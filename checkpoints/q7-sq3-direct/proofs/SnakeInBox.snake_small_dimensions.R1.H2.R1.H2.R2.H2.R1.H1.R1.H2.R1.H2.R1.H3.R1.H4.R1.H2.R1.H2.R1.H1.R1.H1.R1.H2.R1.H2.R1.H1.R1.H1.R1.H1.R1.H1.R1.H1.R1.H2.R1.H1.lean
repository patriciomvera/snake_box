import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 1187857) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114909770817673) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 31337759285257) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 31338833158153) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 127007486173319)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 40136939708425) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59929625468941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)) (.fork (leaf 131406606508239) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858316945) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995625029)) (.fork (leaf 48933972254741) (.fork (leaf 64327672045637) (leaf 51132995510293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 135804250415303) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 136903762043033) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 62129453998121) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899561) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991998988336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (.fork (leaf 136905775456473) (leaf 141303956283609)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4325689)) (.fork (leaf 4227389) (leaf 4243773))) (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4407783))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 100067101294636) (leaf 11543207980)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2b2b586d0a920ebf03be81e901f6c07e003f2958b10add4b62ac368549075f81df40f480fb603f001f94a5b0d61b42a483afc0f4807a607db81f800fcb4dd2ac2e87ad03d91547e9b5d58451d5e076003b203b581dbf5482a6e605e9466b3552117be05f003210190c0c8a0672067301db81e2c078c03ff15554119c05656af3213000986056d0b5323cd90d4886a6434681a401a3e55ee421a157844dc885b802e52e8f82b3215200b7005ca02b3345b45d4851450f7b55e003fcb53b80fea8b6f405d06224dc90b6e15aca30dc405c07f542b3218880f7a8a8f028e155bd0b9a55946ad91572caacca87d43462a75d0d1a05de48d5056542f5345b414ee053e184623ebd1f3c865d17170b8912f50071c438f2a0550dfc07010332819441cae0e7f03a70397817ec84ec5c6f056542b3217a919aed16d021a09ac90884046a037ea1c010e0886fe038081c140e18072a039701cf80e940751038a83a7c0e8455664a0f029dc0a7c0faf6abb0f9e82b2a15990bd48cd768b6955a914ee053e07d7a3e799d2ea6b2422101bf50e008704437f01c040e0a070c039501cb80e7c074a03a881c541d3e07420bd405078a9388651032802fd90cf284ec02b1306482b3345b41e6ca6e402644fda82e69559d0869559aa2db3a820800a8f802f422f3d72de85de03522a75c0d1a06a00366012550928847905bf82079085c16520aca856668b6814500a2c0a2e02b702b580ad80f8f43deb4c48151f41beaa8a05b82950d478848f154c111bc0ea603ba01df80f02078803c69547c0b70056668ae01520aa66553444ef52f2aa940eee821a011105fde3bba0acc8cbe02a41549d0f6207e407ef81ff6a905538e769c15990990551d45cf01eb01f7e0fd62a3ba15950add4d8a0acad16d2a82816e0aa28851402b714d89a9c43dda0accd16d2a8834e543ce55428aa1807b607bb4ebf82b3345b6a04d45b40ec40eff03ec81faa8afc15950bd28a2e2a76215b40c4454fa42f881d880fb207eaa6e9040042f4b53bca5de84ca04cb01d581dcc07a30278a90e0b5343d5e977c16a80b7553860acad2f443b483d5c0fd4542c42dc02b3c0ad52a620b934bb208893f6a0acad49e429c815b4159e056a2a69a1da41eae07ea03fe016e04ff405ca9a5b54c9475f01e8c0fb207e32a3c21599123c04c82977d43a8200217a5a2da54b7457b815f00afa057e02f881d881dfe0fde07ef81018081205ec02dc0172a85f41001a966881603b75444aa5895102a3bc1599a2da06422a55a2478099151420aca856668b683cd914fc0a77029f01ef51f5e8f9e428e0c0f03adcc6f2a8385458a91d056642f52335da2da0cce465b019700cf28bf642ac0317c0af486804a7eace782b3351e515dc0aef0bd421c550e0207002a4221dbaa3c417a5a2da05b82a3c2ad6517be0642078b03cd974fca6b283b3547602dc5298a977cebe82b3217a519acd16d05ef819080c8606450339033980edc0f16066f83cd974ec85b802e68e9f9186e0a8f028e0a6a14d64887f037ea1bf80e12279827a4892cc24d41599a2da091e026401520a896864203b70e9d9186e062203dea9b914d4c10010934d443440b0205c094c094e2977d394aa1614bd0a87e85b8a5dd516d2a1d13af91dfe0fdfa2bf049a466b345b40a940a96054b815300ef807d903f20127819bc06711f3487b6824d23359173e05d0078703d5c0fd407fd02dc02f394e3423e826e4a3dd90b920444a5d9056542b3345b4098004c102610130c0ad20ad72a0423d5c0fd407fc03fe81e610a9005b828a103dd90889451609348cd669fba2a5c0a980ebe03be01e8c0fb207e303f2033780ce2079368b692720a5de1eda0acc85e9466b345b4a7a685c929ea22f7c0be006420321819180edc0f16083da1a910d4c868d0348035dc1a3e1d4c02dc0ba900f7aa6e4028e0c0f03adc2ea02753813e15d4404d002918f9e82e753d2a9e553d182dc52a1a9e794e529d3c1001a7968816040bd2ef8311539182f4a335917be05f003210190c0c8c076e078b03cd920f686a4435321a340d200d5e06bb81b301a3e056642a4016e0a762862202e53e6782b3345b40f7aa6e4028e0c0f067ce1d6e024ca98b9043c10010934856642f4b4dd109940996077301e39129e8548035221a341a5c0d5e035a94e050c4413c64da3451608008816040bcebe820034e3908194dd2093485e944a7a1a910d1a0d2e06af01ad4a70885f1a6e953790ea813af90accd16d03d8897740f38a6d103cf21471bc8410010bd2d374426502658278c16e28ae415951e9c07da07eb81fc0a6d8856ea5eb5362a5eb04c9075701d600eea07a507a781eb8a27889de9d7d056542b3214500a2c0a2e0517815a015ac056c29aa21e750b705298454748ac8200b4d09082c08de075301dd00efc078103c683bb90acc85b8294c344e5123c0a8e02220172695bc12690acc8cd668b694ca5152e054c075f01d800ef807a303ec81f681f7e07e4024f033780ce207b647bfa16e0151e314e294c22479f34d4c9d0b714aa2a648876202dc52ada990a11141d4f4c220accd31343b181da81dbc0759475b22a3ca2da05b8292eaa1dc629c0444a0db5311421a521182b334c29151e05480ea821dd80b714ac2a60e8f1702dc5162a981a1ee10b704540a4bb52fd478783ddda5be85c902dc5139a8b694bd90eec8eef58a7115d40b7149760b714aea0b7145060b7005caa501077403c083bb90b71450a0eac07a3a0a9093642b322778a5be88de04ab83a980ee8077e03c4016e0a562051ca56f52d742a483afc0efa07a407db01f800b714ace119c05b8294c22478a59e8f5703f509c6a73bc126919acd16d296121528152c0a9702a603af80ef807a303ec83efe78ad4aa0a57e8762a55552bd428a4ebfa95c21da81e1e05ca289cced3a8b6cfdb849b345b4095851611ddd516202e5513e848f14a610b9a0fb6a5530af607a783ed80b954a9ea27344fa0ead4152a2da0764077f81e041fac0fdfa19905654261815b80ea8079603c701e4c0f300f1ea2b9525c02e514a24a51a525d078fa3dbc0f38077603ac81eda88cc13241d5c07a507a7d21e82b2a28b8a50084c9075703b9c0f4a0f4f278d0f1e8200217a5a2da526c457b02bdc0af8057d02bf017c40ec40764077f81e040fb20fd607ef81018081205eca17d040042f4b45b4a19a84ca04cb0265c09980756075783b980ee807a307a701eb2822c277a92c43d5c0fd4271a28b00798824d215950acc8cd668b6814700b94523c42a503af80ec0077c03bf01e8c0fb207da07df81f900f26ce8866e4a2a3c0a2c056c192c83dfda3f0314e27fd040042b2a1599a2da5222440b0205c088a0ea603b181da81dbc4dc96769a2a3c186e0516056b015b01d6ca87718a714891086947e2a2da25c6a0d9516d282a1487915ed485a0acacdc96769a1874187e056c289ca97583b8c1d901dfe078107eb03f7e851416e0a40651f8426483ab81dce07a507a781eb40f64079d689ca11100b9a3c7a0a920ebf03be81e901f6c07e003f283db9a272844402e68794a8bda21fc0884044428ef947c10fe007fea3ad51e7457b01d8c0f000f4e03ed03f5c0f2c85cda23551d645cf01da81e1e07ac07df83f58a3981e66088a0ea7075781d800ec80ed6076f81d550b9b44e6a31251cb446f03a980ee8077e03c081e200f18077242e6d1188200a20b90dfa8700438221bf80e020705038e01c840e5c074a038a83a7c0e8417a828c021724a2fe056642f4a3359a2da51a94321819181e6c8f8f4547875b8283c2ebd07cf211e9500c1599a2da0a8f0eb705078a33687a303ec81e4d1efecdc9575e87d85a3221f2a0800d190440b0205c0ea88eb666e4abaf43ec2875c582006e28200345b4a0a850a342068f92d4ff737260c840ede078b81ec40fc80fdf03fe83cdd0b9b445ea2dad2621eae07ea03fe09c6a6e4d45b40f700f6f03ce01ef80eec075907bb01d680f7a0eee07bb81ed80b9542f60ed8078907af01f840fda0ff607ff816e00acad14042b70172a89cccf9ce6b417366e4c17280b7050cc4200215950bd284c102611450115ee057c02be815f80ec80eff03c083ed81fac07ed07ef81018081205ec0802a1a340d9945120a393f6aa11005ca0b2705caa19b0af602e514336769d44e8a19a3dba0f3a8622783709de9da7040142b2a17a90a280516051714489099a04ce04cf01d600eea07a603d701e751e7cd1232892a1110a2323c7a0acc8a8f09ed3e450acd5110288d1446ca23ad1190f295104688cd114a88c875583cb29d666e4d4411a228b097431ecdc9879b81dc80f340799a147091e26e4a1874186e063d0c0506ef4a1aa510328812d900088807bea1c90fb79b950401449b2335da1d650e542a682a7c1dfc07e2025503db90f809c6743eea71e8384825b34df8811840e389ca1437f01364eb6417a919ae8c8f03c681ef90b9c7236a1c207bc077703dde85ec1005126c856642641435911cc08e7025601e280b9c29d9092d396e8bef0401420a01db40ee0075a475ba11103922da520c4537260800856542f4b428ca17a8af702be015f40afc04060204817b01ede8a2e284b0cd682b3337250c3a0c37174807d850c440f1f437121b919da68548034681a400a28063d036f01a9809901bbd03dca17383466396f13318e3243dd42778a10e040042f4a33599d7c8af702be015f40afc04060204817b0a110309b436621b390d1a069006f7036fc1bbc0bcf42f4219050c808685326d0c3774dd056542b3214500a2c0ad602b602a3ca0d05070252f21874186e063d174806ef4a0ecb96e8bfd079047972ba6c3848314e28351c2583e0aa1dc629c2e9b22d913f39126cc7d10acd04342831a9d09612e863d7517049a466b329790c3a1f61437121b914bc8868d034801b780d4c06f802f42f70dc40410010bd2840e026481328132c0997026603abc1dcc077403d203d380f580f5e03d88101408100bde02e513d300f38cfe3421a015950acc8a8f280f214500a2c0ad602b601e794da2a6b258a70a1dc0dfa8700438221bf80e020705038e01c840e5c0e9f03a1050783adc2ebd079fb3b8c08f4148a2e9a049a42b2b1a980f1cb0976806a24dc49ac4fea423c01b79092a84924346829dc1a7c121a0acaa6b2438221c140e841d6e124d93b8c49ac4f17274693fa90dbc8dbe46dfa1a341a3c0690035201af41b2c06d0036a81ba80de40dee069781ad80da806e806fb01b3864aecf7a1b9d2fec866b22f3d0bd09851124f21a14175d3d560acc8cbe054793f649f8c078e428c817389db005ce9dad093642b2a15990a28051603cf2ba6c50ee314e22d911f4418ee05e30236a2359384a045505bb2727e2c9c15950acc88ce028e13e7c9f2e856a029f029dc1e7e87a167a833ea50dbc8dbe5425a11e0175e068d068f036bc1a5e06a9035b036d816ee096752e607d78229c926c9ea0cf12436f236fd0d1a0690035813b75186f3dea2f508713438aa1bf80e02071c038001d0543e4159549364ee3126b13a349ec08c3727ba21b791b7c868d068f01a901b5e0dee069781aa40d6c0db605bb93de41e7ecf7a5425a11e0175e0555189907d7a78ed3c658dec159508f44f264e888154a776c1595309a98510beb876e40d1a07aa43d4234b80d6a111142dd13a9c5d402872174d8ba880f3c8f3f42a8a5dd866b2b4240c80864167a893d509e24249e4c2882f3d0d0a4ef79db505655425a11e0e7653b7866b461443b7207aa60c507a882b2a28b80b713d1e12de15445d67056542b3217a919aeba7803c733c9d0a720a76029e81e851e7eaeb1421a01320122c065d02e7086740930a62e53058387939f486fe0328819401cae1d0245fb219e50d12f1c60c453c7a09348565466b22b790a4685224326823dde3e4b424278c100112cebc2d092b3a926feb06a4035e9edc86f3a935037ac127819bc0671981b06de46df236fd0dc2868d068f01a400d2606a4035e836580da006d5037501bc81bdc1821069781ad80d7806d40374037d80d4406ce037a81b2992bc37b91bde868d068f01b781ade06dc05e7a8fe47b68285e0d4806bd036801b541bdc184d4c10836fd0d2006ce63e10d77435e21a341a3c0dbe309b067c12ce93b650c5a482a3790335a6fd21e7a3b5ea9e44c9f219d0eb7068cdcd1537250c3a0c3f0fb0a1b890dc686e44346834780d2006a006ab81ad41b1c06cc036d01b781a7e0d9703534e47a75dce77a75e016e273bc16e00c3a0c3f0fb0a1b890dc686e44346834780d2006a006ab81ad41b1c06cc036d01b781a7e0d9703530172a723c1c710e3c86fe038081bf40e260e169d1d25cb4bd421c4d0e2a86fe038081c700e0007413b912e2e171225ea00e38871e437f01c040dfa0e1670f917a870f90d8e436521a340d2606e1309b049a466b215240a940a9603b001df00f4607a503ec81f840fc607e402dc068249cec8c3702e54dc9a735017289b92861d061f87d850dc486e6434681a4c1b1c06929cd105cc0310cdc982b2b39710988298b13fc85d340f2685ce139d068cc4c9e219d7345056542b3214709ca0843413a1a9bac15bc8a77029f01f4163781f2a0aca85665e460ea6d0fa084c0026402b7914ee1e4e0800849a42b2a15999c2484c002608130809860ad726fab384c9c4e094f446f0237c08e40ea7077381df41e1e0789078b81dc5151e051c022207d780f06b6fd02e70e654777c100109348566422281118111e0ea6075703afc0ed41d5303aa29b640a38477144fb827fd0b9c062e1cca8766a703049a824d217a1179e8baf02eb02eb84b78a2d242ee82ef89beace0443b181e004a7c12699bf6094f422283a981d5c0ebf03b503b7a6f9423781d4e0ee703be83c3c1e2f37ca0934875903bb094f82b3337909bd8876c03b333798767c12690acc894f43c481e0d0f0a8a8f028e41d9820021269086832e166ed0253d11be04700249017383b8c100109348565420501118111e0403040709b6573b60b1704d70165109fc8b7f02b5049583c14bd58200212690acaca5e429c815b00ada0acf02b5134b508140445044701120094c094e075303ab81d7e076303b501db01dbc0403040701274094005e966b41364d17ac0cd642c293668179ec245032029279794c868506f7a1a341a3c06cc036e0164d16ae2efe0dbc8dbf59750ad9d0d1a069006cb3e7782b2a159919acbca903b3335cd0dbc8dbe4370307812fec32ea0346834780d220eb646d781b881bdc069e06db0377c16ee2bb74320ade3819ec05c2451b9107d0920053d08fb056542b3217a1175c41df0767a146883b20759453f107843aa410d09aba85e945eb0ad9c179e8585212282cb90c809070794d056542b3217a59a6286ed46ef2377d0d1a06900348834f80daa06e2036701b800be48b2e42f422f3d799e0b7f02ee03b3d08ca4d3403aa29b640b9c2663426401d651bfc8a76029e837fc0eba875c438c024580ac0097f58590565453b81219a36c33590c8286406184cc848200212690acacc81446f0237c08e004720252012941d4e0ee703be81e001e1e0789078b8203c127e4ce003b8a150014fc0a77029f01dd91dec87796685210d00bd2bca903c1b33e517ad3422991ab7d109250566667e819050c520c570777a5d34155c0458026c0dac8507c1bb50d1a06f20657bec782b321e0d99de4c8d421a014708314078559750e0e5bd0415990dda8dde46efa1a340d20069106f701a880dc00492421a01470831438d40f0b056542b3217a919ac891e2659229d80a7a0ef643bca1738122c065d1e548d7c52fec05e845e7af8d9175c05dc0346874090dc40dee037f0597519ceb8d4070f01d288804068103c2afb1c7e403809449728e54182c08fe167b02fd90ca20ccf42baad3b83bb2111079524ca70320217386be297f605e7af8d90d1af29a0dda8dde46efa1a340d20069106f701b000d9206e0065f017386be2b8d403c2b3251709e077954f32662877b21505122c065d1106814805ab212620bd28cd64320a190186144c8445eb0ad9c37a10c4e0bd2ab605f6924dd82b3217a519accb74262d22e781dac078803d681f801fae0ff603fe819b8219aae94436f236f91b7e86e04346834780d200691034601b880dd006ce06ef8bad00c82864047bb218380b2c8434028c8c40093fc317a09348cd665d2210d098168549054b815300ec0077e03d281f681f7e07e103f20127809420cde0338930e00f26cc25575a210f00d18868e661921a341a3c1557036f01bb40db82864179f0565453f029dc751087d04ba6cc1ea60681ed95d688876027801a310d1a0d2e035a8373c0dda0452088d064182b2a15990f6ccc1d453b81f410a382e86791905e943c9b30355316868c434721a490d1a0d1e034981b780dda06dc037302f3d973e19020acc84c87cd3040042b2a17a519acb7fe25d5aeae82d38185a0bfb017a1179eb83202ea81770493606414320291ec85e80629067b81a1448e0860e060f0fb4819ce859346f7237bd0df08582041b01a341a3c0690040f235fc0d7c06ba0427810a416fe05bd1f1b2f87c12de35f5429d12f4097a84bd347db915003cb511e478f52f210fc407e683470401449b2159908ea077242e703bdd0990e13a97804bc243b681d690ebc9d920eab386c25decbb882b323cdd2a072ee60acccbb143cd25d34099106220acc87b9478fa1ee92a8804c8028d29a28a8181599831084c80797b0764797502a148f6b3ca0376a6f11179e868d956d4b9e19f1a12690bd2cb9a19ad3e900be5049a42f4a335996f684a1033892e290dda8dde46efa1a340d20069106db81b880d9c06e002f9216597d222f3e0bd2864065bf82f3d0dbc8dbf434681a400dc406ce126e85f29725017a51b6e06e22c1f0cd64bfb017a149360641467b8adcd6e2412690bd28cd645eb12c5056ce2dbf0866817a1179ecb59462b927150c82854c0376a1bb91bbca4900346834780d20308e069781ad80d9c4ad7165d049a42b3217a519acb3e342a482a5c0a98076003bf01e940fb40fbf03f081f90093c04a1066f019c41efe87b6451b12c840c8286404de7818a40c000c6603ee22cb90d9886cd4367236790d1a0d1e034801a440d180db70379034bc0d7806e8069b81b040dec0bbf5af9816b05c14ae9d170d01e4d0990f99a080086ed46ef21a340d20068c06db81b380b2c8b2e45dfa1628161c207a19ac84342583a15240fc04b092054291ed67941bbd4de81bd7862b8926c320c12690acc8cd665672315c0c8286ed4377237791bbe868d068f01a400d22068c0352036581a5e06b6036701b805d68298b143e843340bd08bcf656992b75152e054c03b001df80f4a0fbf03f081f90093c0cde033881ed90a38b87a093485e95c190c23853400593430182c380a0084b208a5040142f522bf80f0407da833d040142f532b1915fc078203ed03f5c6ffd067a955086ed46efa1a340d22068c03700bad0219a05e845e7b2ad90ec0077e03d283efe55acc23a054412690acc8cd6454b815300fc207e4024f033780ce20f7f43db228d970f415950bd28641432026f3c0c540600253f92a5881508b9e03c401eb494fa8a7f1d3c029d80a7af1ba0aca856643bf01e941f7e07e103f201f711efeca7d5d3c0bad10a7a0793434621f290990068d051b8f1800d9806de1c3d87de83b003b5a0544126919acca66205422a5c0a9807e103f2012780ce207b64ba68b8790d18868e4346834780d9806de06cb8164d179e8b575341049a466b22e7c0ba210cd46df234781b6c956e0934856542b3217a519ac8cbe24fba2e78173e05d002e901da41dac0f0e03c401eb40fc00fd707fb01ff4127c04a20337019c00bcc86de46df236fd0dc0868d068f01a400d22068c035201b540dc406ea037401a880d9c0ddf2508214500a2a05160517015b820108f7645478c53850ee4a1a45eb1288d0868287d1b7e87988200217a50b2c8b2e430002c3818fc881e42c5063882f4a17c95b180fee62d9210d00888059643cc218397bf415990bd2a3e80320a19011eec8a8f25030165956ce43f60acc8434143e81e610990051c24ff0dbf4804417a520b80c5707f3217c90c6841d91fdd049a42b2a17a519acc8e942a481528152c0a9702a603af80ec0077c03bf01e940fb40fbf03f081f90093c04a1066f019c4932089f7028b125200f26c9be03db3272015bc8d8e4364a1b290d1a0691034981b881bbe06e10320a1901179e8c5702f9218d0ff8c1595098004c47cd305e9462b8190524148dde430181a4140b417a513bc2e896483013002a06499103ee326b8790e85e9647c019010c1c0c1e2481859682b3217a508680876043788fc92c1a868e44ef826981a3c14e002f921af80c80860d029804c7c18cc063403e821f790ac011114384a1bf81c7e072504fb05119233105c82b3217a51efec93b24a401e4d0a9005ce24a901ed95d12a3e824781241891f404c00a81925bd920e246602f9219050c8091480307030789206059342cb22cf847e485e65f18068e82b3217a919ae87dc647ea116017ee0585247901f29155c4953421a086746a08a662530c22fd91a2c065a030a838790e2086fe0380868e11cbc06890af549110bd3056542b3228d83fdc1daf1f332dbf5098804341f1c8ade82b2a130c15bc8d8e436421a340d20068c035101b3850fa04955f30849482b2a15990a280a2e0517815b80f6c8a8f143b8c53875368434135929d0d0dfa8700438221bf80e020705038481c700e42072e074f81d08283c1d6e175e81f297a42047a03ee2125508b0269223c2a1a850ab40d1e19e7a1af0868490dc165c913c4320a367d0d1a0601034981a300d64736e48cc6f3e0dccbe3e4349ae8d83662367d0d1a0693034601ac9d82c317891ecc8f80c830dcf5f3606e98376aa961212c17a50be4ad17192d06e2826a01938291c35dd0d78868d068f01a301abe06cd7ccf056542b3217a587f28514028a81458145c0a2f02b7015a015ac47b345eb02fdc91888ebf03b081df41dfc07a607db81f880fcc07c047b722a3c0accc8c54264011105d363d2103eea9a488ece3efa8fd01e52915e075903bb01ee00eb40f77077701e74917447e81e3f0566448f06028099048b35e9091d9e2f0cf4840f72c00023b387baa442260289142840142b3217a9099a04ce04cf01d600eea07ae079f21111f2341005126c85664222013209120454024441225d088b15127a420401449b21599088804c824452105811cc08e7025601e280f1b051e8a8048874753c575a442b1d9e2e951d9e2ff521e890f8487e23f401e580ee521de1d4c076390ef08de03c04877875703b9c8fd03c7a90a8859a243901d500ee2f4860800849a466b3215c90bc88df02380f92d3eb686a04351217600d1a069006f7036fc1bbc0ce745e7a1a14dd251819377a868d036f017a139d605d8379d0400424d21118d9641599151e093642b331fe8905e079a079b81e410eaa0f2e58a70a1dc08b047f75359211088b6286fd4380216a80dfc070123c2a1cb80e60073407338345c0ab4063102bd216640ac60b0f0256a2ed82d4410010934c81623f421114111c044803b603b781d6cc41f43b32c53850ee05aa022c11fdd086826b263c2a19e83cee868d03660161459741001093485e9423803a9c0f120f17040783bbd7c96b14e035021a890d46c7f7434681a400d22043406cb037781b3c0b2e42cb28b410c000b1745ab8c7e83b503c3c8fd01e66126c856663f701e681e6e079047972a1dc5d371f4a8fd68ede078bc7e8a3e391fa10f131f628c0cc7cf034681b780dda05e863ef06f38612eb0fb50fb0cd643360f9498d348dd64ff9a87d8777aa1dc5d36093642b321e0d384ac7cc4231a415a30321a340dbc61460802893642308118c8f7212b60802893642b321db01d6c8766422c0a1dc5d3608d642308118c095a855923db21364260b164e0accb6b223c6ad5c8200a24d90acc8cd662d1a19b00cf445ed23b8211141d4c0eae075f81d8c0ed4076c076f03ad90eb2c41f43b322a3c629c2877022c016a88f0a26b2174d8235908c204630417212b509b205591b590140d0a1c050d027b21c794b648701068b03979207c15990bd48cd742f181bf50e008704437f01c040e0a071c039081cb80e68073e03a401d281cce0e9f03a146b382224544a352216a88e4647564c0511da50efb1d9e8ecc0776192e475782b321320175c05e8436f21b810d1a069106f70377c7c0288de075383b9c0f0115d67b92f8060934893642b3217a519acc727239601e680f320796079b81e411e3c0f2e43b881dc81e3e875505478a1dc5d36325c0e12a116808c604ad425711cc90d1a06de02f422f3d19ee05de063f31a944a7c17a50da006d5037102cbc799e17ca0800849a466b31b498d9d1c920efa0794635da60cd43ec10d08e3c8f6e422211b483ca415990bd48cd7637881ee00f7807be03ad03ddc1ddc079d03dcaf1fd08b046f24c05017384cc684c80d19a1bf51bfc8700437f037fc0e020e2e039081cb80e60073403a201d280e4c0715073383a7c0b32141e033ca1968481e0ccf43029c3ba3690f1f82b3211108d8c46d203cd01e640f2c0790478f01dc80eaa0a8f143b89ac9629c06fd438021c110dfc0701038281c700e42072e039a01cf80e90074a073383a7c0e851b120800849a466b31aed11be04701f25a97593eb686a2431a033ddf1743c5c8d763cde8d820f2e422c46b88200212698d7688df023802eb8fadc17a57caac6a5612f056642f52335d0bc6079a0a0f016640cf29d6e032d015905d7a0cce42bd219490ab206300304956682e71d79831a2440a345a10d08d3e0776234745e1822211a408d34077203aac5b18200212698d1c8470049f8f92d45a08bbf435021a346dbc1df40f28be5563032baf90a74159919aec67403de01ef81eee0f6e03dcaf1fd0f7485ba022c0119411ae8709437f01d380ea4141e033ca15900c7405e03e1f040142b3317488cc68415020b01e280f1a078443bc21e19151e05ba022c011946fdea5b411af0566632d21e981f6e07e203f301f750f80c49f1f7d040142b3217a98bfc4649231ca1334133c07ae079f21ea51eacc5f9422c011940ae82d1d0a07040142b3217a915fe058003f603f3d0f8487e962de216e808b0046504c78235d26f4a1860acc8a8f049b215998c3684c604c791880095a8713437f01c248c5207f803e221fe98a7518990fecbe710f91462303fa0a1dc3e1c16e88c0484584ca10ff707ff01f191fdec49e1fcf461547fb83ff80f8c8fef61660fe7a30903cbd0f0b18268c1a07f603fa01f0d50ef16ca2222c603478b83cdd8c0c868d036f1bf5834601a9050faf9568c020f8e83b305ea466baf94d74dc1599301404c822a0117dd0802c5c40bd5447322f9a1fd980001fea8bdec00003fa0dbf43e1c1fe06dfa1f120bd285d80dd0a17a10dbc8dbf434681a400dc406ce02f921839880415990f70075a077701e740f728f1f5e3fa1ee94cc684580264011940b742d7e0dfb0401449b2159908260414022481128112e076d03b803b391d6e87684547c47a826681338133c07ae079f21ea51eac846575470cd743f601fb80fe20fcf43f4b03f170a0863a121c87098232c5a082b3211101e5e8f2e43cd01e640f2c0f3703c823c784d648a8f037eac539689d14218a6445798b15093642b32ba6c5d3808d64256a11540ac64593438e296c90dfc063a6d6f04014eaca75b90c46062403a12c4150e0a04ea4c330400424d31601088c044803aa217580b061db94d1a85a18200212697a4288df023801dc50bac7d6e3014455f475703b9de90c10051e1e0789078b83bbd5daa9fee174d875b90c460624073fa1d090dfc07050383038b80e380e6f03820bafc33f4c4168ab88ebf03bebd2182b3213208a804556422201d6629ed1551088b14e68aa407598a77454422a7a3c3de90d15350f12f4860b9c454610ce84a600f901d6e0d199dc89b7ea3c5de90c1da80ed80ede1b7e8eb683b281fb07cac1ee28a74844403bb3d21a29c23a9de90cf4851e1e0789078b83bbd6dfa1dda0802893642b321054082c08de04730239c1d4c078a03c681de11ddc8a8f228ba111009900496470f21c450dfc0703073f838f83adc155d426d1cd1866b21dc98a1ca87d468fac3ed0d202470437c165682f4ac25d7caaa47043070922035243359881844d34376a37791bbe868d034801a440d1806a406f701a880dc00ce742f422f3d177c05dd220f910cc89da88de0777311b15d4a04440ee5040142b3217a919aec447431311371099a04ce04cf01d601dce07ae079f21ea51eacaea57cc10401449b2159988628414022481128112e0ea78879040042b3217a519acc46611692339d487e0dee46f7a1be10df28c7e4346834780d2006930633018d00c1c069503500355c1aee06cc036f01af81a3e06ba06a79107c0b268596574b817a1179e8434041b02dfc16fc0a4e2236112710ec207a607db81f880fcc0fbe43eea1f011edc8a8f02dd01161bced12487c962ea503cd01e640f2c0f1e03aa83c7d6eea1e4208008401449b21599123c180a0264010f981f8080f0214814740a624479223c211240894089703b681dc01d9c8eb743b421d690b74df9a7c561e760bd48cd76239911c10c4d0b221ffc07c65b5f8f77a163b11b580001fda800105c20acc88de07772ba94151e36ac0ee54461434681b781b9e3e4e179f056642f4a1a300d4806e206fb817c918ce0d0f463f2f939177c05dd031481ba11a3c06a106df017a1883e44332223a23781ddcaea50547be638200a24d90accb6cf2218a10500892044a044b83a9c0eda0770076723add0ed0875a575282a3c0b7444300eab049a43be98839f2ec42f822237e6a215212690acc84c81f25988382b328af90f120f1703c1a1e157c968eef43bb22a3c80649a4a0acc8445075303ab81d7e076303b501db01dbc0eb643aca1d991d9e8a8f023290765629c23ca487826b2866b30d1c88040c7e462f290fd0dd08683068f036f85e7c33590dda8ddf434681a441bdc06e00673a1a0c5e7c10010934856542b3217a519acc2da432990e7d111c0448075303ab81d7e076303b501db01dbc080e025010ed887943ed221a39077c0c808ecf4376a377d0d1a06910371037b80dc005f24673a307c0d06065402cb22f3d0eba843402600130c0a8643490ea905e9466b219b0878406404306817c987481b8e0bd286ed46efa1a340d2206d506db81b880dc005f25e6782eba02dc17a517ac43aa4315019050ddc8ddf468f01a441bec06e01f4ac28b866b30e8c0c8086820673a37bd1a3c7d8a1bbe8691037001616122c10010934856542b32335985fa88de046f811c008e20472075383b9c0efa0780078781e241e2e0404040781270864c84c00261813100ad20ad703b8a1520867e435f61bbacf28379e86ed4346837b819ce868302eb05e6a1ba23779255b0dba19ac864143202315c0d042426692b05e94377237791a3c0690069781ad81b6c06960229016140b868bff219b01739af8c17a519acbed221a3819010ddac345034681b400dc40dee0597817c919ce8c1f032a01a0c0b2cba6f077b210d00f0a85ce048b2a9082f4af9b866b417a50dda868d0371017c9183ec40219ac866c2197a1bb50d1a06bd037101bc87d370cce0bd2850044d33e7d82f4a17c90c200a5f195d05e94320a19010c58062a0306817c90dc4868d809d05e9466b30c1c0c828640523d81a080c1a43194315018b40be492ab6f590cd64673a8b491bdc8c570346b49582f4a335986140ce75169237b90c00068d03660b2e866b233dc496417a219ac86ed46efa1a340d220dee0370017a1179e8683334d42ea217a21bb51bbe9bc4434681a44497624ef2ab705e94320a190148f6060d205425fd818ae062d1c048bcf82b2a17a519ac84c10b5326d190d4c8d4f4341018340d2006930dfd01b900df218230c8305e95fd6908d917ac058521580f2a88570c2c10320a18a818ae42cb215fc0a8974db8509975073cc2d4ce5be6d723e3a0acc87cc43ea21f111e5ec0f30f7506ed60a0a49b8b5321a910d4a868d068f01b301b2ec37e49640b2e436621a340d4806e206f705a99e56c10010934856542f4a1114111c0448075303ab81d7e076303b501db01dbc040304070128085148434125902cb90d9886ce46cfa1a340d20069306f7037780d640641432021804493c84f4026189b643acc2eb8c4150a090dbc8dbf597501a340d200d9603673e2c82b3217a583ec42450320a1901379e062a062b8180418cc0766475b228dc84d40ecf61380f8c85e7c15950acc84c0026181d510a9100020aca85665c11079dd39c8186c4346844f10df08d5e036601a400b2686d805ab82ddc0bcc8bcf5adb21754098004c3023b01d51087c854802e7013c5802684994270815681c3c9fe6437f0158c08c6ba2a19ac86ed46ef21a340d200d9603670164d162e9e77433602eb87d2a064c03151d318200212690bd2c1401f691059c844685d619e50c4010b063caa42f3211180890380942d0a1838704a1b520800849a60eba1114111c0448075703afc0ec6076a03b603b78101c076660ef83b3d83c041f3421a01659165c85e96103019010c1c1101458ba1b8d1a3c365e0aca85e94376a37790d1a069006cb01a880d600b1743088279c0eb2a6d942618a53c24ac159509883ca3179f0566428d015950accc1e303aa2130c56c0c1e803aca2a3e0ecc17a5087a05964307018456c0c15990a9004c8800117f6481305e94f3ba73900d1a05f24376abc9981e0a4799e8410010934856542f4b05152fec169c1bfb8b51c30b416a61cb78f99c0bd08bcf5bff0ad81493605d505d7819050c80894f56e2218a4493c860e060f025bc097804ba021a037bd0b268ade468f016080b0c0551035f0207914cc084f20d423c790f3a980a7c5741a047db81f880fcc285a07b721e513b241f46833c1503832f040142f522bfc0b00076503f60f3b03cb4159983108aee026401e680f320755079b81e491e3e8f2f43c8a3cb950e41d6e52914182466ba33bc0ee007f654d187faa0be23fdc1eee879943eb2a170ec9505e10eda07f454d187f88200a24d982d8c17042dd0a68d089208976c63056647d3a1ee582d03cba0acc8f2f43dd21f510a90764a08028936420a8105811cc08e704ab812b01d4c078a03c68f2a8828ac1544bfb05a70086816a60beb2dc482b3305152d382d470c2d05a987cce37fe077721dc9151e051c0264012590b9ccf9e793024090320a7db198a47dacb53433590cd8067a05d7102d581e21bc412ce819050c808629031683198823041016091102a10aca8566426185a990ee486a646a7a15200d200693037201be430d8dab20aca843419f1a130c2d4c87724353211100d2034361ddd040142b3217a9099a04ce04cf01e980f5c0f5f07b303cf90f528a3702b32335d08b017e54390a1bf80e4a074e033ca159050fd03c92d4c86a6434801b605bbc10050acc85ea457f816001f9e87c243f4a1461e66c1520e9e4b425fd7c1001093484450223011201d4c0ebf03b50100c101c3ca803b33038d50761bb60aca85664320a19010c52062d075b2d7d10d1a069506af01b306f5884c0026181310146e04582066a1b950d2206d916ef093642f4a178c0be49101431a01838183c0434021f23b3d0b2684f15de5a16e80b0404d003852b5991bfe04a8039a839f8176e16a681608ea6075703afc0ec7029a3788259d0320a18b48148868d035205a985a1237fe7ced044503b5409582b2a1b786f5885e6426085a990d4a86a646a7a34780d200693036e01b900df2d4ca0acabfff4260013040986408d203aa3b7a023415990bd48cd7431301db079001b464b5326f100d4886a646a7a5a700d1a0690034983e390d9806e4037c828dc2202986c021a33968200212690acc85e960241012c2d4c84460447011200ea8bca802a401d99809c868d036a836dc0dc40dee02f92f33c80b48ddf434881b80177e179a0acc8cd64320a19012cba0cf6075b21709146e0db6468f01b3600341bb46b6c862d0c8306a44b4e01a35fc7c11d8807816a64de201a910d4a86a646a7a1a341a3c06900349be858200212690acc84460447011200ea8bca802a4100c43b34111174dc17a57d1e40244376a377d0d1a0691036a836dc0dc406e002f92f9ec2f3415990c828640431683ad9146e4006434681b780bccc01802e74013821a0998d412606fd56898ecf866ba12651c3c8710437f01c040e26074e070b03978283c067952079c258371037b82202986c021a03b3d0b9ce3260934893642b2a15990bd285ea466b2178c0bd0bca9036f236f91b7e86e04370acba8496497f60346834780d2006910349810d00d8a06e206db01ac01bbe06ca02f9219050c808c160314819f019ec0c66031a82b790b8485c0455b011d80b043faf43b603b7809400766475b23b3d157e85181439011600b74046505fb2235d5a3a0709438521bf81bfe07130392838380e6a0e7e0bd4014496ffe05a9487a82edd096c07595e160b6283ae4dff86fdadfba0800849a42b2a335911bc08df0238011c408e404a3075383b9c0efa0780078781e241e2e0404040781270127e3ec71fb4a19b0175c3f8d1af8a17380ee284c33eb706da0faeb5b682b2a17a50c5a17f616a3815500c8285e842f321bb50ddc9d31426201a341a3c064d06b3036dc0dc40dce069781ab00d6c0db602f9217053eba3e900229027fd0a0084fa44d7213900c248b1e13cf056542b3217a519acbed21f87a1bb50ddc8dde46efa1a341a3c0690034881af40dc40dee06fb81ab00d780db6037881a880d6006c90370017c919ce8c1603408319c7e2485dc0ed3034380f0a8531077b2150c0cba3f3242600130c15ae05e503b8a17090b9c0916064f2d7c5441a04985c6f811103bb415950bd2be4b456f21738122c05501af8a88340aa207795f90012617e38843404d7216590c22279e19aeab774ed7a1940f86c1261125ca395021a023f809e82cf6169da1dd93adca0620aca8bcf42b48d0f82b2a15990bd28cd643202fbb845a48ce74307018d0183c0dee46f7a16596200078543468347808680783436f01af80db805321f4803bd9179e854302600130c0ee285ce028d38c982b2a15990bd28cd64342818d818ce078542f92ad810dc486e342600130c0d1a0d1e03b8a1b781b2e0548028d017990bac0b1703c1a17380b2c8434719305e9466b21b310d9c868d034801b881bdc0dde02f92b608673c17a517ac05851f4d8faed0d9a86ce468f01a401b6c0dde171785c3866b2164d165cbead0320a1901379e0c571adb21a341b2c06e206f70d5f8673c33590dda86ee46efa1a341a3c069106cb01b881bdc0df706db01b8019ce85c15abf0f9e871a82c5e175c064c0315017090c8292071b6d0565466b22b5c0cfa17a20b122efe0c68a02a19ac86cc436721a340d200dbf06ef019057d000cf70bcd06de036e01b900df235320bcd0db70371037b9a994180c087c2cba799e2efe0aca856902f28d0f836730df9b680dfb90f2c0f1e03b937e98232816e808b0235e0d04060d45a5068d034801a31752415990a38f99a47e4a98a0acca743054714c183b921111b564c01c20043c7908ca04c87547076303c001f680fd807b8575281e590888f65a5db62ef8612f0626672d0cd64336033dc0c7031fa19ac866c0342913582002126911be047002498771827b21c710e3a86fe06ff8ece90e4405595ab906e2437321a340d2606925d1f0d8e4364292bc364c1bb46b6c86405c1c892791bde8d1e036e280a83480377863f42c5c2c9c10050acc85ea426681338133e07a2448b014640ac005354e2c84f682b2a17a57a423e0d42b6019010c82adcb19dea96556628868d062b81b301bce2470430681839ed7cf6b4179ea5e4036f236f91b7e868d068f01a401bdc06e8037abd9c8200215950bd28cd65edaa2b587bba0bcf52f201b791b7c8dbf4346834780d20068c036801b541b5e0db6036702cbc16ee2d8c1ee1817c919ceba6f42c2818d80b140b2e463f2207917fe04190b870400466b217740bbc0ce754eb88ea0175c3dc342f4218d00b1206de42cb2164d0d1a0586036801b547018207a1bdc86f9434681a4c0dbc0d4f72df05e945d7017a10dbc8dbe4346834781b5e06e206db037d816ee05f252ad98819c1cb6d086b781b701bac2567050b063882c9a2df865fcf6a40bd08dbf5e49b03682f4a3359175c0baf0c10a1a340d980de70330a1981192c0b7e0341bd7c866b2c07d0cc2864a064b0c4c0673c10050aca856642f522bd815fc0aff02c001d8c0f000f4e03f701fc4082405b81e76214500a2c0a2e02b7015a00f8487b84547013200b9cf5ea45a48c1f0b273d0d1eb18e04c0b94093642b32f4841f9e8458046b2118c095a8713438b21bf80e0a072103970e0a10ea004d80557050799e7c3359095c08ae02e50f4890b343cf803f4af554179e85e85cb7a1774175c60a6093486de46df236fd0d1a0d1e034801a300d4806aa0368036bc0dc40db603670253d165e0b7702ef0f4e91c3c8710437f01c040e26074e0a0f3d2a8200217a5093084994240811d811fc04bd47cba1174103c858602c9a170d0b12064e0be50cd7470b0397811ac845a1207879dd0cf419e61f9e840042eb0160c0bd086de46df236fd0d1a0d1e034801a301b5e0db6036702ddc0b82859345972106410ac207a0c7a061d0fb0a1b890dc8868d034801b780d4c06f802e50126919ac9bbd12f2217a11f9e84581e7c01fa50bba71fe19aeb85042dd0f3350e12870a5c09a18e80dfc0dff03a701cd5e73c15990a9005ce0264016e1e72c19e5176c2d3a711e05665e5503f3d799496a64da321a910d4c8d4f4b4e031980d1a0690034981f090dda06e4037c828dc30d83ccd0fd3063402c48b5e8232816e87518ef2e798e97f602e536a09e62a2eb94364335979660ce7437c21a401a3e0566575a01728662887b85ca181fa50a3205ba1b18ae141115ee04e19acbcaf434681bb515e41b881bdc05ca198a2926cb2ecf201c24c1729a46c18b00bb0910a1b6e06e206f73531824d2128079208d36434ea1a340d260db7037101bc030e4a19218bcad17521fa1ba118cee0960d20064a037a8661820021269088c088e119f049a466b22a5c0a98077c790905f2462b826989054127819bc0671172407b69e3d16a682b2a1458145c3d9e19ce8abe129f06a443532353d0d1a0690034981bb40dc806f9776d05ea430b0185029c415950ed20f0e0866a1b791b7e86e1434681a400d26068c036001b285d68977a5d4004581439044450b7407094385238591c2ead76037f037fc0e020703072781d0c0e9c0722072b01c401cbe141e12ff210050acc85ea466ba2ab80af4b3cf426e81378105c8bf642c68f0c5785e08fe051f814b1092c865003330198c0864067943440c36849b24abc2b3415990ab2bc9e0830114e0bd285ea5e11813c509a004d40507a17c90c60b5a20bd285ea4270813980a2485f2431c82fdc5fb410050bd484cd026702678133e0ee703d283d3c0f5a0f5f03d903d98082205f602fc0f00d0b92056542dc0ebd90ada16a65a1b86a682b32ee3c76e6056542b32efb10a72056d053f014f414ec0f1e43d021e8975703ac71dd98eb4d0dfc0e1e03a5012614c28ee6e126c85665dca83c790a9015031dd283d5977943ab81defa12a0775cef5a77aa3bd703d4a2dbc5d68985a12330915079f4eed075743cfa0acc8575056f8ecc9766086fe070f01d280932852a0cd505ba29df16a6435221a991a9e868d034801a4c0dda06e4037c8eec8772e0f3e5ddb01ea5772804580bf2a18a40b70190616de3a9c368d3b94756f3ae80acd093642540eeb8772c3cfa0acc88ae02ac84c040a068721437f01c4c7658ba7216dc37fd175a25a990d4886a646a7a1a340d20069368430936466bae9d4121e7c3a2d4c85b82d393b630acb09364390ab4750dfc04643b75056542b32edd50a7205760577015c015cc054602a1815200f4087a2478f2130c6ffc85b605b702dbc1eac87a95d5a83cf908b005034232ad1d82b32ed9d0980057102b3213202f508f1e438a2dff91bfe0b6e03930ead87ab4159575e83b62078f2130dd3c415950accbb2f1d960ebd915ae16a6435221a991a9c868d034801a441abc06b506bb8347c0d7406e4035a0ed21758e07a05d6303cf90ab2ebfe0accbb4042900eb1870508f3e437f028ddd9d410010bd287a05d7381e897614ece2126c8713284106a4435321a340d200d5e068fbb059c1421bf80e4aeada0acc8adf1d91210d0757096a642dc017280d4886a6434681a401a3eba3e0800856542f4aebd915ae16a6435221a991a9c868d034801a441abc06b506bb8347c0d7406e4035a0ebfc7608bacf03d12ec1509ca04e6040f217c909aa736e47e4279e126c85665c1421bf80e264abe18ee3ac703d02eb181e7cad5c4391237fc0e8a18960b703aba66b1056542b3215b414fc053d053b03c790f4087a25d5c0eb1c75ce8adf759f093642b32335d75a686fe070f01ca80930890f0256a1c510e2c8dff038281cb00ea005364331032d851f8295e126c8713072b8e0ac256c24d90acc856116a0212b50ca0071352498a57847f380482002134409e29f71027a22079083204181c6fa13f90a3c84e209f505b80c2d2eb4821a2eb1822c05038232a82682b2a154474e40465141321c950dfc07091c28211b10868044c02b2a13440aa204f446af255f46afc24d908b026924384a4c050dfc04a8237933e90c83049a466b21528152c0a9702a60127819bc0671298305654abc229f8607086e64a9618269c148b67984da1b313ed6bb6e0aca856c053f03dbc0f6c07bd03ce03dd80b7037fe42dc018880f6c07bd03ce03dd9748416e0087abfbe0b70ad660acc8d16065b066982b2a1388156e53b63b40335a0acc8622031083dbd151e3a2002e50e8a474843a4403e0a28d8388c1c4b1d2f0dbbc3cac2338629c3a2b436f236f90d1a0d1e036a837b81a5e06d406db0e9390bac3044423c1f5d87e726f91384ab9ad422d02eb80b5c85c142ef011e0802ce734743e1fa20aca8514028b018f80c7a07c152e307118629c2ed503caae8ad0dbc8dbe4346834780daa06d41cf903f3937c89c25422d0b5e8edc860c8df24159508682f91436621a340d4839d342b60bb6d3a141729ccbce74c741e1a3302b321728742a07955327886740a32e68a0accba070edc83f390a38303c6fe3056642e4817380f2aba07097a03f390a38c75e0acc86de46df236fd0dc2868d068f01a400d260d3e06f701b500de20df6035101b280a3839f1543903f390c5c05d60b4105655cf2a18b40aa80bae0e8e019f91f9c864d148f0ba8073b83e5a19ac8ce75ced83e59193c202b07e72a4785d402e9e2abb056542a8814f808f40ade4249a1574157c121a086832e142e4817385f22a75b0f2b39c6421a0cb854dd605c9192e0e7013a1415957350079542618173464b805654c1921b791b7c868d068f01b541bdc06ac06fb0e6b50c5a055405d7031fd0cfc8c6f0326826b9931c33593b428ce7431e017742d6c17384c9e05664d19886740a38040154e80ced1093284984389a12280dfc082e438e01090abb4159509886f827144219d094c0e32472b28c371cb10e6250f120f1703110e5783bb4e6110f6207fa4fb0a9105cb74e5fc72f807f803110e5783dd43d780c44395e0f39397142f52335d0c4c0c4e0627818a017ce06741c3fa9105c3d4e5b972bccb82726e126a19ac85ca0fb0a1b890dc8a5e4434681a400bba06de037c06fd4673c1db01dbc062203acae1046768b3e7027c2e02ce6341001093485655ca822058088c088e044781121c3b410010bd2b93442650265c1dcc07aa5ca381729ca1c159515ae16a65c3e920a824d233594936064143202e1f80c5a06360673a37b90d1a06de02f422f3d175e55fa0800849a4b4e061682fec38d1446f811c008e2047203c483c5c0f0ab8394376a1bb90d1a0d1e035e81b881bdc06bc06db015950b9438d442b482b5c0ada0401449b2e3793adc07765c6f81de54c1626184a0f038791c3e8710437f037fc0e0206fd0389838fc1cae0732039d038bc1c2c0e5e04fb016f071d804ad5c780235908ac082e5c7903bd93b9888665b4b0a5f427091bc82f521180706286150b1d0566466ba22bc155e08fe04b7215e90baa0bb602e1219e50c9205625b7b04d10a4505e95317083840ef28ef64292214c514be864e030805f282f422f3d175c769a2d4c38ce5c6507fa975a0e32d71941fe2718685ca7065093642dd04445702684a80457b8488200212690bd285ea42e5017a1179ea49b05d702ebc0c82864044a7a608518ae247044b781a34182c060e036602fd90b268586040f2213c2a88384842dd01ee970821d63426e2d78849b2335d0a9c0a9f075f81df40f48388f0b4e05fd82d4c05ca124d8e0c80c808fbe4633011945b1ae14209348cd64fb0a17280dc486e452f221a340d2006de035301be02d4c05e845d702ebcc0ec1fb4fb0c19050c5a73ce50c61006534a2f3e186e062203de29830cbe43b3d707286ed437721a341a3c1e77435b018b40aa827fe126c8566466ba2e980ba8079942640e1241fceb86102e536d082b325fd82d38185a175a03ddd0a3805ca1c190926c1fde864042dd0319808ca38505c1485b482dd14ee8eca0565832e8245809308b8e4e3d8e1e82e5335c8237238590e020710024ca12610914cbfa08028566428e0cf9c3adc0499424c268cd6b3c190518ae06414320218b40c6c063445a5382a09350936438981ce81cec04ad42de3824848785359c0d9bf389bd0e6e83860387809001266240e190212fc04880b8d0695434b21a340d2006e206f703778c36417a50bd0b25c02ed019050c809ce4062b9147849b21c251c2c86fe038081c4c0e206172165e74f6093084dc700105e9466b217c945a4ab5b0dc5056642a282abc48d212660914c99208aab5fe172edfd60d188d1f434921a340d2006936bf10d8e4bfa06c99a0825fd80bd0985a6fe1291e3b91287d4d371c914ca136d00f2137e947a70d0406da01e5a6fae8eaf1a0837d882f52235d0e128e16437f01c041cdc0e7f038f075b813de9c1e430c018685b3cdb403aac1599146e370d1bb60dee56820df422ff0377a0f280799079b81e681e5cb7af59f2015990bd28a8f174d8dee965d4325c05e7a19050c8085dd02ef02d5c0c0023a80b27378f1e5f05e95bd10dea86f58868d034601b881bdc05f25bd70cd6078fcde7050fa921e0dbc06ed6f4105665bc8a1f880fcc07dd45478116067c8de7e65d4325c1bc705e887df216e85d369942080086ed46ef26b090d1a06900201010e80dc406ce088cb0979bc536f9974d8c538888c33590c828640467bb6f482f4a1b791b7e86e0597501a340d200691034601b880d9c0ddf02f9219010c1c37795bbb079a9bbbaddd83cccddd550fa165a0acc8f37079723cbd151e314e13492ba6d0868165a080085e94265026580f4807ac07af01ec4081005ed05ef01e390f50a86603ce2dd6c50bcdce6086836f9436f236f91b7e86e04370a1a341a3c0690034881a4c0d4806bd06cb01b400daa06ea0379037b81a5e06b6035e01b500dd00df6035101b380dea0ddf03650c95d4126a3860a7c3cfe6df28cd6436f236f91b7e86e04370a90250d1a0d1e034801a440d26066c035201af41b2c06d0036a836bc0dd406f206f7034bc0d6c06bc036a01ba01bec06a2036701bd41bbe06ca192ba19050c808cf61b880c5386df818e2093485de05bbaf6a8200215990bd2891e1b6821328132c07a403d603d780f6236d41b76a27784da204c80ff736ee863781ea95d3644460bd0a49b05d7019050c80a43f466b219b00d0a2409179f1daf02e733b482b2a15990f38ad114278a10d00a7a0a76079fa1e85155c05664264015990ac005ce1305850780af4872e472f21bf80e0206fd0389ad8382b3214e4151c04f10f3905ce6d41040142b3217a9099a099e03ac01e980f5c07a9479f21e751eac8458051b011945a3a5f960acc8ff707f3a3fbd5d3604c84d250566426433968200a1bf40e4a082e427505128390a1c890dfc0dff073f81c748f541005126c856644730239c0f08877843c321320146e2692516704968200a24d96d02366e422481128112c0410025483add301433e46d2505664264101582b32926c0c8286290264028dc11ac870a470b237fc0e02070d039101c400a0c8499455704808200a24d90acc8415020b0239811ce0957025601e280f1a077842a40cf90125eb67019ac0eee82b3228d99f3cd9686c7e87ae03f603fdc1ffc07c647f3a602867c805664264028dc08b03358198a23ddd65d42e9b1b208fef849b2159919ae854d054f81e981f6e07e203f301f750f80854802b32926c0c828629051b811600a0c872159ac01bf81edc8e7f0eb7316782dd046e82220f6e8200a15990bd4b61e457f016001f9e87c25b0fa28d808880566426401161b14411b90e148dff039a82d3d169c862902ea86f10320c926c662886415975018a40fd285ba023728fdc5a7ccd603dc410050acc85ea5a31a1334099c099e03d4a3cf96bf60548049b2159909900a37022c0d7f109ec871c438ea1c791c7c86fe06ff81c040e0607130391038580e221c254281a1261097c905666b01e7608682dbf0222079d837681be00dcc61b20a3a747e1b5e2dde0aca853c4b330400424d215950accb463446f811c008e2047203c483c5c0808080f049f83bbd0b9434f142600130c09880569056b815b40ee28a370c050d7290bac33ca0faea17990db48db64346834781b6e06e206f701bb9a99433590f0684581adb21a340d7a06e206f70d6bd1b7c86e05259234780d22043406db0377c0c82b5781ad88ce7866b21b680dda34954320a2eb819ec170a19ac869806b301af41b2c06d0036a836dc0dc406f206f7037dc09f20b2f1a8d0d56019ceb571421a0d5e10ddc8dde468f01a400d7806960367010f96afc358d42ee879dd1a1e9d7308bd078542dd044455d402d76070b21c0408ca07101165897f81dec8779452fa277c291417a50c6c0c6702f92a6800b0a164e19ac86404c3601a080f0a853102dd349782f4ad5990d2006e906ef019050c808c5e4880a161417fe883e0bd286b0036702cb90b2c858502f92307c0c22053104f383bd90eec84443b25056642f4a33590cd80bae02f32d4c06a6486ee46ef234780d2006ac035e036d80d2c06b00e88817050b84877942c281924155c05f244d78750c6a7435260eb5877682f4a10f9163c15410278a1178183c0b5e177f06404c36280a821a011104cc68776437ea1bf80e1235260c3609a483c2c1bb91bbc8d1e034801ab00d780db60358074440b8284f442c2a00782b3253c00ef28aae1a8822eb80c9405c24330a4df86db4335919ce86811a822998d0dfa86fe028401c2408bc26920f3b87858200a335d4c30a60b070f2387d0e208679437f037fc0e020631037e81c4c0e440e160507a709509ba72720accb48b03b8ad2340f06b49c03bb25d300a90056642f4ad2dd1b7c86e05975092c91a3c069103c2a10d00d780ddf0320a19010990045802dd044455d40062906330b5d80e12870a470b21bf81bfe0701023281c940e9c071a039101c401d2e22cb0a0f012650930a5fe198e81de54744066a4e8881924481286010a4b0566466b217a1179e8bae1a4aa1a340d7a0dee0ed30339d0f0a86830687013204d248709470b21bf80e0206fd038981c404cc625e914c608e88fae41599146c0a8e022233bf8eb71cb0877b21195165c17a50db40dcf03768190518bc8bff030005c382eb0cf282f44159968da8434021e81dd92e9a0a8f174d8c53868b805e9466b21e0d222207855975017a1179e8bae02ee8339d1bdc868d036601bb40c828640521fa2d5c0c00164e092486a0435121a8d0d1a0690034881b881bbc0d9e2193340e1a0a0d0fd68aa1a090ba68d045a2dccf28edcc3cdc0f2085ca19ae0cf8d0868d0c20aca8566426185a99368c8f3703c825d340d4886a646a7a1a340d200693036601bb40dc806f919f58190567d20a8f686105655a1aa130c0ada16a6478fa1a990b940690068faea482e50cf8d66b00f1f4c0da87d974d8c5380acab41e426185a991e5c86a443532353d2222068d034801a4c1e5e86ed037201be4c364172867c6b314436f2cba80d1a068c143e83cbd22223cba0aca879a4261817343036287d67c70566448f0cf95098016a64da321a910d4c8d4f463301a340d200693036601bb40dc806f90320a61b00c52054819f48cb812e9a33eb19f90cfc5672c3e3a670e1f22673607c443e1a444550e41d6e4b8d043402e5110182f4a91a066b438795d32a76667c0843402e50cd704964cc520accb3ab07c701f2065e885ca19ae02a380f86b314597501f112e9a04c8094c0a1c85d40a1f20acc8cd74507a15e90c62705a0bd28cd6436f21b810d1a06910371037b81bbe06415234064099daa7fb8ed7c17a1378806de4320a19010d1a06e206f72dd18ff70a78453b20498424ca1005126c84880245068cd0c7415990b94335819ae0cc510dc0b2ea03488377c0c82864043148319866c48a8e0ba6815990990129819cb0ce1d9b8415990bd48cd7431401fd10ff084580888a11940e12ad1d037f014190e4a0adf5af9056642f52335d191c0c8f03fb21fe9391a8458023289a495a3a0709470b21bf80e020725074b8333d0ae405750289213d4507c7fb85d36336503f92756508ca06230312080bd3ac684ea26f31c25423088058eacc159966ae07be0264028dc0a90cd6a0bac1bc448f707b9422c335684ef32f3997987bc8200a15950bd4b2f302e50cc510dbc8dbe46dfa1b8165d4068d068f01a400d2207ba437101ab00d7806ce06ef816e82222aea016bb019050c8087094385238590c520c66037f037fc0e02072503a701c680e440710074b81194283c0498424caa6304bfc07b543da214e8663a066a5941a1540141e8424030509bf82b3217a965ec0a0f56b322b7c121c0512430b23df82f4a2f3d0bd08bae05d78b7113042868d03660373c0dda0641432023179493c8bd60300037bd0b268d1e05ab8365d4d041005126c846e483501c25105c86fe023f1dba8200acb8c2f543d9d5b7c85ca175a21a311a3eb0fb434681a400dbc96da0dbc86e0434681a440dc40dee06ef986c8607010904dfc30dd400c1595098004c1026102b5c0ada16a6435221a950d4c8d4f4346834780d20069306ab835781aee06cc036f01bb40db80d1f037201be465388c3703202190530d8165d03148cadd0868326703dca1ee91ece85ba022c0c0f5331ccad464d01ee664d0040142b3217a90f748f6742dd011600a9005ca1759a1c291c2c8dff038081cc40e6a0710024caca780b52842503030b0f82ea8a0282f34ca6530d895784d950566593501ef80f7287ba43de016e8651084341331a9b3c0dfa965d037f03d9d0e120a374d25056642a4098fd6506a6ca2d39056642f4a3d9d08b00a371365011b90c80864142e501c251c2c9101437f01c040e9c0710074b850780932866a423b01924149c86013fd115780320a8fc80bd284f4521597d882442d78836f236f90d1a0d1e06b301ad809f4c4ca1bbe95633809068d260f1f614a96a87d8200215990bd2840e026502658132e04cc075781ec4080a040802f682f78629a31bb59228147191e415950acc853902a1015100f428f3f4f6e21548f88c159919ac8cd758f8219b00cf4313203cf2c8710c7a3097421a0711838961d594bd401c710e3c86fe038081d381cbc06794a0f0903c0ac81a444e42823590af484ea028111bc82b2ac700119c28770bd40c838612e9a05021a016400f508b2f0e25816b52ec418f06402063842d50c8080f508b2f18fca10d00b201c4b12da85ae82cd1f58863781ea90b3031f603d4216e84b7e8434024aa12510902bf02093485d80ab9a168108a285924baf0cd64673a1a046382056558f1a14580c7a079e584baa1dc086817a8638531cb03cf2c750612e8c7f421a016400c5c07a84597816b40f54b03c148f0ba80ee44159519ac86820343014c015bc87a142a88c6f079fca1dc2f5031c446370c6383ab284345ef73097421a0c638eacc15950a7c0a77079fa1e856332159a0aca8566466b26818630a0ce743408c65c50bc319d02b2a159919acb1a003cf2145820b80640589801a180a600ade43d0a15440ac004e918320f3f82b2a15996328853e053b83cfd0f4285600274b06482b2a145418dc190250ee17a818c70756508682f25608b0566438e21c794b6486fe0380815c80e9c0e5e617b0cd643360c4c80f3cb151142f015950acc865518b38c5cd0ad8053e0320a96741e7e8629170787a882b32335962be064152ce818a419ec067c03d42148c08b02e0e1e7f0721439121bf81bfe06fd073f81c744d64a1620aca856642b4014c00f42856002748197460c81db4574601bf84d64071c3ab3056542a00c4a4330ca1dcbd4430dc340c0565466b2c4a00f50a85e0eb72188c1cfe874143a121bf80e020705038481c700e2a0704181e0c4d00f54879e428b0c4c8e6ec5ea04d64c28a0aca85164b990565466b219b00d040640463f2145862f4c48466b475b90e848705038209ac80bac31206207064a19cf0565466b2c4110c6c302d0673a19050a2c0568056b015b00f3c867e43250a1780caa1d6e43118189050ee0530073fa5ea00f4286fe027481c7026fa13da162ec4020aca8640428b30ff82c1859382b322a3c0c46062461bd049a42f4a33590d18868e468fa1a341a3c0690036601b781b9e06ed06cb81a980df005e845e7a31f919ee0ce745df01774129e85d9062f22f580c0029a00b2705ea426483abc0ee807a407a701eb01ebc07b103cf22fd95d362877073fa1d050e8497a8037f01c040e0a071c039703a7c0e08141e185101ea1374230bd434681b780bd0b0ac179f093642b32335919ae86a4035e837b819ce8681033ca15680af4856302b0012b50f4284ae3db9093642ee0c2390d1a06de0e7581ea908ca2e9c181008d68200a1160384a8461041724bcc27e613da080085e9457b815f02c9c1595608a853902b6015a814fc053e053b8c1f5846c1760dd142339844c68cc5072265f501125880c26a76e42fae06404346834b80d6a06cc0e40abe444bba9d661b7e86e0434801a440d9c0ddf0320230dc5f22056653aca13241d5e077403d203d380f580f5e03d881e710f428f3f42b0013a40a3205665829a9ac90dfa8700437f01c040e38072e038a83a7c13dc97a80a0f015e9155e052952250566466bab8915c5c071c438f25ea00dfc0701072b81d381cbc141e147f2e379757b01a82eb016850b40862e08a3047a034681a8024ac43c1759c1d0950e48705038226b2980f2c0a92f2433590dbc8dbf434681a401bdc06f50673a1a0c3304335939d6862c56e1056545170c0792ff806e2437221a340d2006a003532dc0943584ad8876866082b2a2778145c15785b7d040057fe21a910d4a86a64346834780d2006a0036601b781b2e0d1f024aa12515f2205e8580189d64165c8596441f010b840f410010bd2840805ef06144162e0b7f0b29040042f4abb6c5f222f92426483abc0ee80f4e020402f785fcaafed5fd9056545172eb0926b1806824d2253d545284ba03468125149a61a8a179ea2d0436f236fd0902068d034801a600d7a0d96036801b540d44049557cfa30dc0c44079c542f0bf284d6404780f6e0bf190f428e57437f2dd886ff237fc0e58047802b327b700f42865d02b0013a429c412695f6c24b642b32120c0f42865d02b0013a438b473fe0934893642b3214704d6486fd438021bf80e02072e038a83a7c2f50141e023d011e01e7e894f4f6e025bc0f4284ad4557af2782b2a2cb90b2c8640463f21454145e0b1757ca02d7d166c2cbe093484b808bd2f8d5edb040042f4a2bdc0af816520aca85e9466b29d64165c8640463f214580c0028f802f42b701167c0cf7120386a182cb231f950f6317a0bd28cd657b4a17c00c86064502f70337c5edc2f26031c22f3d29ae1baa5ed828f8179f049a42ef09e604a7c10010bd2aef842650265809980f5e03d88102017bc2f25461b818880c7a063c03ce2a17850ee26b2437ea1c010dfc0701038e01c840e5c0e9f0a0f0baf41e7eaf38431b0bd1438a28bcf4d96adc0824d215951b7c86e14ed0a34780d260aa6035e01b2815bc8522544024b682b32335919aeaf2605e7a1b790d1a06bd0375018e10d0206860341019e50a60055a03d0a15802bd4bbac66b433590b2caf20434282d5d77542f3d45a086de46dfa12040d1a0690035e836581bdc06b004f301e714d648dfe4380237fc0e020718039601c541d3e0b17449b2159919ac8cd7431b0339d0cf4067942b20bbe4095a84ae0f6e01e850a8404e94875046325ef05e953ac82cb90b2caef1430702d5d772c17a519ac8b2e42cb218385dca8685031c21ba90d1a06a0036f2dc08200217a5179ea5e4116821b790be4842e034682c38aa141b391b3c86900348836fc0d46ba9a0802a5c60e23075650e38871d438f21bf81bfe0701037e838381c5e0739175f820b908c204ea046b2721425d68501237904d94753068d5453093642b322ab809b0057a44f72158c0a182d5c095b23f25d630566428d2d5d82dc018896dfc1bb51bbc8ddf434681a400d2206a4035101b805b802f3e50fab7020c4423f254c909ef54d384f8837eaa1c03804a69c4f7ca62d3ffc1194e42c1c25389686fe073f9d6e8200213593fd08f9a0bd287ea0866a55a82f9417353acc35780d98a98a0d248fca1bfc9db80e0507250a251d1856df2a9606c7475b91cfe874043a0a1d090b7006fe06ff81c040e0a071c039701d440e580715074f81c10283c2e6e03e52b9c02f5053060aca8a2f5c8b0401449b215950acc8cd74274813d909a009b6026c020b91efe85160905218a40c5c07dc57270b95115be056202b0819e5095a865005db068082b32335d0af48558033ca32d9725c15990ae2065d02468538834681b315f2cb8b82f5008ce2983056542e6821dc0a7c1d1846c721b210d92868d034801a440d1806a2034e28fa82b32335d502a8650033ca15880af48a4f0a6d0bff0c83040142f521c4d0e2a86fe038081c700e000741141804f882f5213e113de97ec44db813b09774159950fa298b0eb7879382b2a15995bae0a7703e521f413adc8e7f437f01c845c1a845805571c7c82b3213a40ac07e0a0aca856642f4a27dc08b00c5e45fb82ffc0c022df103e8229dc0a74079343e522ab809b00a0f4390a1c890dfc0dff037e81c7439fa13e20acc85ea42970b7840f26add703e522ab809b00a0f4390a1c890dfc0dff073f81c753cb424783fdc05414ed78149908f80454023489d0c993c1c70e7fc15950a7c047a0e8c212552ff01b2219aca5a912caa339d18ac0c6756c106de437021a340d220ddf032029654320c17a549640bcf52b19821933a849a84ef01729688c15995b688e1e470fa1bf81bfe0e4f16a823958e83c1599125c84994244012284cc6844116bc21bf50e048aaf037f01c0c0e5407293a0d093642b3224580cba2d8e473b239dd0e7a86fe06ff81c141c3c074a038a03a780e5a092e4a0f023f8199e84ad4294015855b942458ab4cb448288c18d00b1216b60bd285ea4314818a8141e85f2426f2d688388298c8633864083202580c4f3c26f842741bf80e1211b20bd48cd74627018a0288c1005204624da0e26ad71437f011540e1211ba08028713438aa1bf80e0207090380011b508c420ba182c2fda08fc7d8e126c85664384a1c290dfc0dff038981c88256a12b608ca11b20acc8a370457050382b3215c43b5e8714438aa37fc0e02072c0394206b82b32335d0dfa074e1692a998c4bd285580e4e9cfa86af21ac10d1a06900371037b81bbc5976126c8566466ba15840ac47c3a080285664e7d0addc0930a3951694a1bf80e940ccf42b9015e0283ca4d1074fa14e10e02043040590401437e8a17d086020ba126c87130727812b53b5e0a3f024407dcc29641c850e4486fe06ff81c4c0e14a14a0bd28c5e42f924aac6e7c4de934944538384c10010bd2ad084265026580f460f5702792adbd61b4159956f42d01429c8152056fc2cfc57752c6916722173856fc258142b2a335919bc067103c9a29f960e41005126c856643a021d050e848dff038081c140e3007150382012b5105c8561431b0566456f814d02964b1dd59be8b9e07eb81ff56244b36d0fb40fbf03f22c22849b215950acc85ea466baaee90a7a0a76165a22e98174e0ed703d701fb01fee0ffe03e6a1f590cba091605c7239d91cee873d437f037fc0e0a0e1e03a5037f80e80072d1647a15e40ae20ccf5309214e10ca288ce080285ea463b8b289099c099f03d303d7c1ecc05f602fc01e810f44865d048b029bd1caeac4e0e59093642b32335d591c2c6642a702a780ec20fb703e8aadc9122c0e57439621bf81bfe0e1e06ff013204cc612620bd48cd7463b817e4191c0c8f033c01dc00be80bee07cfaaddc58fa26185364a18954d181d120e228712438181c140e8c074d473b056555bf0b1b458e02c6643f20b1a879bc15950a922c6a0f29056547df81e6514fcaeea0efc078812ac2bba8200a15950bd48c77162422bfc0b0207da07eb81fb80bea0bef15dd229f80a7a0a7603cb23e5d1f4c865d048b02e3d1cec8e77437f037fc0e88074a074f0189530e4af21123c2c374866a1b791b7e86e0434681a400d2206e2035801b381bbe064045972b0a82cb4b0895d8c33591abc86b0434681a401b7e0dde02f422f3d4ff819060cba09165847040042f4a44650c1c085e02f92180c2794ab15550c126919ac8a960250833780ce2b03e0bd29d1846c721b210d92868d034801a440dc422a803580377c485a17ca0aca85e955eb229d80fa0865d048b092c8179e85dc0e8121bf81c3c2bf54376a37790d1a069006db81b880d9c0bbf4597216590b1205850be5056642f4a19010c82abe5436621a341b6e06e205dfa18d00be48bff15f1a132008ec24ba4126284c220305e946d7836dc0dc40b7705dfa44050c6806cd42f9234780c000db60b871d184bfe036390d9285e845e7a1a340d2205d606db8377c45728bbf431a064082b2aadf8577a8793453f074611b1c86c8434681a400d18a8c60acaabba453f2bb18bfe017a1576a2f3e0bd2ab6749ed0cd6525d8a09156b660864ae08bae02eb0ae8c179e9821434681b300dda0640524f21be10d2006e42203040042b2a17a519ac86de46df236fd0dc097fc4bd981a341a3c06900348814f414ec24094356836bc1bdc069e06db01ac01bbe0bd605bb8339d0c808641463702ffc0c02060002792170d09d0840208fb056543cc2433514fc5ff20934849e049f2b7382b3215e43b5e9b9d199f0baf4ae1065d048b0a6e921306de86af21ac10d1a069006f7036fc1bbc280e0c8105e946dfa1b810d20069103670377d29fc17a548e005f24320253c437141a340d0a440a0bd28cd645ef817c00c8406430322019140c8c0672067303b7c1e2c078c03d901f940fe007fe07ff82f5c0bdc066d066f8a7b5551eaabb1598217245670ab3902e70a85479b4acd82b2c1595566a8a7e56632b3202e70abf479b4a92c0b9c3cda55c42b2c429c8abfcea6412690acaaae4453f014f414ec0f3647cf23ebd562c094f435221a950d1a0d1e036601b780dda06dc02e502f3d41262efe0acc84ae0264024d919ae8916032e82ebc0b9405e846df234781b6c05c2423b07f6d125c8650070f21bf80e26074e13301d02957ea173550ac10010934856544a7a1a910d4ca9fe034681a40440686a006af01b081b1c06ed068f8417009e889e7456f276580aac881e4290810b4248c1728405687060934896f049b817280acaaabd155fa29f80a7a0a76079b23e791f5e85ea432e8245830bc2ac510ce898611c3c9cfa437f019440e740e7605fb216f00c2a2e3e4cc6887e037ea86000dfc0e1e125d2a4b153f8f36829c8a92cea6410d00b942a5e555aa1738087a3cda0aca8566421e83cd93a9823f243462aa810d1a053d053b01b781f3c8faf45e7a17780ff2865d048b01320441a986209348566434621a390d1a0d1e036f01af8179e85de025d01fe5433e0faf432e8245915fc883424c415950b942a85429c829f80a7a0f3647cf217384ffca7da549e0f36552f8a9e13a9805ce153e21a401a3ea9921b7e0bcf42ef08a4d4fcc75300b9c2a6a4346835dc0d9806de06e781bb40bd08bcf4320aa7c541268a4e0934868c03520253d54168690035801b3809e889e751fb0400821a2a5d94eba3f282e7075304cc40f9e552b21a340d188fca1aee06de06e781bb444ac05e849570641824d2a899126e043d0200212690acaa8801514a1a340d1806ea1518a1a400d8806c806df8377815bc8bcf43202177809740638424a21a8d0d2206b1027a281284f3c10010d4406b0024aa125109e889e7420f1f75824d21a800dbc5fba0aca843d150a841ed0d48a9fe034681a801abc06c206c701bb444068495427a22b7920b87dda0800aa0b43480347c0d4406b0024aa125113ce88ee3eeb049a42b2a1b201b7e0dde02f4219010c82896611b20ade8292212553ee81af20d48868d06af013d145c0279e0acc8f364264220282b2a29f80a7a0f3653310f9e879b299881f3ca256255d056643deaa5f81e6c8a8e1372017294f04a7853b5e8715438081d04eb748674eb74a6785348056642e7099881f3c851c53830e1e4967a9d0824d21a311a3e868d034801b780d4c8f860bd48e1e4388a1c493a9286fe038181c140e9c0e3e03a68507809f089ef524f866982b2a4a6009f089ef4268013845364a0e114d8a3ebd1aee853a02ae01a340d7a14c2430e056550ce8838434660faf542c014e844a83e3e0a3825c6222304014a6885ea85ab859382e7264f8aa2044450b748fe208008856162f05664eb7218900c460e7f43a0a1d090dfc0701038281c241c3c0719038e01c540e081daf028e298a91610401923e04008200a24d90b9c25fe024ca126124e89d6342120243808621c9409c10565547da14e414ee053e07d7a3e79172e296c421a0a5b40934a79804a7a1a990d200d1f50fb065d529d093642b32335d5254896f032e8a5390a3826b2437ea1c010e0886fe038081c140e5c074a038a83a7c0e8417a80256a50783adc0aaf0667215e90ca005620cf30b7f0bd10566428e0a5140ff2a9471440aa4882f5475b950e4a2060acc85de05e7a1b810d220ddf0320231980ac004e9149aa75b91cfe9f82437f0136089ec159939fea82c438f2a05539268aaf04c781c040cca0e5e0af5049a548ba9e60129e86a4434681b300ddaa46250e4291e0aaea92484f7c1c710e3c86fe038081c4c1c2c6fb24126853a179e86de434681a904f3041ee126c8566466ba1bf50e008704437f01c040e0a072e03a501c541d3e07420256a5ea0283c1d6e02b0833390af48cb602ac067993cc28f28234aa0153ffc1b791b7e868d034801a300d48935e172e049a5452aa2b50b5428be14400a3810974048205e7a1b791b7e868d0348036580d9c0b170b2d0400424d2159545a0849444bb81a810d4286a24351a1a341a3c06900348835b81b2c06ea037401b201b7e0dde06cf02b790bd086404320a1659165c8638458ba2cf810bc0c5e427e0a16824d2a1f510dc068c434721a341a3c06a0036601b781b2e05e845e7a2c5c0974059345bf849383fca17783fae8bcf544021b790d1a068c50fb0400424d2253d0d4886a5435321a341a3c0690035001b680dbc06ed035701af80d8c06dc068f82f3d0c80a88203fca7f5d18de0abf5444012510a64842a139f04004242020792f54891f041b05c382d5280a8ee887f5824d212f009728b42297410023adc7722080084944597210b8fb3c1c550e02070003a089ac8ff4c39fd0e8286fe038081c240e2a6fb20b9417a208028566422a820b90ac672ba0aca8a7e09e3280a0c81046e4837a86094288936822b082e9414093682b322a3c3ce415990a861f5a0acc85430fa3040142f52557513de84da026c94cf8bd423ca8389839b8095a846402f08b6689e1280a82f4a2e5c175e04780beba1b791b7c868d068f036bc1b6c06f105bb89e610b828602193d0b7743468daf832e868cc505a1c930200a15990bd4851c0aaea27bd09d809d7341f1c9b0acd093644f7a1c710dfc0713072b9fd082b32146850f4335919ce8dee437c21a340d2006ed0372055e04860064151b522d282f52194525ac1b3859741c711c7c86fe038181d380e98141e199d0cd642f422f3d0bb4602219ac8685177f0565453b814f83e4c100109288495442ba4b99375818893fec16e423449879331c9e513a5433dcc10c9734fb0c3d5d38d410010934856542f4a9eb50994099604cb81e8c080a040813e021b791b7c8dbf437021a341a3c06900348834f80d4806bd06cb01bc81bdc0df7069781ad80d4406ce034e011a108d2a7d4449b811e0f90412690aca8cd644a7a7b7012ee0976022e012e0195e22d0458b815a80b288583022a2973013fc8ce7431e0d0f824d23359179e97d70c26a61440d1a0d360234225dc129e86a550a7234780d0a0d0e034c835bc142e22fe09348cd65386212840ce21f614c5421b890dc686e64346834780d260d36036f01b700d240bcf4edc82efd410c9e5e175e77020b58720617ec84ec13dd056653c721ec80fca0fff139e07bd82b329e211d5c0ebf03b609cf03acc15994f0484c903d203d784e781e720aca85b8061f818740b9a271a13b923b9c0efa078903bb297590a72053e1359298783bcc15950acca75853b0a15240f4a07d903f087d854d648a8f0371298780d1a07ca46c7014f8e8c410010bd2a759457b815f00b2886cc526a06ce93ab1f6183db09b290dc486e452f221a340d2006de035301be00bd0849a466b25f5cc07c15994e820f6e03de03c7d0f3a05483ed504440f2704440f2b0566422203c780f340794135922a3cd19c1599151c2734477381df40f1275aa4e6084c903d203d78eb5415954e34271742a481e940fb207e10e7ea7d850e0086e24380898782994868d074f81f291b1c141e0e8c214e83a061f420fd410cd4ab51f61938a23d3c187e9c3239fa86fd437f01d28187e270c47db01fb4d1e4126931509f61437121b8d0dc886e64be881a341a3c06900349834d80dbc0dcf037681b700d4c06920234a71a04dea89774575049a466b2253d0964089f05e72959c177e8c7f43360c5e82b2a1304098404c3031109b444dc69d6d1e6d049a536e01ed81eec075903bb0609536549b644db084440ee304440ea926cf437221a400d4c044403c981e60b5341e7108881e3a08009f6142030102421861e561ede7d860bd48cd742fc817e80c840c8e0647819201dbc0f1703c681ec40fc80fdf03fe899d84d62862203df219a10e9486fe037e87c68200c9a280b70268e079ba9a680aca85cd135381ef914fc93420acaa4d0429f03e7d0cd08e9646ff839584d2207c84bfb017a1175c961a08028565451701ef910fe044204172744c37ec11951e541599155c04d814af066843a521bf80dfa998e0aca85e94261815b40adc16a6479ba1a910d4c8444034681a400f7c8d5e037681b900b70242b027a25f60320c14e53394125130cc04ba129f056542b3215200a860a8f079ba1f610f7c84c30517016e02ff806220c24017351e447d80200c15994c7217aa396219e60802856642f5299504c36941e468b81d3938b006fe038e25e88200a17a90e94a5ed0e99046511af056642f5215e415de1daf4389a1c550dfc0701038e01d280e8204f844f7a19a5493e19aa0acc85ea47b701d680f7807b45317215e43b5e8713438aa1c590dfc0701038281d280e8297c64c16141e12fc098080bd48e1e03a5097f90cd48715438b219440ca00701038281d0502841c012a5697e2283c98460cd4a4b44c250704105d0498424ca1220091486021a2e06500cd525f00bd50cd74334a19a90cb406500cf3045a33f3074e474fa1d410dfc07010382838780e0007164bfd06fe0389839fc4bcc0401449b21261093288ff047f181c82f521bf50e0886fe038281d280e8425070cd506694335232dd060c1bf80e060e7f071f25e88fb30401827c253444f7c1c490e0a94260dc486e4434681a400dbc06a637a3054115bd040042f4a1328132e0405255111110f55095e092b0400424d217a50818040d046f811c00be484934d9686e283169d5792e3011b508dc8463023095448384a38590dfc0701037e839fc0e3c7722388c1c4b0bd4102b837121b910d1a0690036f072050df0927a08b4709625a075ba399271b20acc8cd7438e21c790dfc070103a703978283c83020bd28cd64320a190119ee062a067b017a10be48dbf430681a412c4c33590cd8062c0deb864182f4a2f5817fe0658197f05e9466b21b881bdc249e4b2e8339d1b7ea409434101a4017fe06f5197f06ed4c280ddf82f4a335949640bcf52bc984d82f4a33594ae08bae05d7892c8179e9821434681b300dda0b2e42cb219010b0a060e0342a2d282f426f100dbc8dbf432021a340d2006e203671101824d233590d0a0977177f068d036601bb40b2c8b2e4320218380b0a91c20bd2860005ff85c08200a24d90aca8566420a8105811cc08e7023a011d40f14078d1282817a1179e85dc1294294f40b9c0772429f01de949dc8aae12738778859721800320c15950acc85ce0332019980ee48a77029f029f81dee877a4777275b91cfe8740437f037fc0e54072c029622b7c537415954a208a77053f03bdd1ddc8566428e01599309a9851034681e190dda065d032022e3918cc073c42b0013a408ca07010727051282b321dc90990092e470f21bf81cec92a60bd49d49432801945028417a50dbc8dbf437021a340d2006910371037b80d9c0ddf0320a190149ea862a124385f282f4a335919ce8c67123821800597437b91f8c172449b807784bfb017380ee485e842f4a6135175c068d036601bb40c828640462b891c10c1c165a0acc8a37126c017383b94932126841a8925c41a810d44868d0348036fcc26c70002b3492c8309a85e8434681a800d98049545bf8b2e82b2a29dc0a7c0a7e077ba1de91ddc84d8052b239591bfe071d027489ee866b219b1202c20dc40f412693008601e08f0253e17ec865038b1214e129f06de46dfa1b810d1a0690034881b880d9c0ddf220705e845e7a2eb8175e05dc0c10a1a340b8c86cc02c4059683051cc7866b217a130122f3e0dda8ddf4de221a340d220bae05d781b80c24c1bf8395426dc09d82fda0800849a4376a1bc10d1a0693034601a90be9441c02cb417a519ac864143202319c0c1c0ce742cb233dc0d9c95620bd10438313505e9466b219050c809bcf0316091c118ce060e0673a8a50fbd417a519ac85f2516921b890d0a6c820dbc2f3e3a7e295a18ac062c2caf040042f4a1bb51bbc868d034801a300dc406b0036708fc813cea43702f9227380c22081e42c2105a849b215990c82864043148319808ca051048de21c990dfc0dff070f01c840e2805044256a2b98a6947570320c6090b53460902f94335919ce8c5e46f721a346e7c197829c41bf8e8948d9435241bb51bbc868d034801a300d6006ce482f05e946af01bb413ce8c1e0c8105e94b5326d190d488c1e473f229419cf040042f4a1bb51bbc868d034801a300d6006ce0e6da279d0c2209ce11f9905a8e6da90504f3c1564256c10010bd284d503018560040f424d90acc846302b2012b50ab215ea1b7c9fb20dc10d1e03740c5e824d2159519ac8cf7033e819051bbe9bfa434881b240dc0222a15bd22bd093505a94e2e070a85972165910bc083f103d20280801049a42b2a335919ce982143428343812cc14420c8117fc443b23e5841f8b2e820021b792ff8868d47c117d6129f086f2a8523d2437f038d81c7e07250277015990bd48cd751b6a144d0a30062813ed05664384838780e42072e03a201d280a348efa0b74045808d905e845e7a2eb8175e1821434683578227889e7427291348200a24d90acc85ea51b7a37fc1bfc071403a003a78105c9daf041788de8472aa39d05fb2507817ee057a51cb2392822092c5836621b390d1a06900c31836fc2f4415950a7a0a760f93068d06af09e782f52335d18ee0c8e0647817d00c4a19a20ab253ca080284984210092e82b2a3e3c1dde07c343e083df90f888f674a99829d80b94062211bd8279d1abc86b0435921a340d2006930371037781b3e440e08684446080285ea466ba18980c5007f447c725d6c08b2049942108505871b81c991b5c38d80e4a04ee0a2505e94300818a809e8a2a843468d5e8200217a519ac8cf711ad213280f6004f44673a8a506af417a519aca33104f3a35791abe86b04346834780d20068c034a01a901acc06ea06f701ad80dd00dbf0673a2f5c0bdc0400424d28ce8103ca33d083da12f115d41764462284d218bd049a4c41a12690aca855e04bb012e40c70858a10bf0400424d215950bd28cd6460f01428461a04f446af2357d0d1a0d1e035201ab41acc06d0036a81ba81bdc06b60374018e119ce8bd71188841ed0ab804bc04bb013a110bc8ba2093485d90259089a062f412690bd28601117a08c0031068400435221a990d1a069006e78347d17b410010aca855c027421ab50d5c868d068f0373c0d1c081e426912ae82002126910bc042c1172a12f045cc868d036801b540dd4063842d721670597c1b7915d412693ad286c6468f01a94c41c10010d4886a5435321a341a3c06900350034fc0d8c0d1f0eb482079083c8b360bd296e119ad04944fac8bcf8e9f07108248a29782434100520d4046d4384a38590dfc0701038981c40093095020244882e91069d398c41849a825e0bbf832021a140b942f3e0bd28cd6514d88ac90f460f5702f6a29682f4a5ff0219a229d515421a341abc06ed027a21804320c17a519ac86e206f70339d3a309dd94364218040d2006b009e905e94956220382f4a33590fb207ea02f60339d4406868d1bdd056542f4a335917be05f003210190c0c8806450323019c819cc0edf03f281fc00ffc0fff05eb817b80cda0cdf03fca896044d6107b435221a950d1a0d1e06af01b081b1c0da703768898409e889e7432022b79400a880e44bca0421024a259827a213f90d6084fa4348014241bbc19021bac0d5f0377203990138880d44a6068d06db82efce38425bc0b9489420aca84d102a8852386df21b813f2c7eca405607f55116a1a340acc85ea50f303ebd122c065d1106888c8125c857902b8876bd0e268714438aa1bf81bfe070103a501cb00e820ccf4334a14e10c0a061617ed0401423b01080444e884f4453049a436f0880d09782f3e0d180d964429040142f5220b9430006fd46ff21c09346686fe06ff81c0c0e68072c0394828f80b7415440537a1858aa8c1001162e081e42cb216180d9a9dbb0b8705ea470f285f939f486fe030281ce81cec0e7f10f40bf690f10565824d217a9405c07f550c4a30dc433a1d6e03dea17284382893710ed01fe543cc0faf448b0197409309cfa470f218140dfc0bf6439d039d80b1805bc171f056542ae084590d1a0d5e06c70373c0dda04f4456f2190509fa317a0bbc0bcf436f236f91b7e86e04370a1a341a3c0690034881a4c0d1806ad036801b540d8606e803580377c0d940b2f106f819053f2c317a4344a1b8083da1a910d1a06cc036f01bb441262f3e08008baf0de2017a10c8086de46df236fd3f5a8c6f0346834780d20068c0362836d80d600abf42e12279d11ec04e5103d214e10c5a2ebc83dc15950ab814c608028936473fa1d050e8486fe038081c141c3c0715038201265093084880245085bc256c243808cc25fe0bd0a0be409f210710b907f986bba1af10d1a0d1e0352036f82fac41ee08029524126d05ea470f21c490dfc0705073f81d380e9a141e0334a55000cb82fda346620e110b70faf823f082e824d215950b94214710a7041ed175e1bc4105f017a140b886de46df22adc0d1a0d1e06b301ba80d5806b606db01ba009f4063802e12190118fe88f7047b025780c44132618bd06a44352a1a341a3c06de036e02efc5e7c12690aca856644b781570422c868d06af036380dbc06ed056f22f3d0974053146bf216e80d200dd71090a84ac0f7a851c0815a84a438960f9e42a88f8f8271018884f3c24d90e128e16437f01c040e2607100bf784ad82b3218e00a340640494c040ad0c44070943dea1bf81cfe77220800849a434601af41b2c0531425d01214179e881e458b836fd0b0c06900367059482002126941a6893702ef01728179e86de46df236fd0dc2868d068f01a400d26068c035681af40da006d5036181ac00d9c06ca05978837c41c20faf4298a14c10970048505afa207918de058604e7a1888597424580cba54ea0800849a42b2a157012ec0faf42d7276480b1407bd440f21888ecec82d00bd485ca02f421b791b7c868d068f01a901b6c107b42e1211d811ee049947cf21c49410475260ca22fda0af4855a0cf3049a42f421b791b7c868d068f01a901b6c107b44af85c282b2a1599175e107b435221a950d1a0d1e06bb836380d9806de06e781bb40d7c1a33104003e3d0b940bcf5049a18880f7a851c094c027bd09c220914567015440a600f9e4bf60faf832022d5c2cb410050acc851c094c0557513de84d0029183e79136c67ea08ec8176080084694234222dcbeac19440ca081aa0aca856644fb831780c828518103aa2b380c4407bd494c1f7082b2a2b79156c062202e501ef5179e85dc103421228dfb428f8537471600e0a81420acc8498470f21c410dfc070103a707c611cbc141e02ad057a82920f9e824d28161406c1fdc20f70565456f236390d94868d0349836dc0dc280c23b482fda0aca86e1502101a4c0d942b7a09c67f561b6e86dd434681a441abc06ed03762039836f236fd0dc0868d034801a440dd406b006ef8279d0c80850a0c7106a44352a1a341a3c06de036e02efc5e748058d3ac17580b9480aa0e0020ba0bac05830ee705e884379cd7824d21595402a05d605e721b791b7c86e14346834780d2606a4036801b500d94107b42cc200b88f49d6e8ff8012690aca86a5036881b5020f6859802ec8802015bc84b102c185a18ff90d8e8200220fc4d7c10010d4a86a646a7234780d20069106eb0347c1b4c063842cc0138c103c883f020e076590bb216861a3c1a3a0d1a0db7177f0d1e036e0bbf838aa1c040e0007410e7e875b8e23410010834135a126c8499470f2387d0dfc0dff0389838bc095a88ae12dd095f3fb30916032e9d7482e5076f42f44159509867f523b2c207a3ba41f9c0fd687f3cfcbc7730256c10010934856542e6817a13f808966056f236390d90868d034801a300d4414ba30cd0400483da1a910d4c868d034801b300dda0d1f032022d5c0b26859642c31f7b868f01a440dd00ddf062f064182b2a1b791b7c86e04370a1a341a3c0691034981a900dd00ddf0365041ed0c828ade45538c5e82ef07e5d0dbc868d03461f8985cb8bcf82b2a36fd0dc086e1434801a440d2606b006ef81b2809e88641427e8ade820021734179e8dbf434801a88297460120e80874146ff81c040e4c072004fb0a1f8437081e836601b780b268b3e0bd105210aad042d103d0d1e0d430e564c02892e8ab0840084f7a73fc09c205301f5f1b212d4d068d0d4904014220821f8d1a4161040f41265093088ff0245082e86f306558e2e85e98220821f8417417580b0617060a623bda092685e84ab106a28200212690aca856642f4a7c31126e049d024f024f80bb21f10426481328132e04cc075781dd00f480f4e03d603d780f6204080e82a1b791b7c8dbf4370276850d1a0d1e034801a440aaa0d3e035481ad80d7806a206ef827f80c82879e461b814600aca9f15031101e710b9a047804b3a11303e3a843402492125514ee121a38961c460bd41d588221021fc4174335d0e9c1c9d3a050566429c815181e7e88ef0a451f083abd065a0d1504ad4e4b06798f3607c1d0fb207ea0ef39db9824d217a519ac9ef945cf817481eae10cd4ab4236f93a708d1e02ff01b502d041001093485e94f6ba1328132e075603d1810143a0a86de46df21b813b42868d068f01a440bb006a4069781ad80da8069c06ef8253d3aae06414f6d07558eb3c159514ee78be10ee0592022885a4824d2159519ac9e7d42a481528152c0a9702a603af80ec0077e07df81f840fc806710f4387b040f6c8a7e0eeca4aaceeb4159513bc1ead453b82b793bac86c9434681a440d5a06bd03790377c18fe8c6f031a019540a628530424209cf83e827aa5186e15683b73056642b00146409d2056542b3217a53b728dbe4370a74e12ad08d1e034982ff80d6c06ca04ff074611efe853e03e521360155c09ee438e21c790dfc0701038981d381cbc141e0bd4057a82b2a150015bc9dd64364a1a340d2206e206ef843b4320c75790800849a4223011203ce276e619ac86d506f70339d0c6c05dd16bf05e94e9c2768517ac05d834b70400424d215990a721e58440b0205c111c04480253025383cbe0a8f0eb31e5a42ec074390da89d0a3a511dad0abc1da582b3278903c621dd6434681a900d5406ad035e81b880de41e470f22a1e8c0fa09dd902a107b682b32150c3eac12690acc894f42ef074150dc0869106ef8190518fe8c6f031b018d03c6c85430f4305664876855e00cac0a8f3979056642a187d28200212690aca85e944cb013300f460f5704a7a15700906297e0934856542b322a3c0a8c1e1143d183d5c1e7e9dd64e82a1a340dc29da1435201a4c154c094f43651d4a8ef1210010aca85e9466b22bdc0af8057d03ec81fa8080c040907cb2779c39d69dec42ec017903b6286360cff2339d0ab8048306f7237bd0d1a0d1e0697036381b4e0d56056f21689097a8551022e04518e8e22f391b4e85de0346900586df276851a3c05d8036a1d1c8eeb21a340d1806e20eed83dd80f6c757a304c1dd74e8c255e0a66c5ff0ee9c36380dbc1d1808669d0582e6817583b72858306df276ec2e0415990cba0561024605388200a15990bd48519027c227bd13ac04ea341f0b97023c05f5d0b848dbe468f0db6838984ad82eb17ab86ff81c0c0e5807293b650e4f072b828f829b431fd310c16b6126c980e0acd0cd6437121b910d1a0690037681be0e94c6fd066b475fc320c335d0e9a075038df1d8519ad06d506f7073702d6c159539b689e74ecb02b790ab8055e09d104d204d38556829d0154456f41599122c065d02b0013a40a708e57439621bf81bfe071c03a0075b8e7fc1b790dc0868d0348837b81bbe74a60dda9ce94346818d80bba06d516bf1cfd4382268cd0e0a07423add1cfa125d04f90d312556409c832be09905306209c17aa08881ef60dfa20ba09b04162346673f609ca04e3157f05ca02c1817a1346a1692080285ea482c213e1103e49d63ab61d383a0b1d3a0b470c3f0ab41d05887b1a478e0a88d68c428565824d224dc3a0811460acc87544547075982b3215200acc8a8f1e3f056642a40f3682ae0ade870f21c490dfc070503a701d34a61c23fc09ba052d424ca601472b41c0470b47478200413a409b04bae2ae81bba099012620bd286de437021a340d2206e206ef9d21866b21bb50ddc868d068f037b81bec067e19cf1cdc18ff05e946d3a1b510d1a0d1e037101bb80be4863418ff0a670a830428042b0b5e8200217a515ee057d0b41049a42b2a33590a940a9615bd1a0b0cd1074e0cf30565432682a982924100109348446022405a38310034780ddc1906155e0a3f0a5905ca39d7045c08d1065c2a53073a073b016f05c7415990a327322080284430220082e870f21c490dfc070503a701d34283c333e19ac86a446a7a1a340d2606ed037c9cdd82a9052285e7a1774d8fc335939c80ce748a4253c46f7433590dc486e4434681a400dda06f80320218d8673c100109e884f14215021d840f41005126c88e60473824bc3b9417a91c3c8711437f01c0c1cfe0e3e05fb227584f7c13a44f7c18645fb417a90e268715438b21bf80e02070503a501d040ea0720e0800856542b3214e40a8607b542ae0120c14cc84bd421609cf82f104ad82b322a3cd1e424d91cfe874043a0a1bf81bfe0701038481c600e2a1c850256a245c4bfc13e12ffc140e0e7287010e3d065a0cf30461105d0e7f4e2c21bf81a2e074a0cd30750438287168e4284ad838e2702071f43859383c870104eb17f782f52335d191c1a1d4334213a80e98903513df17a8045708d685fb25078e1041b7838ec17a219ce85de02ed094f826c0a0f837f0e7683180136809f097fe0a0905e9466b2373c0dda0c7f42fe1c5b85d78bce833ca50780cb219a60bd48bf64d43a708873fc6704c54424d919ae854e054f83db938961b9b4275027bd30ee287a187e633e1bfe1cd619ee317a0a709bf70e390cd7473fa1d050dfc070103a503a7ce2742f3d0bd085de30c7141e033ca1968334c3859383c9aa44380813b4bfbc17a90e2687154df5a1bf80e02071c03a0813e113de84da225b0401449b215990bd48cd7463b818950c260616030a01449199e8adf02b20158c0cf284ad4318833fc12dc85a84e0f8a0f822c1a0a8389a6fad0dfc04ea24390cb70cd30424161f05ea4384a38590dfc0701073f81c7838022fda0ac819e6126c8c7702f18118c08c204ad4d520691d115c046e438f22dd90e021ce60dfc070303a701d30a6242f3d0bba05de37f504da09f10e57439621bf81bfe072e074f14578376a6f110d1a618e0dfc395e2530691e175c17a20bba339e129e85de179f0936422c022b81fce07dd095b17a8222304014389a1c550dfc0701038e01c00d0843ed81fac07e848888fce82b2a1304098404c30802a1a340d2a06cc021f0594866b21bb53788868d02ec037b8673c5a985e7c1a145e7c3158dce4159519ac851502b702f3d0d0a06384673a37591a3c37be0dda8ddf434681a440d4806e00b5305e88ddc02f3d0bd085d902ec1bb082f4a1b790dc0868d034881b881bbe1ba40be5049a42f4a33593042868d037686e900be486e4434801a980df06076187e0c5618fd05d9304305d80316017a12ac831fa34161c4e187e19060802893642b3217a919ae8c770d9d21908191c0c8f0677819e01dbc0f1703d881f901fbe07fd05f7033b8343a9a520d2201724105c84f844f7a1bf51bfc8700426c013840dfc0dff038083e7d0e940718039303a3c0e2a0cce4d9985ea00ae408d64236a113008b008ae028081fd9095a896f0db1216a818ec14460aca8cd643fd2144509d20c6602d901f6112fe853a024086d090c3a1b46097a21b790dc0868d034881af41bdc0ddf0320231f90ad0062c053321950673c15950adc16a64d9086408d9184bd8093486a403680253d0b3005d9364904014d8906948105c86fd437f01c70d23c16d816de08d74236a11600fba5ea20d1a1a820800849a42b2a11200ecc875442eb0130c34b617a22d4c9b1c4a7886a48a6b8bcf85e7a17a10bbc67fa0aca85e942b705a9918fe86404353217f00d2006e40be50401449b215990bd48cd745d302e9c0ba8076a078781eb01fac07fe04ab019d4348e871c438ea1c791c7c9a82437f037fc0e020703031481bf40e1c0725072b839b81cec0e0e03a481ce40e98082e44178115409b208d7446b216d80980057902b8813200f329ab40d4626a9917ee1a9d4607818200b920cce4427211d835841ad34633017102dac10010aca85e9463fa31f90ad8061d02f921b890dcc868d034981a800d240493424aa10a440f410010bd286ed46ef21a340d20068c037101b38103c85f2443701874162c165a0bd4863002d306a1d109c89d60289230b8185e0cce4329214a00b908536091d0c7702f18b768200a1c251c2c86fe038081bf40e3c68420802856642f522f9809b41034027c220b90e3c8e3e4d41211540e0207030607838580e98682218ee071d4d41237fc1d1c18ca0bd492f305fb213e1242839fe0802871c438ea1c790dfc0dff038081bf40e440e1604172115409b26886080285ea466ba6948105c86fd437f01c700e90074a027c227bd25e684d8026d0186429948668433b0652866b235981adc0dee027c8339d18dc285e0bd286de46df21a341a3c06e2036a017c918ac168e126c8cd7422a8136409f0871d4d22237fc0a9a0a9f03910503827c227bd13ac4bce0802871c438f21bf80e0206fd038983858d1041c010e08870103829a2c839d039d80b7817162ae836fa105c86fd438021c110dfc0701038281d281d3e074202f52335d2994941e065b819680cd48bf6464f86798d068566841725ea008aa235a080285ea466ba3238191e07c8433421d290e9886fe038181bf41c7c174f105d082e426e0bf68507a15d046b41bf83a545ea046b42a3c2b3423590af219aa0a32159a19ac86de437021a340d220dee06ef988d824d233590bb005d9305504ea105d0401424d224d90acc85e9466b21fd1336619bc030e830fc0be486e24371a1b91151e068d068f01a400dda06d6035301b480df00c7f459781470338685dd02ef0339d129e8cf70316812b80bd08f8e42e48173408b0079a422201320253008d6427c21c251c2c84d9037f01c040dfa07130388185b85e7a2c7c2d6c1001116e1880040f210e0234c17a50dbc86e0434681a440dc40ddf063fa17f0c67c15990bd28c6f031a018d80b5805190cd421b790d1a06e232510bce4cd28bcf85d70ce7824d215950acc85e9466b230fc0c4205cd02f921e690dc486e3437221b95151e068d068f01a400d220d8e035701af81bcc06a6037c035d80caa0ce74c3e019f4129e845d04bb012e0139e0ade4222063381f5c853a028e8a67824d224d90aca856642f4a33590a38193503fa21874187e05f2437121b8d0dc88a8f0346834780d2006b5036f01bb40df406d603530359c0da406f80597864f518de0636031e013e819ce993f42ef0253d095c05da02aa817a10cfc85c902e6819240f348444026404a6009f089ef4268013a813fc17a447c72122008b004ad48a598f385e7a2c7c2d74335918fe8b5e45afa2c7c0bba05e8467b8ce78c93a1b790dc0868d034881b540dc40dee06ef864a8316031fe0bd28634061f85f28c89a18d00c6c063c02f4a3359187e05f2437121b910d1a069006d381be019ce85d802f421644179c8b560b41049a42f4a335931de98994c45a12c4096405dd0c7f0339d0c580c7f4376a1bb90d1a0d1e0371037d80cfc85fd319f0dee46f7a1be10d1a0d1e034801bb40dac06e4063fa1678c42415990e42074a0aaf0506824d215950bd28cd64c64a1a340dda0c7f42fe018b031a60ce742ee82f390bb2059c05afa1b591b5c8d1e034881a940dc606fc04a7a17c9157c0c171a1f05e9437c21a400dc8061d0be5056642748158013de9877143f049a42b2a33590d4806d50371037b831600c7f4377234780d5206d40c598339d0bb00bce42f4216910bbc094f42aa955a82ee82f3d163e16c20bd28cd642fe018b00be48ce74306017742d8410010bd2861d061f817c90dc486e6434681a4c1a6c06920467a11a108300435103d049a466b2622d0bba05de04a7a1a911a9e868d034981bb40df20c7f43160ce785e722cfc0b3a0c7f45afa6174376c15504ff461d82f4c2ebc4a7c18a80c9819fa0800849a445b81170bf3c33590c6c05ac0673a17685e744850392c2d7918fe860c02fe05f2869b21a750d1a069306f701bc00bd28cd64320219050c6806363047049a42f4212c024ac126919ac86a406f705ea44a7c13202b341a3436ac53c824c4452841741a311a3e8692434681a400d2606ed037c01b98b2ec2e5cc1941a340d2206e005cb85f5c0bd08bae0c108bcf82b2a17a519ac8a7e0be121a341abc0d8e0376813d113ce8641432021804183c062d027e817c915bc86e44343180c85cb981b824d233592fae05e845e7a2eb80bbc05dd04a7a339d1a9e86930df314e20801094f480486e482f9218a8673c126919ac86a406f705f4c4a7c45244174126919ac868c468fa1a340d2006de035301be02fae05e845e7a5f504a7c1314131c12b60d2006f819cf05480acd0bae03428ce784a7a11e024ac37fc70fc1001172e0495424a211e40904207a0e448dff0e3b06de434681b882af05f920d201a8a0e3c27be0dbc86e0434681a440dc40dee06ef965d847f0499824a212e85e7c100509f089ef44db0275c4174253d089a207a2eae159a0bd28dbf437021a400d2206b006ef8279d09e886414320230780c0217ca172e0baf0bd1044e103d0bae05df0ce7834e97c68200212690dc486e4437321a340d200693069b01a980d2404684234a1138113c55b2080085e9434601b881bdc165d46ef21a400d6004f444f3a1348134c081e44e705f2836f21b810d1a06910371037b81bbe15782cbb0b970bd10479092b05da19cf093642b321318131e12b608028498470f2387d0e228712437f037fc0e060705037e81c4c0e4a0e4f072b838380e440735073f01d241c7c074d0417220bc2eaa05b80200a24d90aca856642f185d3908ec08ff0211011f8084804250bad81f39095a8bb70329016a01f1c896f03fa215440c5c05d60bb2819052ed8157803de255fc27c412690dc486e4434681a400d5006a62ebd049a4376a1bb90d1a0d1e035201aa42d4c094f422809678200a159908440424050722b9c282c15950a280516051703e390f7884d909f115032e97051c0acd0a370acd05654b6a25cf01f1c9743426c813742e7a1ef20aca8566427c040690f788aae029e87ce82b2a159919ac96dd0b87a134009f007bc453b0269809e00fae4b8e25c850dc486e4434681a400dda06f80320a18b419ce863602b001fe108ca14460acc85e942f9215802cbe1446080085e9432021bb51bbc868d034801a300dc406ce040f217c9162c41f2080096fd4376a37790d1a0690034601ac0103c97040b7107bc82b2a159914ec086f07d7213c909c2530a0aca85664320a190118ae16e203de229d81f5c8560050fa144509c216ea0279235790d1a06e206f7165d8200217a510de081e43492597c0d2606e60be516da0acb05f24673a1b910d201be20aca862203de227bd09f089b603e7214e809d23eba0802856542f4a57d509a004230213058ec0f7889b6026c827bd0f9c8a3e07c7213840aa216a2430e830fc0be486e2437221a340d2006b506c701b780dda06a606b381be02d4c0ade4b57027f918fe850909f50cd64317018b40fe88ce742d4234380baa2f3a093485654260813084a7c12690aca9693426081308129e86a443532353d0d1a0690034981bb40dc806f92cbb040042b2a17a519ac9655434681a300d480d66035c81b881b9c0dee040f259750ddc8ddf468f01a440d6c06bc036482b79156c16690b39a315c0c5a05f24673a2c580d0c184a0934856549052140109f48ab702af01478129e895e0a450565466b2194c0d080a6e0673a3eb90c5a0ab7027d120a831a011943fc417a519ac864143202315c0c5a05f246338ce7824d215950bd28cd646c701b780dda0ade4320a190120b80686062b818b40fe88ce742d4237bd0df085d5068f01a40179c86dc0372012f0b07c24d90acc86220aff858341f1c85064ab28154015be04ad44b7858a90d1a0d5e0278a138450fc10010934856542f4a33590d1806a406db81b881bdc081e44a7a21bc09e886b0434801b201b7e0dde056f219050c8086860673a17680c540bce42f9218d05dfc10012c02868d0346057ad103c8c5704378190509e88dde434806b082002571c2f4c12690aca84c102610253d203e86a4443781a341abc13d209f007bc4311057452bde04551f1d15de44d3057ad0d1a5752080085e9434601b88103c85f2443782738162c09e7435921a4c1b3e41f2080095d4434681a30103c886f027a21ac10d200dde2ba706ed082e011583fa410010bd2884e4282816081f1c958d0ad6856f90d1a0d5e0376813d109e286414320221bc183c0c572a5f040042f4a1a300dc4081e4437813d10d6086b2434801a4c1bbc0d9f0320a190120b48c5721fb040042f4a26982b3a868d034601b88103c85f2443782738162c09e7482d21ac90d26367e0934856546c701b300dbc06ed0320a13f415bc85ca02f422cb9179e8baf0437812f080fc100109348565426081308129e901f4352221bc0d1a0d5e03660279d10bc416a0af019aa0bbc253e0d1a0d1e06b301ad809f413fa0bd2861e2a090566428c84f8868f06d4836f236f90d1a0d1e036801b500b30168e129e88b6103d14d70dc5065d171f06de4a6b06e085db85a88aaf856686efa1a4437041a406dfc13c5085413d20ab2141a0aea19aa0acc851c09f106e0179f05be12cf04e20a8b8a5f834621a490d1a0693037681b988a4424d90bd48700438221c040e0a071503a1012b517ec84b50302018182d4c1005204a24da0d18207a09c845d619ae941e0335219a5193e0cb60cf30498470f21c490dfc070503a701d34a62410010bd284e60272817c9103c86e643498692838083a7ca0f417a90e089522038281d085fb423f811fe408e19ae86fd4380253290dfc0701065b01d281d3e0679464f866a8200217a50d7a86be46bf21a341a3c069006af01b8c0d3406b808a002859142e88be4214018d413ce86200be5051a0acd0936424c21265121e047e095b093642b32335d0bc604b50256a1201176e856102ac033f82bd41220256c1a34376c2e589c0c116023741194236c10010aca84c3056f236390d90868d034801a300d6009e7421b010e440f410010dda8dde434681a400d1806b0040f210684f3c1a3436f41a340d2206e206ef91488244049884db826d817ec84ed105d06c94320a1a446efc1bf50e0086fe038081d281d3e141e0cd3141e0cd50560143f056542dc04c9c0f2684c302e684ff8a5c421b80874207a2836143f09e0810010aca85e942f523dfd28fc04f644f7a1340181c120a462b818b829240ade46c72363d0d9086c94346834780d2006910371034bc0d6c06ce06ef817c909fc86404307011490830041d0b29040142b2a17a90a7c07ca44db0188c17ec874043a0a1d091bfe0701038281c980e40070404fb020b908c2512e0802893642b2a159918ee05e3038e21c790dfc0701037e81c4c1c7e072503a7038581cbc073904fb0512d08c20465023184c7c105c84ad441784c2808dc8b7642cd0515815bc8a77029f01f410f9485600557850782bd417a51b1c8d8f4346834780dc40d2f035b017c908a40c5713ff056542b3228790a208560063301f410c808a7706efa2b790d221b26126c856542b3217a5186e061d061f827bd0be4871c438f21b890dfc0701034681c4c1c7e074e072f0363815bc8a77029f01f410f9485600a0f015e9155c0aaf04fb012b508c646f20acc8cd7468b938282002159509c204e903e8229dc15bc8d8e46c7a1b210d1a0d1e034801a300d7a06b6035101b3814be8484040f210e8092a841e041b820f809fc0b2e49b50f7f82b2a17a90a2c0f7f49e0a13a813ac12f3098221154264a093642b3217a918ee05e3046b211b908ca0463028684f3d0dfc07130733039fc095a859905fb215640a0687224391a1c911bfe0701038281c740e700e0f039b013e116ec8604030302139096a16a2126c856642f521c700e4204f84282a140d0c08055905fb212b520401d06260c1b72274413bb027b227bd09b4062326fb0401449b231dc0bc6071c438f21bf80e0206fd038401c4c0e4a0e16039c820b908c208d64236a4ad108b008ae05bb212b50b62091710cf093642b32335d18ee05e3026c8115409ec871c438ea1c790dfc0dff038081c4c0e9c0722070b039780e7208d642372119408c60b764256a15640a068a0f4287018c40af48d160cf30c97029224aa8330c347837a417a917ec92d026f306fe0e13093642b3217a917ec92f343a021d0508c20dff0380823590e4c07150457014048dc41001080285e9463b8178c186e061d061f818840be486e24371a1b990d1a0d1e034981a800dbc06be06f301a480bd085d50995827bd0e38871d438f21bf81bfe0701037e81c200e2607250717838580e72133704172213c08c2081e446b211b52568843a022c0125116ec8481258d0400449b21599105e0455040f2235910dc0463024aa12b508ec4ada09c204e903e82195429841738952c26b827f41c251c2c86fe0380839fc0e3c40b608b4046503ef218d00b1206404376a1bb91bbc868d068f01a400da006d5035b01b3816bc85934597a2cd8166e27fe08980456096a914683768641868f06e3890a882e8200a13a813ac40da126c85664384a1c290dfc0dff038981c88095a85590a0705e212ff068d036f017582f4410050bd484d9026d020b917ec8704438287428200a24d918ee05e3027b21c710e3a871e437f037fc0e0206fd038401c4c0e4a0e0e0717838580e7212c504172118496741f710ddc862e068f01ad84ffc1c250dfc39fe11ac846d495a222b808b004ad45bb224380b62219e0802893642b3231dc0bc6045508752235908dc842502328118c16ec84ad42d2815644b741564507c24d90acc88d64289222b80ac612b60bac317a0d201b3a0be4868d0dc506f4468f06bc827f227f90c5c114a0bd29280461b81874187e05f2437121a341a5c06b506bb84a5c13de914d24d104ea0200215950bd49268093a013e109a009d6027482fd90fa084da04db83dfd0f948516027f227f90a74062e0291220dc229415950bd491db090303dfd0a2c12580934013e109ec8616081621005126c8e7f43a0a1d090dfc0701038281c241c3c07150382125c8200a24d90e38871e471f21bf80e020703037e81c4c1c2c07110417212610932842223bb040142b2a17a50bd484d009052315c0c5c07dc4909848b109c209d605fb21370136e082e43e521bf520d486fe02dd038780fbc8498424ca120408ec123202f9218d00c8086ed427481a340fa086bd029d0a5f82b2a1b890d1a0d770291214e887e410010bd285ea490d82fd9182c05f2437121a341a5c06b5027f211490804041802e5112b838e09ef8200a17a909b80c0e0417227bd0dfa86fe0e390401473fa1d090dfc0705070f01c1009328424105d09fe4320a1ad91a3c1bba080285ea4872047a423d484d9026d01360105c8bf643e521bf50dfc0e1e024c212650902047608ee2159509c204ec03e8214e814be90d0435ea1a346bbc413c2f541005126c8e7f43a0a1d090dfc0701038281c241c3c0715038210d7823f10d2831189ef849b215950bd4884f08a6846d4236c851607bfa13a808c204f644f7a235909b408ae0280846f10dfc0e1e024c22438095a8714438aa37fc0e02072603a0814410c262fda126c8566438981c94095a8563143d046123630e16438081c40091412620bd285ea4236a2359089811700275013d913de84d00607046601efe84fe435b234780ddc064143202417018ae07dc42f9216e80c681f7a08008565422c0140409b007dc43e5246050dda86ee46efa1a341a3c0691034601af00dc0081e42e50175808f805e842b690d082f4a17a90c828640462b031980be48c1605fb21d010a208dff0e4d063503202285d0dda868d1add0400437121b910dcc868d034801a4c0d6a0da7037681b480d240640440f2319822b607de42cc016e80fb8858421dd0c7702f1816a809d404f64268013f81efe8458028082dd90a208e6f437f0725838e241310dfc1c4e0930890e095b10fa0bd306340be50565422a811581efe87dc428b105c82b2a145418de285e0e3813da0d980dcf037682cb92202058302c28317863f410010dc486e6434681a4c0d980692225904ed17ed10fb103d0400437121b990d1a0693035a81b301b9e06ed034902cb90c82881e441f81610161c041d027f0c5e8200217a5165c8596488801838103c8b0e0be505ba205705e9434621a490d1a0693036601bb40dcc05964320219050c1c06000be511010c8106ed0c8105e94597216590b0a060e0be504e90fa10586165d06404320a18d018ac17ca09d427be08028465027502359105c8709437f06fd82eb05a182f4a1870187c17ca126c845504272235908fc0463095b0401449b21c710e3c8e3e437f01c040e0606fd0389838580e22104c024c21265105c847e022a812b5097c235a09a004d8029107ca824d23359173e05d0179d05e94320219052188860020fd05ca165d040042b2a17a5088810114517041dc2128081e434621a391a3e86924346834780d20069306ab835780d9806ed03570365c0d4c06e6083d816e00c4406404320a426d17ac060003008416909e884f2453b02c5d18de13a20aca85e942f92307809e489e7429e89af8200217a508881011483b820790d188d1f434921a340d200693036601bb40d4c06e602dc018880c808641462b841ec0be4860e02e50596824d233590ce40ce6129f040042f4a2bdc0af807d90802a41690d1a1b32126c846e4236a22bc08c012b60dfa8700437f01c040e120e1e038a81261093289364237211b5096804be095b0b6f0317064182dc018882cac10050bd4903e437f01bf40e260e7f04172413009f0862403118bf68200a24d90e3c8e3e438081c0c1c2c0711024c212650862090e046b212d0256c10051c3c071c024c213e109ec86230219040d041741c0c71f417a90dfa8704437f01c140e380742027c218905fb41005126c846d42372118808c804560457820b9095a8700438087158200212690fc207ed07fb100c82f52335d0c4c062802820f8e8200a24d90892044a11ad0400424d21ed81ede0f76040f2253d1a3e86900d4d049a47bf81f144a7c10010934868c0352020790fd4253e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17976 22071 == neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17976 22071 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b36 : f 36 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [73, 85, 86, 97, 106, 113, 128, 145, 175, 200, 212, 215, 249] := by
    by_contra hno
    have : (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b87 b100 b106 b107 b124
