import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (leaf 31337759285257)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1384489)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 97318121824393) (leaf 97318121808009))) (.fork (leaf 128104447385737) (.fork (leaf 128104984289417) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64324987412501)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130305886871693))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 61028197556239) (.fork (leaf 100949364581849158054887438) (leaf 131405666967695)))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 46734814781461)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470487))) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804116164759)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105784551419033653416149022) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025179297)))) (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 17114833147))) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732019261) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4358443) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227433) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4358527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4424101))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37984780302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38387613732) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39864483934) (leaf 40133034092)))) (.fork (.fork (leaf 40267268206) (leaf 40535769206)) (.fork (leaf 5128759) (.fork (leaf 5210739) (leaf 5292669))))) (.fork (.fork (.fork (leaf 44162933309) (leaf 5472915)) (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 46981849669)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 5898951))) (.fork (leaf 5915337) (.fork (leaf 5980881) (leaf 5997267)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6308601) (leaf 51814277715))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 53156618839) (.fork (leaf 53290852951) (leaf 6431319)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5a4f425d01d180ec2078903c921e501e5f5f72122c8fff2d22a11a0123e074203b001dc11dcc0eebafb90666466b160050b6c5a3f43a2d7fb8200a245d1ffe5a0942088111809320e9e03ab21d600eb20eb71f8f3683c0ea2d7cf1b60030980c20158a475da36691b3686ce46cfa16f81a1e0689068b0346c1d0e8ea6434c01a781af406c6036c8347c0d420d4e0364834ec1a34361d48b18eec022a00a46ad8705c105bd83aed1d0e8ea6429359f987ff967b10e820ed603b8a3b9c0eec59f642e082dec0ef08ebe43b7214980a00502a4d2da367d3a18f3521db4b6c003bc216f81d7c876e6c11b5b352b14854a6c3b59ea43ea57d187ff967951efe8f8603e357dc87ff9603cb3c08c772bee07d987ff961281f5e07da03aa83d9c1efc0fff026c9614c0f94d90f2c84227f8155c0a9e02a88281c140c502a43d023078b2288a972ce321972c81c33391ffe063107db22df80f028a4603d4366bd3eb286e046e3a37390dc206e406e7919391cac0e5f0737039dc0e545994b1430cce6a62a1b900dec071c0723039981cee0e7e02cf166350dc086e246e721b841b8c0dcf072b039b80e5c072a2cca0339d0cb0592b426b015cac9642edd0c900cc6432d02f6d09900566b275091745dba33390c6206780673a1920b2a0865a031816580b2dc8ae62cb782f6d1c9e86e1038a01615b2e80cef458d02cb90b3084ae174d091742e501630126c88bb0b31062592bd040145dba1059477e04e2437f237f90dc20dc6072781c301cae0bdb431296ad8200a2edd136e04d5028d010590a248ace070ba386d0dc206e607278396817b686258c6d040145dba33191cdc8e6f439ca1b841b8c06e603870393c0e180e570717164e5136e04d5026b01451082c8bdb4423818945fdc1005122ed924051fa105911fe0ae6049b22e980b0a85ca14aa22c68677c316c30742edd0dc08dce43708373c1cdc072a2d1f0bb745670263c09c486fe438021c050dc206e606e78393c0e720e2f0663216150c9452c2b22220a0425a4afc832e01a0a7a0c3ffc0a40052a03c0a3ed90d0405009e470fff2c8103ed90d040500279ca0a085dba3ffc0cb80b7e030e01e0508c00502025a140a90d0258d5455782a7c0aa44df9422107d650dc086e246e3a37390dc20dc603720373c0dfc0e6e06f3838781cee072a179c163609aba8a4603d42c9050c90464e466321894b35c26982d46550083670fff2c4aa11083eb28afe02c101b810dc48dc74372a37390dc20dc6037201b981b9e0704038881c601cbe0e6e073d8377c1c1e0e1e071b81c880dec0e06073b838580e5420512c5601e813042854e2ac702838134c37c384ab0cce47ff818c413cc4d5d452301ea1674a464e6c4f229b819ce8628432c1697848ba15610a800541049b22e98117e23ab458d8b2f87ff918c8b0d889e626aea1514151e0a4618ae21ea1166c313020980f780472c86e4071301d00b10005586b05ac24848ba2edd199c854e029b029b8126c8ce742e90196019fe8cc6462d819280a200a1b11c322f6d11fe496388050917466723ffc0f40a25f437201bd81c0c0e26073b96159148c07a84fa7029fc09ca0558429b029b8126c8ce7432c2fe9853f815610a60bf8a1ffe05761c2f214a8b096369803d0227febf8427fabf855f90afba584643dcd7dcac0c215d86d8058124343016f8b07407842b60a27f813fe240073db0bb64333214a8b05e8c3e031003edc17740bbf2b31a27feb37d6088b04c38616097227f813fe158a5b4c0d87479f41f456c3a158a0281502a85dba33390a9456c16815218f818fc064003e8a588151a41400ad828f9a43c2217049ee63efa6d800fbe1dcb56c187ff830ec1d5e07c103ee01f610a04502a4783212d070c20f9742e08dd147ddd5f8caff887c103ee15f4878355fe51e340798af9b57f5476b01dd8afa43afa1ffe57eb03ec83df8afa482820aec36c0059d8a531140cdaa6afcc57e42bee231dcafa41e121d6e57db1d0f07c4afb90fff022301d040e8a0755475783ad80a055b061ffe57d2474f03b581e340f7b07bf21f040f895f42149d5f320a055ca60a0559ee0a020616a0550502af19050005db219991ffe578c2bdf95f0118760c3e031001d601dcf5d86af7d40aa0fa95ca61ffe57b943b8b5ed068f21de21ffe57b343ec35ed068f23eee0d0d5e36199c8fff2bcb35e350d0c0684068301f680eac0f6707bf8339d1cee86e406e395e652b1486ce46cfa34581a360d3b068d0458c22a00b3bae0f0fff1f7127d643e543ffcaf1e075607db21a086d8005269d713479075dcf8e832e578b83cabb858200a245d1ffe5746459b15d8d082808d702360236811b604960497024bc0ee28ee703ba03bb8103604922815230780c6c56cd076d2fb61086c0444025a15b790aa456d0452315b3d0eca86e406ef01c681cee0e7e85e957482b94d75b87b581f081f6e0bba05df959bc7d7c1005122e8fff2ba9a20980930075643ae3eb587ff95d380fb40f7f059dd70485dba3339ad82863e063f019c150dc1d641677177a176e8cce47ff95cb10bd40c3b0338819c80eb2077403ec340a9183c57371c308f97859f95cb5080285561e60a1b901b8e0dff038b07d6549c49ded75655ca409680460ae490fff03aa03b7c1f4c87d6ad830fff2b8f23a7c1dae0f7f43e3568a866723ffcae26867003ae03bb80fb4a335439c21b90167caa06ae0c887e2b83a2ed90ccc8c3e031001d601dce0f6b05dd02efeb354aa0e81555becadfe0fff03ab03d9c7dc4b22b0f9509176b45212607dd81d460802891747ff811b011b408db024b024b80ee28ee7076d340a90d023ed8460f010d8ada08a462b67a1d950dc80b3f2b5c037780e340e77073f15b790aacc6aaada08a462b67a1d950dc856b806ef01c681cee0e7e18d52e941153c09ba3c3d4ac8829d0a46108207658ac521b391b3e8d16068d834ec1a340ebe48a80458eb6142ceeb1642ced5a055abd1d4e0ede03c803dec0f7c0fa703ea9046eb5842edd1c8e8725437081b901c9e07381761254ca7d707c9820035aa1102e0ebf03c501e301e5d3ff2176c86666b45217900c780c7a066b81d681dd407c52b4e0e0c43e6415d8ad1807de434115a2d0b6c0b7b0783a1f410a4c065e46db236ed1a1e0d1b06873efd82e08f6a8783c1001122cd67b440781024111e0e9703a703ab86ce6075067baa1a180b824ff27db10bb6433335989178c0c3e031001dc81ed607c205dd02efc0f04d66a07cb359ad0b82f6aa9ee63eea0aec36c0059d812d010fc5663556c2b359e693819ab2d23b381eb607ae077d2e1841ebebe8994c555e842bb15828ac920efb2815256291b3486ce46cfa343c1a2c0d1b0693034ec1a340b3b528b040045db2e1850ab2055a055b01570a09a861407c721a180a54563b043f563a82db562d8bad012d00af28d7b435f21a241a2c0d8e034a0233d3f66160842df02cf9f4fc1001122cd6160ebbb587808e4047004cf8103109208adb02bca10b90b4a57be080089164ebba11c808e0040c4248211693c8c1001120e08fa0abba10310ac4045102bca9e4816bc06460b530648a9ff0400448b2205808d2046a046b01da86e74502a4777a30782b14868606cd2366d1a1e0689029501a600d92075e6af70fa1d166c087e0e2cadec57096e6ee0ccc85b602df075dd1db68aef3abf0400448b35729102c0469023501da80ed8d02a43af357590a4005260777a1a180b8238700facbed8aae82343c1b341a5b0777a1705f7641a60ab9685b61f6c210d9bdf412d0487d57110ab207bc618c03e3d0d053d02a0a68c1e297b83ddc7b8885b6077f2293809b25596425802a7c0aa40556025c04159096c13f606f5a1bd90d020dc603720fa241c3c070a03948eec50b7c07c86ace21514849c2fd72acf28e59a6f841791e9d079e5abd23b391cb34df06af40f4e43cf2291aa8ac1a047d123bb14343016f80b8007c86a835589837b038180e100e26073bb86e85dba33390a2a551c2aa9012d0aad4d56e11cb2c4c00dc80e26073b8156114dc0ce7432c033190c940a1b050f8271d0dfc86e103870393c4592df0e2bd8c24e17eb92b92570c3d3911cc55536ab1a57b1849c2fd795c9424e17eb92b90223a879e4687226981a1e09c6434c01bf9121e86e1023c81c240e1cd63e44a754fe086c22532a9f83d3909681d3a434c21a69aa888d0f068b01a700d4006b895bb079e4af6026983e9c3ee8555b0400448b22ed90ccc88e62a8ea15100a8c1d3a434c21a651a1e0689034e01ac80d900d3e035a0684852d43543450b2ad1117fe0600053f019f009208b6642d8223e80b48040c441b893f825a242c853b02a7814fe054103cf354481e9c84b421270bf5e0bc43339aa1c54ff6a842396821b0894c0968424e17eb92b817e8c1b900c9054aa152c05450547829180a4254f21e9d23bf09c10bb7589803319146c065a028c828dc138c86fe437081c381c9e14f6468b0917466721180a9d2079e4af607d38134c0a7f6c7309ce1eb914eb9153c05512a58153150dc806f6037d01c941cee54d7488ea1a291a2c0d3b059f5196848ba2cf8a32cd2a72a2a21a711a748c66068781a24a97a86c606cb036f80922093702e4151e42ec410051b8e0dff070d01ca40e7054bb4b511008848ba1bda88442edd1bfe0e1f039481ce009c484c805eda196814768a1e198d043604dd026ec167c544e2a2a23198a92c549f42e8152910dc9441a199c86f2070d0aa3c46226286122e893646f5a1bd91b8c06e4070f01ca446a34ed6122e8491049b817202cfc5463434e234e91a1e068906ab81b181b2c0dbe2a3c902690bb086e40392238681c3e072906e314ed50e32073e03308aa2509421452176c8cce47ff82e58173e0ce7433a019200b8a0cfa464f0329c198cab444737a2f7c0be0296d46e3016a908c40907a3871d1d422c023dca3b48dc606f3838780e48512642ec3460146908b9606a3a327a88bcc4382e688d26468781b780cf0c78e122e873a473b239dd1cf486e106e301b901b9e06f0070b8391c1cbe0e1e06e381ca41bde542f0b9a234990d288d0f068b01a700d40069a155e87475094c08f728c00936820021005122e8bb645dba199918cc063429e68aa3c126c85144253017400cc2064a086f01761147ea34805eda3f1d170e095a020b217f81fee082e02110ad110ff205f102f801f810fc2d3d529ec041fd115e09f747dfa216c0fcc8fce47e7a1fa10fd287ea47eb23f5d0fd88fdb47ef21fc10fe48fe747f523fbd0ff4d3e507e3219e80fca8ffe03ff03fe80ff80ff603f221fe0182c07f603f121fd1a54c2edd1fdc0feb43fa01fe11fcc0ff643f883fec1fbe07e443f703058f6cc227808e022d0557b091646af2357d1a1e0689034c034e8557a1242122c891745dba1244126e05c802ec25970172c53b54330819680a288bdb4237017b8a7688d5e46afa343c0d120698069d05468ebbc8d20a97c2ed95688d21945ff81160a524747608028bb75bdba2cd818cc0634296614d25a6f086e406e3837fc1c340e1f039481ce0a70ed39005eda13200c9404e0466321354146c051c028d01059640c88eb46d50401426b0196809c08cc644c782878082c885f147d0bb746672aad8a6f885410673a1920198c8a36032d053d827042edd554cc01d426b2ab182002245d176c86f6037d01c941cee52b6695381a711a748d3b468781a241a2c068e034c0357c1b7c068a036714d650be205f014b6b111c0898040c447d075dd08dd494e0800891745db2ad11a4328bff022b022bc081884720ebba11e4a694093642a0401f82e444d6820021005176eb13011cb21b900dec06fa071301c941cee0740295b34a9c0d388d3a469da343c0d120d16034701a601abe068a036714c4c5688d21942ff01158115e046202062277d105c04720260075dd138e8479037f21b840dc0070e07278105917b684d5032508d15198c851902ac214da018c1001122e8bb645dba17b80be205f014b6b111c089804620206227dd11f404cc0ebba271908dc06fe519581b84126c8e4f02a00174017b6cb44432d10e4a8450f7117dd605b605bd93cf1a1180460025a074280d024f3903e922938a5c08a9f02a9015580baa4dcc42ea02e9c4029026aa16085450547829180a420f5768ab82cfca5222bc85ddb2f780826006e4063301be81c4c072521dcb4b21223acae3046310ee834454a9ca56c869c469d234ed1a1e0689068b034980d300d4e06af81a280d9c5268422c01188a5414806122c891768cb215000a8250c3449b32d110d30893705cb0343c092086a0022c2aae86aba1ab11a1e0689034e01a64a187465a176c8cce45ff86288122c891742ac215000a82093665a2224dc172c04904ee90d3a820022ed9153c05510875b49490d388d3a469da343c0d120d16069301a601aae0d4e06af836f80d1406ce088e85db918cc5268422b022bc08c4040c54b6820b808e42b444ebba17f817fe0479242d21b9029e085c81047409a82002245d176c8464690ca27dd0898089b02ee017b84eee040c4ebba109808dc48ec437201bd80df40725073b88cae88442459176e8cce6900237a91bd686f646f7a1b841b8c06e406e781c501c8e0e7b06eb01ca41cf45215290d01761172c0b9f0673a53c88ee8c8ec45eda1300084c0ae602ff0161556888abf2912a115808b014f44248211e4113c047014b6a60fcebbc10015226c5674687823dc12ae868e0350b111c0d12068808194373199d0bb655a2241e40c0227de199c911d6571834390d108d0f03448355c1abe437305dba33390bb08b9f0673a53c817b6900c42ff0118452daad12122c891768cb21b901b8e0dd70394946f4126c893702e40124108b008f728f6a44750d10868903509daa8200347691b8c072428c021a810d428d0f0344834980d3006880232275dd0898089b023701031084c59aa08008401437c9470d1a1e0d0e28e5075dd0d348d16034a011910898089b2071accf0206410010802846e023901295081888a62f990d26034c011913aee844c023740e3848b23339094c05d002482227808e051a4049fa2e1c0bb08e47439221b841b8c0e36039d01cf8a35294f231430bb7647622f6d11fe08bb22470400434f234fd1a1e068c06870356c223a296d15a2322480bfc040c4417485a848b2245d0df40725073b945e9223a84840242834390d108d0f034481a780d425180049b212980ba0049042ec2227955bc2459126e05c802482176108b0a38a122cd168449b81720092085d8422c023dc172c095743502343c1a4c06980232275dd0898046e46570916448ba24d9094c05d0024821761113c047005c3824fd1a7c8689069381a6408c8d0fd3aef043602c1011083eb286e043712371d1b9c86e106e301b901b9e06f8037f01c441c8e0e7b06f38383c1c3c06f60703039dc0e54512e1f73243ad140e15870b9a2a7c049f40d264693a343c0d120d0e034e035780dbc0d3e606b0c66285883d19a20a8a9e04dd14454a2128916448ba1244126e05c80241012410bb08a3f422c023dc172c0c9e04aba351d1a360dbf19f50917469d21a241b7c5109424881720090405d8451fa2e58193c33ea122e893642e8019e25a2543910d388d3a468781a241aae0dbe287dc31f822b011e4a784245d176e854e02a00150458488936424112d110b940b960a79033e917b68c9e065381358147cab4442702143852da844c46570916448bb43650d308d0f035010c7d0a9c05401869b0da049b42459122ed0c315c321561173e053602ec224d9170e04a602482227808e01d77449fa11e41a7cc01f4344811581a4e1192122c891742a001504126ccb44449b82e5809208458047b8255d3aee86a042370343c46568d2656bb0a06871b0917654f03d1921d609a6053f8af210dc806f6070301c201c4c071c073b81561a1248afe02c1011083eb286e24372a37180dcc0de7070f0385884aaa2c65ae8a503848bb09555f4a8c5f0272a941027f41554155caf2e08008bb642ad01570a0ee8555055701a18200c8f8e473ba18540dc84f3c46e3814983eb23ebc42db4e60a82ca16d80b820efb47c7214980c2a04b4270da2818149c4e60421b07d650dc086e246e3a1b841b8c06e403888383c0dec0e06073b84158871a07a5447301910ee4cfb613eb28dc7437201bd820acf37ea0548f77682790aac7c741a089ea13cf21eeed04807c721a089ea03beea07085b602df03bed167604b4043f0adad2c108d7b435f21a241a2c0d8e034a07ecc467c2cec1df684b4043f015e90d7c8d16034a01ae01b5c06810467a2cf88db683320802891747ff93d5408c05005420a011a011ae046c046d0236c125c092f03a081d840ee2877407770206c09245011076d23af90d02bda20aec05a028040fb61a012865c034311b1075f4bb843bc417040ef0cfdf1d7d0fff27f8a3afc0f14078c03c801e490f280f2f230083c6d9ff085c19fed3ed867f981e690d044f390ef306860295322b85dba33391ffe4fd842f5019c40ce40eaf077301f619fca4f901f2f0576153513f790b820fbb478321a0a7a84bab10d024fd907ddb3d4261fc1a1a315c3ffc9f6e07da03aa81dc01ece0f7f07d3132f59f944fc842bb13eed0cb918c20b6c4fc70340b86487ff815d89f76865c05bf01e05140c052a030e13d5d1ffe0a46835b0fff07db21a089e721e069f568ea7076f01ef80fac4fac42db104b90aec427f43414f4fa08dbdd78200224599f2684690235024781d9c076a077593e681dde86821b600dce99f3605a05c6905b65093065c034313e510b6c05c11fa1876c859f3ea3a7be13e089f1a8681059db7c087bb3cac85dba33390d02414560a2218f818fc067002d011ba89e963efa1d2e074e075b0a4e916763d8a0ea105b627b923ad85274c12e459d817041d748e8643414f39a7b7a15d80d030b92828885c105bf82dec9eb08520054b02a5c0a8a0a8f27a593cf11f1e0fbe07bb01f49148c0f57459f90ec88d5246a7250a43b9a7ab01a0617841a0a7a4c1005122e8411024c81d1a09cc149a7a4c1f250f00beeb279cc27f832e13ce679e4197093a436c027a22ba2078353d081db53cf65a744f399e770ed707c313ce43bf53ce477f530fe65dd30fc997682821ffe05262791a3a9c0f2007be07d323e9c0fac07c95eeba16d816f607ce57442696d1b348d9f46878346c0d300d1a5fa30bb6433323ffc9d708bc7061f030fc0c400eae07b581f081f6e0bba05df83ebd1f2ccec3430a8f6cd0b6c0b7b07cfa12d0149c2fd7212713b4c3a748698434ca34dd1a1e0689068d81a981abc06b206b581a940d5806b406dd93b709ab69f5943712371d0dca8dc6037201b981c3c06f6073b8385820ac1006276ea283c11cc06440507019790a2a0c9e0d0908b74142c87a142a228eaa69e87a9850301e859da8050511e3aef1c0a8814bf213106444aa10436088eb356d1a1c868845030343c0d1207a146ab81b541abe161c4463823186f72277a296c86d546d72343c1a2c0d0e034d0f6cd0b6c0b7b17e88f9f820022ed91ffe4e6344bb025e80e88078a03c601e491e5e0f1b674e012d09d2c85b60c3903c3d0a504ea2421b11a9d6fac636d140c2bc8437201bd820acb1829cea4e95674b216d816f64e681e3d3ce67db10f0f4294139a5140c4e86078f22dec7db09f5946e3a1b900dec0e77082b04019bb2416e89ce09f5943702371d0dc206e4038201c440dec0e06073b84158200c0a7f04d30ce95552410d87db085b605bd83c799cd00f0f429411a9c91fc4e69450343b7a52f8786a51f219100d68868906dbcca287ff9397c0eaafa229c3338fa09b20400448b2fa21111c088f022403a5c0e9c0eb6040301d41096836cc5ec52b4e10c241a5b431a036691b3c8d0f034601a901aae0d6706b313905141e04c409dd0749670d21454d0941001176c8fff1f4421568156c055c07bf317a916f604b4060f03de99c36bcd7437201bd81c0c07080713039dc200c438d03d2a23980c8805a943632363d1a1e0d1b035901b201ad42afa710f4be31e7508e62ff70cce47ff812c0155e0a9f02a91382119be0eb6077583dbc0f8807da43c22fb610b824dee1f7d0fff26fca3a9c1dbc07b207bd83e990f00c27f5eeba2dec0d04052603e72b9f571143ffc7db085b626f6a29581d2e0ece07ad83d9d1df4ca62429332a68200224591ffe4dde440b011a408d40770434081d798d4e05c103b223bbd148ccad6122c866647ff9373114ae052c074b01eb01ecc877c63538170416f60f4743dd21ec1148c2fd72efb0fff169281d541efc0781434083ffc579086e4037b037e80e100e77073f08e909b1a8526052303ed90f508b7e030e0c4c09b5284d5026b08efc138e86fe4370837980e1c0e4f1920b365516742edd138c86fe4370837980e1c0e4f26cfa196829ed365608028bb74667228fd198caf384433819200c94225762910bb74667219680cb01d2305eda339d0c4ac4ea1ffe4d84595303ed984f08b7e030e13575134d06521ffe07a866beaba2534b68d9f4e8620a98200a245d176e8cce47ff83ed984f08b7e030e13575134c09c6437f21b841bcc070903870393c141c0a3b5be1828e90cb41d230673abce109580bdb4218812e5459a84a0393f0fff25f087a085db219991ffe0bc6061d830f8187e0620066d03ab80ee40f6b07d383edc1f5e87825f6c216d80b820b7f05bd83ee91f3e868202930b4949a1cbde02098123f8122c8cce428a8af2168ec86e4059b038180e0c0e26025a0bf5c849c33a515aa01e859a388a7602a2029ec0ab0849045370227808e00ce744ef22e7c1ab6c09a434602e1c1a7e24fe122c8a9b4298029980ab0849042a0823dc08b04b4444fb22e580d62a98512af1ce143d4a307811cc0644048b2245d167e04b417eb90938436c2bc8432f21b90193c06f6037d038180e0c07080388038981cee10062673813940a620a9b453b015615f4a07a1453d81241126e0936429d21740be8c245d998e4cd104e321bf91bfc86e106e301c240e1c06f10507028ed45ba054e02a0013982f302c24449b22e3c08a85e7208028bb744d30135409ac04e6020b21318114e110d92bf0bb74370237390dc20dcf037f01ca8138e89c644c722c987ff928503d041e100f000efa03bf03bec1d0e0ebe218c120d57db0868202db0b02d139c4ca1452381910994e855402ab2d2596faa696d1b348d0f06db0194032f43bdd0a5046a7247f132385bea9a5b46cd21b391a1e0d1606b7034ec298a4bff077b2281879ae86e498030a9602a282a3c08c04c8645030f35d0dc9305a08008916477b3285134b6861206cd2366d0d9c8d9f468781a241a2c0d1b034f0357c1a760d1a059f9310d0dc80dd703948af210aa24c5c439d21b841c8e0c5a1a4d22e58172e05d8424822e1c113c093f447381031115e3ed991254c464723a1b841bd40c5a048b2245d176e8cce5a4d219e0172c0b970673a124146a80937247622f6d126c88ff045d94f4866723168462cd26a18b4349a433c02e5a5a2410d808880efa074383af80f080f06077d882810efc43181eeba27380f00078542db016085816b876034107d650dc48dc74372a37180dc806e6070f039dc1c2c1006260aa1480148e0ef7660b03bd99428a12d43090319a5fbc28195aa4b50d34b68d9a43672343c1a2c0d6e06db034ec298a4bff077b2281898028a0f0322028380cbc8a4e064f22dd877ba14a15aa4a64d18cc053e048b22a6d14cc049045cbb49a866723be81d0e0ebe03c201e001deeb9a743702371d1b9c86e103720373c1cf60e770395040180cf0053e90094be143e0ae7d820022ed91ffe4b02432e01a080c2a0c1f03090b9f50ab2055a055b02adc0ab80e9e076b03d6c1ef60f7e43e201010101c05bc258483de996f4843625c48245997760490422c023dc0ca0279142d927d5c35143339126e0470044f029985f0e0a4e029f02a6d1adc8d6f435ca343c0d12068c035301b200dbc0d3e06c7036bc09a21d60449fa16a52a568b3f023c819e018b40650067d22e1c0c820644022b02318172c07a5431cb1a9c91fc062119e421761153c055103922e15c1b8c54da0d388d3a468781a241adc06d506a70357c0d922afa0268831682018abe304630639859f92c28961a0a4e2599231989682869c469d2343c0d12069803520355c1adc06c606cb035381abe048a4244a134408dc04700473011e40f4a84c425ae21510879410051ffe09f7454da115808c4053008050cc810b8a067805cb02d390c824b4443720371c1bae0e1a0fac81451131e485a4a7a04168667239dc200d216e122ccb3d468781a60fb1424590d4c0d5e0268814f8964689f7435c211601a2c13bb092109166590a343c0d3806a60268814f8964686b8435ca34580d18069a034a849c824542a6d5208245a122c8d26034c01a901adc06c6082182339119e848a4fd982398092084c4069d21a241a9c04d12514227ae556c23ec194c3eae09130b3a3ea70b7b1f6c27d651b8e86e4059f8f304cf9c3ffc95f88559074f83b5c85703dfe1ffe4ad703ed01dc41efc0fa607db21a040a543ee942db02df81f3cb7ba17eb9093895c2911d46872343c0d304ae4453b905d5df3529e1176c860195012214434c2343c0d400916429f02a6d14cc0490447b9daa8200a245d9552846c046d824b8125e0ed6077701de18ee2868602e0810d80d020bb6426c814a80b4045df03b7216e0849c2fd70e9d305e40d30869a4687834580d4c06b2034a0141494f0860125560134594fa88af04f38119109d22a6e14ee08fb032a23cc85dba33399542863e063f0337c0eb8429b1f7d4a9e43aa03dee13fc1a0495324a9a25314a96a4fa8ebb874f03d6c94c00bb65f758f75d09b23db202db02dec0fa4c24e17eb929e10c024a800e9d329f50d3489e7027a0345815368694027484648437044752df213463a748698468781a98580c134694de911d434421a241abe3a014633023180a7c27de122c9d3a434c21a691a1e0d1606af01a502e688c66029f027dd4f482a6e1eb63eeb1eed49f51f1d040045db23ffc0974097604bb812f00e8c076103c501e300f20079243ca03cbc167e4604434107ca8946c3eb445bd81de51e3c84b4251e9290d0a88d5ba122c9da84687835b8943a2a6e0c88773214f60458047b841d90d62868c06a31daa821b07d656b90077946e3a1b900dec0e77082b040184a9e85b605bd83c796ac8863406331287d14f608f7027d2122524ac357a122cca1c45333497848b2276d303206ac424821a2408e006990915040047ff925d10a8a05460547029ec93e88817025d01d180ec2078a03c601e400f2487940797918041e368b3f03bcb27d90cb849fa421b461c9f5a216d85beac7c42f75079a4527c9d4820022ed91ffe49d142ac81568156c0ed6078d03dec1efc87c103e2127481f1c8a4f24ea03ddd2eb449df443f0efb82bd235e90d7c9ac846878345813de04f6027c035780d2840fa0aec05c17dd3065c5a450bb7466723ffc827a3b85087e926ed0bd40671033901dd00fb08f97614621970937c30e8421b11c58783416d846482bdc1e0d0fff24c111bf593628ed703df03dfd7b4ac31816a18f8f8200a245d1ffe49a142360236c125c092f03b8ab4e8167e0778434301704149e46c31d7d0fff24c8210d8932e427f216da16d87bae3edd23180fb687ff819708fde8b3622a701e0070941e06930a865c24c62b6743c043ffc7d7885b616a188c900f02911d475b427f216da16d9f5e42edd199c8fff031f031f819be0670077701f698df68b3f237503ef95b3a1e128fd00784078311fb50aec07792314925ad1e34ee161df6077e07ff920e80f003ebc42db1255c3c0c2edd0afc057211df8f7605edc30dc0990056602c2a2fed0e2a8dc61caf05c11605a3be81d7c078543410b50d0a400a96054781488148e0525077bb1a9c91fc2b0702d0124e4927e8c860897236b91a2cad9e18b40c6f436aa343c922c882e925f040043108311818b449164201020b8925e8d0f2493c86b85db233391b34221a45e722e580bfc067890bd06d506db0a419118c491d42ff0194890b48cba4372486d85db22f391b36868906a70357c09a227de92288d0f92210400468705aed3b6f11da08008bb6434801b54520cc8fc422022318085204280d0c827dd1abe86b04344834581b360da739e30aae20981006a4732226c113c48f54310818c8188f22a208008916462d031bd0daa8d0f068701a700d41220e08028dc703948105947da098f8ee904006465a3118919c48d3468783438081888af02322349d0d2c8689068d81ab00db009de4637a27aa23b434981aae06d50232301e84ef42b1c130e14c924bd4892245b220b808008c5a2435a188418de94554a6321b55107405fe068792169393286e405cb02e5c81348b8739f104004206234391a348d0f068d81a901aae0d9f0262041e413be900a031081001188c486b2440a1b900e52072c11f6922409124040c46872343c0cf0065006db1215d19748ace04c78190417f71dd2115e455b898d0400448b2275808c4089e04fb2357d0d628689034601a201a740d4602062b020248410011ffe0725073b91fd4081888af22632343c1a4c0d2e035d01b181b2c046442b20227811d405c502d5219040cf0ad96176c8cce44170226c0cf00650242ba343c1b341c9945e722e580bfc485a4372039dc2983026a08028dc7080447398200a2459122e8bb64693036d808c88cba422b011600c822b6543720371c1bae2bc8420b2154409aa0ae6092211ce5086a85fe047f82f39126c86ce449b9001821b01e00906820a0475f0fbac3c2c3ffc0cb8068203c0a3af80800bdc442db016085816ad43477d02a58151e0a471c3b0e69d1dee86e046e3a37390dc206e406e78391c1cf60e770395040188fdec7f5240801031115e48030a71912e844d9200c90108c570a6323218130e0ac7299b0cce4a2aa261c0cf047ff19cf0632062311ffc0cf08ce6176c8bb7453702e3c29e4409a45eda2e580bfc349a179d0d0e468781b5418b40c6f462344e38832043dd0b6c10018fd488176d854629077dc6fd825a11cb1086c043e043f021d810dc47dd078d81d441eef1bf608008bb647ff91f0d102e04ba04bb025e80e8c076103c501e300f20079243ca03cbc7db085b602e081e690d0405260c390b7d51e1e85548d4f0bb7466723ffc8f6c8bd702f60337819be07c403ed2fb610b822e891f7d0fff2399918a48f568559078d03dec1efcc5ea1f5e217047c741001199c8fff1dc284da108188b36059d023181a1c8688468781a240d7406c6036a81b641a9c0d5f036481a048ed4865c22a211dc486300f7f07d30fb890a5405b6216da1484148c048503d4318c818b409f74637a133009a2862106230fce80bfc0564033c11ce50b5486e405c3839dc1cfc293b19cf0bb746ff81ca4b0541005122e8fff020a024bc0ee285c17d79476743bc2149969d43ffc8ec087be07bfaf6951f1e85265a870fff23ae8ba247db4f6450b6c0b7b239a115101f5c42db43e9214800a420a460242012141eaec74c0637a315df9ac2ed90c6409f74266013450c0a060406230fce80bfc0b6642b202e580b548b87239ca1b901cee3ee481350bb746ff81ca447da409b17b7052646490bb745eb01d640ee807c109b43153a2e342edd199c8fff230d218848e2685ea05eb019c40ce4075903ba01e500f8207d84340843f4167c0f97638b21a180b82ee321f76852602de14a1820023ffc8e108817025d01d180ec2078a03c601e408c1c1e4a08008bb6631491be48dfa855a055b03ddd2eb4057a462d1ac89dc2843f60a241f1021fa3e6a176e8cce47ff815d88dd2863e063f0337c0ce00eee03e201f69167c46ea22a70fbe82e0c62a87ff91b650ab20ed6078d03d6c1ef60f7e62f503e390b820b3f1f6c31b690a40fa1e0a54e6960802891747ff8ee148a9c46c2420a0235c08d808da046d824b8125e0771440d812480ef08b3f0343017047db086818c4746218aa146a5618c03eb81eec0f8f1dd6a2d1c139c24114312016d816f6059e031a8fd3c85b687d2429002a3c0a420a4622a403d5d8d4e450e4557104c1f72415587bc0415a1ffe0f6707bf83e981f6c868117b1016788c6085b605bf0fd3c85b68f9e429001484148c061c03d4318c88c9c040045db29045188e0c460319113348cea040c468721a211a34c559468781a241a360907035d01b180db20dbe06cf815900c8c0bce42d4a329e037c20b811360472232d2135415cc44454727a1ca10dc20dc6037f01c501bac04e242c2a1300157e4447468f21a241a4e06990232275dd08ac0479086b0401420b21b811b9c86e106e781c501cac072a2212918d90ae41616199c8afe02c0811083eb286e043712371d1b9c86e106e301b901b9e0e56073701cb81cee072a231b213580cb40cc6430721920a7342edd17b6a3bf03250bfb85570af29028cfb897dd485200facb18906e3c8051540c14a950dc1005122e8411024c83a79f8f4e1811eb5187485e0852a030e016e08bbe1dba0a410c0a08008fff8c2f040047ff91801102e04ba03a301d840f14078c03c801e490f280f2f230083c6d167c4604434101498294285b61580bed883cd21a180b82fa8a0aecdb0608008bb647ff917990ab2055a055b03b581e340f5b07bd83df90f8207c422f5117b11676156902bd25585ab2c3ddd167f17a20cb806825cb70f8e42e0beb5a09e8904521fa3b85059b02ce80d03177682b6333a0ee9171a8a9c0401448ba33391ffe45c7420a011b011b6092e049781dc50ee80eee076d21de10b820686030e014a88aa085b882b945bb45dba33391ffe05ea0338819c80fb08fbb47cba17040d0cee3e0802891747ff9160d0b6c05b822cda105008d808db0497024bc0ee28eee076d21de10edc868605cd815c416d48e3f439021c850dc20dc60372039b80e500e7610b821550f6c42edd199c8fff22c6231f818fe0cdf033801f691f7c8f9a43e8a1a184312926055030fff1ed28f75c7dba0fa607db21f291f3c852a8aed0fff20a230bc10a40455022b881f681ece0f7f07d303ed98aec454c1f3d0b7e1f4eaabcd3eb2a22740a30cce62b6a337c863c3efa86300fae07bb0f2b116f6454c0fa54560444d82b1c130e04646223a4714693c10010818907f4687222781a1e0d2608c90d0e434421a291a1e0689068b01a600d420d3b7fcf0fff22a6877182932e71a18bc2f0974490bc1151e0c5a8a853d91618c03dd887643d5e1ffe30411ecf04004637a1b550dac8dae436c2343c0d120d16068d834381b3406d2036f034780d580d76034d01a588a44c52a02b22226c083c515608008bb6456382fac081889df447d022be263c10018a36040c447d022bc3aee847081bf0bb642390226c888ea2564ebba1191130e04f405e72329c19f48b5f0c0d06210623018c8899a4507457d01602239c10010802c4d551f6a15f81c9e87284394a1ca90dc20dc603720373c0e300e4706eb039dc1b9c44e30206220b808e40416426a833390cf00ce745c7817610b1cc04742ca824dc086a8479207b1d7785db233390d108d1a43448346c0cf00dbe06cf8339d179c8b8f0653882382ec42edd88e6856a0573015c8477e44c4224a0bdb847d022bc898c8d0f069301191113d037e1abc0d9a81d70cce625d2133009c486fe46ff21b841b8c073a072bc3bc85db312d11a1e0d9a036908d545e741005199c8d26034c01ae8892e882e02390226c082c9d77423221b811b8e8479022b01b840dc806fe0723839581cee09c745fda2a78192e401f4673a1720a99c10010818856488ff04004200a393d0e5486e106e781ba00dfc0dce0271210590998082e223b2343c1a4c0698035d0159088f6040c6210a1a210d120ca72dc908fa0457875dd08c8846e521b0400468705db4a95c333988168426026a911151c9e87284394a1b841b8c06e4037f01c501c8e0e1e039a839dc138c84e242c2a2a7809800abf2210a17f888aa8d0f036f019e0194ead4a0800868e034c1111c08188688434521a241a2c06780350834ec196e196f7fcf0472044d883e820022ed9176ec42502c2a1c511c5e86e106e781ba80e0204e2426402f6d0bfc0bce6210a36691b368d0f034481a600d740d4e06af8159109a2083b04fba75dd08ac047929e90bb7455f8159839e0040045db29045188c063205e7236691b368d9f468781a241a36068e06a70357c1a3423c5426888f00081889d60239083e8200b100887f4873a473ba1b840dc8071406e3c3fb8200a393d0e5486e106e781c501b9c1c8f0b0b04004200a2459176c8bb761e722afc0acc0ace05eda10590bfc04d6037021b840dfc04e2426009045188c063205e7236691b3686ce46cfa343c0d120d16068d81a381a4c0d4e06af834ec1a3423c544eb0119108b008af02482103108e020fa08028bb74667216150e2887154717a1b841b8c0dcf03700395c0e02041644c78138909ac0bdb45fda325cc50c1a25eecc3d1921d60a7f04d30f35d354e06e455490436057f01604160c0442044387d650dc086e246e3a37390dc20dc603720373c0de006f8037f01c100e2207180723839ec1bce0e0f070f01cb80e6a06f60703039dc0e5410561f7210e301e8c90eb053fb86e86672279809cc435121bda188431428bb7453702e3c29e4434002ec2163917b68594026b060e866730d9d153c09ba21b910d3d090485d0462b0b8f314309175547a1244128c048202ec228fd18b40b96064f4341849b951a848ba2edd86404334449b2128809420946062d0b091163c85d85162031bd0b280b9605eda1b5509ac060e4687832791a4c281c0a6ac8de199c89ce219a22a780aa209ba051fa3278868018a145c781761172c0c5a0e428c6f85db233390c420c46033c0339d196e8b8f02ff1011d179c89372cb9091745db22edd86400936449b814d8465685c8062d0b0910898165c0a7902f6d0bfc04d605e721381188c726e0a800678570d0bb743430170486308bd7214ba335a141beeb8200a245d104e041402340235c08d808da0497024bc0ee80eee040d812480ef086862179215d80b823ebc475f229180eca8444030e08da90dc80dde038d01c941cee0e7e059f860f50aa4319844e70455876d2bdac75f50b6d0aec42e12173a11a016760ebe425a021f9b3fc1001122cbf411c32304b95ed01e1208008fff040781d040eaa8eb6824b0400448b23ffc8572888e044781d040e8a0e9703a703a9c0eaa8eaf075b01d411d74a93a434301704166c3ed8421b03a19096804645540a1a510dc80d16034d0122911cc07494294a104826cc2b783e3428487ff90aa908d00760076701da81dbc0770477303bac0ed88eef42e0bd8a85dba33391ffe3b8520a230a5517ae063e063f0337819be0eee03ed23ef90c38052a034301704198cbed8570d8e6e85dba33391ffe428842f5019c40ce4077403ec23eed0d0c05c1059f3b8c87ff905c885048f7f47c7a1705ed2d09e04800427c47ff83e997dd63eba0f0a8fff1f74a17043c0c12d01ffe422707d703ed91eec0b3e1ed9a2dec0fa4afd7212110938149c091755e421b900dec0e060384038981cee10561f72109201e8c8a7f04d30156184aa8b9f062f9026909fc84a44a07091746672654c19ce84e5029c8df0449b41a711a768d0f068b01a600d14bf465f228916434421a240a7c06a183d109164875abe454f468d0e434421a291a2e8d1a5129a14f81a1e0689068b01a301a36086e054da1a601a9c0d5f035b036f81a760d6606cf88bd4924c24591ffe061c0295105cc1ece0fa602cf0fba516fc0f9e57eb9078d086c111d4437034390d10868a468ba34691a1e0689068b01a301a3606980350835381abe06b606df034ec1acc0d9f21012281a0fb424591ffe2ae6437201bd80e100e26073b8814483e08a9f20f901e81528e853e09df3f2384d3106520e3d07b114fe055842982fbb848b23ffc0f40c176054da4ef80a600490447bb0d387ff8894c6f708698468781ac85f2207a04503106b9141e0515053f8af21134c1a120372038981cee205120e3815610a602fc15aa1a7d6509802a910dc1040145dbb06cc138c86fe4380a1b841b9e0de6038481c381c9e0e2f0507028e91476af38443381968538016163eb2c1804372a28390dcc385a1ffe07a8453f8af21134c06e4037b038180e100e26073b8814470dcc194422107d650dc086e24370837180dfc0e6e06f38387809c0c138477f0bb746672c4c0138c86fe46ff21b841b8c0de603870393c1cae413805eda13200c94056605fda33190c4a54b208841f594371237181bce0e1e179c0a3a829f02459829e2a6e0a88be5a11f60a7781f905c17b670401448ba33391ffe041402360236811b6092e049781dc50ef0868602e0818700a543ed8421b03af909680b3e20a881db95696057105cd8dafc3e34ae66439022e3c1b8c0e7619cf225317c8c14e8d29c0fc8763a7c4d0e1c8e1e4370837181cdc0728073b23b09ed2bdd787ff81f290f780f9703e483b681f35049e080289174208812640eb2fc7a199c96a3432d0bce1198c981c4324018b8673c39dd7bbc1cf2824a07bc07cb81f240f1c075002810f711167d04566d800502059d8a4e8770a3f1f208eae184783504608234b8610f010b3e208ac1179c308efa9470a1551ec9c19990b6c0cd602800fd300ed807bc07af81e381f2c07501fa92118009683f4f05a381a045ec43f5407cda1a180b7c052a03e4303d1fcfc291811cc2f89054da243d0a6406984687c0d184e70ff88802c2f9142a282a3c0a420a4620750f4e8b220bb682003025c81928470023901031115f037e122e8deb037c84159145c2ed918b440ce2068a343c1a4c06d50232231bd188c09d605e7253012926366e122c869c035030cd86538267815bc09f75a4e0606820021005176c8bb74ebba1a610d32869a468781a241a2c069c0350036680dbc0d3e034a036b87fc61d1d444f024fd08c88b8704578316808188c6f44170311880dc8bce42ff0329c19f48b96204d21b901b8e0dff03948105920780bdb426a8217c0990138a0dec0725082b05d882002245908f208fa0483823dc0818882e044d901b80920869c469d234ed1a1e0689068b034981aae06c606cb01b540db20dbe03670119180f28c470ea4227b8637c2ed91ffe05c5062d031bd188c0bce43230329c0b508b5b19f50bb7449b90114806284560232234991a4e8696468781a241a3606a6068f034f80db0093f45c3868a52a568c5a02660134518de85fe0310813a0107c8abf2023a1b901c3e07290396028fd20780bdb4330813205fdc37780e34c052122e854e0a4e215000a820648049b237a91bde9244462d01b841b9e062103780385c1cf4145544778130119f41005176ec01f43720371c0de40e1a070f81ca4803a841644778154409aa0a3f43308196829ec14520dec105629e1040146e381ca4472c8416481e0135554ec1001176c8d0e434421a291a34a253468781a241a2c0d1b02a282a3c148c0d26034c01a781aae06ba036301b540db206a106d3036f81a760d9f1ff3a241c11ee1d1d444f09e4808c88c5a0637a3118179c86460653833e916be0b5b0303216a509e827750ac909164ebba11c0092084584f230bb64667210d8223a88760437034390d10868a468ba346920d28d0f0344834580d180d1b04630231c0d30069e06b701b540d420d4e06af81ad80d920dbe069d835981b3e3fa242a282a3c0a420a460242812101e9cbfac42ab015444f221d1d449fa2e1c0cf00c5a0806231bd09a2860503023f3d91cb21b900dec0725082b0fcd1126e05c8083faa3882ec414f845ea13be3a3b091743cf257b07f1c843614a8a1b900dec06fa071301c941cee1056053f815617e68894745753f72447d02ed90cccbf60053f826987ec80f4e4523023984858a0a911298dee10d308699468781a240d6406c8035a068483b2a0bce456f033d80cf82d9a0800bf60053f826987ec80f4e4523014c444a637b8420621a61130c0d0f709b2aad5aa7240f14578415a0a4208fb11298dee15f56869842a2014c41a1e06b206b581415b0dc19700a4cd33a2a683bb1434134c2825a010f80a4895226d803f48475702ced3cc41001122cbf431f9fa223db39c1001122c8469023536229dd8ae185f9142d990c420b967e550bb643332fcd50bb80ccf0c8d04d120190917466728e590dc806f6073b824d90a8005d00be898a182ec2391d0e4886e106e301ce80e7c5a0e45ea1242167605be14ae0eff9c30877e8200a245d1ffe04120413011180930074203a601d590eb00eb703ae0fbf10b6c3f09428103a1d10fc04b40340a6bd83a8a170416f60ebb475323a1d0d0405260c202ab941b768d1b069bafd182810fbd9166c3eb5075daba24743cfbbc0ea285a01f5a83aed1d0e8682501d36c0075da2cf9f5ac2cfdf5ac1705eebcf709f6c4e699f6c4d7350dc8cf9a1f368fbe776d068607df100687ff81f600fb40fa61f5e07ca87ff83d9d0f6c07b97c7f042813ef0fff1f5e231dc1d6c075c077583bb81e5e0f6f03e203edc0fb485021f5f21a180a541a75473721ce50f0886e10373012d00dc00e2e1dc52a5487df2fa243c243ffc0b3c3eb4452b01d301d9e3ea61ecd052a7d0f0fff1f5623adc0eec07b81f5307d9834c240582d943ffc7d488758077383dac1f5ea09615823e408340be9d9f50a14a9d7e43aec1ddef2b21dac3afc1f1d3e2c028001005122e8fff1f4321044088c049803a101d181d3c07565f4623a1d7b5e052a1d773e87075da3a1d0a4c04b4654d065c7b250fff1f1e0f9e40ee0077103c903d9c1efc2f4e07ff83ed95ec085260f030401448baf91108d0092e03b083b5810360a4e1f370f9ac75f440191cee86e47cb90cce5f2f21498148c077843b2a82350c383aad037208add0cca8e772d093e59432e2f1f86ff81c580e52bd5a0ef0a08d4372039dc0c383aad115ba19957c8a8a0f0667219600cb40ce75c2da32380dc20dfb037f0d7ac4e3c9a1c3b2cf8fc7b12298e42aabb9e86e3be16876701e281eb6f75e0800891647ff810200812088e044781d041d2e07555ec4882587092852a075d2db3c743427f80aac0aae055383ffc7c423e1c423401d081d9c3b9e0ee10fff022301d041d2e277a0eab0fff1f0a21d180ec2078a1dcf0792838b01ca5ee5c3ffc7c1c8e9e076b03d6c4ef43dfa122e8fff1eff21258125c07715f030839c3bc419705cb49a5b4367234581a7614c51ba28ebe848ba2edd1ffe3df51efba126056341d5a1ffe3dd70f030fff025a0f7b87bda8e9a07b3af5f47bb41499ed6c3ffc7bd23dd717a70fb68200a245d1ffe0449022502258112e07565d428ebb837b237b90dc806e603948620547da74421abe27de6d38393e7b8887c95ee282cfc798a8e474392a1b840dc806e0072781c5847da3b944587a2a9c4bd68acf3b1d05a07b193db55ee08f5f8527b9a69ede83dd91df485267b67065c02950f6d9152c3db75ec5a1249eb38efa9cd33041834082cf9ed8cf645e8b43079e57cf6a57b588526025a0b9f56cecf2b10a54f64e7b22f59e7b4c85541ec40efe90b90efe8200a2edd1ffe0aba055d81eb80f7c0f7f43de21a040efc84b402d00f6541f1eb7455cc70686158120da9dd6a1a19d7e4f5c409683d8b42d00bcb55cc8f3167b0c05a05cab055402ab09b95e60c3dac7b040f7642953d7f82930db75166cf2d61eec86861820a1108110e1f595cd3216800dc08a46037081e910e28c61a1674cb3e0f7007d51eb6a15590b94f5ac20ac85ca0dec86e406e381ca5dd14f4590a40054a0523014987a5c3d5943dc01f540f4487de450301a187a64e126199cbd5146730f3441f5c8f4f43430c2d10824f5311ed60fba43430f4c9aa24245d199cbd3442970297814be049503ce23dd90f48aed9050301a18420889a6037201c2013f4bd38422130418aa5231780dc223bf55213cac43433b8682ab041590deca0143b6d040143d701ef80f8a0410126303ced0f4c8f8f453f826980d0c061c1cd42e06176de8dea437b212d80dc206e40aa3239b8143c199608028bb75e7622ae8157607ae03df01f14498c3cf1421b014080d023cfb05270f4101f1e86867031065c1bb2240190e748b3e1731a1b84183c0714160f105646f521b840e283cf207c7a2cf85cc68c1e160f0b3f41b529c7482b237a90dc207144fb53cde43dc01f540f448a061e6e27d651b8e86e4037b039dc20ac1006059fa0289e600f341e58c9de90aa81056437b21b901b8e072911f6a3b2914c211c0b14c28183d0c281879fc7d650dc08dc7437081b901c8e0e77059f8f304798a10064a9f0917466721708170cb99a155e87be122e849a07b58f2c5086c0502025a02cfc796a0f7642953cb2832e01a085cfab94e71843dda0a0405a05e5b3ca942db016f01f7c0f8f07ddbbad9e2e212c00aa80556082b21bd91bdc86e403730371c0e523c77453b8f21134b6bc621dff036691b3686ce46cf2367d1a1e0689068b01a301a36069806b701b180d6c0d3b06b301b141a340a9b4282bbd687df03e3c1f760f9b5dd6a2dec3eb207d24c40abf5c3a200a9b42988f579e378696c1f7c0f8f07dd83e6d1e8c9f5947650d9a46cda1b391b3e8d0f0344834581a360d26034c01a481a760d1a78c33bfe77cb1d17488e811f011ec25c54b630400448b2f01478649a5b46cd21b391b3c8d9f4687834580d180d1b034c035b80d8c0d3b03628346822c63c3c423e023ec11ec040c42d08124111bc2298420d029e8246e2a6e080089164244a243d0830040c42140f0cd0a78441e77fc5b1677b88b5a047d812d0782a0a7a1bdd0bf5c1536bc2646b5aabe035b4ef00783404894487a21d8223a886e068ba5bf00d181c5746b31dc5834c2343c0d6405050edc8a2f84730243d0d30869a4687834580d3806a00353035ac1b3406b80b158195014f43bbd122d0a77025a0efb977fc3bdc4473014c57c3c245934b68d9a46cda1b391a1e0689068b01a601adc0db6035b034ec153685320d2d04909deea2d6811f63bc5488ea34391a1e06980b8eafd18d2da366d1b3c8689034601ad81acc0505778f2e7d07df03e3c1f760f9b43e922deddcfc1684080089165b0d2ef2d109e0906047b010310920841a246f04004487a715d08e45b2e11f60ca6212f0489434c2343c0d640d6b77710bb643008195428c42a6d34b88532156489e44248414143b72425e0a400a46029083d5d5796cf2270c43e6e22c611500290b6bb9dcfa155820ac86f6428101b901b8e07291dd103e6d1676cf2e3eb223ed059fbb9490b93b9890140953d0dc80716039488fb5252c3e6d6d3489fe04ffb7658200a2edd1bfe07160394a3ff859b02cec1f2eaa81500a2eac859d83e690c381f5952bb0b3f75f9040145dba3ffc12f604be04bf83a380ec40f1703c883c990f2c079902070207c0bd005e91db02ed9876ce852a1db6bb5f82702aa39cd4416d80b8205be03c721de973523c7e76543cda0a400a9611abaed7d0b823afd0f1d3b5576bd0b3e767d3b58079b21a086d80078e53b6ae458343014a8167cecce0b6c3b441da6217040f1c877a425a021f81676d9fe1e6c86821b6001e3916f6077a478fabd416cec2a58152e235742e081e395ed61dea76668680055701a18200c8f36439d2db000dc2078e437f3b249d9103cd90d0436c003c7214085c8abb2a4293077a8d2da1b391a2c0d3b0a628b9f43bd4b915183c13820cb805021d828ec0c0f1c861c153621b901bfe0e1f039c0138109c48665433221558153c0a06050388448451c8e47439221b841b8c0731039d01bb80e6090b6097005046f950b3b0acb03c39140c381842580e7c03bd41005122e8cce42300e9d5088c0449022502258112e074203a301d301d3c0758040d02078124c04941d42a12c0153e055202ab03a1d75763acd03a8ae79d2b2c07485d6b01114396486e4038d01c701ceeeb3a199c86ec46ed21b841b8c0e36039d01c643484e60e0aec39d95d62ae69973808a460384295443a5482350dc8071a038e039dc199cbaad1ca888add724e339e199c8b3b03a8a1870754c208d437201c680e380e771d5688add0ccab92773070e6e439ca1b840dcc0e4f0380038b97ab42edd734c8a4603a5284110dc80708038d01c701cee0e7e12008b6645b2e318d1d44239b91cde86e106e3037980e1c0e4f03788bce0551208ef051fa54fc09b8ab0e456e86655c9e1d239d3e81d4542242170437201ca44a98b94738d70b3b0acb01d2173d8b90f473b237181c1e900673f0382f5d310e9550ecc078903d601ed049380a06079baabe41ebc8b3b159901df1096815870ac537c582002245908100409044783ab849380e865d2c0abe43a842cec5660ab3752753a2d1d2501d78749e26f41dfd16dd21370b3b03c103bec2b2c0a061ded0400448b212d074588576059d821f8747e88160234811a9cdac2ed90cccba3245e3030f80c400bba05df828180f42b65d4ba0a1515cda41001176cb9f042ad02ad8fdbc9bd1b61ce8a94de83dde4de815ec43b603e58741ea54f43720755c451c873812a6240f01c8eab4b03322e7e80dc207c85023897dd0a7c073a17eb818d81536b7b402988f4e83408c438520c8c1e1cfd0e804223a17345b2e01a510f90a047068b01a6957f434390d148d0f068b034981adc0d3b53170a46155f0f4e882b287bd1bde86e406e781ca40e700e7a73df0b3b67931053481e1e3b9b4c0ef69cf3890004a9886e40743aa6c843f012d00a5439da42ab0e77073be875873b72b400ac501a057bb41d0820a6e6a242e295320a54061c13a4219950dc80e6e439ca1c200dc206e6072781c001c5c212445dba85c1096005561ce002c3d161c89c644e3a306c17f42f6e734c8a9705230900462e81d22080089164234011a408d4074203b92b4f825a021f80b721734528921a511a1e0d16068701a700d34dcae6c3a562a20ace0be1d7c7d66086c0401448ba3ffc71848449022502258112e049803a303a780eac881e0493012500d0c0b3f0743a1870199cb8d91c82a190472f6b9824727a1ca50dc206e4038c039b81cee066446578e544673cb65d0ae20b9b071bae2011b8c0e763be50ea642dc01a0444a637b857eb81a610d328d0f034481a700d6406b41cb3a1558140c211210b82e4f0728e813a176e8cce5c91227987278394e1ca3871ad0dc8071a073b81d0042e08a9f1ca88339d173e11280597a2f6d15f605f9163f0cce433b033ac2c8438dd0e388dc60372039d870a025500e950bb746672e494724e0bdb4647015980bf20ce7458fab67039d433390c620e4f439421ca50dc20dc6037201c601cdc0e370399039dc0cc8b9251c93818c019ce8598433b02bec58f433390cfce326176e85720305059883a42e47d723a1ca272368e7646e30383d1c8c2edd199cb90f454f8748c38d686e4038401c7009f89a42026a1d1f866728448307a9a4203922339d1b8c0676067581c642c849d210cca86e40737239bd0e10071a038e039dc1cfc06e106e30393c0de2070c15478b65c1d4c85b80340812d042e0855202ab0aa24176e8cce454f8154871c407484d21013f119ce84d44f1d0bb74a9f82f6d0acc0b1f45fb014f80a28242c0e950cce5c642393d0e5087294370837180dc80e6e071b839dc0cc88665503e8323c19ce8cfb0b332d99438c21c690dc206e4039d387b866723ffc717286860342034181ece0ce7500a0e77848ba333970e4b8785c3c8e1dd14bc0f5b0493819b8167e0bb7576c87d65110e044203702373938e686e106e781bc01c2e0714073701ca80cca86411c428aa3c712c865905eda2fdc0ae2836a0f6285b811298bf450d308699468781a240d6406b41c4328b200f488515047306848bfd4c61902d42edd0c920bdb43060159506d419911cdc86e1071d038fcaa3c71ad3bdc9d220f14c8ae1df43874482b2805037b42cfc2dd67d661ffe0f6764570dc74a9ab83e848ba33390ab08536029a829b8126c84e50673a22f8d3643ffc5ed41f2a6d80da6a1676cf320dc80e7740a30fff03e52db007db42edd199c8e4f039d205e848ba39d91cf48dc606e7837dc1bde9d920a5227485bda1c6b835906849aa1c155157a4b50d737c2ed90cccb77c432e0e0bd0bc805e5066b81d681dd438316eb10bb7466721b811b9c9c7343708373c0cb40658073701ca817b69ca119cf0b3b19e60f07820022ed9703c381a42ac81568156c0f1a02800b1f81eee975a077da12d010fc1fbc460f1faa825d01e240f181f606d870500703107956f65040145dbadeb86fa28aba055d8157817b4074e03b501f08700e8b361371a1b900e2c0b3b4f1f37ed1470ae00116ee07bc459f88371371cdff40f7885a0423d1596059f03ced41b0228e510c884481c8e87244370837180e04073a038c8dad409cadd0e183c0b3e1371a1b900e2c0b0703de256291b3486ce46cfa343c1a2c0d1b0693034ec1a340917483e85314119c88cf422b088644224044c0597a42b482ec1005176eb54444bd812f80e8a0b3e03bd2df100f1ca444460f02ddd470c1871222419600a8228ee0a8469f25eeca194298b0400448b211a408d476625d0c58ae0a8827da0b70abfa13cc315c421b328385dba94186674daa43d0c16e41db604b455b50916433323a580ecc0f1607ad01ed0123606681bbe83d7908c00b3b1599010010ef884b405bb8a3856f0c8c260ac5229181b348d9f47a3a343c1a360d260363036580db20d1a15982233d0c8c15e90206222bc6a943cde51c2958a46cd2367d1a1e0d1b069301a601a349d526456a4026e2e84361b950ddc90f580f5a03dd2db001ebc94b24dcd376407c701e681d740eef07c783ee80fbc05020fb003e6d167615961b548f46820021a086eba881703c60db003ec03c6e176cb75742f201f146d801f600f990bb65ba8a2f180f8436c00fb00f969b9b8db506e74373d1ba4a3ddd0a040b3b413536c01ba223bf90a04d1e60a4cb9f65212a386122e89a6053f88e4548ea08be4bb7040042048db003a841001102c36c00ed905760200a2edd3ec08aba055d816805cc6a6e3460f01b900e2c2c1e4450122a08028bb7420a812e812f604be078b03c681e6cb6c0034101e3946ae276d1717a9b8d183c06e406ff84e09b89a3c681e6cb6c06d93371143c636c89b688db500a04370707c703ae81dde0fba03dd0da687cdc1a086dac84b402930db606d800f9603a801db00f980f5e1b7801e796dec21c5460f0a50d1d9c2cd84a9e86e41b78a30791d9ca485470cdb75166c254f4eab81b901bfe228e439321b986dca291c51c30c1e0d2da271d1b349d10068783d391adca5da43a2a14b10a3885b55ce4696e2eb433e81eef0efb1b600efe82ac81ef16d803e3e0aec29c7531f05021b6622cd979b4a4e938bcab3634b727664faf0400440b81e696d80298f1e3735ea1e370f1b5af5215d9a8bc32bc3e1a86644ecb0e3f820022459565e8489447b011f0f84433396d608c5f0673a2e3d5744245d0b308b2e445f07598126c8454163d36a04295090011dde0eba03ef03ee80a040b3b6bf53698077783ae81f74da6e2a3c271e0a040b3b19e6078587ff8d9f109600a9f1b4583ebc0fb2075503b80140816760781443f35ed825c04159096c0deb437b237180dc80e1e038501ca452a2903c6af506811289257a935ec1001122c84601afc21a186cd8888f075701d681676293a4ac5236691a1e0d2615980e869b2d21dc80a040b3b159981e0910fc04b41b2f8d9810b7c2ad11f3f2ad16cbb0a971887161c87cfaad2c167c890a176c86665b14218f018f40c7b07750d94516ee3c1e1e0e887e1b1d88f2851c28c1e04d3029fc6b5eb646465b23c88332239b90e7286e1037301c240e1c07001168a13811434283a148c354a0f5535af5a8e214d814dc06e4037b038180e100e77049b2139419cea39144fd219601174095a55850400448b2d87908d2046a1b0f81d7938b295eb67fb0b770ebd05006c312b2f42381dd0832a0a2f82908d34514c42cec6bf4361142db02cf8451cab4b520b3608483ea34391a348d0f068d81b541b3e068167a33600454d053151a768d16034501b382b14bdb26bfc2a8351c305be077faaa0c55bea56e10fc04b455250fff07d781f640eaa0770028102cec1ffe0781443f012d05680158a5eef09ce132f040045db23ffc0974097604bb812f012f4074403a303afc0ec2078a03c601e400f248794079781e690d0c355d460f014a80a0035726b9709174248814d80904d63e1b8e195452a30460059d8d71d09681de66ae807865ac20d7086ab8d6f26b800a7f6b5f054e066721de5148cd6d2199c8a7f03bcad6810b6c35af42980d50c1e1eb51c453701b901cee6286080285584f9aa1c451c4c86e1037201b800e12070e14a8ad470141c0421119d1f138200a8f586b1c0558515427cd50e228e26421081b840dc80416438481c386a38357a447f82838f89c14c016ee35430787ad4710dc80e7706672d46c31443c3e153e1056425b037ad0dec8dc60372038780e1429514200ad470134c0a0e051d2217caa3460646ab8d59e140c0786459d8d571ab4c61391a1e0d5704eda319c9ea41de50968d5926acab37f1a4d355f122d09164c0c861391a1e0d260467a410cb57c1401aadc21f83bccd5080a540b3b1aa2216d80ef2b4f4043f01180096834f35aa60d46daa5c7d386a8caab6148c0f0f5556a269814fe1f4e081e2552d55242cf9256c2399a8cc12c0153e055202aa015580970105644b784fd80ef28dea437b237bd1676087e037081b901b9e06f0037f039b81b8e0729073d02ddc176e9ef0081e0d481148c0f0f5473aaa99551eab166a3c137b0f0d351b0787a2699553423980a62048a5022850a87ff819700d0406141a79212e80e880746075f81d840f12078a03c801e491e4e0794079703cbc69f084b0054f8155820ac8deb46f72140816760dc603730383c1c0ed17e0ef2852605bd014096fac28183b761e1a176c86665a74218f018f4066c03ad03ba80a040b3b681534e5428102ced9f5cd35869b234dc1a7023a9da6ec3ffc69840755028134ab87ff81ec869843d9a1ffe0ede1a610770829302de869a404b46995054c699f0489423916d282800d3280ed8075007af2d9d9a630cff4167633e74f270e9603b309d3516769df61dfcb4ac4557815500aac0e8603af01e101d0e077c078301de81d7c077e077d014081676294f17b321488148e34961def0efa69550b7656e70500694b0fda47f301fb90fe23f7e1d0c075e03c203a1c0ef80f06075f0a5350b6cadce1b4e8d160d610d9b4344836f88be460642484245d199cb47642e102e181d4e0ede03c803dec1f4e07d507d721a08690607c9430a01e010a4c0b7a4f272bc8437201c940f0085261a3c812d0547a85a002db2e668d2da44b40a4cbc6a6790068119f38d115688884b0054f841591bd68dee46e301b981c1e0e071a2f81db00f980f96078d83ddc1dfc8526173ea1c5830a0d1491d7e0f2e03bca149816f4087e0c6da2698139c04e51546a39185db2d1310bc80eea0783a14999d44d0046890a79845bd078285bb0cff80ebcbdba0f34cf8208008bb659f58d0ed12ec0f2e078da185030227cae6824076c03e603ddc684285b61a1683bf909680b3e10e881e79134c0a7f67ef1a5b46cd21b391b3e8d0f068b0346c1a4c0d3b068d03bf9298aa92a68269a5b46cd21b391b3e8d0f068b0346c1a760d1a0a6283bf90a4c111d4a252884591b0bb6433321850680485e4031e031e81dd41ccd065d236d90db897f54687834580878a5066800b3e81df733f945bd08eed080089164234811a9379c1d7867c27002122e984c11472391d1c9c86e106e78389c0ab08535029b0940d166c2ed9178e29581f2d0b7a3ec92b510ea106f6070301c201c4c14d3443905b6529d0eef07c703ae80fbc0fba07cdacf3067a094c5434e234ed1a1e0d16036a81b382b1483425eeca09846cd2a5e86cfc12d19e4c12c00f0a887e558f057615e421b900dec06fa071301c941cee0e7e082b0cee51e4e0f2e03cd21a099c0c2ed90ccc868119c1ace4c670285e4031e031e80eb40eea0783a1498096830ad42db0870432f473451b6c922851d709174667214d4098a05585612229fc0a8004e6049b213c509e084a11967233ac0a28a3ed4e300e1785db22f181d5c07720b0e21b551a1e0d0e034e053140f048526088e89d8d0b6c05a054e507de07dd033393144cdfa1a1e76a2122e85585612229d814fe0540049b224dc0b92336907a323a3c1d8c0786079d03bd90a4c04b402d00a9b95cfab4e208008bb642300cced183c23ed549d01ca91b9e0dce19ada25dc09780ebf3071091659a6a12d066a00eef07c70419021ee1069024824474821c14985a4432bd657f04004200a24590f0a875e077d8851c429614c502482410d08b004664226020bc094aa11d447597cc820022ed9662832ff455b015701d360769040703e391df68916425a014980b402a7242ec216d816f60b9607bd2cc800920b31c422c034991a1ea44e1a7486890364819402d842459092084581489a11991a1e044c034c22dc820022459176c8977025e01d101d7e0807020301e693b5098190687853140920869006930410d0880852614c219bf996b8cbe51d0c078550a381d78a62ccb740f0aa14710a581d7808008401448b22edd0920a16d422c010d808cc844c041781295423a88eb0213010590dc08dce43708373c29e406fe03952b08820022459111c088f075d2852c23341001122c84b4195a22238111e0eba50a59c5e959a2f62848ba3339098a04f04278a128419d60514470ba1c310dc20dc60370037f83eb2687a0a4c299343a30400448b211a408d40eef42930cad50b6c736e6550a1220800891642d0075ad0b6c0b7b1952a11a408d40eef54242149834b69257121f2e7d5d1109ce14f80c438520cb295488ea21d810dc0688468d241fd0d120d1b022c0357c1b3ec04a2b28a1270ac3834991a4e869443e92343c0d120d16068701a701abc06de069f01a685fa28a8f606b0cce47ff8c9dd0d0c0684068301dc41e4c0f6707d301f295794339e199c8fff191901dc41e4c0f6707d301ea10f94abc84faca1870088406e4037021b891b9ca3d6438e039981cee06e106e30373c15fc058205bf039b81bce0e1e039506288199c8631188705cd12b0e274e46932343c1abc06de1920a336c0c900cc6462d0c049193c065a022b033e90c600b960b350bb746672b09119ce8a9f179c01960198c8a3f432522c985dba131409e28c4e116484e0991001d940f100f4f03d203d390b821f59430e01b811b8e8dce437081b901b9e0e6e073b81ca91d84c70c0f920eda03c703d7c638e85c002df01f21199cb10e0b9a2561c4e9c8d26460f0343c0d3806a0036f02cf863ec854e029b029b831428bb7439d239dd0dc206e403780385c1cdc072915532aa3c09ac0bdb432508b210a34331a122e867818f1a1ce91cf486e106e781c441c8e0def082b015610a800936449b817203a3a85d8422c2aaf86672c75c19ce864805c78331918b40e6f431ca37180c42073e2acd0cce464f019600cc20ce745c7831680c728cfa431082e5824881566482b01cf920f417622b0e274e460f02cf955f41005176e8cce42e08c6c512f604be078b81e440c3804e0437f21c010dc206e6039d01ce45e841992420886e406ef01c680e4a0e77073f01005122e861c0443811085d9409ce059f0c61854e488d7023602368125e0492022a8c6610aa485c2631a237a0288a2899459004dc0324028e92aa4070e4ecb22b7870ba1c310dc20dc60727839bc551219920802891745dba333914b60a5e03b4010595c2e8dce4e39a1b841b9e065a070b81ca8477e168e0a250401448ba3ffc08240498024c81d590ea28ebb43a521a180b8221044372039dc1cfc310e059f085c1199c8552033c0339d171ebfc6199c8fff189481f600ee20f2607b383dfc1f4c0fb643d421f29472c861c0372039dc40a2310e18980c518c50c27192a3c8c52176e86480663231680cb4063943108c4e9477e84c8026a873245edc2edd138e86fe46ff21b841b8c0e4f072b82f6d0acc2fee1cdc8739437081b981c9e07000e881a71988601f241f2e0eda03c701ef01ebe0f9b47a728e590d0c06e4037b038981cee0e7e082b0245d199cb10e0c51815610a800541049b2339d0b92bfc60daaa1b449f50401448ba2edd61668d0e434421a2920d28d0f034483458183c0d260350834ec61d88827020a0235c08d808da0497024bc0ee8077843b2a1a180b822390576502cf80aa4c21e176eb0e742f502f5982b42cf975643339617c30cc07d703d5d1e6c0f76157321b900dec0e26073b84158200c298f45bd81f492e6884840c5102459122e855842a0024d9126e1daa0921068602e08c30d1e2e156546ffa1b900e4a276654e530b242a9025bc096c0b3e6159040145dba2ae8157607ae07c7a1a180b820586438b21b9185744475855c72c9395e06e40f8c81c94167ea9ca0c38c1f20802891745dba27382b0e173454f809d3949f40d264693a30781a1e0689034e035780dbc0d3e1831a2abc0aa4096f025b02cf860f88827020a0235c11b4092e049781dd00ef0876542e08bb28161e8b0e42b3015c817b68e4f43708385c1cdc0a26534322b785dbac1e10bd40bd660ab040158208c1bc60d0879102070207c46ae97590f11040145dba2ae8157607be02c2a5b5082b4b49020ac8fae42e08a4c9775c2edd6018b05c45eb817b00eb80eee54a90bb75829a17a817ac075903ba0a9a85d5885c11f770401448bac11d08240826024c012641d76868602e08168042e272ca6082303b476f81e440f7c303d1f5d0768078b81eb81eec85a002e0af2f981aa1a18200c8f8f079b01de161041001122c8bb6580981241126e089e14b6841e45688863945ff818040c420b3f04fba13e9115e04e8067d21031172c082e046f024fd398e8b87055f817610e488dc6037701c6408aa164608b00bb6462d040310c72860105ef0bce848b2245d1ffe07d803ed01d580ee20f2607b383dfc1f4c0fb643d42ab990dc806f60713039dc1cfc205117f781241094c0936429b0b0910b941566462d1f4f848ba3339126e093642a0062882ac4245d562489a604ad02719147e94c20dfd0fff17e822cd80c6c2f6542db02df81f3cafd7054da14f97dac35b90d708d0f068b034380d34111d55fd2fca57ca034380d382f84429f170187ff81e8152a286e4037b038180e100e7704e72fac87ff8bddc0f94af83459b012d01ffe2f4e42db02df81f3caf9e03d02a5450dc806f6070301c201cee074017bf013957d2c745d0d02069a468b01ae014f42a6e122e8cce44d30ac4948ea08be0d180ce7866723ffc472c86e4073b8be59148c18a20f512f9146872343c1adc068121e5111d0b5b81a0455fc9646434d234580d70952a1adca1b4477508fb053b844ac487c44754b1412d00d0227a3088e881a93a74245d14de1953449b2317c0ba4065819ff06815ed527a3083e89d391b3486ce4687834581a4c9e224f46107d4f9127be3e05087e4d7b0fff03c0a12d010fca9f61676a5d61ffe2f4e17b00fb6859d012d14fe4bd6134b686ce468b034ec298a0fff173e878187ff8ba203c0c2edd47da0b0f4587227190acc8fba22c685ba30b32f411028814a852642f3a030e08add0cca9d234727a1b840e28a5762d0819960e748e77437081b900e280dc70394a2a987372a49439cc245d0958120a5e602edb474b83b381eb605005e5f078a5db72f2d077d2edb848babb805db6849a052b03dac0f702f22434001a185e3e3dda5e320f7643410b94d34b686ce468b034ec22c6b9f60cb8061c02950a4c8411a86e403928bbad0aac0a0610f42a9b91c5c86e6039c819950c820681177da44751a1c868a468ba343c1a2c068c06b3835b81a760d665dd9224203d8a16e044a62afe434c21a650d348d0f0344834580d3806b2035a01ae04aa0bb565d6a87144717238bd0dc206e606e78393c0e720701394f06825cdf05200293029185daaaed9176c215590d9418707bb4bb584282868e155c86ca5d822ed010af23eb90d0c850608028f7643d221a18526421e745dba1c511c5c86e103730393c0e7206654fc4866485578155843648f7654990bad50e288e2f43708373c1c9e070151cf0401570ba2c3d161c86e1056701bf8082c8434138d0cce47ff830ec0ce20672075783b980f280f6a03e081f700fb085001748212c0155e055402ab087bd1e0c86e406e381c585d26852643a92e91460f295d9738a1d487832ba1c5d162e8a430e2e7f834303eed0a4c04b45ce30c1e5d0b05b83a5304b4174121499740cb9f41f768686119b0b9c14aec16f034b68d9a46cfa343c1a360698068d04474091484724b631d0c1b3f06825b3b2a820e2d091746672b98d0b840b86076f81e440f7c213805d722abc2eb4b86c723c2ed95cb485e603d601f001f0e0efb4281014996914b94d0974076103c501e3056022d9e43472e45452b03a581d9e0f5a03be2b919155e21ef43720371c0e2c07294f0705bc51c32e3443a701da81dae07ae03e101f145c7229c7526822abc2a2487be086c077e4293014080968b66e5c5e8520029301de81df4acaa5c4c875a03bb01e600f702d9f55800a3850b783c1e5c2a8e97076703dad710cb8802004140170cc16e84aca23240e8ba44755edc1b840dc07d661df484b45b3b06e00727a03282800b8290e8a076003b101e545c1828e142de2d9282580b6743bd4b7d05c0c84680773ad3a96cfa1001101e0eae16cf0858142bc86e4038b038ec1c7c07210394880ec0b442d960e6d0b48d646cb7c50e822b0058b92de847738b7a9155e21ef43720371d4444a3850b781e0a5bcc84685a752dbd42b28b749155e096f082b287bd1bd48def437201b841b9e0dc7037901c581c760e3e03948391c1cf4b6520802a170510c8a3853b0006e4037901c581c760e3e039081ca40e68204256c78528917362d4c442f81059107eb57a0802891745dbaac0042e0a2191470a76000dc81d19438b038ec0e42072905cd815c40b442d6042da2217c082c8422041f82c1d181e0bdb45f7081350b900480126d2b0542ab21a682de2bdd8370871882de08c9143f417180aca2c7a17368aae176e857143b1040156850cce83bf01de84088ac160802891745dba33390840041645730217c10bc2d6042b2817184084ad7305a30814d17de0bdb46070b5d50ba009364250811d8409a8ceb1937108d1089059a848ba2edd199c8b9b0a55aa50026249142108908e7c17dc059142cd2128419f608ee567ba339d0a9c8d523a328b9b5a8b0bb74667269e50b8c288009bea8e7c16ce05da5026a2fbc1c8e8ceb05eda1b8419ce8c0e02a099f685dbab5152944a04249bea15c417de4c4a3a3285a2456905b611920b4f457b807840743ad38825a0531530b2b02e592685bc1d7d05b611920b4cd0e822bdc1d7d2d2c43a283a5c0e9c0e8656918b4996334af701df4077e03bd0b48c58188554082b2af2437b41559668c1001176c8fff02ac83a6c1d3c0769076b03c681eb60f7b07bf21f040f88080e02f08b3f50aa80556082b23bed0dec86e415e42cff82b281718407885d645cd82e7c294493364673a10800c9823ba1eee8b7a581b2cfa07bba2dd9606cb3b10b6c2cf11df7091745d7a391d0dc20dea06fb276482dd03de9167e19f30faca8f99646a2ab8154e0efb425a0b35516f60f7a4e710145459ae0a06079d24f3d203888c60c20236d91a1e06a60268952b821f05285669cb349166c968258d8610252789dea080089165660a223c0890293a459d81d4158b88b7b03a9261011b6c8d0f0503068a4747c1001176cacae425a0af7509740977025e01e305960acb1421b028180f0c8b3f0c2321a3850318db878da281895dc1de4580a28e15605a6164298a28e15605a610139c4185906db21b711a1e0d16035c0b26d140c1a1f1ded09164d17828181dec853e110d22a6d172e49260e820761076b08c901d7c84b457b92c10425a0b21d0e820761076b2bdd820022ed958cc8559055b015701d360f1a163eac0d82d026e6963d0af30149c7d82122c866645bd83de90ca01859065fa36d91a1e06c802d9216c111ee067c56d30db646dd2343c0d1806a60354a2f696300b18d56f41d4257ba8f1b44e72bc682bb0b15858b82bd951c3074503a70a4e9166c21704ec021628200224590ccc8fff05bd8b07d0810088e0447811200e8a074e040302468527487524c2022ce81b6c8db7436e2343c0d120d160359035d81b1c0d97034a01191086c2c22033c0333c345205c50747ab0bc33f6b09a176c864404730a1210b5488fb02b22684817d667f20e92ac0457c30cce4e40abc882aa8401955ce39de08008bb655eea12e812ec097a03c6067b130e4055002aa8341c200c8f0f55ef8e7783bd03a181df6b0322eb473be149cb0261dfc8b7b1dff0ebe57ff08ae023f279184579a29859da793853f8af210dc80e770803195384e70af1857b228e1477f22dec0efc0eff4e7106101433a8db6459b0343c579086e4037b038180e100725073b839f809ca100615ae218a418b421d21ded1816429f2215853f8ad51570c06e4578f2324088ea87e847d096fc20641001176c8fff025d025d80f18079003c921e501e3687794293067b10aaa1006473ba1b901b8e1f5951cd040045db23ffc0aec067815bf212e812ec0744075f81e300f20079243ca01005122c8917459d876ec0f0c87794293067b110fc192a4c8f829fc0aaa10064fdaa29980a62073a473b239dd0e788e7a455f812411e1e89a60370837180dc806e606e781298570c071807078381c1bde0936427281720472289fa422f02c9c0b2c0c5e020b22c79107ead86199c86e046e3a1b840dc80711073b84018c11caded16761f641df72b79459da93a8200224591676297413d18adb55b842cec52e827a30a62841f455be9d3a08d2046a509304004d378bb6824822998e4ac19400db832ea199c8e770673a29b8e4642edd1bfe23b348071dc4822604648667231bd188c0678119488c6919ce8a762fa30a7f04d32aa4918b8cfa949d2185075d41d7916ee28e14af59c598723a1c950dc206e4072781ce80e707b62176c8bce461727d506cd436690d9c8d9f4687834581a360d26069d834695964562921e6349a52b25d0653f4a9a656563e5a1ebc887e0ef9050221cf0d9f468d8773514c4a9cc873c2ddc3c143a1c1d7c2b1e43720371c1bfe07290fac88fb4412a28e742ab2606837b039dc20ac10064c0d2170437201c580e5223ed058722c3d0ae4a702140c09a611c8a38391c1e86e106e301bf80e5023ed138d22c9138d0b3a0edfa9e9947d28e18372087bd2a7c544953648111155e201443df0400425a0745d3bd0122a11f65e8a3eb2a4021a1e0689034c01a20e8bcabc482b418704eca7d661bd486f646f7a1b840dc80dcf073701ca41cf477e6189e163a0dc80dc751cd0d0e468d2343c1a360db606cf9d3086cd2367d1a1e0d1b068d27c08333219a9563c1b550db08d0f068d834380d38069620e5251253be88acc1a1e161c434e015244a2e69ae080088562e0706664334aa928e8a813582d1c14520c5c0a3f51df8aa4438749aa1536424dc08e02a8f04872145108f25486170e24fe176e8cce42a7029b82d34aa9a17b6864a4e0d0b96047b8957853f82698554c86e4037b041583e9caa920e522a9d472d0cce470301c201c4c0e7702728a4042ac41005176e8ddb06ff8387c09c0842102640111517b6865a4691068154ff06e1037f04e090218401880a06fe84fd211580c521aa521cf0bb74667219680cb00bdb53c68ce7953e158a83720245d0deca83e54f8158a05bba6bd86cd21b391b3e8d0f068b0346c1a4c0d3b068d20ca905b88cf848ba333943de2a6b4dc7079c079f887bd0b0417082ed416807cbca7c054c4911d46872343c1a4c06d553130bb643120114049f406394467a2ff81a4c8bce4687817c40d54157d4b8704e485dba33390c7c0c7e063f8190019be0670059f01a05524c44750654a8910b6c2a3b07df21498547a9a5b46cd2367d1a1e0d1b0e85a51291920447540a41a180b8205be07cd21f4510fc26bd460f05629198c8d9a46cfa39b91cde8d0f068d81b841b8c0698068d01b800e1c070c46cb2a1a07cd221f8543c8614150d8fbe950d83ef916f4a052542c245e122eaa0d140683ef90d0c0cc7473721ce10dc206e406f501c9443de416a183c2a0007df2149834b68d9a46cfa343c1a360d1a088e894490b74a7320d0c0cc747372a59c39cc7bc4223a9db21b3486ce46cfa343c1a2c0d1b0693034ec1a34111d3e870d5743562343c0d120d0e06938447504fc189008a029dc14f2218553cd4a7391a1e0d9a0d2d855a4537ea984029f2963820022a3c0a4a29ce4687834380d540d9a0d2d8944d39ba9cd5442709e7427243498533ca6fe0fa2a18942b8838fd2da62c3a08028bb7455d02aec0f7c0f8613e607bc82b30bdb820021199119e884e108ea1064083429ab46878355c0d8206d513e5a7d610c7284e442c9035590b128d1b0d8106aa06bf813904f9686ac435721a241a3606d606c3018e53eb085920b13040046930355c0daa17344233218e5115e09ee108ea10653e5c696d1b34a14710a5a98d859f882553734343c1adc053e14c20a9b8312011400c72a12208cd068c1a8d091645330124118b404580233213a409d81a294967063986878346c1a4c0d1a52a1053121e50b764f27069c469da343c1a2c06d503670696d06842ed917bc05f113bf0bb642f882f7c28641b840dcc06e00717295d93d50a9b82002410c119c90604457a0aa82cf21e88be585f8c0d028342151c58721f749ccb034101850e5ac100508620867165f0a0644bf107d527d087f4311061405bb28e187ff83ebc0fb207700acb07a087ff841a43d0441f4298a832a0dc80b3e4dc70d0e52110b9b059f108d8467a8308467410d904d429b8ab343ab80eb47baa161e8b0e44e32271d08680424082d0bb743702373938e686e106e781c500e541d310587a2c390acc060c17b706e103730393c1c5c8aa6166c291c434302cec52123e6e16761d570ec00a43052120f9b481e0781c408e3bfa176c86a6036f054ad09a286043991044c24c90aa7029509e050b783bfa1a7614c54f13161e3c150b6e1dff0a66024821160a95c91d4c1142cfc4a9ea028037201c580e528fae167e0917547821b900dec0725073b840180bb2a0853a330dc7038b01ca447da21dc3a33111d4f0f0bb64a6008b8827d4774c4e3c37fc0e52188151f69dd385cb095793ec21a000aa00aa602aa82ab8200c8686068381a1427ec073a473b239dd0dc20dc6037201bf80e280e67070f038dc1b8e0729143122cd80a040b3b1452893405180876010a6076c93c0aa2f10f2a214c1f2d1565145c21498412a3bfa516628b251920447442983bfa42981f324f06256505dba85301dfca2a6425a012254764847904d3028fd31c626fe08028bb7421b0a1e85128897b04bf81d801e2c079503cc03cd946ae077a425a09138444c1e22080089165446211a408d4077207750a124777c9e05511028874fac87cc8fac8f968fac83d78510685261dfd2324077f212d143f41718451e528a0800a2a40206296c52b0c1005176e8aba055d82af80ed40f5a03e101f14179e0f8f43de22c1d0efc84de0293012d04aca2226024521e9908dc22a1064d051485db2199950a2863c063d019b01dd407de465d236d91a1e0d0e034e01408298a2787488e8f07820022459508e8469023501dc81dde850203af212d137942ed90ccca836461f030fc19b40fba463721b551a1e0d0e034e01408298a07824293044753b1c1400505e87ba43be212d00a4c277d4e9b27f914062a0405032282803bd07d6477f47a183e04a77413df053144f80a7ac468781af935908d9a068b036b818eca7c30f0b04b4140a03cd83eb226bd1f3705261192094494ec6862e1f1e877e425a014990e2c1005176ea803455d02aec0abc27cc03de22cf93eb49ffc2aca27e613e48efe825a085144fb226bd07cda14993a9410d84fc827e9488ea21f8167c0d0e468d26b6d3610a14506878346c1b6c0d9f0f1ca5ec93f283bf92aca05a0406527a320fb040145dba2ae815760f8f53e601ef120fa9b054e22a7ca859fa4d0859f2095823027848d3ba6e3834087a183e04a774022b09ef80b3094c5031486b213d6416810aac189027747118e2a49dd03d0c1f0253df0531442ec233e176c862a0d678bce8693035e93d641001176c869c469d234ed1a1e0689068b035e80daa06bc036702bdd4ef01616031d2180810ae15c20af8a78c15ef0d6e435ca343c0d180d9a06d79e0a8533179e8687234691a1e0d1b036a8367d068427b8081884193917276c4f78977685db21999187c0c3f03b91bfb83411aa3829a1108853f02e5c4abc83683de42f6d171e8b12080088cf531908ce834a034ed065436d90db88d0f4a2d0a4e4ef30f1610190f5e87c783cd81f369f5943650d6e50da275d919b1f5982d021a3859f274a919a0bb68200210b0268c10784ed434391a348d0f068d835e80daa0d9f393505a00f1d1ef113b3a343c1a4c1dbf3e87069c4a270b3f0f1d23e438e7095f126d0dae436c234581a36069a034b275486b721ae10d728d0f068b01a301a1c069a034a812254e46122a4a248d0f06cd01a0449f48342122c866642961781924d09d1938241ca40e707586122c8666452b814b00ecc0f5a03da03db81236048e03be214080968271f03dd21a080a4c0a9b46b721ae10d728d0f068b01a301a1c069a034a844743a2e848a5391a953d167606e4132f0f5e82002233d119c8836284926f407af22cec10fc1d5710b021b900e70103c0332a1991176ea70c079ba28180cb409a605eda17f122242edd196c065a0af1a2f6d0bdc7ca208028420475d0400448b29bc108d2046a03b501dc81dd4075e434081408096826f20777a9bcc0ed896eb4d4d0b3b3e3b052612b2890f9342a1528152c0a97136d03c1c0efc2606077f22cece0049b8d0dc80dc74c7b0e2603928426d0bb28917466727d1121748cfe305b0526052309a944da687c503ef29aac3d541005176ea6c9455d02aec0f840f8f535e81ef14962836a4d8a0fba135e885907cdc9b054c780f96459d9cb5935e892704c7626ab1e9d0400448b22cec3e0490fd0f43075d42ba488cf424604104093823320e2ca10a8081888b74e5f86888eab88581207806e4039c26898faca6a4821b26969046a5d900c380b0f458721b900e4a0e77084da17652a088e6e43708393d1fb421f84d228f8f43de292c5268497b14a9e86e412f101ca40e700f4e481e019950cc8864a0324155285db219994ca0863c063d031ec0f8a0f074281012d04cc68436088ea21f81a1c868843e62343c0d120db60364832f80fbca08d430e05d90411806e4058721f410e4a056a02d822e582ecc99754a9e8b3b037201f311b8e85864a248d0f132b81f79197ca5160db9249c132a0858c3e64755c207823100f0087d085db219994c6c8c3e061f81f080f048502025a098e44c88263e1f2d0b3b031c236b92fdc8d16095197fc931e23de8fac9f5b924e05d903eb2938e086c087e10d18f9692fb81df80a0406814c63041c3e0b2604130481e154bfca49c0fac83bf9167610fd0f8123bd93aae20d8022b02818207817270e44a18a44c1c261546872346936108d0f068d835e81b3e6aae080084014206220b8082c8430053f84fe8200a1098082c842104d304e0930303bf91676884e3aae23ed4137043612ff01e154648107d10d18efe92a7a1b90411a1cb2477f2281821fa3bda4bc084360281021f8223a86811192097b549a0a5e10e2d24ad10d18f9b8200a371c1bfe0716039487ad8082ca3ed115a84e29046a1b912a7c14000800a54912dea10092ed4779049b412d0454e25bf03408968c25e88698434d2343c1a2c0691034e01a504b8a84a6104fa953d2ef806e40eab81c592c7424590920889a0820a11910b3822de0d04256525e9040052daa3e3d096825b1034108c904ac21032096825b103408968d2cfc10011b3486ce46cfa8a611a1e0d16068d834980d300d3b068d012254b18103213cc14a1088c280a1098c10014a8e256e0206296250d34a565068b03d191b5c0a0611f187d290dc80716039488341167620321f370916423d094c42484100109148489447d010a808f42561048b21f4933e62570468781a700d540490427201270127425314693a1a240d5809de44ed2311891ac349821ce959a1a1ca324068783d194a248a06059d88f8c42c63e6e1a6e8d1b06dd8683033042ed94ab88d3748b30346d17bc2459176c848a4244a11c008f40490434e2343c24aa1160179d06e442090531344f0917437b01c94f02c1ca40e70413614cc43ca096894b20d022541469b21a300d5209b64260a26b8200212290912a53846872343c1a9e09b6441d2289820027cf50d508d16034a094c408e491da08008916424e023782848119208028bb75281092b515740abb1290a2cec0f78a0da4a891f4a92892343c1a1c069c0340885810dc80716106d094503de41a691a2c0694413f1d753e1d1daf3e870400448b234980d3008cf4467212290912849c041b010a8129e41fe0c9406483bd50a6f045f09369273293d03aae1d8010b021b900e2c24c649eb06d5436c2343c1a360696413f20324989040145dba43f449d68aba055d81ef1137c2154160f1d5710b021b900e7009be495124be1265a43f5271485e8eacc2edd199c9d5710b021b900e2c07381268075641e9c903c0332219950c94064805eda8a39195c527e08028bb7455d02aec0b081ef23aae2160437201c58498a8a061e771d590503040f00f3c8b3b0b5a0780479f41a0449760a06494709e60200a2edd494690fd1256a2ae8157607bc42c2218700e2887164b920e2e90b021b900e520738081e019910cca9f73451d0b0f51fb0b0e879d8928043461e7a16761d750ae9211d0245437392e605b7208028bb744bd812f812fc097f03b003c580f2a079802070207c0bd005e903bd214080968241c123a091e1490024814b992281821fa3c3a140c8a4a10fc247c4b9901a0879b421f8223a973211920f368ab2a85e86ffc89c82064317c4fd410d8488ca449079b28a490d042226050301e2148a0854e0537014d8217486e406ff8387c0e420736027022bfc34fc8917466725444126c8b9e02eca391d0dc20e0e039d013f119ce895a0d318b6b922727d2c70d414492a4c86410237086d83304187048888a9e4887044550bd0ddb8b9384e084df0281c140c0f0e487e81e39451ca11210b02391d0e4886e40370837181c3e0738039881ce80ddc0730115ba199521bc90ae477467fa122e8cce4318855191474865802488256c12b40ce7431801154171e059a457da049854b88d5d148c0788520401e390c381727027022a780aa2904221ee5cd2451ca1604723a1b900dc20e1a070f81ce8b4642cec21fa087e0f7ca3c3908ac20d805032391829507858587a2c3947f4842405fd20298200a8fd009c28434082d040151f60bb785dba8fb4161e8b0e4270a2b3c18362f6e391a2ede0ae4751e08028bb75155274c40ae40ae60ead8b0f832ca07486e3a1b903e8890ba4543183485db21999187c0c3f066d03ee90f048682449b06e046e3a37390dc206e406e7839b81cee072a081e23b08244a7cb0517c16f81e0ea3100fa109db512b04c482a2814900a4204fa4a6004d183191d918200a2edd0990098f42bf052646050d6e435c2343c1a2c0d0e034e01a68f8ac371c1bfe0729474306644e9186658210851487ff88a407db42edd199c8ce7432401728198ca2c42cd7091744b7012d449b427193e38271e122e873a473d21b841b9e0e4706f7817654436176a1b8e0dff0394871ed3a2a69c614fe547646d486e40713039dc46ee2386461b0132045909f1e138f0bb745eda393d0e5086e106e30385c1c3c237a028f2156114dc554a199c854e02a09cbd8667213580cb40618051f21c390dc206fe073701381198c8648050f94ec85dba38681c3e0729116422cb82002100546b8041642130135408188a3e42391de28200220b845c2040c447d1d7783bd2149879b4329c30342e3c0bb09a6429e50bb74667219840cb0065a09222339d0c4a2f6e0dbc33ea0802885f02180a3f851f228e90cc2066202a7013813e3c144a199c854e02a08737028a4217c20b433390f080f0619cf211a122f1a751f7d0af74f7a9eeb820022ed9166e1ef6116107be03dd82bde0b9022ba094b0917466722e7c0ba022ad19cf232005db234692452588a176c8d0e4687836d80cc085f223f70cce4d1788c58e4cc2e58d3842e580cf069c2176e8e4f072da2bb85371cbe82002894c460e040c447d02b6c0b6486c8516006c98239015880b529dc9496006c69120a45412f3a0d0e49148343c23468db6033022ed90bb8483a1b76444609a4136a176c88f7053d8243d153696ca4ee288ba9188c0a2e42670bce848b22ed90c6404ea04fb2605912ac0cfa430204d18237023981eac898f144f09a645a30916448ba15380a800936449b81720092084a5447b811b8487c29fc51dc1a652d5c24fe0c90331a0e040e0e44390bdb426b1dd4826b0bdb826401928513c2e7c18be166a223e06250b230b370f7b2259868781a240d300d3a4429154b0ded060e17b7091742e401288a75418700a54199208682c3a0ae22daa0daa8dae4687834580d38069a44290936449b9a4b82b88b2f82e09d498e98a02f82951cb091528f8f8a50879e8341011c8259a2298453905c605bf8159416ae926121370bb6433023218257c2f3a1b3486ce4687834580d300d3b25790f36478721a08a50c2e6c846c245d0bb4984c4229093642e412cf82002245944d6048a4244a11c044e41d3f4206241fd1a1e0d1a42540353c1adc06d5068d82a6d136c8d9f04eb813083c2e31be080089164216011e809b484904ab00d4f820022ed90d308d36468781a301a1c0d9a035481031136c968009b50dc706ff81ca434e2903c0f8e09c6859b815b057bc5a34673c100113bc883713b70d0e43452343c1a2c0698069da21482002245918de9d45036aa36b91a1e0d16068701a700d3446520b7c416e080089165118019811b6c8dbb4966a343c1a3604720238034380d380d3702062124122c654e20800891646430468d245212be48b00464890fc7c2c244c54d46e3c8890415267c61b6c8dbb4c5ba343c1a3604b10687034dcd284139427e42e3882ec14f8e4cc37bd30988dcf073d100682750a9b88b19d3a848b219994386a1c20c8f836d91b6e86dc46dd26a082f4e21e40a628343c0d120d160346034380d220d7606c70365c0d2806b806d7035f8119c88cf463b273904336848c025505dcd15368cea2bd30917466721bd80e4a105642e102e182eb41005161e8b0e45671c5f85db236d90db88d0f068b036681b5c1eee0c75040145dba2c3d3aba2c3a0b08856605eda303d0c4c3eed0c38873a14fe60b220d210f7083221c68200a371c1bfe071604e322c39161e8434391f111d42db05bc10e081981190c715a1b6c86dc50db2343c1a2c04720238034380d281773088e88ce86db24b351a1e0d0e223b09174667286990b840b8610d488505175c855542cb0aaf02aa085942eb4868d0aa8214e20ad0bb750b0285790dc80619061b94b18e7102dbd0c742459176c84904ece2226835f88be60ac9069c469da343c1a2c06d5036720d08328032fd1b6c8d0f06cd20d085cd9cd6829288614298a832e0d388d3b4687834581a9e06d5034501b380d02063a50bc8c768372216085db25d212ecc71a2413ea0c2068781b55068416810b241b900e4a0e770803183d848b22339208608af0248282cc20821a5b26d11f5c0e4b1d8010b021b900e2c83aa1cee853e3b82105a41069d80080321ce91cee86e1037201c500e5280be0b088714438b21b840dc8073a08031d6b86f52824437b476010994349921ee8d0f06cd1a5b869da84a0832433391e2e079103cc9c83848ba33390b840b8603c881f500fac0baf42d00391d0e4a86e1037201b801c9e84ba412a1d6b4eab81b900e2c80ca424e89670a62a4dc11a76912c34b717344ac38696c87bc1a180f0083f6176c907944f7017c4cfec3c19089c1001081896e3088106e046e3a1b840dc80e47037b105a882c05d983bf210c871b238dd0dc20dc60723839d8c1ec841d1d7c077a0743883c082b43af80ef40e8741730bb7439481ce038d69d31032d05a38332c245d41d2896f025b01df81d7c0efa078301e100ef40e87049b216801bd486f6437081b900e280dc70394a032875f03a1d073477d5046c1005176ea0d9455d02aec0f5c0f8603e3016803ad686e4038b01870583c1e11068c38391c1e86e106e30391c1bd60e763c3f0f0641790bb6431d231d90c5458b23ff4199a0d028322119ea0b7119d1e280467a23394184162b0f061e1c83672367d1a2c0d1b069d8346905bc3be80ef40b3f0eab874c504dc1001122c889e044d976f8200224590d9c8d9f468b0346c1a760d1a024824104206436690d9c8d9f4687834581a360698069d83468f8ac3ffc3c0c233d119c889e044d9773902220838200281e45db43bec34b61e160aaa0aae080321ce91cee86e1037201c50fad42e5867d41c58eacc245d2ec81d59437201bd80e4a05d942e702e78f01416803aae1d6b4ec001b900e2c80be199c866543322323ca8041568156c055c04070178501041b811b8e8dce4e3d21b840dc80dcf0737039dc0e5477e20800891646cd21b391a1e0d1606930816c1a7608cf446725ac02064339d40a21ca117b70d263bcf052a0faca1b810dc20e67073701938332c17180aca2d5a199c868406830ce783721c6b82c8a81250e309494200d05da4847859185bb816e03e44607434cc7600facc1080477c10050aca0b0742b882b98214c528a405e8bb742e3015940b0897a102b882f6d168c0bef16ad0bb74fac8723408028bb74587a2c390acc0ace0eb20bdb848ba371d269886e402e801bd83e989c7e126d2012500ea12d077dc7e501eee8b3e034083bed137c1fa807c721850fdac1b901b8e7d663f600efb425a016283f7885a00eab875ad0dc80dc7039c07ef41f1c86820293019993b481ff70467a7fb90d388d0f06b701b5418ec863a42761e18833321a510d2c8d16068d81b700db0063a42de11bc848b2245d0898089e024821298126c85c802ed2391d0e4886e106e3038d80df207190fe6a36b91b5e86d8468b01a301a36069a035c81a58119c894f0255012191536846e029804a58200a2edd18ec862102c8a159808440afb05eda10590b78085e09e08421c1e748a7f3bc91d313f1f0f77434087ed41f1c8b3e0eab840f0fd44149816f449c6122c849e024e0b4f860f07e501eee861407c723bed09680b3e0eab875ad0dc807380332219953f180b77048b215e50d7c8d7e468b01a300d280d360467a122909381f882c11040142d0075ad0dc80dc73ead1c6b4332a7e0d176e8a4603d2a1968b4742edd0cb20bdb4473019283d2c781c3e948f7a4372016e00e701c6b4332a32780c821f72468781b200b608b9602eca4228e91c3ffc1a4c0698036303658119e848a45a726bf011cc05c543d2a19d00c94554a0a4c061439df048a4a8d8489859f87d203eb21f4a437201c583d6c62063eac10060c48763e1a2c1b2a08840887082d0d0f0da9062402280233d26702c5e0c4218e6098a05353e6b1532199d06e4039285274fa24371d269886e405cf8771885d41001122c88ce4467a1138113e5dbe3a5804da44db210010912848a4216020e82064269814fe05584388a38990dc206e40727837fc82e4437c34c47ca50a4c1de633d81de61af486be4687834581a1c069c06cd01a501b5c104c207317990e1905023b2104014ee58bb785cd8b6a848ba333914b6052e0ab104894f89048a84d31d9782002245911be047124331f0709130caf02e705b482002245911f44846241e103208009f04122d08570819048a4b0c121a8f7ca53150d388d3b4687834581af406d503671c9a8f4308ce8e5404540f7ac18b0d64410010af88af7456315148e231cc082e0040f0efbc31d90c446aa215ae404e15ae2f3a0800891647ff810200812044604470223c0e820745074b81d381d4e0755475783ad80a007b5e1fb41f8a207877e63cca1ea7034087b413d9e075042e09ec58f65a3a1921ce887e05bb9e8683a827b150d0c052a0f590717874343ae91d0c84b40233234990d2886964ab4a343c1a2c0d1b06cd01b700db01e390c750bb74ec7230dc17f42c3e0d2c8d1b036c040701d1e8a060e5922cfc0dc810ba4ef31dc68200a10d83cf806810f4481d410884088707432105921268dc7469321a510d2c956943720343c1a2c0d1b073b836680db806d80803018e93c720b3f075d214a8b75c7a1d16ee3a1a21268d26434a21a592ad28d0f068b0346c1b3406be036c1b9b82db03a190d021e6a4f3703ae90a4c1d6c03a822dec0ea486500849a43a465fc17040ea08561062312d28e3383ae90b8205be0af10750825802abc0aa80556082b23a191bd486f646f7a11990dc206e406e7834990d2886964ab4a1bf81cdc0729073d0343c1a2c0d1b06cd01af80db806d80340840700c748e8f4f1c83ae920781e3a421b078f10b6c05c10d5587508829a748c332478c8e5942ed90a4c1aa845db219990be4067919770bb645dba16d80c540bce42f702f9817b691060e690750869321a510d2c8d0f068b0346c1b3406a8036c176c8eb385da87372530851d42ed9179c9e160f0b863a867b8a9b8d540bb6820021b551b5c8d0f068b034380d5004da44db22668b0ec31180984430218ec863a46231079859f0755cf00c1765173e05d00ee3093685cd817651c8e8725437081b900e7407380332277c8332c19913bdc19960dc80725073b983d85dba3339195e06593a3f0bb7466721924191e0bdb46570ce7847d1168825a10448bb205500eacc77743bc2156208f275de122e8cce429c81290a50433390e228e2743708373c0e740e4e0673a17242ed4196851f474544e341a241b7c33ea1b3e9629468d834688a84239850bc269c09a874460b52848a4c1f0d8e8c1d0cce828405058318837fc1cbc544e1b9c94f517b7069c4ed1a343c0c4460ee203892ce3b510651032a07d284cf040c86f521bd90dc206e4037f039b80e52729e0d2c96f0468d818a80db018ea172e045812af040045db225dc0978613a167c6132176c869c469da343c1a2c06d503671a7b82002233d08cc884e116f04b4090d0a7f147506e11cdd053105db2142917d4285a09d013ea10fc75ea08a02c5e08028bb746e3837fc0e2c072905eda5e850c320b0e45750306c082c842409c50dc749a621b900dec0e770eb3109b83af275dd0d0275d6121c8a9609110698434d234d91a1e0d160346036681b5c0d7e393505263ac706f60392839dc213685d9448ba753066742ba820b44a2c359e4b4a3a6219960ccc85b2433d05b18573815d017b68acf082d0729039c1d39848ba33391c9e8729437081b901c8e06f6073b8426d0bb285c805c78427049b474c45874311c4ef42f6d159e717e0ccc8cda075701dc8296c955322c7040046870103108e404c1340111512c830bb74e98871ad0cca8b0e4587a183017ee2f6e2d222ede176c8cbf4330219488b5410010872087a0819040046cfa5add1a360439043d16c685dba33390cb4065805eda3238673c24591ebc076c03a8049085b7816f077fc12d0223a122608028bb7426b0135438f82f6e176e898f0264072e85edc346c1a3444760c2a1d074292078585db218540c220c2703c2a3bbc0f740fba03cd03ae80fa484b4021f02f390b705ade122c86d5436b2343c0d12069c069f14ff83030bce82ff0bdb820022ed90ccc855a055b03ddd0af09ac846bf21a301b7446f20a041add2feb0b6f2ff314b643d4a73600c8848da08a0727a0c90339e167e176a1d748b6f0ea50fba45b78f9f82b885b48312011402ad2119a09a8403e176c8666431e031e865dc1f7916ec1f321f748b761f2d151f1c9f0c0619f5083e4347234791a1e0689034e0349ce5dc5bdc5db41a243494192028a4339d0c90289a298a233e080286e5038001059135c271a176c8bc60c030f9686ff81ca4e54c15610e228e26437081b901c9e0dff039c1ca783161adb85dba40f038ba066444e3230685edc32380c3419960c4c33be0c480c764a2989de826014558dcd8c7685db236680dbc121c179d0db6436e2343c1a2c069c035c1c8e856704168a628a9b861b949e873f123b831201140a2ac18e935901adb0d6e97ee867d2548036ac339d34a41cea0dc80e26073b94ec82e482cfc84dc132420b440f04e342edd0dc08dce43708373c1cdc072a38c70bb74370237390dc20dcf073701ca82d2219920e701c66461786648bbb04da82931c5685dba1ca40e700bdb433222fbc663c1b84727c2b9820b412d023342edd34e2903c02fe0665843f012d04874148451746b0c35842eda08008bb6468721a211a3497dc468781a241a36042906db01af01b3e1ab8179d062a35b71a820e172315815ae1ac80d6d818e915ee86d5436b26eb41a1e068906bf81b100d980d9a036901b780d840d8e06cb81b40db047039385617dc20fb040045db22bb80ad80ad6031606b2035b6063a420621b550dac8418068781a241afe06c40366036680da406de0361036381b2e06d002d082f3936c085f20b53062c020022ed935901adb031d215f115ee86d542b60343c08188d9a05630bce85db2199937d48c3e061f818e10daa8dae436c2343c1a2c0d1b068701a700d7c06960200241f40af894c50bf721070467c6cf10d041b784dce26e89375a1bcb4200241a418ae1ac8031d21b551a1e06cc036901b78193e053e067d26f480af08606420d19ff848b22ed91ffe0605056d054ad12ac2e6a0c541ac80d6d818e90daa86d646d72343c0d120d16035501b480d5806dc027206ec908008bb642148301c08188cbf441781064151e276a08008578420d0103108506d5a08008ad7062b06b200c748578436aa10681a1e1ab346bf907b862302ed9179c8d9f468d8346883ec6b3cdcd46aac31d42ed937260af746bd26b211a1e0d9a3551040045db26e2d0adc06020d6406b6c24be15f208008bb645e7236691b3e8d0f068d834981af406d506db034680af8863a42b10103110ae17f6454b08ce85db26c2018ec86d5436b236b91a1e0689068b035fc0d8806cc06cd01b480dbc06c206c70365c0da006be036e06d800af89ad321d1040045db26d540af0856202b081031179c842803150327c30341001122c8bb647ff82bb80852040c4417810600832125e05e72180815ae0ada0603816240b420cbf458b82d3d341e054502e2a1230cfd41001176c9af942ee015843606057c42bc210a4188c1b080206220bc083004190340831d90daa86d6468781a240d3806a00355035dc0d8806da036f01ab00da005f643228245933fa89df4272215200a880a66062d01241357e0cfa4d848492129fa8ad6045b0195912ae85162a5705ae0b430d0e468781b54a9bc10f02fdc54de1af486be4687834581b5c06810d620c76848b21278093816aa176c9ae505e7236690d9c8d9f4687834581a360d2606bd034ec1a341ad44200241f40af8856202062215cbeec1001176c9ada4301015b835901adb02062158820fa15f23594343a35ae0af743151ac88340810f02fdc69ea20fa2bde080094af4969215b892fc2ed917cc05f202be26af4d644343c0daa6b160d7c8d1606d701a0431d45bf45db44854d36c2f39345e18e41b350b9702e605708333235f90d180dba033c8cba85db217700be4057043280cba8200218e90daa8d0f06870361c0818884e164d0bb642be2568c57bc18a85e7414d4098a62f20d2c92d50c751a89421e06a751a1e069c0a629a9a86bd01b54203269b60ccc8d9a093821001176c928b020e02f39119e8694434b234581a3606be036c02bdd0c0418ea176c97f50bf70198118ec863a42f91a2f836e234581b5c062c0c750a3b4d318cb7845f04fc85e7218a831d417180ad02d5e0dc80dff2acb0bb74667218f818fc331e2078271e298217620ab40ab60af11a2f0c750c5f13f7091648b18122909128470024821a04d07441e839f43339150c0cfb033f027e90bb290891c1d08fb0a311a55176d0651047b01979121e8509145f0612060f8bce847b994e837081bf8ab2c1001259a84894c5ba11c4a8e468bc347e8d0f036a836d818de8660431081904d2042e7c18be16660a726776122c8bb6466721a701b3406de024822f3914fc0678064f833e919ce8b9602e485d8829c893685db219990c54067905e72686865fc357818b448aa122c9163054da29dc14f6050602482237c50b431688c741005138e89c64423100888700d9a85db2316813ee8d5f43448366c194e2f3a122c8666452d0506832105a9848b2253890dc2ed90ccc8698434d234dd1a1e0d16068d836681b5c0dbb0cfc8cbf8b5289b68214040c82988a9b862304ee864398208294074985cd0cfa833c8327c22fe31be199c873a073f984d8bc5a2e789a642ed90cc08cbf46438327c5e741001176c8817025d025dc0978097a03a203afc0f18040602f106555126e0a4e33b905c919df18a4429b01400337a19bf03c322459199c8678053f815610e2287124370837180dc0070e039d01cf819ce85c90caf2343c0d3811630248229f8134c18d132dd181908b193d48333215200a8806780cd0266891a1e06d506db032fd0cf20650031d23c79166c05c806672669832bc0ce7439d21b841c8e668e0e7c8dc6039202e6c2ec429fc309c1e1a122c8bb74667215610e2287124713a1b841b8c0dcf037001c081c1c070e072781ce80e7c0e4e0673a172432bc8d0f034e01a80309c049043c32269832dc86dc468b036b8139c04e5027e227e908ac06290637a18e90c420b360677a1761192e0b9605eda255d0c140479147f04014330232fd0c820c9e0328033bd147e8f1e4310811e4090211f7420b210d8131e62f20ccc86d506db01981197e8641033c833bd0c4231be0a00653e212a1006199c8e26073b860f02ac42938ca6c14c8248465200f0c94a1421b06398c7fc245d323898e6421b064ad0a601935065fa19401e3c8a7f02ac21c450dc20dea06fb024d909000b9e2f890916448ba36d9259a8d0f049d01a7014fe04904c1285588c3d01999323e11630c8d02a6d0d7086b9468b01a300db80daf24d30666434e2343cc8ac644c167c64120ccc8cf6067b832fd21e018ea0daa0db624d30917466722cf80cf018720787a29b819ce873a473d21b841b9e0e4706f7841742ecc245d21b4093642a104338bd341e192942981908b1863e50a604f5231ce0916448ba4368126c84a60867012410bb28a6607272373c1c4e184e42ac2343c14ec0d6e15370b3f31cb188031c3087e1e3712ce0c7505f806078bdb825a062801e36887e0c590636829421e1a0ccc97ba4c5f863410a601810031d219e419ee440621fe2a6e08028917453f815613178871144c781b840dc00dea038103838082c89364272822e8134e13f20a6a04c5053f815611c4c86e406ff826984dfc24591b6c92cd46878237cb70c245d094c09364c0a837a91bde878643708373c0e220e7a053f81561314618721e1f0cce4537019e0673c1005122e8b7b078f261642ff21872031d23c3d0c52185b4253024d9302a0dea46f5a1bd91bdc87864370837180dc806e6053f81c441c1e0dc70c40a381c131e182b082d187e176f187a0c3e078686ff81ca4a5742cec308c3c6e09680b3b02ce03c6d16f60f1e453f86164c384191011cc6082122e985b4253023dc126c8dea437081c440ab085300c2fa343c1aee06c8056f81940172e2d9a0d300d570244a231c4ed4245930b0124230841a720ccc8a66044f027690d58868906b7836dc15368cf6197f0d5e302d0cff19cf0dea46f7a1b841b9e0e47073d183d85bd83c79302c8d5e4687836d80ca032fe0d5886890d331505199d053819cf06d518ed0e770a6a109b848b229d8302810640921091743702371d0dc206e403888426d09481562134c27ea08028558429a8139413f6843213f50711425310bc82ac229b8673c29fc2ac41981142e8db7434486b48200a2198086213fa1a74868906af83168842c29ec08b004f948318d5e85bb0f1b8298024590daa86d6468781a240d3806ac024822278803c199919b40eae03b9052d91b5c97ee468b010f00ac406be0af9064402988a1686d7234580ca053fa2378199a08008db6436e236e91a1e0d16034617c3820021b551b5c86d84687834581a360d0e034e01af80d2c5efe0daa8dae4687834581a1c06be2f8b14c5119d0bb64687234691a1e0d1b06bd01b541b3e0578463b22f985e7433391c4c072502ac233b82ec4109820b436691b3e8d0f068d835e81a34107d2bb108be12bf0d0e034e01a501afc040c483e8531415ee8857119d0400448b22ed912ec097a075f81e241e1e8a470322019811b6c8db7468781a240d3806b40248211d050bc449436e417650ab08e4e46e78e27865305b285dba16110c102c3e08b012422452453609e084a54262847886e30dfe848ba1318137e86fe46ff21b841b8c0dea038101c14126c84e6022904f0848ba33391b8e934c4372017380dec0e77084da535049b424590ccc8a5703dd21a0854dc245d1b8e86e4037b039dc2dc024da0800886f043b840c8200224591a1c069c0abc040c8ac004008457840c85db258ac136c9569431d2136917ce0c06179d0714438b238b90dc206e403730393c0e740725039c9696859d8f778200a245d176e893646f521bd90dc206e403780385c1b8e041644bd825fc2a4c8512464b08ef834e234ed1a1e0d1606a781b382c5626da2e688d264693a1a591a1e0689068d85aed0d5806d8044d858710a92277a119e889e2b29078e430e172e86e781ca881e41005176e897b025f01e3909c485c1037f237fd0e0086e1037201b980e740725084da1ce4b6ec34390d10868a468ba343c0d120d160346035b80d4206b6069d83598153685052e170bb645ef0316831cc24590ccc8a660248223d808b00a2f433d095785db2180426841a550d1806b903408a9b862310fc82002103109a0868843448d4e8687234691a1e0d1b036a8367c0d02430a176c8d264ab4a343c0c4443f2176e8dce4b6e2373c0c340c2f03950bdb86d3060686872343c34841a702484333926989522213715040bb306e046e3a4d310dc206e40737039dc2a08426e1bd486e10e290400423e023d80818907f468722598b5ac266c206434391a1e06d50340912e868d040c82002366d1b3c8d9f434481a301a3606b606b303468b5d45a08200410310a0a047c145d0d9a4b14a343c9bf457492bb0889e0aaa86be84570227824841a2469f41005176e865a033102f6d132c051444238bfb82452545c354c196888142edd2078098f02712135817b6864a0aab0cc68673a13580cb05a3e0c94331a176e85c102ed217652a088c2f030d0bdb8663219285edc316c5edc1005176e8cce44bd812f812fe0512451da1920a9645598673c3438297e1032133404c2179d0bb7466721b811b8e8dce437081b901b9e0e470737039ec1cee072a02ec22e7c19ce86480a79033190cb42f6e08028bb74252a1be10df286fa4370837180dc806e00727837f80dd2160c082d091646cd2366d0d9c9629468781a241a2c0545069301a600d420d3b0248223dc08b0090e42322255d08dc044c05cb15ee8b1f24958b20c2f3920f2099e13ef04894245223dca8b42459176c869c036f0124122c60681047b829ec0912869a468b036b8172e0c5a067d231bd194e0c46179d0bb643089541848b236690d9c8d0f068b01a601a76583e1a360d9f179d11504808958a88318d9a8260840c85db21999187c0c3f0c73047202b1151985db256280d02057c457ba31d917cc562e09209163047b84898a728263c17b684d609c50400448b22ed90ab40ab602ae03a6c0ed207ac077da3ddd1ef484b4043f015e51af486be4687834580d3806c8034a01241119c88f704ab05b182ec24238252c28183cf41a6121e6562a08008fff022701070106c05c50b5515d80f610eae03a92424d1a4c86944687834581b3406be0ac5158f8200215f115ee958f42b102b6c80941001122c8bb6425a056d51a1e0d26034c035e80daa10e74467a15f115ee8857020e0103120fe8d1a44a7811641a36048946cf82a5c2b1e0561031d2180884242459176c8d0e034e03668092086810ad0a1a510d2c9569468b0346c0d7c06d802be22bdd0c748be603010bce82002245921ce88cf44570253c0818841c041b015f12234243a21f4955f2b1508ce4467a410c115e089b20ff0bb642be22bdd0ac20ada179d0bb64613018405e7410011b348d9f46878346c1a4c0d1a04672233d115e443a0c4804500467a13b92aa8349e115c1242122c8d9a43672367d1a1e0d16068d81a601a760d1a02482458c22a008f7121d0696468d81b60a9bc1920677c1005176e897b025f09bf86bd2343c34e436690d9c8d9f4687834581a360d26069d834688394146828944384467c1a2435644b3834e42edd199c8658032d0339d17b68e77437207298387054a5196c28ee0b4416d20de80e1f051d228ed196c120a184e2f3a0dc854c20c3004d60332239b90dc20de60387152d823d048983408c76839f13d583720e7782e08efe85cf85d8873b8339d0e4a52760de80e1f02410a3f832c0ce786af100c873b8ce786f301c38090428ea08028bb744bd825fc288c172485dc198451fc343c36f427190dc21bfa134c13f208f4103208e008f70921057c488d048a83460d36847d011c883fc15b0206430e84e341b9038b433391bd48def43708373c0e220e47073d015610bb28a6e02e70ce7886e05d98667219950cc88676033f0ce7849f8490836e0cbf836aa1b591a1e068906bf81b080b12533a09902f6e1b9e1caa09b00aeb086b0c9703128cef848ba1bd80df810c3126d055842a08ce78667212950bb0853921770c5b19cf099602b48425820022ed90daa8dae4687834581a1c0d5e06cd01b700818900c43280267822d432ea0b92339e122e845c053f824d90a6c15620ac02c5e0bec86d0434481b5889741b4513be8d161ab51444176d091644b3812c824841b8438742e3c673c52dc20041001176c866646af03668179c90790310049504fb42ed90ccc8c3e061f8c6f859f8f5e83948bdb82b90bdb88630c7684e3a442c186e2f6e16f6057105b5a38fd0e4086e106e30391c1cec40fe0b8c4fe20968524a0bb4908a19cf061917b70b9f0bb309174667215000a8209364673a37bd1b9e39ea0dc21cea0d12357e08008bb64a46a10180bc45006176c86664a35051d028f21466461f8188017740bbf0637a508d0daa8dae4687834580d340489424522378a0bc1001080a1401462b843c48aec1001122c8bb64333230f828cc888f022401014245e500608008bb64407017849e7c100122ce048942452516111bc13660a11a315c2452040c421602168193e49a2285c94400a29125384efa31bd202a1ab20800891645db215102474121708fd81241269e094f02062273c10761346062d02f3918de92ce1b350c46027502459176c942d468781a701abc0d9a036f01241179c9079053d8253c095209f743020cfa8a16141b86b710f285db250891a1e0db60330217c808e4115d2847042a081914102797091645db21a70282e849042ee0253c8c8424592474049044a7917b848b21a701abc0d9a0248241e414f6484a080086664203020380cd4040045db22f3922ce0d9b4244a1a240858042a06af900c820022ed9279e8977025e01d1027d093ed029f13ee85bf815949954385d0e1886e106e3037a80e740712082b123089de8a9b848b215101274048a49f2869889ea2151027c48d0f06af0316827d434980d3006d50244a245918b40c6f427d213b01abe8689069d04e84248433bc673c14f818b40a9b427d245d86b741001122c93c142049283820022ed90ccc840c4687245351a1e0c3e061f81b54637c4ee90a7c13bd05330a9b835c234580d3445460a7c0c5a048b24e811a1e0d26034c035b80daa0db60244a2a6d18de8cbf43288194009d813a4468b034ec0d601381092109164697823f9129e1192122c869c0353035780920938f0929a31bd23ee8dae44a7823d81a2c100c44fb213450d504dfe122c9381054da1ae11a2c069a035401b7009128cbf44a78463513ec84e8136d04ea022c09f684e789b6834c115182b28171898ec4dc12038891646d721b611a2c0d1b034d01a580914849c119f0916480e21b550db08d0f068d81a700d2c41960800906908190bb642ee02ee8177605de05df04b1c22b80489424524ce508008916420284d3d12741351033021b711a2c06b822a70bb642f9125382002101408f44b520dc08dc7437081b901c8e0e77207f1330498c832fd18b40c6f436aa36b91a1e0d160353035780d5009b6231b12e0260706c243448d2786f521bd90dc206e4038f038ec87dc10010cc0931646dda20e81a364b4226481056084da1b901c760e3e263d0dea437b21b840dc8071e071d82d185abc16b124c6871e480a1056836e234581b5c462e0cc085f646dba1a2436842edd0aca05c60846817591c8e8725437081b901c7e0e4f038b02dad17b68c0f160f0400448b21999096812f3452b814b015368d6e435c2343c1a2c0d0e034d0103108e4122a0800891648ae045340912848a4206220d811bc12d444a7811910d288696468b0346c0db806d808c58660820022459111c088f0224012d008c88694468b01b7022fc19821a361b62122c91750921057c48628c76869b848a829b04a5868786d586db236ed1a1e0d1b034e034dc95e41001122c840a0234811a80ee40eea24410d0f034e116388b00459822c6122a08008bb6425a02cec10fc127142ad04a2c253c0e8f03c301e840f440f3707630468d2452122749518103124ba042a057ba4388873c10011076041c02452438c467c4a602524875a0849a4a1924281a52115e10e74877a1a511a2c06dc24ef128f02452449434d41001122c8469041d928085db217d017cc066048780c768200224590810088f022403ab88c8449f51a1e0db624ef0400468701a7008188789093b01698330424590db88d16034a0410c883c19990af886be46bf234580d180dae06dd046f031d432fd0c0c8db6468786d284c78425884da16b10dc838fa0dc81c860ac41032190c17da08008bb642b702168179c848946cd2343c34c436d88884215827d414f818b40c6f436aa36bd1a1e068c034e01ae422c62a6e14cc12421ffe0d8e06cb817145a7c33391bd48def43708373c1cf60e7a08030339d171e33be0d388d0f036a912e849f0b4f88780660848b234e80d4a0490446f84c488030558862b845751b6c8d0f06af014f84fb4457c6874343c68741001122c8bb642f00487d08d20ec648b3848888b00459822c61226193e33ea09502a6e08e0040c423d0490890a818a8637c36b91a2c06dc22bb094f13ed040c447b8237824841001176c866642f9017d017d411fb08a8047dd23f2040c442d02bd90d7c8d7e468b01a301b5c0dba23c7066648f30d0e8200210088f54199923d68d0f034e0458c0912869a469ba34581a360dae06dd91e388f2866683332473423ae11e2468781b541b6c11bc18df0916434e035dc22c604904254023dc153686b8468b01af88b6c199912cc08de024521a691a2c06b806d702a6d19ee31be122c854808e2224e81276048a441f21a650d12347a0ccc91b00637a31d9166e11bb4687836d80cf232fe122c8666434e035dc092088f7033c815c0197e8af6488c8dba820021b550dac8dae468781a241a2c06aa035601a6809c8048a441b04ee820022459176c8bce46cd21b391b3e8d0f068b0346c0d300d3b068d0458c22a004894245211c022d212420a7c0c5a23150c4618df100b432884d188a18bb685db227d91abc8d5f468781a240daa0db606cd831bd0cc085f2179d0bb642f9117b83280cfa829f0316818de89f6436aa343c6af42ed90d388d3b4687834580daa0db60367114582be22bd9166e15c2190c2f3a08f404720819115c469ba346c1b764576122c896602588490834e2343c1b6c0c9f197f0bb6434c243d1176c8d374898a346c0be40dbb0cc10916449d10f28238048a8200210e810f61032176c8d0e468d2343c1a3606d506db0367c0cc08bce42f9112e848ba33390e3087194370837181bd40df6039d01c9020ac100602ec21720171e093648400ce7834d234581b5c0c5a18df0d3b468b06ce854da1a691a2c1ae2176e9087462d90ea868b036b880e42edd15d60435460b859a85dba17e8887c100110dc087608190d3643460d7e87c703ae80f3407ba077783e6d21fa3d1a179c8c860cc10bf719df089b08190c4e026504f285dba271d0c1226fe0b8824fe08e012421676087e0873a43882be426bc51fc2a6d197e86b8468b06dc859d90fa86cd0bce85a30b568832041a420e48696468d81b6080e42f391a1e366a0a7c2a6e18de90bd0db904b4043f0439d21c6122a140c3d1a0c1833fe21c21b720ac22f3a0968087e059d88ce862d8cff8870869a835f2345834a4343c6db4343c6b5c33390c6242220bb48b8f21770cce46f5237bd0dc20dcf03888391c1cf4055842ed21765171e4296122e895e085221561171e0e2742ed2373c72742bdd1b5c8d160d7d05d012bf0bce43110c7684db231d90d508d161b5d1014126d0b9f19cf0917466721bd81c4c0725073b8426d126c85d944af017440ab08cee19cf040145dba2ae80abc05c802ed2423c58f4108020b433f8673c245d199c85d104af0339d0ab0873a4370871182e88ce78392839dc200c176a09a213ea14ee0521145f044104430416820022459111c088f08cb107a0e33107a0df30aaf080322eb90e7486e11c8f0ceb0c510b9f062d859a829f04fa85db22f390ae0901a1b370a8712bf0400480289168200210e080bc2c582c44371839242ed90ccc8c3f20c3040045db225dc097813e608008916483401031115e043804672410c12ce124220c6343a122c843c08208410c24841a711a1e06d520390c57179d091647ff83d982484174049b440f027042e6c2ecc17650bb485d002e40936848ba12d812de24da1bd486f6437081b901cdc0729081e0665848b21241176c87b405e72315c0c748a9a044d88cf8259011604674259c1134233e200c1766119c8546201b0bb7461b018605edc1001122c8bb643332409c081888af021c0233909640967054d031d90c74861e062b82f390cd812420800891645db22238111e0eae03ad01199179c8a9a062b863a83408316831d41a2435e410f0158c15f2087810321a1e1b220d121b5a0dc237aa179c840c46cfa346c68d418644e3417e04dfc27fc27cc14f818b427de188e0a6713bf04d5082d050013b51004199d100208190d0703428ce78345234581a761242

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19033 23128 == neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19033 23128 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 5 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 19 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scIncC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b63 : f 63 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 127, 152, 169, 183, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b63 b76 b84 b91 b96 b102 b103
