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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (leaf 31337759285257)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1384489)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 97318121824393) (leaf 97318121808009))) (.fork (leaf 128104447385737) (.fork (leaf 128104984289417) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64324987412501)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130305886871693))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 61028197556239) (.fork (leaf 100949364581849158054887438) (leaf 131405666967695)))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 46734814781461)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470487))) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804116164759)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105784551419033653416149022) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025179297)))) (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 17114833147))) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732019261) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4358443) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227433) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4358527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4424101))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37984780302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38387613732) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39864483934) (leaf 40133034092)))) (.fork (.fork (leaf 40267268206) (leaf 40535769206)) (.fork (leaf 5128759) (.fork (leaf 5210739) (leaf 5292669))))) (.fork (.fork (.fork (leaf 44162933309) (leaf 5472915)) (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 46981849669)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 5898951))) (.fork (leaf 5915337) (.fork (leaf 5980881) (leaf 5997267)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6308601) (leaf 51814277715))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 53156618839) (.fork (leaf 53290852951) (leaf 6431319)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0bf585a2c1316175b0aed8cb264f620ae29164c7f4c160616db0f858296a49931f1906904e326764209ad1864c24ec2f8d20c9849d8309a7e930a3504c04bd262c260b7c9ba4c20042dba0bb50ad085cf419123d498acd8b5263e1608ca9aa4c5b6c422125498b5082be272930be50ad187d8c1ab61f5b0f858262c13960ceb1c6887652649316650424489263ffe171b0f4d834743e5924498b99855ec3ef60c3b0f9d8779c2bce2c010f398ee263e3a1f7295c4c272c3e160d5b17484f6262f921f2c96c4c8784106535898b448572c1a5608490fd88246243132c01046a4fa263d4637510b6d87c2c2f562a8985f285be265133f510b8548a263e16170a9e44c20042d1216dd041e8fc24196216371044cf34411113f0990688b34471a20c889384c7e4c2be53b09845487652561308711984c260415e208489e84cd42415461f629a84c5d6c4a13168b04ed8dd4252131f290b7c4c42613021ef11f04c5ec410912e09840085b7416660a7d04be855f477e221511ef88cfc4130215a10b7a82fac2fd6168b04c585d6c2bb638f09df8c2ccc59e2170a99f8c200414022af09ef8c2ccc75e21f0b04e58e34419120acb0f6585a2c3b16175b0eed8e3c275e334f105994abc6166636711eb88a3c459e31f0b1a78c356c2db638f193d887d8a51e3168904e587bac71a20849045487bc43b2a08eb0b4582fac6da13d718599859a42f620a89056585a2c11d6175b0eca87bcc3ec536718b448225448e215c90ee482a242f820ccb1a38c322c2f1524718599886c43ec616e30f668eec43e1616db13d8c33cc3fa53bb18b4482ccc13961eeb042487bc419e608750fe985bd4662215da90d8c20041ab60b5b0bad87c2c1916168b0555826ac15960939054485b04177138b1840085a242dba173d0acd82e6c3f361f0b0b458762c11961dcb0ac58e34442a22531864482a245263087119688212242630be50ad18a8c25c6316230fb14d8c674020c53062c4e8c670a216dc9518c5b742df217ab0fd587c2c19160d5b0b6d8766c3ec608331fe8c29f42e792fd18b6e829f477a127d18429857ca77a30be50ad187d8c2df20d5b16e8c7c2c2f5535d18b6e8272c3b961f0b0b458356c2db60b9b1a284db4613ea16f50f66821d255a316130b9e4cb4615e222d185388260279a327511668c7b2c3b161ddb1ba84e3462d12166906348212241a309cb1fa8c7c2c2db637518fc987f4a4ea316dd0465897842dba1ecb18c88762c14fa1ddb04194e5462d1215c914f04c54610e20a8890a8c200415c21de104c04d9462dba170b0ac587c2c3b160d5b0b6d87e6c68a308330b9e8e14614fa2e909428c7a242e6608c70663830ec2c76157b0b7d82b9c124e2d41160082374113a1f1d0b64880843ce53191856585a2c2eb62e918ad187d8a6d231dcb1348c5a2c17353a918eca82b2c2d1608ea9148c7b7478421da315704d2462d16175b13804e2463dba1d7506b087a0c15993f118f6e82bf47c213711840085d842dc209809588c5b2c6623098b0bf548c462e3e15d7056782bbc3eee1d9f1bf0858ba6223173d1088c584c10653e118f7e87dca5c231d9104c04d8462e460a99053c4e8463dba1e39064187f624423091d0fe44f04610e208489608c77342fc23ce11470827d250231f590fe24c0463b2a1fd31ff0c23ac2d1609da9bf0c773457c127e18acd85cf277c3162d0b564af86498232c114e08f78616961d8b046d89c024bc3173d1cf0c7c2c2b3529e185f28765263c31f6310f0cde8413b53ee184b485f8479c238e105444eb862c0a162e9570c260c3fe532e198708276a45c30c350b9e4f38612d217e10ee685cc249c31da30ff94e38661c20aca9470c2fac61c3168b04a5483863e1616da9fb0c7c2c3ad52f618b998318c44412761856e87c7477412b618b99855ec3ef60c3b0f9d8311c3c4e15e7046a82b7419ba1f1d1a504b9863d1217a91250823543e3a1e47056e87cec2e4d2c618f7a8d1862eb6168b05f54e18610ba1fa89430c5cf4144616e29030c5b642dc608ab1bd0c5a2c2eb527a1928085b2277431f9d0f394ae863d12173305bd8591c1a4e1ee71d9085b2419ba17a9062e823542ee61e729b50c30043dba15d505ea8227415ba3e210bc64b28610420b409a50c5fcc3ce524a18f4485ccc18ba17a90f398235415ce0c3b062349c8618ba1e729d90c349c3dce2c01056e48c8618b20af89e90c7b94184a1f449a90c30442c220b409c90c20042d1217110f88834c27c432bc106634b88657820cfa9b10c7d545802175d1510c2b9c64430c3b0f13488863ae608a29e10c7e743b460acc9a10c2f9415f124218b6e85cf410ea2b010ecd480863c2a1fa89fe0c2004680216889be0c200411c23d009de0c5a3411192bc18b1d8249a678316dd059987f0c61812dc1840085b743dd209e9067c4a706100216891160826043ea208e10b988e1043cd208489960ce3042e1522c18b4482784608234c19c2082122498309cb1c60c7c2c1ab627009860c7a8c2e7920c18b4487ffc2cde08489ba0c21742d91274193c0820e276831d9d066e4ad0619ba0add11a0c2174113a16c896a0c7a2416d21f690b644e5062af60b7b061d824ec2ece0ca71b20c9e041a6526418b44821242dba096f0b9e87a8c15c615951220c76443e6138418534823442e6130418f34856443e613f819600833725f031731058a8d8024f031edd0b618230c3b793381840085a242dba0b331e40826043ea208e10b98829a43cd215950b7182b8c17861ea30b9e826cc10913c81840085a242dba17110f8885d5c15ae0b310b9e856543d460ae29380c302c2b460ae29580c322c13d5330184f0858d413e93d0184f0826025a031f0b044d4d40619160b5a9280c30ec2af539018b9e8a406130231018fcd8762c2b153e018661858e25c0308fd0fec4d8063ff20cf89300c2f94740315a30f7c4a8063c461e650fdc488061ab20b409e00c20142b712c01920085cca6803280104c0490063c160d0b0f394a006151630018b458772c1091) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b0f7349656183a17f69ccac7e7411b929958f73879cc432b0d271b924fa5612f61f871b4ac28243f8926958469879ca752b17ab13004aa563dce1e72994ac59ec170e0a090ae24b25618021edd0ef487fa418892895864e8ee82612b0c330fe2482563e160bda9f8ac58e45e2b0c3b05fd4dc562cb209f8938ac2bc413013b1584388ac563de20848998ac27d456220a889e8ac262c2d952d158af8829c47f81251584da82602722b15c30b1c4a45612760b46988ac5ccc2af61f7b061d87cec188e1e270af38235419ba176505ce879ca682b2761066e490562e660d33049982dcc402b0bf30f394ff963f92084897f2c276c3fa537e586ad82d6c3e160c8b0ff58286c191a2e6496f2c22643b7935e58f9d82a9a4bcb08d90eba8358253cb1e93069187dca43cb1e8905bd827ec70c216c89372c2354182a1e729572c5ccc1a5208dd06728ee8259cb1da30f394d3962d320cb506904e396100216dd06ad85d6c3e16168b0b8585eac2b3609db04c08980410a6179915688574a4acb0c9d0f394e5963d1209d10ff285b2416ca08d49732c20d43d19366585be8216c19160b5b17484c99618b61fb90b45856aa58cb24450b6e4d1962d121e6905348212250cb0c3b05c34c1963e3a1e729032cf69410013fa5840085b74166617ab0acd85cf4678208231ed2c95242df12da58b6e82ccc2f861fc30fb14a6963f9a17ae98d2c329c3b7921a5853a876f27d4b2c610b714ba963c723a110f61876f2754b1ded063a875b43f8e0827061d858ec3c4e16e71fc04a296163a23f89852c25a4524920a5856e8fc9654421e729792c330c3b7937258fce833724e4b1e890b9982054182a16c90f3987dec3e7615e69292c30ec15cd3925864587eaa524b08010b6e8d89416020a3d18024d8962dba0b33156289714678a2cc50fe18208c2bba1fdd0fb18e2141ab6175b0f8585a2c15960c89054485ec47a0933c5840083404600a1ea318f08dd424b8b08010b4485b74166617c3166287c4411220d011f448c012558b08010b6e85c04187a3e789662c200479a20c89054488d142f622cd91c4287a8c6512098104d0856843f2622c891a2cba14408a29451ca44d5163f721f631ca2cd40413552945840085a242dba091515c48f42477e208491f2c87ca413021f390ee08b164488b15a30b9e87d8c5cd2159a9022c588c157216890b6e8da143e1609cb0bd58566c17b608490b9e8cf043bca1f29065487be4120615f29742c9a14760936858bb58a7824d0b16dd144287c2c2db60833053e829c46ea238849242c2a841301388590828e9e2510b16890b6e8272c7a0a084904ee87ca442613b058b448ae2410921f291de84f4162d1209cb0bd58566c109233c10ef28a422420b0801059982c042e020ab3040085b742e7a3cd10ecd83224191609a1055087eac4c013005840085b747cf21ee904f48245c45f236f905f28bbe247f31fed069a8aa625bf31e8704c3830ec2c76157b05738291c5a822188977ccdee43b2936f98b44824542b920a891a7c8232a45f32579048a8a3e469f31f0b0bd58568c15f128f98b258232c1ab60c890b448568c3ec60af904dc87eac191615cb185c821226af31f730f39495e617ca15a30eca82be45ba2176a9f3cc20042d12307906408e0a274f308010b6e82ccc1302170b1b2887c2c2f861fc306ad87d8a60f32bb905f28dee45f7316650eca4dee611d6168b1ddcc2b2c62a12bb985f28568c2d1220b90f858592c1196176b06ad85b6c19121d950fb187f4c18a6085304dc892e42d161dcb04358c0e4109124b98b4487d2c2fe230b98f94824c24173168904e582cac2f5608491f1c8e5243ec63df10bad87ca42de2168b130085be418b208ab1fec4f8e62d1230390eca823ac2d160acb04558276c19121fd30f948d8c42df208b90b6c4c0e6157208d10b7c4ff663e7216d897ecc232c62a137d9869a82c746e313bd990ec89c042d12175b046d85a2c3b160acb05a582a2413921f3090ecc5a244e020d5b046d87c2c3b1609cb05a58d30245b3080119608260259b316dd04ee857743bba0bdd0bee8f1a44ea20c8905448ce641002168906808f9642b92315904198276c2d1608eb1ca84c5662dba0a7d1ca44f96610020d010578895a24cb3083b0f1d830ec12761e270f738fe0258b32199198c87f4c2b461f6306ad85d6c3e16168b059585eac115616d91b184ce6641d2381891ccc286c19161e4a96ccc55ec16f60c3b049d82f1c3b8e3be090ccc200410662d190eed857043b162168954cc92645a823b21049d8771c2f8e2f18924cc55ec16f60c3b049d82f1c3b8e2f198b1687ab26e3309ad1c6482f1c4a022d40998cc276c2d16175b1d184b46610660b7d0f6d8322c10b529198f6e834d4163a362105ae8789c1a4e0c3b049d87f1c3e4e0b470eb6876f43e061e0c9c0cc20042d120b3304b48e7a43d4a09a50eca85dac11d61f0b0b4585c2c1596098112f4c29c4151139e9840085a244ea23651064482a24130216c10bd8895a43e52093104a582d2c2d161d8b04ed8236c746208329074c20042d1217110f888224412d2093104a585a2c13b62fd104194d5a63b1608da92b4c5a246ba2084894b4c27d468c216e290b4c7b2c15113e6985b2834a25cd31f0b06ad4d9a62db61ddb0f858762c13961ecb13d44f1a6100216890540832c415620a770abb8822240d31f0b04e58e3425f5320d1166889ea671a20a889dd4c20042dba09690ee685f8463920ad51d148bca43e2e0b0f0617828bc3d9e16371c588ca24791238a904c08dd2415421ef514708f382715308010ee082704151238e10f984bca646522929056b8e4845852250904a548ca63ea23ce11f708252c2d1609db1ee44a4a67c520a891a4882b2a7c5308010b44832c43b8220289d14c5b7412fa167d0419887842dc52c29840085a24110238298f88822442eae21309014cdf243e1616db1ee44df261002170b04e582604191e2dc91ee4c2cb410652dc98b448276c2d16094b14e4ce104782131c985998872613ea) (ReplayFast.packedGroup 6 0x2c038599856cc2eae0a7716d285d6c5dfa168b04f0828d44ffb0beb04fa4eff612262bfd863285a1267fb175b0b458214c5fc92dfd93d882cca6bfb08010b6d8276c2bb61f0b0b458262c70f92efd84008356c2eb608db0f8585a2c3b16170b04e582fac16963fbc9c7ec356c2eb61f0b0b4585c2c17d6347c9bbecd1942e61277d8b6e85c2c2b161f0b0ec5857ac1ab61f9b047a85b8c2cfa173c98bec5ccc2c8e0d27046a85dcc11b9267d859082d0274fb159b0fcd87c2c3b1615eb0ac58d1f66f822374923ec5f443f51387d8b858272c129617eb1fdec26046f8234650f7a87a842e612bbd840085a242dba16e90af487f5c191e1f0f0f128244c106616db0f6d87c2c191609cb04b58212412e21e849e5ecd24413b52cbd866e823542e4e1f3b0f234a2f62ca60a6c985ec7b74121a08830f864bcf611a208489b9ecca246ca1273d843c834a41a3208f0999ec58ec2ff5233d8f4482c643fb20bfb0bfd830ec2c76157b05038341c2d920b390528821e2747b1e890b99878ec4cb2093b05ce82dec3dce3b2112b285b22607b1689059987a9415de37dd8505876524fbb1e890f1d824ec16f61ee7107685b225bbb08010fb087b84130139dd840085a242e1609cb1f6ec8f5413012edd901a820026dbb1f5104c049b762dba3a8d0b6c8cb5415c60ad9166ec79f42c06173c926ec251c168e1747061d824ec16761f2705738349c19ce2d2c95aec77343ddd335d860087a243dba16c90abd82dec1876093b043d87a1c3c760b410ef487fa4592a0a450b4987dc244bb09cb0ee587c2c2d161f2b05cd8ea342db1305d92ce8592c3c960b4b0f858322c3b163bad04d58236c3b22270d064a85ee24b3b1f310bc8894d2533b0b8f04e18ba72433b1f3b055389e025d3b0c010f6e877a417d20b8f051c83074793b0bfb0ffd8201c493b0c3b049d82cec15ce0d271d908339c6ed9371d8b858222c15161e8b0f858322c2d16098b0bb5830ac16d61dcb0b35876541a0a3a1c970ec5b742f7a15a306714e8762d120b330b32821242de208d10fa282bcc3d51381d8b6e8300c10b1301d86a58262c19d60c0b0eca4dfb62c4627e093f6c20041302085919f6c222c1916172a9ef6c5c2c2b161f0b0ec58356c3f360c0b1430487b62dba164b196a87c2c144627e09d76c7b742e76276d0f9d82b0c3e860aa70ede493b62cb60b029c76c5c2c3e16084a9876c272c109120ed8b9989964512a3b209bb6c905419b9276d841d878ec4cb20c3b049d85d9c3dce24151d90495b62af6396d861d8251a52db080104f885bc413023fc10b85859a46b593a6d8ecc8260254db170b0f858356c18162e909636c562c1301346d84008766c2f361f9b06458262c3b160b6b0b358562c57593bad941682002575b09810682827c42e893dad8acd8ca346b5b1f0b17ec496b652ea23750bc88d55417d521ad8ba88fab62f2208489756c322c2f9536ad860087b7415a60a330ede85a64128a1e210efe4d2b615123d1506554e2b615a628109456c7b744f021f19051c82d643b7a0a9316aa858ca565b1e7305ac8234c7c593d2d8549858ca5a5b1edd060e82b7419ba24151896c7d0c15861dbc9f16c58cc5c5b0a930ede4d8b63b461dbc9316c30043dba17330ef482fa43fd20a450ee2890b6112626949c16cb3543ce5282d8b858fe941301202d8acc828642e792fcd8f6e85ccc10761e3b0b9d830ec12761f3b0f1385d9c3bce1ee70553823743f3a1e7304498a7942c663acd8569876f2559b0c010f6e834a411f60cfb057d830ec2c76093b041d87c9c2ff60cbb130682d024e9b16890acd8766c1736328d0f858322c2d160d150b258232c18561dcb042487bc411a21709049887aa4176209910b4e8bbd2589b2f8d16a48c132489b173d19e085e643df1304d864482a243de22d1497c6c5a242dba09cb05ed8212471a20c0b0f788779419120acb0b4585d6c3d3a15a30af987d8c3ca6268d8b1185cf2751b16dd06218c152651b16890acd82e6c3e16168b04658772c7c19288d8ec587e6c2e79208d90a88c40454692f0d9c608566a6e1b0c1904c049c362dba0b330be187f0c19c5230d8538828d466292d0d8b6e8a8d4181609f50f7a85b8c2cfa3a349f06c212471a21ef106444983669ca1f191506c76f416b20a389106c20042d1216dd056a85b5413aa1d97065b826bc3bee1eef0af7825a42fc20cf50af582fac3e16168b04e58226c129608490b9887bc47deb16a906364bbd611ba2e21069449bd62c0a0bce9d7ac232c55eb39e1151a4cbd610021fff05c8827042d820d1d05564e3d646ea086e947ac5d5c14ae39210b258252c3e16168b0acd82fac546a3e3491bac200413ea1ef51f1a828d43b6a290094bac20042d1216dd04b48d6d43e16164b0465857ac1ab63ce10f98827d43dea1ea104e0826047f82158b0f94833443b160c890fcd87a547c6a0c3505718280c484135b58b4485b742e1609cb0acd82124181630b504a582d2c65aa168b0ec582fac11b609f50f7a82b8c716b167d050185cf2616b08010b448f3843e6217510f9482604138216c104fa8ac442e112d3595f08fd54546925358b9887cc470821f510ec88ff027c6b16dd04fa87bd4186a3a358ada85cf2546b16dd0b218210c2e793c3584008566c3f361f0b0ec58592c2b1620358b9887cc43ea22e109beac248c10a21f3105dc895543c9523d58ba8821227bab16890acd82e6c3f361f0b0b458762c11961dcb0ac58212471a221510f7885c2265ab0b4b0ec58236c7b292cd5844987dca69ab0c010f6e877a417d21fd8986ac57ac41ab1f0b04e54fd562b360b9b0fcd87c2c2d161d8b0b258772c2b1629c096aac2b1414893555987087cc24aab0c8b04d54e5565cd209ca94aac7b742e6608d30569879cc3b7a1ee71d2ac24ec194d2a5585c38ca542da61dc49e2ac28b412d92c5584bd87e1c2b8a1dc50b698282260ab1e430b9e48156127621949fcac230c16b209330bb3830ec2cf60b871b4a48e5615e20c889ecac302c2dc52d9585f38d5e26b2b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2efd15e5495ae6f821ef49cb5c20047d4a296905da8fd227cd716dd0b3e829f413ea37ab11354a9ae3e160d5b1a35489ae17d6168b0bad8d1ae18160ae29235cdfb42db9386b9a848db2a50d7173d1f458938c2b353fab8f4e8267410e937ab859985fac131615db06798574a475716dd04ee829f410ea08530ae94e6ae10020ae306ad87c2c2e161e1b04c085c842c993aab8b6e827d4716a1ef49155c2a8c2e793cab86b2834644f4534ab85a58d5a415c538ab9915827846e561f0b04e58d1945655372b8af58356c660236ca9595c2ccc2b3621c9040085b74745209c10b9e87cc412960b4b0b458762c17d608db0f7a8280c15c5322b8b6e8d7f45dfa08330b7182b8c14fa3e8a9415c276c2d16175b04d182b8a5f971dc51c6587b4a4f9717d104fc4ef2e2e7a2bcb855182b8a67970b1d045a87ab27b97093b0ffd8d3526b971edd0b9982f8c2fc61e3298e5c9e043c7121cb9832823727d970ad50b6a823d26d973e8b057149b2e3f461df89d65c5a2471a20a890644821c410920c0b17054932e57820be69c65c5ccc2c2a1df305f9857e419ba32210b8349d2e3be208c49da5cd52c2db92b4b862985bc417a61f09064287d126a970a430fc185cf272971ef117294a52e18760bfb1a6a4852e1002366906448f68c18e227149d25cfa2c7f161f0b06ad85b6c3ec6083306118304c4095284b8fce87e8c1999204b86728ddca7f1716890b6e85ccc1396159b05ed821242e7a17e5047987e4c2be61e730b4e8327411b9218b867285b227d1716dd059982a8c19e6173d158587f4a651717ab0ad18aa22791716891c68876543dca1de50582821243f6216849f85c568c5c612f0b8600878e42c72162111004ac2e41c2159a9985c5b742b461ef90fd58322c3b361e530b9e4a42e2d120b330ad282c127c170a1306564b82e2d1217291d844982e2dba0b33046582b2c3d961f0b0b458762c2b36175b0eed8cfcc3fa5200b9a5685b627fe708a104c04bfce18ca1d949bf9c588c177127f38f098820a77e708a5064b4afce2b3a15f299f9c33cc3f263fd10fb14b7ce2e660ae70ff38d90a73e73a3d0bce8996263e716dd041987f4c3c261f930b9e49bce100216dd0f4082ba43dd209e90af48245c3fae098f0580828f46aa61ec90b9289dca6ee70c9d0fb949dce49460b6504028decc7f660b0f0b4485ccc11e61fe5046a8311c148e0c3b0b1d820ec170e0ae705f3879cc193a2f530f858272c71a208490bf28596462c62ed29fd9ccc0c71a225789bd9c2ccc112a09150479882cc51661f0b06ad85b6c3fa60cf3042982b8c2f1e16cd044e85ccc59662f530f3982b9c18761e271c594b2ce17ce163b04938e2ce3b3a08dc9459c7f945c860b0e9059c5a243dba1733046a8311c148e1e47061d858ec3e76083b050385c1c170e1f27057382f9c2e4e1e73064e8bd4c3e1609cb04158b90c10920b0f0b2c8bb4c13b6168b0bad85ce41a7209f90afc82d4419461f6305718308c2d9a1f73046e87a4c2d3a1dbd0f5482a0c7da70cf10fe24bb4e180208330fe98304c2f2608530fb987f142f1e0c230678830247be20b4105b087c644f452f5385998356c2db608330fe98304c19e61f73061187d8a6aa708051f294954e6a420c009ca9c5ccc2c8e1ee713c1823527ca717251b294b94e14ca08489b29c894c161e30a505b08b38c7fc522538f4489c4c59c60b611d49821946b261fd3042985e3c3fca08d50623830ec2af616fb0b64820242f3a247c9ac9c5a243d1216db1b3487c2c2b9209cb0ff282124690608d49d49caf0c55270b331f898e34456261d950475833ac2d16098b04ed87d6c65913f1385998272c3e1635129389ce44c2f9a24129589c2ccc2de61ef30fe98878415c5351386ad85b6c659139138f4485ccc2f9a08f314e187c3c2eca1e7305738579c18761f3b0f1387dec6e820cdc9209c7a2456c216c9050a8b98459793fe385878c294660638d119f1821944af133e39e7185a243d122b610b6482ca45cc20849066e859942e4e1f3b0f238b90c11aa1f0b0b7285dac3b293ce38fe68d38a59c7202318714d38e2fc21d8e9271cb9a415c538e3847e87c0c3b7930e384b48828c3b1e17e114d18ad8c76c730a505874ad8e16662bbd1fd18858c10ca21030571833cc3de6301098b1cff843b292163860087a243fca08d513d18311c3e320c3b041d855ec140e170705a085b241a7215d10f2c827e27f470d65068c87f944f4708d50b23824ec3ff616590fec4f68e2d1216db1b3487c2c3f6230ec94d1c7a24165216c91a81855ec3ef60b0f061d87cec188e15e70ff282354714624a394e187c3a714717331451c5d94614708f30f394828e18021e890ef685e3c668633fd14e182b8c3e1e0ca31da182ca42d9235030abd875ec16f6177b0587830ec2c76093b059d87f94188e1f070f1d8c08c3c0e1f191d4182d0260472fc30f6e4808e578627c305874bf0e3ff60ca7175249f0e3b9a2c430ec74af0e12d21dcd04e68763c3bda178f0ff28cd0c438529c38489859c4410521c38f448ed0c16521ef10b64855ec18760c47046a821947e861f0b0f758226c3f6a08530f4e859b27e8708cb0f55832243c6215b89da1c5a244686084899a1ca10c139523438599859942f2215b904d58322c3ed61edb0eca85bcc3fa52e438bd58b40a6c871ff30f394990e2af61f7b061d87cec3c4e15e71bc14b10e3bda178f168185eac50871f0b0b6d8810e10a61fd29fc1c26ac5f070c8b06654de0e682a173293c1c23943ce53b8386ad85b8a57071ee712b28ec82470716890b728940c4982084892c1c7a2410761e3b061d824ec188e3b211b41c24a411a926838b2c857e275070c01046a835941a721df90530857e269070c47059489e82710708d51441c5d943ce530838ff282352410708330f4287b6c6e070c8b04b549c0e18021661063082fe2660715cb064587eac5a0715a31a104d40e3bca25038468833e4718217aa9881c5bb43b1d2103843285a241ab60b5b0f858322c139609ab042485e447801) (ReplayFast.packedGroup 6 0x8db05714aade3d3a08d10f5448ade100216dd0f74827a45c8524b78be68990a716f16dd04e58772c3e16168b06ad82e6c77952737840087cc4166217210f6848cde12d20b089e9bc7f942b892d37861d85d9a6a6f0c650b6e82a142afa1684989bc22e415f121378bf08af5a7c6f08510f464b8de18021edd0f1d87fec168e0ca70ede8c2f41986170d0aba8760c16820921051c480de3c762659049d82dec3dce2cd71d904af5e17ae3dd706058d75a7baf17090b4a822226baf08cb056585b2c3e16168b04c58566c2eb617eb159349b5e164a38d69d6bc2dec1a4e1ee71d908f35e19ba2cd78f448995c2e6524d78aba82d0271af3a291f358a5a261af319706994835e16663f57853682bcc18d937578f3a825d476af1dbd0f9a82d0266af0ca704738ce5a7aaf1e890b9987c9c194e0c3b049d8789c16f61ee71d90833744caf089d0f8e89c842d91325798cb85c3244af1e230bdc4f15e3b7a1f351fa34d15e166615b30bab829dc5b4a39551c684fe5e1002170b04c0829c41832200a95cbcc544609933978f6e8c65c758e0d330b8687c3413061efd0ede4c65e625a1edc90cbc5b743fa6083305298ab424d2f080106708578413013297840087e6c7b5a1d8b06708578458d938978f6e85ccc15a608d31f8bc76f42e261e729b8bc5a242f5e09b7042b82122662f1f6d04f687fda7a2f09691b88832226a2f0c010f6e82d641ab2311793e3876f2422f1edd0f8c82264574e1dbc930bc762c742f158b1b884a85e1a863c1704928343a782f16dd06a18310c3c860d0f0fbb82bbc2bbe0acf0aeb8297c12d20be10b9e823b47b5923e78b448356c16b61f0b06458272c2f963fe498f3c2c0c2e7921e785fe876f27dcf08010b6e82ccc15aa16d50f77823d444d617eb04c58576c4f6124e785028ddac6bf928e78fb68cff261cf2da5065788d9c12262d889bb3c21445e4d27678449879ca76cf1fcd056e4ad9e2bae1f6d052b48d9e2bbe1f6d0fcf4b59e18ea096c9ab3c248c10a232d505984a59e12b23e0098b3c5b74166609e30af18774a6ccf0bdf0b768267a74cf15df0b7685a7a64cf3f150f934899e2c0615f29e33c5f041716178b0f858322c13961e4b1dd34819e7bda16dc9fd3c322c14952fa78449825126f4f1e73044985912774f34650f984ae9e18020d3b040382d042eb216389ad3c5b742c7a2c030b4f4a69e3ff60ca719534869e11aa3ea786238591c1876093b0f9387fec654f08e71e5348a9e13463b6a9e53c7b744f0237470499858e42b061dbc9853c5c4c15860d329f93c2c8c3ee52f27849185b8c728a17b89d93c20646a892b279d9d85b8a664f16dd0acd82f6c4e12173c9a93c5b6c13b61f0b0b458272c11d62e269f13c5cd416812e279a32876526c4f1ec317924989e2fce3b889d13c248c10a235449913c2b8c44d63b6b1bb58bbf2684f15f3104a8356a704f1e7314a582b9a604f093b0b2387b9c4dc92fc7864e87f34764127c7864c82d02778f27810b1c4af1e3dba083b0b9d830ec3e76176705538e31a738f1edd041d85cec18761f3b0bb382a9c625a09329d63c239c598e1f43049948b1e5bba0ad89e63c2c945a8d2cc78f6e8329c11ce38c78ede824cc3efa1e329063c30ec3e4d3f478b3a82d025e8f096905984dd1e3dba31cb13c0827f41a6533478bf0825a42e113d47861285d125a8f386b143585b724a8f08010b6e85c2c1116158b13be87c2c19161d8b065085b6c13d61f9b11d585cf2588f0aa31db54d11e50562e870b5187ad444d63b6b057187bd41ab60b5b1b5d87c2c19161feb048d8266c2b360a5b05ed8286c2e361e9b042d8836a5d0f2e071d4389df46f813a87840085b742eea09b50b5a8268c44d63b6b0571826041ab60b5b046087c2c19161feb048d8266c2b360a5b05ed8286c2e361e9b042d830b42e7a20db053e832b25c0f09a3040085b7444d63b6b0571827d43dea0d5b04da87c2c1302159b0b1a85cf2400f16dd05998abec2f861fc31dfdc238c1ab6175b046d87c2c2d161d8b0b858272c17d60b4b04008df0413ea3465177e827043e612afb93cd8282c47b6273b145d8daec74f60801196087a8c44d60ae306ad87c2c13360a5b05ed87e4c17ca15f314bd823d416060ac11ff94a5ee2d1216dd0fff8340c2b6a3a950b548567274f70aa311358edac15c60d5b05ad85d6c3e160c8b0b4582aac14b609ab04ed824e4537608010b6e832843c0609810fe987d0419821f150adc4a6ee100208f505608260411422d5a9b5dc20043d6a16a3113582b8c11ea0d5b056087c2c73561feb1de04a2ee2c4616dd0b9e87e6c3b16158b1be049cee7cd62b3a9d9dceaac15c52b3b8b6e8e4ec3dea15eb113587c2c2b3622aa9c9dc20042dba3a3b05da8280c44d63b6b1fa4827d2747708010b6e85cf42b361f9b0f858762c2c9615eb06ad85b6c2b1609f50571828d413021ea116fe85a542e6123db8b6e8886c2dc60d5b05ad85d6c3e160c8b0b4587fac1236099b0acd8296c17b60a1b0b8d87a6c10b60beb04ed8836c13ea396b11704836e100216dd1aad823d4146a0c3504c085cf411420aa316adc7e4c1605355b840085a242dba1fff0bba8328413021f410460833045e92173d050187ad42b6a1e030646830b43fa61e8d0f968f82c1a2a0d1d04c48afca4f3708010b6e8cfac13ba0c351c0d827d411ea0ca10b118886c13021f41046083304181616e306ad82d6c3e160c8b04e5820ac15561eeb048d82b6c17b609ab042d82df41a2616891bf987ee412720895048a859942b4608491fd5857cc643622491bf285ad42da20b530f5482d147529321b85d6830b24437170b0f858356c7b29341b84f08bbf47b29381b8af582fac3e16168b0bad8302c48d616e293f5c5a24179209c905564cfae2dba34eb0b9e8566c17361f9b0f8585a2c3b16164b0af58772c2b16256b04008df0413ea0a3504c087a846ef934eb840085b7456d60a0305da889ac76d609811bb5c28d46f8209f49db5ca9ac2e152b6b9eb587bd41546226a9eb5c302c13c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad50b6a827542e020c3d208052e0610761e3b0b9d8af1c1876093b0f9d85d9c3dce0aa711fb55606100216890acd82e6c3e16168b0b259da043b961f310b98886b413015e818f3998a04614e1dbcbb40c592c79ed568185528cd7c10760c3b0f3385d9c17260d32b940c2c741a6a16acb140c5ccc1216160b0f395720612763ac6b640c3134c90208c712928b002c9030add1f1083132f1031eed04768227ad1033703066552206406e335eb840c20843ee150818600834d43c1a0c750b3a8b28451494f01be809dc063dba0b1d069a82434617a0c750ede858b43efa16aca980c7b7466be36273e80c30043dba1f0d0b8682cd42e6a6501926b876f28a031e890f1d899641276085d05bd8997c5f8e16c8a080d4804dc0209690efb5b8064a7e1eef0be68302c3bee17d9115f85c7c128635bea500c24ec3c76335ea900c86fc3bee0969054689efc105a3d571d6b824ec3c7608e71bdf85c7c14160b250599892dc7bfe1f31177f8272c3e16176b06ad8affe2dc60ae304dc88c3a7bff0b3304a582d2c2d161d8b04ed8236c15c609ed13d84bbfe2d121e8904c885e4410920b290b648227415ba1e270493830ec2c7616c7067d8331c6cfe175b0fad8236c2d16098b0ec582b2c19d60b4b0b9887ca415520b090eca82ec410ca0d289b3fc30043dba16e3061183134166a0a210efa876f4168209ed0bd08c1e4784215cf0ff2893da6f7f31971f1f49efe3dde0c0b1adf85c7c2f9a3dbf9eab89e04457d35bf8592857b4639139bf8b4482f2413921f2c90dfc5e0c4a7e1eef04a185c7c3bee2abf84b485f34457f3d571d6b824ec11ce09330699898fc3dda1689067a82fac2fd6168b04c58252c2d961f31054482724447e220c929fc3004105a3ad7049d878ec5abd3e3f9d63834cc707e263f8f6e858941a5e323f85698b8b2447f1edd0669876f42ce20a9306974e0fe781e2a5f0af7824ec11da08e71d63834cc2f260c1314ef87c2c1136086d0b4e8337473bf2a211c4b4a77e3ffe164b046582c6c2d361f31054485cb44fd61671068e834bc12e60a9314aa4937e164a09431f734a37e15123b1506444837e3f9a225f19af8a97c4ebf093b1dafc2d1c56bf2daf18114cd7e5abe0c0091afc248c7c6d3d5f8b4582a6a5abf0a110f0882d024abf1f0b04ad4e57e124608510f9888e643d193e5f86118338a5cbf0d1906b28d67a4cbf29950b994e97e12762a5f86938dc9448bd225f8f1d8996412761f9d122fcb1dc5741385f840085a242e621f3105c887e447db9379f934b82b642db20801064482a24134215c104c04d67e2cb21fe5046a8311c2c8e0c3b049d87c9c3ff62740934fcfd8411953a9f994f8aa7e164a0cf6994fc9bcc19ed229f8af582fac3e16168b0b858272c2b36094b0bad8990467012f1f999e8261a6e3f0a05109b49c7e18023a770f6e4ac7e3b3a156c998fc7a242e661da505d2823526a3f0c89148f82a22723f16591e9b4a47e100216890fd8831c466112e1f9e0f832226c3f1f5305ce825b2743f08010b44857c46211221f9f0482602783f0801120f85a22683f1ea104c04907e1512230d15844a07e67de346504e58772c3e16168b0af58356c17362b2699f7cb0bc2e6123ef9153885446bdd2def84d1889aa6bdf080104fa87bd42c6a251498f7cb11c40cd21ef840e89e047bed2eef8b718288c455526ef8f5a8e40275df1eb50b9e4abbe100216890fff8220419020b110b8887c44182e0d170f4b82e5c3cae0d570fab85b5c100a3d6e99b7c56fc147d236f93c08cfda7adf34cf1e578302c42de3e6f042b8307468dd216f9d378f9be2c2e3ce10bf087bb4585d3a6f842b8d1bc16160aa514d78bd1c2c2d346f8aeb8585c12d20b310b258252c169632d50f8585a2c3b16159b04ed8236c671e0ae296d7c7b745c6e1ec30afe87c32535f0b4b0ec58236c4e021f170b028a69c3f9a093b15d08b3dc58ed3caf860082d844f9e0c0b19178215c14221e110b0b82d0472421e3b0b258252c169632d5049d87c2c2d161d8b0f738566c13b608db160082b8c671e1fcd0aeb82a9475d9322f9e1787bb42c2d3c2f9c908b0be2c96094b05a58cb543e16168b0ec58566c17d608db1d9d49f3e16da161706058ab3c5d9e15d7059289b5c10ae1ded052b8214c724232e10fe94bb3e183a0857061a8588c52d12acf9e638575c183a0bed147a8215a699f08690faa8255416aa2d410b0b855ec16f61f7b0598830ec12761f3b0b258252c169632d505fd85d9c194e15e70f8585a2c3b16159b05f58276c11b60c0b138082b8c3e2e338f0aeb89e04571e0b6113c782db4183a3aab042b49e3e72823b8f9c4b824ca571f298f14d34ce3e2dba0b25115585b7416660a7d06798774a531f16dd0f6e82db41546173d05de859f43b7a2c1114b38215a451f164b04a582d2c3e16168b0ec58566c115608db136e4fc3e79ae0adc9787c5d9c50ca15c49387c5b742e7a2d0f1e8782b8a461f1ef30eca4f43e455616dc9687c20041ab6175b0f8585a2c2e1608ab056c85b642b32370c9307c588c143220609507c5b8c15c6162319e04f03e2f9a3d5718074d03e19ba1f9d042e8a03e58ee16c89807c767419ba1e270693830ec12760ae704738cfde126623f794fb834ca7bef0933177b834ca6bef093b069387b9c6f0529f78f6e85ccc3ea60cd31f8b4bbde3dba1733064987c4c55ef1dbd0ba9879ca45ef15f111684f3de12d22440967bc937440aa3356927bcdddc61ee08d4947bc33c47bad30f78f4485ccc19ca092910524ddde2e660c470f23830ec3e760ae70b93879cc193a0adc92bbc2b4c2f8939779a8b858e252ef0c8b0bed857ca42ef1f9b19468762c6cef158b10a8499de2ce21e849d3bc796412b23116993bc32b415122f830b8d4b1de570617329a3bc22141a092477863187fec2f4e3914983bc5cec6bca1dbc9fdbc272c716e1f0b05118ee0a776f2701173488ada676f0c5304a98297a7b6f179904c04b6de2af60b7b061d824ec17f6176706538f29a7d6f0b4b10f68762c1546) (ReplayFast.packedGroup 6 0x16dd0ac58ca24511941318b6e85c2c3e1616db0419829f477e156318b998fa2cb4623326bd18c5a7443955a318b4e9a8c611e621caa518c7b743e4e1da73ba8588c62eca2fa6a118c2004e522783104c0857c43b6a0a6d044d90344193578318538828d4195a3277103482c6aa063609110a88dcf42e1632890f858e2c42db608330b6e827745c117bd18eed8c442b7a30a59056c5af462dba1ef10ef287c243b2a2a6d1a3b957442c46174505cc85cf2aba316890b6e8298c157216f9168185aa42be651d1848183162c3a30bb10b3885abc3e321e44b768c5964c5a14ed18b4487a24172a08150b6487b24113a0849069487bc417621f08b168c7f943b8942d186658bab43f915cd18449858cad9a30a070b8393842e9a31dbd05ac895dac9a30b590ede5134611320a930f22563463f3a1fa30566523467e220d230626543463d9a2def3348503463e160c8b04658572c94214f519d2a82deaeea30b830ede55d463d12089d05148ab92f6a309c30552824cad6a309610b8652d4618ea156cb9a8c356c2eb61f0b0b458272c15964a10b6a8c5b243d923a4abaa8c31d43e995551860e8c95acaa331973e8051546154a21a6bca8da5443e3d5951985282f3ad2a30a0b24a8c29c46cd24651272858546163a1fed069a87ab461923b20a728c5b741066161317d485cf28ca3159b05cd87c2c2d1608cb0ee589ea2a4a316cf0b8790946141630a4be28c76746c415c518f4482b744c864a20ba28c5b24113a3e68b228c20042d12759105448322410e253911fcb826047f821f0b0ac5822a43e56176b06ad8762c3b2a16d90fcd87ae414323d0f0fb154e461002168904d082bc415b20849106a87caaeb2308010b6e8232c2d961f0b04c585c2c2b360cab04c085b64405a0ad8bf48c78ec3ff60ca718e589e044e3e1638b348c7b34136a1ef4bd48cd8b43ce55a91840085ee43d821db8b948c5c2c15161f0b0b458232c3b964a10b648c20042d121f631a2b8356c2eb61f0b0b4585c2c13960acb12985424617da3b40b048c20042d124311041985b6c3bb636690f858762c14e208710b858272c3d96098104248e34447294311840085a242c2638b119448bea441a229311f8451446743e0c88bc88cd6543c755911a4889950463e549118b6d8776c7b461f0b0ec5831a42e161ecb10a5538461a7209f8bb08c5c746e81561185f28cc9acc231f7b132187cec2bce2c00b508c2ae43b294a119c688ae5ae423168905999c384a1c23f130b6d87b6c13b615db14158f2f493c234650f858322c2d16098b0b858312c2dd6171b0f4d8252c11d6175b0bf585cc43e6216e312739d98413120aa91cee876542ae632f4bef0c7a242e660b7b06938b504143a161d05ae51786180279e18f8685c342e6a3f46a4f0c5b742db609db0f8585a2c2b36175b177782b8a9dc30c010f6e87c346eae170ca370c2434166a1dbd0f819918295c31ddf04e197382a5c31fe5134158b8665823de1126096382b9c30c010f1d87fec168e16390b8687c3412c23e26ac70cdc44db4168e184f698384e1c308332870c584c5a8d60e18b6d8276cb6c21f0b0b45829c410e2170b04a58e7746e221730adb0c5b6c6cd24b618f8585c2c6e2153618f4485cccb2c20a1d0b0e99584c142175d06aa9a682cac31f5504aa9a68416b95961b8b082554b9422d40b8b0c7b7483425ea1049d8330c3d8631a4b730ca39c3eda5c60bb30c5a242dba0849139b856444fd6167d049a5298613961dcb0f8585a2c1ab60b9b21605718610a61fd30b6d9d1863e16159b2160591863b3a2d66a230c3494d0c234653a605a18613961dcb0f8585a2c3e560d5b054582e6c18160ae333d085b8aaf43093b20d059e862dba225d166e88b1ab7437e41286087c2c1ab642c0a9d0c20b4934163a1849d90e861a4e1ee716008de0adb4316890b988e1043ea2084939a08c104769622d8b4d0c9d7c1a4d49a1901b9c686834251a1849d98686168e55c0a0d0c7b9cf9417ea1983b82d02bd437041101b8b00415ce1ee7061d824ec128e0ca73e805aa86121a4aa184a382d1c1876093b05739f28658023ad6ae50c55ecc4820b7aa650c80dca64174a18b258f7843e16159b1da55e2863b96452112605a2862e661e8f06278333c704d60a18f4485ccc143a161d06278257c16be1f5d041691c863c4e0d27061d824ec10761f272e9054c86d48263219d6b8f55c12765d2185a394c02da4379210f348d19443b21dcb2290c9a447695792192ce8f0d476963de0a490c2c2c101e6fc0a890c5b7467821779063e8dfcabc43160f39105b886100209811c7682042ac43083b0f1d830ec12761e2705bd8ad0294432341066e5c88617ee4c20a910c5b1c3d8e0c3b0b1d8789c2dce3782a610de0842fae0af70f0b90f045a8178218beb82bdc3c2e6740a410c7b74194e08e71d638c65c15a62e2d06995bf063d1265c10fb482da417ee17d70afb8583c121e0af70f0b85b24105a43c18abd82dec1876093b04a3878ecab830ca72980597062fae1e172ce05e7066bee6c40ace0c30043dba66c10aea87754175e161f058f820b475ae4ec1849d82d1cad8309c30f0659b06121e62c0a360c5c1c3e0e0c3b0b1d8789c3af616e71f8758b062c1e4f40a160c5b7415c616e3055189a3299832bff05995d306181644c0aa60c7cc4f6821730a260c8a3c3e62173128608ea344c1e270ea860c2e6c3f36168b0ec58772c2b167b40a7a0c57dc15ee1fcd33a0cf55c632e7640bda0c20042d1217910ec88fb72e68308010b4482e6c3f36168b0ec58772c2b1608492aa0cc104130165418acd82e6c3f361f0b0b458762c11961dcb0ac58d47a82831fff06075f9063e6217310bc88764473b97641a4409c102ac83080133c085b728c831df71da58343ab4830d553520c5d5458020ae70f73989061876093b04a38ad7ab883169d0af95b106168e3356a620c7a2449ba3357049d82dec1a4e0cdd3420c2e742f3a280eb820c20b47aae3ad7101b824ec168e7d00b7c0c5ccc1a6609330f8988052cf03)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7210ac0ccf55cdbe27640a40cc2d84bfd20d0f24988df04e2c217f6aff4df2a412766c4114d385fdc2c0a37e10b7b5efa683d20b61050285f846e220c0b24989b7a4859261e905a35b7a6da924de9b8b08767aebd30c010f1d87fec168e0ca716d782d04dbe26b51051c547a6d88261e9849d9f2a283d308050400992a4ded20a012b745dba649ee16c8ab74c25a4f2a27f6906059c5a44bd208cb056587c2c2d160c4b04e58252cd1d20b293f209f2a44fba093b1eab82d1cb8d168e98b44821242b2230410498827343da17f6985059a6a44bd16f6984009ada43e3e096931b48282c926261a904c05ada612d2636906059c5a4fcd1636984008566c17361f9b232887c2c2d161d8b0b258232c3b96158b0644931a4130171698b3c8c29446224169a28098c82fcd308013c54976a41302646905659a6a42d16162f0bad85814e3e22a5f049d82d1c194e42c12e34c7734a6021d9ea634c5a2415e263290424591a610020a890644857c415420af130d485a2414be39f321d487c2c13960aab0424824e4139215c931948792c191609ab0bdc856e42c463588a1d4c592c79c259a8aed4c5c2c92621f0b0b17948a42c0a1dcd38f8966a6e3421d9eb4d4c7b2c3b161ddb1305820cac35316dd275487b2c59a21d8b3de853aa62d1216dd05448322410e20af104248272c3e163549106885cf2c553093b241050aa618ca3c8abe54c7a2416f60d271a07532a6194e08e71b20552a62cca29e0b254c25a49a5144a986059e2a6c15216cb04c5832ac2db20c193ac8582a610020a89064491ca42e161f0b0f9585b642b826450a394c20046f3e08ab0b458252cc6520a712dc458ca61002168904e485ec4490a0930a694c30043dba502936a4857543baa61290ee6827bcad822915152f584a6a4521f0b0b858272c181641a1049d82d1cad824a2904f75e8a615965a298b458252cfc814a299aeb8b87ae4533eb71c2f548a6100216890b258232c3e621731054483224139216c1055087ca47f81582985498224c55ed48298fb29c0a62fa216c8a814d672497923d57101b9068412760b472c649af22af930d5b046d87c2c3b160b4b3f205af26a60248c8a5e4c30043dba37e13ae4857543baa09ef0bec92a843c1975c99eab90684127608e70bec91522b3935f493a648df84a39171c9abd08cd5aa3931edd0b998f55c8342093b05a38239c859233570b9789e0412660d3305498224c3b7a5c510ba98fc9285930c010f6e857543baa090d04f75d3267aae41a1049d82d1cd19258c98b028773ad19333572464c58144f020bcf0ee6896b4601e17ceafa4c302cee92160538a45dd262cf20c010f6e9c5246fc26d490aea8775413de090d31a4c270c128e0b47124e85d1ada9341a1049d8329c11ce278122a4c24cc1a6639df2e285a5263e1a5bf10b865c5263b9e414938b082f3a82931dcd1aeb8a5d412e20a88a724c5cec433a276cab24c30043dba1de905f485fa43fd208370b478353c119e0b810fc0822f4197a0af70502825a49c124b8923c490124c092299d0b028df842e1d60498b0294942809317e127c48a674141616cea7c4c5f846e22299d249885b3a8f1334d52bd087feab713539104c05ae263f4615f8a5c4c2d84b11264890b6794944141659110b028223c85120b950bb282d945742093b0ffd87e1c184e0b67041c87fd45f961e890b998c4542d92179d066e8789c187617070573827e43ce615a91c65875b285135c891d2f8561ab9130a45164a8304c17625b61041959226138648890bca9c222b1130d112bd0876ea91133c9d041c5c2262fb21e050b0285c3c6fc20b8f2e289488483421e270493824ec1876163b0fc38239c18ce0ae705dd8219cf6a20d333684cbd84ea114d09abb88bfcaea131e890b998318c58aa15c50469831243b5215a90f398218c1aa21f1d0566877d4c9014e098f4a9eac42c4a088f220482e3c13863c9d041c85e5418aa4208b104cf7844b394209ae28906843c4e093b061d8561c3f0e0ae71316510263b9a37e10bf08cfbc2e1e0b512360980262c0a6270a004c2a941a1d7ff18f8685c34afe209210afe99402afe30c0125f8830e412c20b40adf8c30049be21edca5f8c7b74dbe21f0d0b86830e43e6a5df18ec1876f2dbe336270f6e537c614ea3c56baf8c30043dba555118cb829d42cea3b570f86527c619a64b80b8f8c78ec1276245f15d0858544b055ef18b6e82ccc2f861fc30ad98577c141e0a0b364856bc610761e3b0b9d830ec12761f3b0bb387b9c154e278121b8533c61912269f0fa2553c617da1e0f2278d08c410bd78f18edc96a44123168f1868a82494184a0af910328316281e30a63189b5fdc618021edd044c87c64fd4177718592940c2aee3176b047587c2c2d16170b04e582b2c6a3d73718f1d94dc63ff60ca730b850dc6126638970699575c618420944b6b8c7ffc84a216debab8c7b742e661e73044982a742c6648d11d66525c63d12176906b485b22c2e31639138f878e2fce31e8905738579c18761f3b0f1387dec19ba7611056e569c63c761ffb06538ef1c6a2e31cab138c7f946e294271aad8824ec2c8e1ee73dd8961c42d86089922688bc7c3c7158718f6e876f43e4e08a7061d858ec3d0e17872bd882f1411aa176514aa55ec62e660b95060a8de9af763173305ac82b4c118617c505c3830ec17f61767041c858cc11261f851372556c63dba15870fc38329c89a274d0b4d8c200418024eb105a082c841ab209810be2829c451ed4eb1840085d04c3a209810af88f75af5630af7059285b3ad5631e53058152ac63e3a08dd12658a792c5631edd0b99830cc11a60ad31224879cc1a461dbcb258c2f6c2be544b1860087e8410c21fc4b458c5f142b8a0c33051982e5410722f1f052257cc62e660b95060a89d9c128957318fd082d02ce63173304878583c3ce55b31ab1087a22d66335cb0bef52cc63dea35ef1d7754cc6100216dd0f668b7bca1a223ef137787bd2ea63089d2ba8834a2ca631e890b9987e7410ba6d510f39524c68262) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd270f738b00419ba6841198b50f163c760b4706539b7c49dc23316bae2cdc44f0f155c58b6e88194a3a20af8bce2ce5dc3c7159c58ffd8329c60466df11cbb547162d3a1ea8b0e2d1be4101608550b2a835542eaa2c0105858782c1a162df9057385b9c3dce0c3b0b1d824ec17f609470f3385e1c3d8e1e3b0653946142d9a0a050ee69a514859240c5041b93284136d40c5b03c93d141a9e4ca10b4f53d1669aa474505929a9042fed4745b9a294d1492623711265085fdae68b4ca104cf54d16e0f269a90f6e932842fee595104b483224a6e20cf10b2c87f1471c61fd8b4a2c30043dba0b612bc2929143bd21fe9041b85a3c1a9e08cf0b679eac415ee09692e4496444111d4a45840085a24988a0cb10558829dc2aee64850fbb53116c0f244453c228cd7c133d444599af85a7af08b335f0bd79c114908b0b250bfb5c116926217f704b497e12808b0b1d3e288a292bf0b080124a882604c6d261a8abc2c30043dba15d50eea85f54156e15af050f8347c3e7a1f1f04f78783417ee0bd90592825a4d3525911054482cbc176261510ac982512a30b16dd059998a1413c615e304d9855dc17be15d30b6d87c2c2e1609cb05028d194f0f237110f0758a16100216893c42832c415620a770fbb82814c90b0bd72242c25a4a7b178858b6e82cccb60a17c30fe1856cc2bbe176306ad87c2c2e1609cb05028d194141e0b251b889c6e2b60b08053e8282bbc13ee096905929bee4d9717d05b3fc93014840a6605228282bdc66be17f6a282cb0bc503e4bb92fbc8d19481f24d790f8582fac44d6159b0b4585d6c2dc670f906875981612d24a050b678cd7cdeb21d9ea502c2c949262522938dc9d182840b1f1f05fb9701612d26c0585929a382980b0c010f6e9c0142baa1dd505ea933e413de17cd2d7c5c016fff234d52cfc993e42fed7ff984b49a284cdf26f590ecf82c94a57167f985b0927e4cbf237110bf085f342e16158b1db58886cd1421f0b0ec585b6c3f36338f26f4597e6d3f217f71a6a967e6105a5300b4fcdc5e46f8149f9860087b742baa1dd50f8f933e413de37c11a0d8d11ca9f156f98fe690b22cdf317cd352051be610624878bd7ccf72ce3b15af986058b0bc503e4bb905a897de4119a34650651889ac9af14cf984169aa82e9f3092305dc553e6588e2546b27cd2ee489f32c2f140f97de468ca5ba10f985c3e62dba0aa31f3585cf281f3164b0af5935e2bef308010b6e8272c2b961dcb0f858322c2d1615eb06ad827ac17361ef523dc8b43415c60a030f50821d29af309f5263c87bd2aaf3176b067587c2c1316159b0fad8a83a92f31665179e5c5e62e16158b0f858762c1ab61f9b21605b9e62ef2098106608e89aacf34db918f78b7728cf316dd059985f0c3f860a771dfd5c9e6141638aaa93cc2594442162798bf287a743d517c79ab60827bab8f31dbd363cc7c7491a14c79840087cc4a6321730b23cc252c88f31dcb2a605e1e62db609db0f85968a290f3172533dc5c1e62d1e53010bd7581e63e3e16cf0ecf8cd7ca6c16fb98bb592d84dd7177b9ad988cd7aaf73082d38b059ee62f9a54b8a3dcd2cc42db97bb984008268418b16bb985e0856e29773170b0ac587c2c3b1615eb06ad87e6c564d6db9841682e3a9b7331ef3cdc87c2c2c963fb71c2f5e6e613967228acdcc7f34171d69b9a4f88e71a93731fa90b645c6e62eb608db0b458762c15960b4b255c5bae62ed608eb067587c2c2d16098b0b8582b2c1a964ab986449c4e4151152b9a91487c2c2b360c0b2e5cd5f2485816cb98b4482ccc134a303caa5cd5924b1724838a25cc329c11ce30d6ac5cc5a2416661ea504d282cdc2b5e096f0bb787624171209f70502825a4fc720aef050582c943b2a176b0475833ac3e16168b04c585c2c15960d4b1b888f45c151271393e548773412765e990bd75c4e610021f310b9885b0449097e39a5ec85ebc3b9a17e11eab90684127608e713c0834cc12661edd261c87b3c2c0a0ad30b2c876f413fa4888a61cc7b742da60ad31c7a876f4177a229eac1cc300410425d70a41cc20042d1243d9065882ac4156e0a770abb82f5c18160a0504b494f643eee73d904db92f6675da5958b9ecc77346e3d53d985929a6a43e1143d9b42c82a542d2a1e952b6c8783c17ee58190bfb87734400d59d9b8ec9a76612761e3b378c5c7662c8e0d271d90833743d121733122f8ae842fe63682ab6cc2c942c4a6959396c8347c17be755905575cb6618021edd326c857543baa0a1f0f8f9bd6413de63492b6059366d1b215df37ac926843b3d68d9b06c93c642d3e1dcd1ad358366deb24e493b8c9d5642e5d6f59840085a243b9a281f1bf08b0bc6bae29750f9882624608209c929988cd1c154209810f688fe9c111575599eab906844f024559849d8239cc8b1595999af92562d2b30b612d2c52566d88224dd04e187c342e1a093b069387b9c76420cdd120a85d9c18761f272df8569662fc262590f8f827bcc69242c8b12cd37a4f952093b28f48329c11ce172f13c0991661a6609333c2cc2a4cb0b3089314aa5a1662dba0b33214c8278c2bc61de3068f8783c140a096938cc82d846e2217e10b858222c133e1f0b064585b6c193617d305ef9b104138624dd2620824ec2e1a085f069382ad410da169d066e5c666dd327ca90ee6824ec133e5e998f1d98682dd3352290f859ea6417be17d32d148276af5334e49254c9c684133d4a999eab89e048462300f042f50a662dba0b332d8c85f0c3f860a1f05078281412d26719244c97c642d3d48998ee68238c2eb62efd0b458e2a44ff95f19a78c97bc2de33335f1daf53c669c927719926e8cd7ce391671985b085f84e2c2169ead8cdefa417ee0a05060598c62a63309c11a0f58c6690326419068797fa49c92335f0bfb877346fc2281f0b7b8f55c8d820b510b0289e04793a3227065197064d432170b0ac58886c3e161d8b0af587e6c75556a198400830041302174105a0821843fca0bf8ae0cc300416420b4106108596410716419ac0c85fdc3b9a) (ReplayFast.packedGroup 6 0xc65057385b9c3dce09e70af387f5410921f0f0b2c830ec2c76093b059d87cec16525875046387c1c3c0e1f7b0b64834e4113a62710afc82f443c9a0b4d0bd182d042f1a1fc130da561d62e66083b0f1d830ec12760c470f738b00471055fb5bbda8773449be1df6bbdad9ed4af6b1dcd2b9259ed6100216890ee692e94e2f26db521da5ced63b9a4ba538bc90ed668ca37c13f6a972e2db6b0cb1055899212eb6b08011f6585b72cb6b08490b328d49af36b085304ed8574ad36b17330f73879cc2eca2626b0dac7b743ff673711700891dadd6b0991049853ad62e661f630b11823ccca6256310f3985b9462f94ab58ff28596492a952b5bd18857cac56b572504a18575af96b0bd70f769871475ea3346ba5ac789c1a4e0c3b049d87c9c15ce08e711b7522d62dba173d0ba18957c2b3540b58acd82e6c3f361f0b0b458762c2c961dcb0ac5934d2f66b2a352d9ace7842c956b35b3528c172966b57e532ca5ccd6ea6a169ea99ac5ebc2fc209f6a19ac281479c17d358fcd8762c6cee4650a69adce5479c175358f768283aaa6b1e170beb978d412761e3b0ffd8329c66be6df135209e71416aa5818af1ac2dec3dce2d41160096062ac6b43a1049d82d1c194e6df10b8687c3414ea40e4a91ac58142cb262710b8387c1c1876163b05fd8229cdbe21638a21ad93442c7178358ae68fedccbc96835abe298712906b093b3ef09f2a2a06b291526ca580d6910240358faa92804fbc15fd58400825a47a2e22f7054455f563be228bcb3eaccd7c804947d58f858322c1196088b1e8b52f56c7aa2d40b9eac270cd372335eb1eac55ec16f61f7b061d824ec3e76176706538579c67ed45d58f9182e32f3ab093b2ceac78ecb38969d58b858562c3e161d8b0b6d87e6c432d7ed58acd87e6c3e161d8b0ac5903e2adab0b3305599e3528dab0d5b046d87c2c3b16170b04e582d2c538162d5a9149bee4e6a21f0b13868272c192a7a291d6559356100216a11c0e5e35616660cb3292a5a3566a2e0b59386acb8b4128950d585d187f14fee2625505c357d568ab24d94b7aac7b2410e27c550b848251419e23094bdaac78743f915b558f6e85ccc172a1765159696552c6ab1dbd0549960e2faab169d2eaac7bc43d516d558ff285964b2aa093b05bd8b5045cbe4954acaac329cdcaa5a70a4aac5ccc2c0e08870b2387b9c1a726025046a5b95618021edd0edd87fec3f0e08390610822641a221dbd0569912c2a4ab0c0b3fca589561876425585fd820e2f8ab70810600571564a020bfab62ac57e416a20ca31a558f382c8ab1edd0b9982b4c11a61dbd363c879cae0ab4f95151a54156127660558f4482decf8297f95a7ca8a8d4df2b1eed37ac53e562b360b9b0fcd87c2c2d161d8b0b258772c2b1654c0b9caded043e6153958f4485cccfbc2759538ec57656139e1fcf26cadf78483417595850e82b72ab2b082d0f4f5965687ca51951b8885c2c3e16164b06ad99192a32b16dd049182144af920ce30f9885ff42c96173d0f85831f4155637d5170e824e2952b1edd0b9982f8c2fc61fe3040987ecc10e617cd060599252a92b37112a6059256922a0b6d3b8a85f7c164a6f151da58566c3f361f0b0ec58e85ca4516f15a4988dc449409771585858307417da159f062f85f84deb24b158bc18a8d42c66159b0fcd85d9c3ece1f0b0ec5830ec2c7608cb0ac5820ec170e098734d852456ac2a159f0bf097854128676150bef57856ec2a17df0af692812ec2b5a150f44558563d126c15360285f7cb42b0b0b0f1985d9c11ce0c3b049d855ecf82b0d273ef08ad02d82b1783200a85f7c164a3b4b0acd87e6c3e161d8b0ac58dc44a4520aed26725005616161e330bb39e69419cd4fe598f78dc449b7157e58acd82e6c3f361f0b0b458762c2c961dcb0ac58dc4470bd43e58f55826ac3e160c8b0b858792c6e227e40b2f2c248c10a24ee524f28350cacf149e5ae7287c2c2b363b4b196a9fd9490ca0be538d253b9610021f150692973943e16170b05558566c769672291bb38d59c2e426e79049c573962c965e653fb25339618be6461063a87f1c72da170cbc72c30043dba15d50eea82fbc2c3e4cf904f750396166a1dbcbfb2c200416621f310b909b88419820ac13ab287c2c3d560c1b06ad9d3e446be0ce3049c829342d560c8d0ec58206aeacb0aab0ff5824e4e9f209ab05d58322c3b160b5b0b0d8338c46be0a4d0646579961002164b0f558356c4b3a0b31067187d442ef26e2106609d3e2e4cb3b4b0acd9e284e9426c64be32c7f34b8cb6a412cec5b1963e16176b3a32c2f9490ca1d94b232c248c10a20ce3289082cc2d0cb098b0b15521962d12166504248568c11a20b31065c826e465162e69067155e963e161d8b0b258562c85495ba586328a782d74b16ed393c52e9613961dcb0f8585a2c1ab60b9b1da590b02db4b16dd0bde831f43f7155a58b6e831f43f7a0984bcd2c30ec1676083b0ba39ba92e34b55790eca54696100238410b98883043ea25540b752c2f348bc14ea59d3e9da9671fa0c0b216059a962e2a270ca352c577c74ce0a0b04a18d69a954b0c010630879843e9962a58b029fa42854b37c12f925f2963fc24460ae52c250cd94b16ed30e2532963ffe1f5f066f821dc5a6a082ebc52c7ffc6582082eb452cdf0468ca54c0b852c24ec2f9a71d8b052c5c2c884940a58ece85f346c415f258f98943042e614f2585b095902ee4b1765166a55c962eae0ad7157751c963e1a170d0b1c878e412c2092105a054c963dba083b0b9d8e71c18761f3b04a382a9c632e1f0d0b8682cd413061dbcb492c30ec16761f270ba399542c24b16cd271282c2c3b9a64250ecf538963b9a3d57101b93094c84a1d9f13c08f03cf10217f6b912c5b7416560bdb1d4a8316412062266b612c264449914c258f2a82a94c0f2642584f685fda884b1dcb1a32991e2b04b2f0d15075a0962eda1ff6a412c5994109208d11d4a58096d7122882a012c7f34f9524501049d82d1c194e75f0abe2c7f34cf8b1e8921e2824ec16f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d5d8b9987ffc3b860c73053987d5c2cee094f0ab78307c13be08df04029097410d21f5504aa82d54fbc2160f049d878ec168e725d059292b82e4bb625d0bc19ba92c4bb639d2570509762c1e785d3a2e9517413867f9cba2ec2c2ca8bb1ddf322ec2c9488bb096931ce5e1762f06685cac2ec23b4652d685d84b494174164a605ca82edbe74c0bb1ddf05859fe76b662439d37525be7613da3b4b0acd87e6c3e161d8b04658562c6e220a89053898da2a73b26170fcd58e7614166e6ca1ced4154168d7d9d8f4485ccce33a0a1d0b0e87edc189e0bef2390966762eba1f5505ae52676ec3a1e26b8cec5b74ad3a0b3d04d78207c3c3e1df705029da76164a512cab4edca7415d20c3705478263cd53b60352f369c582e53b689d0b5285a5c3e6e15af04fb962743eaa7de1049d878ec168e0ca7383c5627613da61c4b44ed2c74172e0ab70f5b82ebc143e0d1f338e9e39485921f55148a9f782ce3b0b6105fb82c94140a09693b3652c76fa3a0825059282bdc2bee5534be8ed647415ae0b770467823bcfcda403530e2827b43c1d591db50e87a5c2e6e1d6f308e54476823a0800b08ec2014cc39411d85769a6a492623d171b889dbd2ec3b0c3b041d8cd7acc3b15f704b49b9b2f43b083b0f9394c02d43b08052a0e8345c106e0a3706a793074c38a09ed29365307610d26e6d057b5507697da581d0458879dcae59581dbf36820043e0217572f3690684bd42093b05a38771c2f8e0c2706539dc04145a5a6d15b39afb6e25a6c4ca5f6d8fb4182e4035274658fb68bda1e772af687d54fbc2093b0f1d91112abdb61c504f68283a8bdb59ed045895cb2b3db6f6d069a94bb43eaa1f6916a09f7842af61f7b049d830ec3e761e3b053d82d1c3b8e17c706538789c2bce4a6ca976c30048742661130e2880dc12760a7b05a38771c2f8e0c2706538259ca1027c6d145287674995a1fa105a087f04bd596f6d860087a243dba403521d099844c38a2037049d8cc5c168e1dc706138329c3b3a0c750516906b412da1fa105a0828843f821e0d0f81876f42efa6c81044e820242d917e6db41a979b616aa5960b736c27b4dde94e6d861d8231aecdb09ed249897e12ccdb0b1d069a85e32f4db1d9d3aa8569b63dba0c752370529b61802542d0b99549b617ee0af724409a0d2f8db0c010f4487b742e66082105a0859d43f4217a120d6834d4163a508139d6858b4e5021f7d0ede85c0cd75a085d0b64830a416e26c810eb98764ad75b3621291082b32e75b1e890f6e85ccc3b3a3aa520528a46450a252213f3885df4189a0acd0614877cc2ee27bcd0f3982e54956141ad998b87674d1595ead8f6e85ccc67960b1d20228df64fce21e6d056e9b2043efa1e270eb9876f418761e730b81830545be54cad8f6e9a2b4514a50811bec831d43efa2918b456ccc5c145a4b50b856c2db492626f2d277a8243c3c2e472cb796c25a468ca33433a0655cb6e49a09ed0beb51cb616da493139968305c9dea17d6b996d34b41a2e1e9705cb8585ce25a592d2cc6534b69dea15f705fb82bdce25a4c0d2c96c2554d25b2d412496d93d416f5712d85aa98b32a25b08010b6e87ffc19aa1d970bcb832dc2d6e158f0ed7877bc2fde0c1f048f85c04187a6fcd04aa82d545a821df705bd824ec89ea7fccaa16c34d4163a4f0105ae876743f3a28a516cc879cc104209930bb85ff363dde15ed36065bf36af9a1eef0b769b032af9b4dcd05b698f343bed7bcd8f4487d743c4e0c3b0abd85bec937163cd8576857bc3f9a39f319af99f129b9b6c4d0baa879543bee09693566877b42bde28e706a29eb342c0a15cf1f3c89c042c6220430b6d87c2c16560c591d4a5eb3617c230a539665ab36a59a16cd20b45cb369b1a2042a966d3c94af7162cd840085a24c19a1f11044895c943b9a08572746877b414ae20430b6d87c2c2c0a328b0f8b58336100216dd2ea6825a4ddea0ae90f74827a4131e434d31a682d842c0a0b0f0fe68b10ce2c1634d8b028ed8a869b1d8f0b028eea2ba9b0cf7340698714e81a33431a3298714e81a204314738cd0c2db609db0f8585a2c11d6764d0b028fc2c2ded764d8b448fa2c2c0a16f705f2958443b2a1e9d19245c936182e0c370b5b924c42fae0969277a5b136841a09693c268305c186e16b7377a5e136100216dd2cc6833542daa09d50ecb8563cdf1a6c0cafc6c20b4b3b16f8dabc6933d42e4a20deabc6c5a2416661ded0af78214c66861fd30b6d87c2c11360a6d043687bc413e665b4a6c6c5b6c2bb61f0b04c582cac19565bd0acc6d0634e31a57b5042b5c636ddea1d8f0b9c963d2831b0b752d4693a34cdea61c4a746c345c172e57250b6690e84406e51a0ad46c20042d120b330fff877b4fc1a08810b8887c4411220d1705cb858042b125725052b8810c2b9a16db0f6d8276c3e160c8b0b45829ac2dd6171b0f4d8252c12620b612886823cc3e66328b068e87c5cfa1a3bf32c865f4362dba09130b3891214155a1df1049a8a42c3afa27f2ac86c325c901a61f4a486c5ccc604e44f4a886c35545802410dbcea87b9afc1b08010b6e9bbd415d216e90af48263c4de629c3042a835543c162c010f879fbd43dcd420d857b8585c3bee4c0cb606cad747dcd4c0d8b9299032e81b17f70ef687fdac81b17d73ffa510362ea20bf1313c560363ea2328ab406c7734e4f1480d8ff2913d412761ee716008e54affeb17392c7a99bd4c38a17f70ef682fdc3fee28e710219b9842db616cd0f85913d412760b7b0b038221c1a4e1ee70bf3834e458024eb506518568ca5c216f6b8facb40c17ca6a10b0fac7f94956a7ef5ac3a824ecf1e96ef5a49893bd66e225f84bb7ac57c4fed20980b37ac20042dba1fff057485ba4131e084f05278253c3b1e0cf7059289bcc99eb0d553a7acb004a9eb1ee7327ac24ec89eb1e3b3c7accd7cb38958f5840085b743ffe0b75047997ed415d216e9048b87f5c131e084f05278253c180216890f4487734776e0b0f067b82c944de617e115498fc4c3fca0d5516008d6fc2cca) (ReplayFast.packedGroup 6 0x1f670671858ec18460be7166a5eb8e2e6617930469830cc3ce61f1d0ad18338c2be60c230b4e8912459aa2d4105f38af0411b978e39e1a972e42f0617cd2faa5c38e18021edd0b9983074c6c61de905f487a3c189e09c3041c82fec100e0c3b059d82b9c19ce50bd049958d8e9042093b0bdd82b1c1a4e1ee70bf39558e18021e8904e187844142254dd0b9c85f34b0c653950f58826c42b621f490524835448cc60a5521d05198ed8c657b106228591489a209d904498571452aa0b87169b9ed42d8c71e8704c3830ec2c761f270fb39915412655863860087a243dba17330ed285e94116e0b413d0e85cec738e0c3b0f9d82b4c3d0e0aa73fb88b8b414894ba3860087a243ffe0a4104648332416ae0c570eeb82a5c16160c1d2410824ec3dce17e72e1185f3487421733052a823cc3ce61f1d31fe53a8e2e661fff32918237c18ee164f0f3787fbc2cbe16df045782a7cb4e209c3049d87b9cc5025c2321919628c614544a38b1c8bc54946158a38f6e8224c2c6615a305698338c184657233fb8822641ab232670ede55c8e3dba1e3905fd85fec1876163b0f9387a9c3b7a0b350efe50c8e2ece0ce7061d82cec3e4e0807108b8c72aca474c23064f87a7c2b6e0b8f04f787ebc3b3e172f2d3882c2c12760b7b0b2387b9c2fce2d410f4485cccb84638a3046a82054182a16c90f3983274c7f95c2386ad92d84af914c23860087a243dba73430b858222c151632c10f858322c2d1617830b25830ac3b964dc30f20825043d6209b10ad885d243e920977047b834dc16160c1d2138953742f9a0a553c215370e3dba79c3055e85af4b50545c38be693572f38717332fa19330c2ebe1eaf0b6785bbcb3aa093b05bd8591c3dce2d4116009f1943bda0a5f12ce82424514672c38b4487a2411aa08150b6487b24d9872ab704245330e16160c1d386187a3c69aa1ffb049d8349cb3725394b861d4d0c14aa1f6905b485f349a855f43860087b742baa1dd505d787c7c16160c1d058682d1c9687093b2ea15cd0e6e227542a9a1ca69c7d4e093b198f9750e1a4e6d438fe694e529a8709c327c15d50e18021e890f6e85ce4786a259d21f2972e4af92164b0f2585e0c3e160c8b04e585eac17b617cb38c187d5414aa1f6905b485f349f061e4104a087ac42b6217490fa4825dc11ee0d37060e95374f0871f0d0b8682cd414ea1dbd0f93830ec3d0e17670b2296164f6a14f838f6e91e0c157a16bd354151e0e180260833ec19160c189e0b810fc09eac466ba088ebec1c30043dba15d50eea82fbc1a1a256d16a05160e925a2d410baf83074a64a75dcb8c1c7b7498064e830f5e826f413ae1777254a53a0e3dba7283055e85af419ae09772d41d5654d5074d5d060e8777ae5070c010f449e20c148216410464833243bae0b0b060e820b4c74229a6bc41d820cee061fb7062782fbcde06175eb041c22dc3d1e0baf0b779bc0e105a0c1d3e9e5dc0ed6060b0b160087c7c2d9e08f720865ac0e100216890b6e9c80c10921ec90bc89b694678248b5067187ff418060c230fe687be415f21f51045c857cc1302169d0ba085ec43f923c670f0e87f5411ba09270b1d82eec198e4a0386a883132e40708d12901c5b742b46260106718300c2f7a173ca601c5a243d121fff046f82b7c16ae0c770b27879bc3fde165f0b6f822bcb3aa093b05bd8591c3dce17e731409f7f410920b290b6482d94921a0a9d31fecb3542b463e5ebefec7a242e661ec90b6482054514608d4b2fec7a24a46a16590ad4858e43f8a286505fd547f63ffe42fd0b6682d8cd37a0b6d0bf685e7cf5fa1d9505f29adf2f5fb176b047587c2c2d16170b056598bf66e225fd4a17ed53f494fa170b04e5921f417ca301caa7ec7ffc105e62a5049d82dec2c0e08870f7385ce49af960fd8fff9eef4153e707d0b66825a4eefb1fff2e5e82db42fda179f2f3e9adf6105e62a5049d82dec2c0e08870f738205cbf7a4d7d869c9a5f2eafb3d17060582b2c2d1608eb0af287652d2fb1e890b9985964a46a6b890be88862c3ce55e7d8b9987ffcb4e2093b0f73969f42c4a28a30457569f6c4fa170b253ec7c2c2ed60c0b14f0589f66e223dad060597f54589a0acb0b45823aca951647d8bb592d84aee1787d8ef887b9475221f08a43ecdc44a349707d84b48302ce2f237112ac0972e2bf7b1e890fb28e54c2d921fa3052e8234c3fe57bbd8605956f2b77b71791be0972e42b360b9b0f8585a2c2c964478aededc5e46f8244f8a6ded7de4503d75bd8bf09bd62ab7b1fff0607916f612d217e137ca566f63b9a6ba4b4dec7ffcb97a41bd0b6f546f62b9a096927f2506f68d7a3b4b05cd85a2c3b9634650fff9be74181d46bd8fff91174181d5abd8f6e9b7c43e1a170d0b1c82cd4bbe142bd9c6882bb466855cbdb05e98a04154a53252b9e8270cf6a20d331c4b87c9c187609473752542f6485a0d32b05ec2b9c3dce0c3b049d8251c3c760ca732a855cf62ece6925067351cf63d1209a9050456cf6867a76dd0f4b85cdc3b5e08053e9e50cf6151e76dcbe9edb4f42bee76dcb69ec7a2483ba76dd056485a943ade08ef289e8202c16167e3d0b77544f6cc7a16ef05059f8f6e53a3b4b05cd85a2c3b96563d9c689be72cc7b09d304e182a94a64a6c41049d8349cebba0b550b0291784bb2a1747059d8339c1a660c1306059df746e22170b054587a2c3e16168b04c5879ac2ed61dcb0b3593772efbb50910637823b4e5225fd504658332c15961f0b064585a2c13960a6b04b5823ac9bbb42a9356e5d776d6ba09470ba387d1c18760b3b0f9d87c9c19ce0c071e535877614167d9ca0eec2094164a1625356e99b74edbb46dd05aa94d82cdbb09c30b7751b76b5ba60a138b056b762eaa5360b56ed837485ba5ea10baf82c2cc14142dd860085bbc125e0b0b29929e784a9bb1edd04a385d1c18760b3b0f938339c1a6650dd991f824cac1bb1f5505aa94d842dde532535ae8251c3e8e0c3b0f9d87c9c180e79c4b5aec3004f43a1f0d0b86830ec2e6a0bfb05a0825842c71)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16710632998ae1512688105425e8ae3ffe09d305058250ca7960ae9048b82c5c3fae0c37064782a3c109e0a4f0f278253c2e9e1f4f23e5821a43f2a0b5516a0875ec2ef60a050ee6858ec16761f070f039fa2a8f970cf70592857b4140a6beca5e5c5814e7973bb7058754f2e2dba0b3322e58278c2bc609b3056b855dc140a1dcd2a055172ed3960a050ee69d7cad3975acb336593b2c83961e5737655072e3ffe50cb06ab9bb2e140a754aa765c7ffc14de50cb0b3759b2e3ffe17b72865821dab5970b250af694b2c12d254caa965c2654f99562cb8644829c452d97ccb84029732ea99609b7042b85ebcdcd954cbac659bfcc3b9a79f3393c5632e2d2e0b37365c87734df7150cb8bfb9352c3eaa095505aa8585c17ae090f0f0b827dc2c1e0af70beb82fdc2bee0a050ee69f294b37a0a250f129692c3ded4d4b8afb9552aea9716ed39da5552e100a694ab2a5c56fc2cfe0bbf063f87efad297161705eb8243c3c2e09f70b0785f5cd94a0b6d39da5392e3cb6168b04355592e3b360c8b0bed89f42f497330304245692e3d1217332dc5828742c3a1e570bdb8213c3bde1e5f06af85d7c1416704b064f8250c101e0b250af69c9e2e09744f5049d8349c101e0b2533c5825a4de2a082d05b696672cf173b4b1b4882c94ac795b8ba2798302cf3e6688b2445821a43f2a2d410ebd85dec2c760b3b0f838781cfd1609b704cf85a7c3b1e1eef0bfb82c94df3a68e0bf45c250ca5161fd70ba7833dc164a15ed0bf08ed8c2cb21739069c9b154c4e1528b8b6e9322c127a15770f0782c948ae54c8bb0059122c8cf215ed05075122e2dda5ff305eb976f2d1170acf20f95222e100216dd3af99dc2c2dd2174f0ec78250c62063a9ebb85d482c136e099f0f779842c16da6d0b0bfb825a42f9a62e105e7859643fca7bf2b685ced2c2b360b9b0fcd87c2c2d161d8b0b258772c2b1617f71a3295252c217720b1da58566c17361f9b0f8585a2c3b161dcb0ac58d1942fee0b251b88948a2e417484536265482e2dba0b3304a19402c127a09e30af1855dca81736670ae985b6c13b635fd0f8585a2c13c260a4a805d002cc01745f30efb5002ecfe615ed2ff9dddc4dfe708010b44832c4156273d8b3f9c2f5cc3e62006bdf9c7a244c865c510f1385c9c18761f3b0f23823541aca0b6538149b342ebe716dd0f1e91a942d3d45f38af68937af3e762b5042b567ce16f6160704438591c72ca4e10b0f9c2db4b94941f38fbb85c7c2bae0bdf0aef8767c99e642f31a328272c3b961f0b0b458356c173662f3951a90b0285e75bbd23208566caf4a1f9aa679c25a4c9e574f384348343cc9e717e13c6a513ce16ea44f5049d82dec15f61647069387b9c2fce2d4133b98793c2e9e0acf0505981cacee716dd05998302ce0e672733039824f413c615e3056b855dc3c1e0b2504b49b50c16da60e105e9515ce62ce16db11449d712d2e71e890b99835941a3208d5248687f94102a0b390b64831e410f20c292e69875cc128a6df1106387a1ae4e716dd0b1e85d5c14ee270d06ad87c2c2e1609cb1a328283c164a371138dc82db4105a5394b839c2f7c2bbe60738b998a28cbf657fb38f8588adabf671e89046a924342dca1fe5040a85b243d920c9d32d9858bc3e2e163705878573c2dee0b2504b4820b4bb2a6f9d2396596ce100216dd04189dccc2f066df12b9282a9c3e76173b3b5987ba413d21fd711c15dace2d126cb304b490acc3eee171f12608f784658208491b888e10285670b2528969bd4cfea56cb38400830042d120d0f05eb877dcf14274a11a3282124708208d10598826443e820d29371093cce3ae2267cbb99c20042dba4a333fe985b5413aa1d97065b85c042e3e1df70b44825a4164a082d29ca8237416da1ded0b4e857bc826608492719823442c961f0b3912504ce2b960c8b064d8214c10d94e338b448212411a27225059887c2c132208cb2768528ce100216890b6e87ba413d209170feb8780416020acf115b8cc0c3e16346504248212c2c963841040882c9490ca3fb2bfe9deb4ccfa6161706879e28417ae3464b3e9dbb4c1a1e78a13a5082f5c10020c010b4487b7410926da1046882d84166209910fa0834a4dc421d71059082d041076173b061d87cec53ca0bfb0553910d2dda708010b4485c443e2215d73a5082cc2f5a708010b44825a496a617110f888575ce9422f46be69d2cd4a3795cd38f4485ccc1a320879063c830a43ae609450f438261c1876163b041d85fec66be2f0abfa9c2c94e4ca62e0b7a9c20042d120cb1055887ddc164a6b5305b68ed9ad6a74553224252d4e1002168904168eb5c16da1ded34a9832c415621f77224282c948aa73b4b1ea487c22b2a76f9d222e5a54e2e7243e52e1196094d4a637110b7085d841116158b1fe08322c3b1608d10fd587e6ca4056a53929a9e484786a164b0f258252c14be1f0b064585a2c2e1609cb0bd582f6c2f960acb317e87c54d60570538b9987ffcf7260b0b04858582c18ee164f0f378597c153e54f50f395ee4e2e661fff2989831dc2c9e1e6f0b2f822bc153e44f519af8270c1422093b041d828ec2e765af104e38599c3dce0c3b0b1d87cec2fea0a0d0bf685d9c3cf6178705538a28c2e660c632e1189674786a5cb90b2587c2c2f560bdb3049876cc112616330ad19480c2f260ad305a8857cc10c6169d05665824e3dba17332486879cc3f2a473d0469858cc3f8a0a9332685ec4e3dba0d19063c85c8cc9a20838a989d044c1a6e088f0f97824bc2e5e0c1d3a89ccd7c1386083b0f1d85cec1876093b0f9d85d9c3dce0aa721b85044ee1c60c9f0adb82e3c3f5e78e3040e82fb4113e17332e1189674786a5cb90b2585e0c3e1609cb041582f6c2f9a5be305ca82d942eca30a32c09c7b7415ce1ee7061d824ec10f61e870bb38329cb2aa7c5505ac876f4152644d10562858cab7c71e8904799c78c15ce15e7061d87cec188e1e270fbd8b50411aa08150b6487b24113a3717046e82344faa971e38b999eb8c3ce608930f8e858cc2b46) (ReplayFast.packedGroup 6 0x4607860087b74baf662fb0aea8775417aa15bd05cb82adc143e78070b669c76412760b470ee69f1e2f00f6dfb30e29001c3dda09ef0fe693b04e3b14007b7fd827bc105a5e20b7fdcb4d42f9a1dcf236097144cc2252210f138249c1876163b050382b9c198e6b5b069c9c2eadbf717830be69c76412760b470f06827bc546a159b05cd87e6c3e16168b0ec58592c3b96158b0f448df0468ca17310f9882d44cc22522104c887d346d423740b17dc30043dba48ab0ef482fa41a2e17cd2a7dc2bdc91f60b8f244485e0cd1f71eed30e2523ee13864888b87dc234c182a1dc4b07dc28544f9540fbadde9298468c95f7b840085a2419620ab1119b55deeb0ba3a8cb3bdc24542df1477b847697f52f6f71679275182d84e0a54b7b8f6e960a42e65537bb2ad830bac6f70ced0edb825a4ada95d7b8b4482ccc2d2e0b370b47856bc12de1d8904599beec2f5e08310ee694cd4100209f704b487bb4c38a587b0b218a8d42c4a159b0fcd878bc3e161d8b0b2582c6c2d360cdb0ac590cd43e620b13197a826043ea254ab0f67561eec38a2a350acd87e6c3e161d8b0b258232c2b164ab8b7dddd44c80494fbbbd1d82d84aa7653bb04d7856bc15de40db0bd78a694b3b153bba4dd85c7c159e15d70fbb87c7c2bbe0bdf05028837c3b3e1dcd169a9a6eecab6162ea4ddc200414166ebb0f408263c81b620df0ec75baee2dba7abb049e8347c81b646bb906f8267af57716dd315d858f4143e40db106f85a7ac5777b3b256d95cecde7664bb0f77828143b9a5640b25dd036c917617f7050299e2ad1770b2537ce522eec84a61c4b85dc7a242cb21fe531389ae242fa276e8b79dc2004190240db042b55cee10021681206d826daf6770b75060087b7441be15d50eea820b4e33a71d90bc1824ec168e1e0cba9dd14441511553b860087b741a820ae90ef482fa42d1e158f0b679036c14160b8f3d589b6e4fa3a71d90bc1824ec3ff60838bd1ddc8ec2b1e16cf206d9936ae477623b04c79136ac47762db256d82814f076171f0aeb87ddc2bbe0aef2b2d8767af0770a0b2d6d825a4164a46db206d85a7c10ae09b704cf85ebc87b60bcf2ded9a3842f0670a539b856f6e2d9a7ca9049d98f6c2f067370b1edd8494c38943dbb76d85b34f9523d57049d87fecb8a20b27059d9a76c9c4a61c4b4edc5e0c76961e390acd8845c3e16172f0bb596e92ddb762e13a509e284db42539d1da551b6e56ba45f30f7756b6e3bee40db0bfb52b6e19aa09ef206d87c7ac5b70b753c729f192f9b70a05266d85b34b6794cdbab928bd1cb66a3b4ab26dd66e4f5f144db840087a04159e40db3e328763ae1b755eb0ec75436e3b1e60dbaaf59036e16ea7a2abfadc7d4c6c3e0933169b87f1aeeb708010b449f4d4191216f104f88887ad6b7173321ad87e8c3ce61f1d22ea50d6e3d1208cd0ba685f4459ae16c904a885e32cab7415b0552900243eee15d705ef8577c140a1dcd2bf55056e8cb61f770aeb8577cecb54e5b978a878e2ecb70a052b2dc773499e60d0ea32dc7ffc9f3608690fca9d16c3ebe0cdf06ab821dc140a1dcd060785f84dbd5745b84748b50416d21d7b05bd858ec1276178705438329cc54a27812bd55fe6e18165229157a9bd629f3708010b44820c48fd60b0b26cd87c442eae0ad739cdc7734ae4a2a350acd87c2c2c9643350b0b5366ead360a77050287734e66a0a0f0bf0825a4fd36419b05f698b543f3d419bb16a9ba6afd371e952e1189c32dd371f9f274ddd2d42f9a5090ab4dc5b741666451b04f18578c3bc61577314d87bb43c1d629b8f0785f84ee3654f130e285e0c2cb21fe53eb59626c2da644f0ac4dc24cc2ece0ce7061d82cec190e0b87040398b44107215850b825dc6e2c4a54ab055759c6efad64e2b05b285d9412760b7b0b038221c3dce16c9069c879ccc4e215f90469857442b5250d4a28dc20042d125e1b065882ac4fc36511b85eb8cd1c75ea6ff2bf0dc7bb417ad5e1b84029186adc377d350438885daec3709530fa25586e184a62cb23285186e3b9a57eb310d82db42f9a5c513a5a9a092c437441b1be085c2c2b161f0b0ec58356c3f360c0b31795106e803615951a328772c2d160a8b05cd8a8d49b79401baff59c154c3895feb85f687fdce0aa7ed53b5255fae2fc20969292a51fae3ffe1f5f066f8355c10ee0a050ee687ffc181e17e104b49b7ae816a2a353dde5d7ae2e721e98aaf5c20042dba1fff057485ba43dd209e90af48245c162e1fd7061b82a3c131e084f05278253c3e9e0acf05859baac2f060aa5040294eace9d562eb8f448312416ca0a093e355b3ae3c76255331525d3ae10621dcd3c75913ae12d20cf6bc75d2eac161e486b287593aac9ed550eba07587f94fad540eb85ca85ccc19ee162525b553dae2e661fe5067b905ac16da7d6b04329c2ac96d71f0f271585d9412761ee718515f5ae180208d51acf8311c2c8e0c3b049d820ec190e0b873152938ac2e0a0c212b988e47a82d70c012d78971ac11aa45511acf8311c2c8e0c21061d824ec16820c8705c3938acaf561ff13e35c5c14723d5c6b843287bb4e1561f0f2715824ec3dce17333b158a28c3e1d486b8fca8b50416d21d7b05bd858ec12761787054398a94af570c012715859642e0a15c50fd08b1529757330327559e6aaa75716050587877349d5665aaaed5cb90c3e161eab0edc8798c4af165ab867b825a4935579abb4d59fecc2c9569abbf5585a229357168919818b90c3e16164b3f55c7cc470823eacb755c2014ed554eab8bf0833daed5750ab05528773491560b6d067b92f2c2fc2083104b49cf2c9956762b3a55572ae5cbe58ab36aa532ae2c4a74ab8f87952aedaaa16590ff28b97cb15727811d2a92552915717cd36a45c2ae2ce2662aa855c21a43f2a0a5504aa82d5411d22d410fb48b7e419ee157b05bd87dec3b9a17e1061d824ec3e76087b05fd85d9c3c760ca70af387bb43dba21ef13c0904ac2c4a1f0f3ce296554f8aa68d4a095d78ac77b20b0eaf15dd8ac3e1e4e2b8b2c96552ec57))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ded057b87e3c857a6e6ca45bc5a543d2a7ab1060e82e3ceb7a0af6af9bdccdc1016175505858b0042d9e0ae7206d830ec171e0bfb249b5ccdea26e16cf05059036c171e0a05344e954dc164a0af6aa9bced2c1736168b0ee58d194df3a0af6a49bda2742f060838a89bc274c140a6837381b82e3c13864d95049d87fec3f0e08e7041c828e41a66093305aa85e542c0a1e052910971443c4e0927061d858ec18ce0ae705dd8219cda116837847482414a9f570378ee68b4d42e1e16052303821a4dfaf43e7057b53f5e18021e890b99820c4d72e0b11064882a442d221e91050b82c5c132e1797046b856042f02164904a49a15c10d21f95052a82d543c2e7757366b8315cf3ce2d35044b96b5c1a2229a7049d82b1c138e1ee72e6b56b5e2e6609bb0add830ec2c7616c705738331cb9af284b38335b35e16ea66e7346b9659c81ce1625044398aa4152d68d7b620824ec158e09c70f7385cccdaae62a73da89e49c3ce577578b998773418ae09c32cab9b10412760ac704e387b9cdaae7b5106999e49ce0cd6d578bb38339c18760b3b0f938201c2e8e5abcacabc7b74b2ce1625054b920841276088705638271c3dce17e73004999b4f4da6c63222b85d9c3ece0c3b0b1d859ec170e1f27063d91cf4c8aa1f710fe28fe5413b270d4a22bded441a664f271c4b5a15edf2e0c57291090e8412760ca726549e29c758d6f978ee68b4d4112e4de73e1385b9c2c761f0730045ae5e8fce7d0728cb9aa5c166e0c8f04d7825bc9c9216050f6799f542f5e1dcd299a827dc12d23c35151a9a3eaa32f08010b448220419021f110bab939242c2e469733ea8215a8d2f1dcd219a9ecd4ae496a97b68b9525c17ae7c9725ec85fda852f376d1d905f25e3b9a0a0f0efb8b4d42c0a16f6aa4bc20042d120969268b82dd43b9a17e13f8b85a0419620ab135b35fc5e2dba0b33298b858f42f8608230aee87f742c0a0c2f374d8c1741a2a4b66a98bc20042dba43e7056a85b547b7d6d17a5ec9c36a9a2f551725ec87bbaaa2f4bd9137a826dc2d3e7c173e54824ec7aae5c510473932a44f021e273a5a824ccafce0c3b044f9e204f7d20be505739ebf416c61d9525bd831942e5d7c1786059708cb04a17832bf39805c6e22259d274d8252c113e78810b4582b2cbfa960178b8582a2c3e16168b0b2585dac3b967464abf3c5894beaa172ea3f3cb504fbc21f7b049d87cec194e08e70af39f79a87cf1dcd32795f79e728227811dc75b79e8cb616f6a6f3de79c80124ca9049d8785c9b2979e78bf0825a4154a56e705aa93b9cfdce08d73b735fb9e816a2a35060596ef29dcf0a173b73ce5048acd56e7b1d0932a2cdcf0aa504e1912e41a66093b0bb38339c110e0c3b059d87c9c100e1747249087b748742086905aa9039c3e1a170d0b1c878e43b0615fd0ede5039eb2ce1e950b129802497460896bbb3c20042d1208b1065882ac4142e6b67853b9f2d296cf09690bf0833b44b3a522904a587c2c2d16170b04e582b2cea756567b70d8a8d28acf2d413e835e59e2fae335eacb3c2d84d2cf0c010f4487ffca18e0c91054885a443d2208c9058b85e5c16ae17810b248252416161fcd0f0b8270c2e6666c734138304cef4e50670f938329c1876093b046385d9c3dce09330fa99c19ec54e1e72a833de9b418ea1d9d0f639011c2c7616e714fb5de9e2cae08ed06059ca448ef67afd04658332c3e160c8b04e5829ac12d679a705aa85814a44243a127939e29cb90179a78f6e85ccca24e167927939729cf14e3ac7049d82b1c3dce081721d087e54c54e1e730fce88a443e9a1dbd0efa833f43f1962a78b9982dcc3ae6084cae53c7b1c138e163b049d85b9c850e42a9054b5e29e3dba173334939e49c3b7a1713059a833f43ce61f8d273682b9a9e4f1733063187c9c114e0ca7061d858ec127608c70bb387b1c14ce1ee704999a49cf24e08630f398233416e61df50bc65e49e2e660bf332635a49e3dba0a75054182332a24f08973f139b89c114d7e27bb1385b9cdc4f163b0f83989c2ec4f1edd0b999f09c3f2a38971d63824ec110e09c704fc8a12c12b23f16be13c5ccca442378314258249c3ce6163b05b9875cc198e084cb413d12e41a66093b0bb387d9c110e0ac704e387b9c2fce0c3b0b1d87c9c18f609873e2a9e9b42cae08ed0605825a487420a5505aa991543dba17330fca82954a38e08971425827e43ce609592e3c5471e3dba3f950ede82cd43f1a16fd05f2825149a120a96b363c5ccc898e1f2704538329c1876163b049d85d9c3d8e1ee70499834ccdf021f130f399931e3be60ccca263d99b4118e0ac7061d824ec15ce7786a863c5ccc3ffe674705858242c2c161e6f0f39928043dcd67478f4485ccca70e478733c39ee1c2f4a1daf0f2482ecc3f9a1edd336e8cd7c3c220a11041d85cec738e0c3b0f9d821ec3d0e09470bb382a9c1a660c1334239f154b48e0cd30ede87bf418ea56c0ad23c31bc11da7291317e8232c19961f0b0645829ac12d658472268824bc1a8a16713c23ca42c57f95847ac3195a02d08f1edd0649876f413060d352b605011e12661767061d8571c3f8e3c54bbc3ceb1c5dee44b8b3c3c2a3cea2547878afb9ee1e970e5b8796a09280416f54b878fe68ebb466bd53878fff879bcea2543878f1d8d654be0d5d878f4485ccc11aa0b6506b285d942d920d390f3985f444d9549878fff956f4153d5187a06d9596ac30f1dcd26795061e12761ee7314057a1e3ffe0a9f206d85b7aed0f1edd0b9987c9c15ce5e80bd43c7a242dce15e70b1d87cec3df61f7b24dc50a1e194a44b925bd8eb1ad90f0a6b14859c2aae90f095525ea5521ee15a7d9cb243c5b7416664fbb04e99f41c127a0d3d0f5982b5c2aee6307235d57c1e3dba1733041d85cec738e0c3b0f9d82b4c11a617670553876f4614e1e72b183c773499e61e0ebe83c20042dba5e072b038335415aa16d50ac782014bf1a1eef15ae877dc12d217e113df85e0c557d5e0785748323c131e20df386d5581e100a4606b303c353ca6f5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd552f3b5027e3c765a1ebf8fc5cdc151e1daf3d7753c7e100216890fff82204190217110f888305c3d2e0d57323796904c90e0aa50aeb9f36c2c2d4d1f8bfc82d542eaa1e550fff9847c9c3e08b1050b85cdcbcee0876b08fc7ffc16220c170f4b95ee41aad4e1f8fff9287c162e0c370547979dc149d5a1f85a38329ce9dd4a1f8fff9707c2f2e16b70ed795ee42fdd5c1f8f4487ffcbfde0b490ba4831dcb03e79c1047b5607e13a6569d1da582e6c2d161dcb1a329a2ec2fad5fef8f4487b743ffe6bef3df782324ac6a0b56bdf7c7ffcf5de0c0eb5f7c7ffc12d25def36f78565c3cde6faf0b77577be164a6d6eb6f7c7ffccbde7aef2e5e85b7acbdf0c010f4487ffc19220a910b4887a4416ae68570eeb507be16f6177b2f77c24ec16760ca718119b7c4422d66ef8fd587be28ddf4e5b0f935ebbe91de0c9f347787f34d19e1e270693830ec1276083b0f9382d1ce9df6df1253b87c343caa75e90f9a8b8dad1df082d2637523bed6de60ef0fd7543be3e4a5966b077dbdbc2dde15f705929cdbadedf09d3055296dbc2d2a7b6f3a3792482f6df79af0afb56dbeb2ce6082b5b7c302c2f9a636eb9b7d89bcb45d536f8bc19f53ac6df656f26b79f5be164a096936b7dbe74dcd94d6fa6a782a94e4dd556fb1379e6bacadf596f04aa911bc2fed596fa9d085fdad2df0c010f6e87ffc2baa1dd505d782fbc3fde09ef060582fdc12d2082d353787c7cd176719cb537c2c2ca06a56c0b937db5dca4df0b0b27eb589bec75e09693a37820b4da7a4c6fa4ce9a33ae8df586f2a37c20b4d539646f84aa911be16aa69d93067561be3ade506f0b7782a94ff5d506f85929bb6c2d9a6b4ebfd7c5bbc16166fafb041828443c22335f2cb3820b410761625061d824bc128e5862a9d7c5734f9a563af84778357cdb5e0b5529d05b6beeb5e2d4129d05d6be16f6093b0f1d8329ca2ed79afad1782094152a16250592974bccd5e08ef06af828bc17be1605058594cbcc90d66af8b9998abc2ce662cf0baf87cbc16164b43241058abe995e1d6f0aef82c2ca65e48aaa657c7a242e664b2f05d285e943f4a0d4904e785bbc125e66dd0b0282c2c90421659049d8221c2bf2472f05089820a8e5f2a550bd1830ecfee24254a597d353c16165876a997c2d545a820b7b25008b6daba5f0c0105d782fbc1a3e08412c648773c165e1f1f0ff285964161609c322b39181cfb6e157b05bd82da41876093b162a85d9c2f0a0d32ad17c30043dba4dcf0aea87754175e0bef068f96324c79e0b6105028302cef9e1725241787c7c16164606a417c274c93762c01057385f34e33a0c3b0bc18251c3c1977cf96a0855ec1876094729e787c7c2f9a719d0bc187832a79f1fcd2b6058f3ef1ca2d410abd830ec128e56f8a6e7d7b3c11de0d5f0517858149d9e59cf99af878ec12760b7b0f738b50458027ecf8fe691402bd9f40cf216798d3a9d9f57b904aa8b50416f6093b3d67c78ec194e6df129b852b3e8ca20871194654b3e2c0a0c2eb167c58143f9d42cf99af820ec3c760c3b049d8789c3dce1fcd30679a33c58027ca8b467c7a242e660a1d0b0e96672c19f1f553ef05033e3d120ac90eb798d3c16c20a0504b487f34d69e16ef055294d3ad69f09d305059be74e539534fa86385bbac69f0a0504169b4f2fa9f654f05b6827b49a9f17df0f8f8777cdaed654fa747821a412aa0b5516a082dec2ef6093b059d878ec194e7b8f0f729213c7696518f2ffb8566c3b360b9b0bcd87e6c3e160c8b0b458262c3b1608cb0bb582c6c16d61dcb0b358346c2b161d95068296bda909f17df0f8f8777c3b3e6d770ef68cd7c14be30233d7e8845c3b2a0c650f575ee3efb1e3b4b0bef87c7c3bbe1d9f0b178cd7ca6e17d8f8acd8766c17361f9b0f858322c2d161d8b0b258232c14961dcb0ac59863aa31f5ff734fb5863e7a2e371104f885bc4d1d26368a747c20042d12680f29878ed2c2b360b9b0bcd87e6c3e16168b04c58762c1196176b058d8772c1a36158b1c6893c3c13e21df10b7882604185a08490bd891944158215e51ec4876529e1f08010b44832243e1208c104c082284e61e09e51e085cc3ebfee346ca987d3bdc2b5a1df104b49a83c2bca577b3d7e87654b21e1d6b23ea82daab21f40f72b07832243e1216e11b8885d843d1627ed04c58f51c2cd63476ab07c232c3e160a6b06828cedc3e896a0f8b3887c2411960acb0f8585a2c1396082b0595875ac2b3608eb1d468254c2bca6f770b445a03e3dca09692efb97fdc9dee167106329e1f2bfef16891da58566c3b360b9b0f858322c2d1608cb0bb585b6c16d61dcb0eca8299456960848aefbdbbdc2b5a1df1347b8dc442e161f0b0465967de6e3a62fcb4fbced2c3b36179b06458262c16d6166b06829e3daddef6f9d277bc5f7c3e3e1ddf0ecf8297c3bda7e76ad7bc30b4100216892b0d9d3dc3e4216090b788260410920ac11ec45d3de10021f091ea3829c474d978f78ef88594c7a4168f786448232c3e160a6b0eb591dda81ef16dd06018354c11896f778eca89d2c14ca64d5313c821228eef0d0519db8f482b6ef08250b12830943d5e74f5227958ddea30e1d9ea1bbce34442a20c253bad5b5defcee0b5516a082dec140a093b0f1d8329ca2ee1d9f0ee69d3caa2ef335f36f887f3494ed7e77a9d0919dabcef45013e54824ec168e0ca736f89a5228cef1d9f2b2d969de2ff21ff934dd529de18021edd0ffd82d1c194e7ff0be3bc5b343b9a1e9f263bd815494024d5caa3bc77342b3e09c319af9ba92b0ef1fcd27eb5a1de18021edd0fff877a417d21fe90b8b828dc3d1e0c4f0b2782d3c199e0b810fc0822f4197a41b72cdb9e6dc154a6db73f5b5f6de10725c5522b35b6de16da0c1d05f682e3c15ee65670fc75e6deaa6e16ceacdbc20942d2a7ab13f5b83074dfae0b8ea0dbdaadcbd6d7eb78be697cdabd6f46b70b678282c81b60b8f36dc9a2728d6f0b0b055285f34e66d6ab785b6922dc996e0c1d05c782bdc12d217e10ee69fe6a996f16cf05059036c171e) (ReplayFast.packedGroup 6 0x1e890b9987ffc128209b10ad8876c42e921f49063b823dc16160c1d04e182a948dbe0b610beb825a42f9ac5414ea0c2eddda8374b5063a87674feb62b1f2cce8209c3e3a163b0b73879cb8a837291313eae503f283394b4fc06e5063c6e391f05c385e1c1876163b0bb38229c2dce4370e8a0da5bcf5dd91418fff82a7c13de1e9f064f856dc2b3ef240ef20c30043d120c410664b390619ae5e3ec720c5ccc715a0ad3239e858cc4e06089305d1879cb0c831ee72f778279b7483d24104f787a7c193e0b8f042b82815e48348ef0be6b5103a48340db050287734ae4a68773f1fb7104c30e160eee20e31055882ec41b0c38203b588317cd6a20bd103188361870afb7d106c38a095539377510616660b6d0b5982014997e09b704f787ebc171e169f042b94afc106209693e5f878b4181651bd255f8767c16160bed05528227d2f027e7ecfc0c58942ce2647d0eca87c2414cab781846587c2d8b0197818b9c947fd6802627d068a87c54184a162555c085cbbd703244d0b6e6ae061002f48164c0821c414e209810fa8bf603c7031e890ebd833ec5a827450fec0c5b742b46b98162c087c2c2c960d5b049887d8c2c4616b90b9e88194724a1d9ae2c0c5a241396082b36616e6063ca617990bda87be49c960b02e4c0c2004180216dd0f6e8f75c11960ccb056587c2c1916168b04e5820ac2b360bdb0be58252c2eb671ff1b8b85e443f9209310f0e87d442b4609810fb185d042c46bb010b9e82ff43ca615f30b4eab20412761e3b0ffd8329c168227810ede835643f42ec81844c828e359030b7b06938b50411b9f481840085a2419e215f10f0487bc4130217410ec8aec04109209cb0ae58772c3e160c8b0b458592c3d560b1b0b4d8356c19b617db05cd824c59e021e23112babc062ef21f62e780c5b743ffe0d1d0ad187d8c2c46173d05898794c115afb018ed6857cb76031edd0f64b44058c020b5104988592c3c960b4b0f858322c3b160b2b0bc585f2c11b61fc90f0e8ca2c752a15a304cc831643ec60bfd0611822e42f821fd57880824ec3f0e0ca704d387f144f021dbd0619822643bf9f1018bdd82b1c9405d1018f4482e544e4a0815060a8224c2d92157b0fbd891242b460c3b0f9d8308c10f61e870af38d5143ee208192f987180618021edd7e00824ec3c760a7b0ac387e1c194edc0105a087dc418aa0d590fe2830cc15a62de504a27f00616f62d4110f27700618021e3b0653969c41682278106ac9b953680308010b6e85c2c11160a8b0ac59ca443e160c8b0b458762c1a2a1f150b128592c11960bcb0f5582bac16360d5b066d830ac2cb617db0ee587e6cf3fe1e090f788dc5c2f22527904988568c3ec616230b9e82c4c3ca615f30fd6876b416060cad04bc9aee4126979ff8b448f75c10e2084938ffc2344c4f151ff8b6e85ccc16c237110b7085d842e16088b054587a2c2b1632c10f858322c2d16098b0ec5858c43c6208cb05e585dac1ab60c2b0b9587eac16d60c9b0bed8772c2cd61f9b28bf834543e2a0c250b12834241212172f26bf82d5418aa62791b8b87f243c3a08f30ad1898043ec60c5906818240cde7d4d7fad38824ec16f60d2716a092cfc3d92089d1fe09471411b9517f85f29af445f723716bf3fc7a24179e26f52e3f82d84c54a093b05bd82bec2c8e0d270f738b5043fca08d5259f878a4aea15c7fa9df857c42dba0b3320df87f942cb249bf0b97858942ce24d0932a09ca448ef608cb066587c2c19160a6b044d825ac521635370b9e85ed42de609f30b3654efe100241bf0ff285964937e172f0b1283194e522477b04c08232c2c321f0b3643526fedaaa5cab13c093d445a8141bf8612877c4e522477b3abe8232c122a0c650f85829ac3ad60d053b0d52afe13a60b252e6554afe4b2a637705059432af97f096905f08249489514cbfa06d912fc2eae1dcd233c512fe10021689385f9fcfc3e22739ab85fc20042d1260bf865882ac4a2357f3fb1bb9861ca27d6f3f8b368308c2d3a553eab9fc5b7416666b3f04ee87ccc16256b3f862c89802967f1e890b99969c412760b7b0f7385b24102a085d18be8c28aaa7f08dd0f138249c1876163b057382f9c7059713fb5e882122a27f1dcd05f693a943fed7e3fb0c382fdabc7f0c010f4487ffc14821641058882324142e099705ab8235c3dae09d727ef82db4c87e0a050f0b85f8412d20c0b37ac590fe18ae0c1d0ef68775c2cae1e17050582c94408669d50eed8762cdfbf1ecb317e53f7e140a5bdf0b669ad7c3bae645d0f0b56f7efbbe0c5704169ad7c3bae1e17050597012fbbf40db0eeb85f34d6bd4ddf8fe69ad7aebbf0c1d3d775577ea1de46deb2efd659c8dbd45dfb675824ecb3e559df8ecf85f7cb6ed49df858585f7c580151df8fff8237c15be165f27af82a7addbf1fff0f3782dbc19de7f1eb36fc22843df146df8fff93d7c3dc616d704eb875dc2eee1f4f0fb78247c3dbe0adf050297d7c16160aa51ae585d9c19ce090f061d82cec12d2083b0ba3951dc95295f5f8bef9917c121d4f5f8fff82f3496be16a504cb87cdcb2be166eb5afc2a94f0bd4b5f8fff9357c3dae0b7704779657c19bd5d5f84658b40414d94d5f8fff9257c11ae1e770eb787d7cb2bf5a41241a9027a92bf0c0b372f5c57ec2be515f855293f5ac2bf1dd70fbb9353afcbf16b727eb85c7adcbf4d1f0402830043d121fff2c2f83104162208c9050b82c5c2f2e0b57262f8785cfade0aa50eeb5317ef0be1dd70f0b9917e164a445f84b49654af0bf09d329375617e3ffe4f1f33cf821dc18ee0a4f0f3785fbcb97a1fff0b6f906f4164a0c0eb3cfc30043d12489f045885d24186e16b70ec085c94bb3e759f0beb5767e58021ee7049d93a7aeb3f17332f4f82c942c4a08f7069b9b10413866d57049d9ed441a661ee7121657a7ecd3e09d33f1e53a7e3ff60b47065396af2cd3f08f73620824ec3dce09c336ab9ed441a66689f0f8285ccc11a60ad30f399da1c2e260c3b0efd82fecebd61e38b44fde1641a6d489fbf8f991bcb8ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f7148c8a52443b79d9918af887d4563221f0b0b25824c5e32317917ec06c6462f56159b75c0646462e66ae9104cc828e417f617fb061d858ec15ce1ea74f706ba462dba96910f858566c14b66ab10b9e65a46180217330b258232c15d6f4910ba0829c43b220b411eeb824c410761e3b067882d441876093b05fd8789c2d4e1ee70f1c877f42f2a1e937e00879cc113a3994fa48c2004130209357f886524610020c010f9382a9c18761f3b045d82fec2e760a3905a0826642e82b7110f858592c11960aeb049abbc441302ff11e1088222c19161e5312767bc462be21f511eeb824c417626c24db88c20042e1636dd1d4a79c462e66e811059083565a2221f2704538329c1876163b049d82fec128e1e270bc38359c3dce1639051c834342f2a08190feab084417fad5110f8582f6c11e61e53295a7544610020b8b0465bc4441302088b05458322c2d1608f306158772c3da63ed33cff7c44614e21d910be074446100216dd0f6eb48441a1a09470fa3830ec3e760abb0603828e411321dbd05fe85cf58422159b0ecd87c2c191608cb057585cac3f560935062c877043df23dd705a8833c44bc9d2118f6e87f54166a21e76108c20042dba62090b118298c2e7a159b0ecd87e6c3e160c8b0ec582e2c2e561fab0ac59a3c418b240f104c085ae414e217c0f408c30054022afe1057387b9c1876093b04a3878eddfc1a011860087c9c154e0c3b0f9d8251c2e76efe19f13834335fc30801060085a242dba1edd5cf087f54166a17350ede82d0417fa0b59041d830ec17f60a39040c988242c460a630b9e8566c3b360b9b0fcd87c2c1916168b0ec582e2c2c96172b0fd58772c2b1668f10b5c824c411a21f5104248260410e217c0dcf0c30043dba173306868251c1a8e1f47061d858ec3e76083b0f538301c16821f19051c82d643b7a9ee18efe87a4c6145aee1864599bbb9dc3162f1d70bdb863fca16593d678f2ac12764954d370c2d842fea0c0d0b06828443c22335f041d828ec3c76173b061d858ec12761f3b043d823ec17f6090706238231c3c4e1de70f3d87c1c2f0e0ba706b382dec2c0e1ee705538b50493be98e10b178eb85b1c31fe52ec3663862e661679059cb1585dec20c23185187b742eca1f1d14f2a058411ba0b8d0ede8253416b20b82f7b0c5ccde6c217950aeca9d85f2c20a09042e9a8c3cec31f1d185169d863d127c550624858a4141208dd0fe28568c2d3a179360b062d863d922b14f9b0c7a243dba82614b3085b2414520c290b148568c921a178d046e923443ec6094d0b4e876f41ab60b5905c187c2c2f2664b0e2b0c78141aca7b12fcb0c5ccc2e7296610bca831542bb21fc50bc9a058461461f1d046e85a742b46c1619a1387d8b02c316dd0b998308c2c4608f30f3987b4c3e3a0bfd788085cf43d92274ccb30c7a242dba1edd413085b243d920b653a98822742b46490d04c889d3453ca1dbd05fe82d642e7a08390b118ec9b04c308157e30c23ccb0e9bc618f6e82c2c183a8c610f5ebd284d6618c61f0509d77be8c30c010f4487904128208b10f58826c42b6217490fa4825dc2eee1d810524823dc1616a7a105ba830749ebe17d75030c58941a6e091104e1956c4127617bb05638349c3dce17e70fe68de0c14aa97a1a33185ce41aa1a7a18adb9d6f42fad87a1f6d082dd58742f3a10458877342fae09690bf09fe6be74308010b44982fd274349875d20916f4121dc3a1840087ffc3e020c1706ab85b5da481eda1840085a243ffecea10b8887c44182e0d170f4b82e5c3cae0d570fab85b5c10ae15d72b9282c2c183a16cd236f82d842c2e09690498981541296093b0b4582b2c15121671064b832949041cea1866cbda831d430b1f48507da863ffeaaa10458820dc2e6e0ab70bdb821dc2cee1d7704db87dddd5430c1d2a376aa863dba17330fff9a1dd2282d4a10f5e82f8c2fc617b30fd985ddc15be17df04e1bb286154a0b0b060e858cde94346df3b0e85d9ba9431edd0b9987ffd11420abd0639829cc12ee08df4c50c777c16160c1d0be6931db11431fff53a0a82843fde90a18f8fb8286183a696ed050e3c8480129f217f90c7ffc2cbe75df0baf67c861a1e1fff32ef83074181d8f2184b487ffde442175f0b6f85bbc2f9a736f0ef68297cf5faa1215c9085c943d1244f5049d82dec2c0e08870b2387b9c5a8249df4490858bc3fca1659046ab54843f3a1fa3564082fe412527028ea90c7a242e6639530f39834e419ca60fb0b646e48613961dcb0f8585a2c11960a8b317e62486c4fa168904458322c17ca0c2b45e0684862d123ae1313e9c5e42e16088b054587a2c2b16729105f287c2c1916168b04c58762c2ec21d95046585cac3f560b6b0bed8772c2cd61f9b35e88c923e44316890fff8270c154ae7410f378597c179a65df0bf685e7cf5fae3c105b08dc442ec2170b044582a2c3d16158b0f858322c2d16098b0ec58232c1856172b0fd582dac2fb61dcb0b3587e6d404216055be0680862d121fff2cea824ec16f608870b2387b9cc50287c10fcaa9f056f83082f3c5282f945f72713ed3e0c59652982f1c0c3e0e6f043fca08d504329ddf3378316890fff820bd6e828bc18eca8bee410ca08490f789cb0bc7831fff394891dec11961f0b0535989f4105e16055d6087c141a8a1fe5227a859645216093b0b2387b9cc502f1c1046a82194c1fa70ab19af82064c4aa083af8e0c30043dbae6c10b1c82fec180e0c3b0f9d859ec190e0b870f9387d1c2e0a15c50ee291cf43cc20ad3207283433cd83335f4060834ec2e0a0b3b0b436eb063ffedac1845787f9489ea1659049d82dec2c0e08870b2387b9cc5025d874a608284466be083b051d830ec2c760bfb0bb3879ec2f0e083947209fdc329831edd0b9990c8c2c720bfb0bfd830ec2c76167b05c387c9c3d4e8e410ede8226415260b350efe858cc1a462694c060c284466be0a3b0b1d879ec2f0e473d0ae273d0617ca8f418b44be5043b29b741848a969f3ae831df10f72a7e03ce830c1d39b769d061802) (ReplayFast.packedGroup 6 0xfbf16bf8a102413021f5170048e3945d2184098ec8b802510121ea316328584c3c321e351b32620262e6635450f0c823cd2013fff10f397802614c616237ff8823ccce61fff18b6e87b742eca1f1d14f2ab2043b7a169d05fe9592c2e79d7f18b8587c2c1ab615a30fb18588dc721fbf192608f784db41dbf18400aafc43d0250dad5f8f28c43beedfb0c5f8c25a534e20b6105f085f842dc217616ef88763c18ae1eef6fd8777c6100216dd0fffb87c43d020ae90b74857a4162e0c3705478263c109e0a4f04a787d3c8dbe0b6d060e82b3c14160b2514e19afb43e1e91f184aabcac3c3e31edd0b9987ffd6de21ebd04de85ecc3f66091f056f91b7c183a645d0bef6dbc63ffee6716518babc419aa158f0ef785fbd57a24f5f060e85c7bd5e308010b9987ffcd0ee22d904c085b342b9a16310b858222c3e160c8b057582c6c1ab60cdb0b9587eac19360c0b55b88274d22a2c771463087fbc2cbe51df055282db5db420c250b1283424115ea6310ad187be43ec60999062c8308c2c46573f05fe824d411e6ce710556824ec3c3a1ee70bf39dc943ce597718f6e87fec194e2a0ce3b8c30043d121fff04a087d2418ee0c1d27af6adc7e6e208f7059295cb3e6e31fff41b882fbc3fde696f0f8f82c94e15983718fffb75c4c8ba16deeeb8d89bc16da1ded4b38a45442ebeeda1052f82094184a16250484834243d5e99710fb187a8cd67d99718b6e8298c3df20999062c8340c120616232b9f82ff42cda09350b4e82ab43c3ace71049d87b9c93beac80e738c7b743ff60ca736f8bb2043b7996718592924c3cce31edd0b5e8335c12ee0c1f116cae54563a19a718f6e85ccc3ffeac310611b91c4157a16bd0639829cc19ae097704a78307c11be0c0b1bf085f343d3eb47105858307498edb4718eef82c9413da30a4f238c20043ffe88710f4082ba4162e0c3705478263c109eb8310527621c6100216dd6518b3ec5bf620ad50b6a87bbc56ba0af50ad1889abbf6368771bf0a4503df63091f1bf08567b9f631edd0b9987ffc16eacbb105f185f8c3f6608730bbb8247c15be17cd55d8ae5442fbdabb1860eaa8c397631fff66d8833542d6e158f0ed7877bc2fdeabd10b8f830743f9a46df56d8bb6c6104a785ed6d8c2a94d2cdcdb1860087a243ffe68775ca8a86c412821eb104d8856c43b6217490fa4831dc3b020a49047b87f3416160c1d236fa46c61816e230f0d8f08c50aa1a1b1e958a31842ebe16ef0f8f9b5dc3c5a173931048248c16da1ded05e68358cf97eeda1052f820943e2a0c250b12a25443d5ef2b15c28b2ac62eaa864124ef7cac616aa41ef16a074ac63ffe1e6f0ff78597c2dbe0c0b28de82f350c620b6d0bf69f2fddb42179f0412830942c4a09c30457a98c5726208010b6e988243c4616230531b6645ae6209810b858222c2b16cd510f858322c3b161e09057582c6c19b617db0fcd824d41626173d06568794df601d7318ba08764414e2ad3106ac859d5a2221f270453830ec2c760bfb04a385aec14720d0d040c87f55e222178b06458792c199609311eeb82d4419e20d60d698c30041682083b0b9d830ec3e7609470b5382a9da422b631053a83433726317330bfa830341422335f041d828ec3c76173b061d858ec12761f3b0b5385d9c174e1ee70553ad8c416b20ad30b1982e0c11262ce4db18c7b743b7a7f710549877f34c6317552a7a98a030c6351df2aef8209466be92310f1d7a8c694026054d518c2a94ec29ca31860087a2418820cc90bcb978fb246341872d78788c7b86287a16118c2a94138608ed7ee882edbb86308255030670c610021fff7a186b0c610021fff4018bd0c63d020ae9058b830dc151e098f04278293c129eb8318fa7b00c43b1e17cd48188282c164a30a505b6980d48dbd9031856782c2c183a515ee018c2dd4c1b58031840085b743ffeb3d1066a82b542daa16b70ac7876bc3bde17ef060f8247d57a29bd10ee68cb5415ea30d534d566f463dde1fcd45e86af4613a60a0b3b4e62f462e3e0c1d35af6cf47bc8262091bf09a1dc2d9a15cd0605b7743fba3ed410b996f74612eeb1d0eee8ee54418021e890b9987ffde3a2094104d8876c42e921f49063b825dc2eee15b7047b83074161609c30552a154411da9d40f8e8fbb4563a31edd0b9987ffc157a0c7305398237c3bbe1e9f060e82c2cf8edeed1860087a243ffee0d105b6823b5d9a2094104d8876c42e921f49063b85ddc2b6e08f705db82c2c3b3a0c750ab687f1c104e0c27061d858ec12761767045385b9c8742095511b77b3463dba17330fffa63442fc61fe30fd9821cc15be17df0acf8317c1616646110649815331a31fff34b79ebbcddbe165f0b6f82a7c2f3e0aa55ba8783463ffe914143d0820950aa2c751056f879bc3fde165f0b6fadd4532a2179edba8c5fb4dcbe73d519af9e444c501c7518b99b6d443f66bc610bef76d4718c2175f0b779353c3bda9951052f7cd4706a21d910f1a878641262f1111a388792b06a3080104c08ff042e16179176a8c7c2c2c960930e6a8c5c2c11160a8b0f858322c2d1608cb06158772cf3fd85518fffb654418edb951859298e73b2a3f46143d066546c8ba87a10f8a8568d42a18951b137a31842ddea6e10f57645463ffe60830f376854610021f6306ad82d6c2eb608db0f858322c2d161d8b0b858566c14b60bdb0bc5826ac2dd60acb05a5a894554a209350ec882f046a89aa51840085b743c6a1d7d04c087ee42be21f5178c8689461002ec5104c0857c43ea23dd70438bf603d8a316dd053887645e2225a911eeb824c43c3209790b9e8794c2be61fad05816e146184616230531b6645e0a215f50406b9c43e0a308010600b5644dbe20bf50f938229c194e0aa7061d858ec12761f3b04638789c2d761ee70b9db8e4413021741053882d041ab217330479879cc3e3a08dd05c6bc4041a9a1ec906b0833c56f023dd6f1c8c5b742e66088b0ac58322c3b1608f30bed87e6c3ce6173d0f8e8794d6b235c41046e756463dbae711055a859d414ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5905d8821c42ce20cf10697824653ad2091514f0675a618021fff0f7c8765416a20a3104328a80482660d1d047985a742e5a0c1348b4824ec3c761ebb0ac38cd7c128a1f19568489794168191698b9987b9c5802ed08e0b4c5a25bcd21f0b04658a37bbcd31689059585eac18b20be5713487be411d608d10b458eee41091a6698b44b09a43e1609cb05958316417cae2690475833ac2d16098b05658352c53920a88f134c7654904a1688e134c5a242c9608cb049585dac163638410b9887cc4151239bf0b3882124123215cb064585cac18b28a290ebcb6aa3b0d31df10b299757c1911a8698ae68e57b90d31ded236f8cd7c3c76093b0fe69833c73e5a0698fffa7ea419aa1f970f5ba3a843fdd9fa98fffbd6a415be0c770bf78597c2dbe0c0b05529977c16da17ed0bcf95decf5fab92161d48dc442e161f0b0465a4ea43dcad7412cfb64ea71e52e3a98b6e8300d0151c3a9a508a0ea611961f0b0415b76a62d120be50eca8599410921ef1155b7d6a618021e896554826c43b6217490fa485adc2eee08f763b882c2c183a0b610605a26a62dba0cd90552820b5fba20bb70476ae484f5fa2b9767a08232c15961f0b0b4582cac14d6094b0682a3ca418069aa9062cb7ca43ea21e790498b6aa619721d94cd54c7b943be20953267872aa63dba1733615482f8c2fc61fb304ebbb2842fbdc2a9de548255c3bdeff20de54c302d9952aca95194ad2a35953d7c90eeb732a62f2e1daf4194ad2a62dba75df3d7783364a6de0b6d0ef68297d72427afd47948300d01522b976f9482b2c3cf209790b458765412960cb90498602a62ec2371119f683163be532b97046587c2c1656580d062c63ca7f652371104458322c3f5660170b31858c417ca1ef8fd94c5a24572e08cb056587c2c2d1617ab04a5896742cc60be50f7c925e43b29a3298ed79d77c2ddd8329ebe485c7bfa5308010b6e87ffc15d216e90f74827a4162e0c3705478263c109e0a4f04a787d3c3f9a903105058aa7d6c524b5f0ef6833dc2f1e09696f14b84a4122a5daaf094c5a24456e1f0b0bb5b70a43b29be298489899dbbc531de5046887bc45b820c6b04c5858ac556db62985b08cd7c89d60cf70f1d824ec16f61ee716a08b004f9520b6d0ef685e3d145349ab04b18598df8521de50f7882be419122d490bd57f0a62d129c296e14c5994f4959c298b44876e4660609ab04248322c10e20ccb0544650a610021fff4ba483454162a17150ef2a5f243d020ae9058b830dc151e098f04278293c129e1f4f60188763c3f9a0cf75be48274d5f920b614e186bf2696be0b6d35f6a47c45779b7c98567b5f263e4a95c8cbe4c20042dba1fff62e48335415aa16d50b5b8563c3bde17ef060f8247d4b92171f0f92a57243dde2b5d7ee485f843bedfdc9857a857ac17d6226b0f8585a2c3ef20b79047c85eac12962f80cae4c2dd4183a65ded2e4c274ca259c5c98f6e85ccc3ffede41343b8df85dd920abd0639829cc12ee08df0f4fa628413a6bec922e182d8568e2160edf64c2db492624ef50b077bb263ffea0c96fd8b1b243d6e0bef0ff79a5bd18c270ad0f8f71b2618021e890fffb0b2413621db10ba487d2418ee572d0fe6823dc16160c1d0f92b86c42fadc2c98fffa132416c2f4c97f90bb68416da7aef376fa18c42dbdf4c98fff8274df7e216cd5ca88203ca90e0c0ec264f432413a698c937368203b31931fff27af82db4e15a493106078dc44dae1d0c9ff90bb68416da4f5ed064c7b742e661fff05f185f8c3f6608730bbb82b7ddf621fcd55d885f7cdcda090ecba4e2fc4121e160f6df882dd419eeca3175a48563cd0edeb498efb82fdc3ffeae09040793d7c16daf549060778d263dba0bf5053a9fdc5fa9346ef0ede6f5263d860899059a834343bfa0d470b1d87a9bea930c1d3a06857dc2fae0d0f05059c2b4104a16950f8a828943c4a0d250f7bbcac57f1278350416b3925fc921613174885d6c2d1679b4ff24c568c3ec60d5b0f85ad1242e82fa48e724c2004184616230ad1ad124140217417d2487c2de492eb08fd24c5b742e66159b2b0885cf42d3a0bfd0479af423e4930d5b0b6d960942c62dc4905fe8294d5a1215d3049db6c23b89316dd0b9e8766c1916172b0fd5831643df1b449ca2487c2d08919449840085c2c775a3db75b8861126100216dd04258356cb04a9f890408858c4194208a1198587be43f56086b064585a2c3b361e5b18f36fe262eaa8641160067e2767121d910bc8b5e2418460a630f11a2a23af1308010b448568c3ec60d5b0f8585c2c1396082b704466e2618021e3b065382d04dbe21f194bb86ce261002e9890b11ae625cb121f0b0b85826043ea209310f2582d2c19161d8b04d58236c2f721f630abcadc43cb13164b0f558356c1262af010bdc6e6263c6a1e1919328bd23d313a4895b4485d04100215a375848308c3ec6354516328356c2b820bfd0f85ab424664e093b0b4e87a7559021e1d11f36da26100209810b858562c3e161d8b049587aac3f36091919e087ee454020c234544c20042c46eb096044824ec194e09a736f8a1225491209810b8587c2c11e608530b6dbd4242ba617350f8c8304c3bfa9770d244c7d45daa2b190c244c20042d1216b9051885e442df21fab06358322c1316088b0ae5858adc1130981220682123811308010fff8349c3dced7f104c087d4563221f0b0b2585d2c15d60b1b0b4d824c4126a17910ab883474155adb098609823ccd369eb098b6e85ccc2e821d9104798214dea121f0b0acd8cc9c2e7a169d05feaf4275a12093b0f73bb42660caac80d684c30043c76220167387d426180216890f4485b742c9616db04988574c16a208d106099a6d412761e3b0f5d913d416820c5506ac859d44892ce7106b082ff43fe2173d0b6482e6c3d923000d704c2d84101e960920a085f5dac1375df0687658263ffe09d305058303c2fae0801247782db4141a740d3856857dc2d2a1f150f1296e1cf2ce1ef7041d878ec2e760c3b049d87cec3c4e1de70f7382a9c5802) (ReplayFast.packedGroup 6 0x1f050b388244c2e0a0bd306a285e4c52166ed10b42830bc122a55c4eedcf7964195d9db98b02830bd2b720d053c789e3dc122a3fa51190656e6122642a8f2dcc2d846e22ed590b858222c2c0a1f0b0645830bc3d560d5b0fd589c343c62163133bd85ee3c3732da506ad85d6c3e16168b0b8582b2ce6de0b6d0ef698bf43f3d8eb9840085b743ffee3390b74857a4122e0a8f04c78293c3e9e1d8f4e5c825a569720b6d14e187c3c114aa2b905b0bcac4d7d9a2b99db18581489ea093b05bd8b50483199cb9eb9cb52e569720b6d0ef6a2ce42f1db4b9ace791b7ba9731f0f0452b2ce42c0ab0b90bc7877b48dbe335f0f1d824ec16f61ee716a08b0049375b0b98576a1ce466be083b0f1d830ec12760907062382dec2c0e1ee716a08b0043fca165934b992553ae730b61236f82db43bda178f439ce2ce43e1e08a57958afe25967216057b7072ce7fa520b0ec59cef8a41226096b064587b6d4531e3398fffbf4e41aae445ec19cf30e57c71fd39866c820042d12445f0b8887c4411221e9705cb85b5c2c02085704b49336ca8de472d05218ed2c12c6159b0bcd87c2c1316092b0f55879ac2cd6c1390f82824641771c139864bab0e41a8a290adf1cc20042dba1fff222f82b542daa09d50bf7aaf443bda09690bc1857bdd8727acf049d82dec2c0e08870b2387b9c5802d8e10697859c412260cad058d87c6c3e161d8b05358226c2ad657d53c237b0e7c7d215ced61cc59c477f9cc398b9987ffc10d21f550fca8295510721fb30b6b875dc3ede091f056f8243c8dbe0c1d5dec85f7b10731fff67ec8795c2f6e0a6f0ef78597c101eff213d77877b414160b2505cf9be74a239cfd98fff91b7c16dadbd90b5287a5c2e6e1daf0f37857dd4652bbd985929654bb7b308010b4487ffd7bb21681065882ac410ee0c0b05ebbcac4183a09370fbb85894d6a5bdd98b4482ccc3ffe99d90f52826942d2e09af0b37827dde5620c1d0ef6878bc15de086f0b129ebf46fb999d98fff9a4b41aae17ef06078302c3ffe44f5049d82dec2bf608870f7385f9c92e2d8d90592858942dbe08af0bf68270c8646cad906ac82d64fee21e3905fd830ec2cf60b870f939824da9b25cd0e56cc7b742c720bfb061d859ec170e1f277e6c82b4c5bcad4d8fe6cc30043dba17330fe2858cc8e7a1e61044982a4cf52244a2ea6cc7b742e660ad304698e25c3b7a1e73069195c8bb1b31fff486c9654c2dbe8f210bf68270dbab216594a60643663ffe08af6fac9917476961f9b130b99503beb30c010f4487b742e661fff0b6fa3c842fda09c36eac859642c720bfb061d859ec190e0b870f9385c143b8a70fb0ae282b4c712e1e73239e826a43b7a0c6106749b34410523f26eeacc7ffd87d2082ef6acc5b7416661fff0b1e8770c2f861fc30411856cc2eae0a770eb78797c3dbe1f5f050791b7c16da0c1d0ff6877b42bbe1f9f050582c94d25ab85920f7a19057f12de598b4485ccc1a8a44f52dc5824ec2d9a160705838591c12d27afd5c909a5cc956a0c2f4e2c85b94122a1de5046a821242eca17910438879cc2f721f9d0ed5ab20413161e1d0fe587f2338b316890eca821942cca08d50424830543de208d148b485be42d3a0c6b343287aa370b330e7065785e0c2ce209130b4487a243f9a09693d7eae484b6c244f505e9824ec2f260b7b057d8581c160e088704238591c3dce2c0179cc834e418ca1d950b7282354d2fa0c2f0ef2821243d9216c905728217462f9f3998f44bc6658b32163905fd85fec1876163b064382e1c18f617050ee29bb44172a0815059c88cf4921a16c90f8e825444e79c599860087b742cb20d5905ac82ce416820b190f288d845fa91f1998f6e820ec2e760c3b0f9d82fec154e1e390b1c85c64c9a1de998fffa50a4105dee9984878203c2bee0bf70efb8785c2fae8c616b0491b7c14160b6d3a0685ce585321e250489bca6412aa0b5534967ca66d7da3b4b0acd87c2c2db6a299842982f4b85331ef70452bcac57f12b89935f68ed2c2b360b9b0f8585a2c2ed61dcb1a32bffa42dee16053d67824ed8031b8998b4a834543e2a0831584c85814f59e093b5a0c6c266100216890b7ba50a476960a430acd8766c17361f9b0f858322c2d161d8b05e587eac3b96158b0fe6b846412761ebb0653913d418aa9d190573830ec3c4e15a32b2585a743d3a08dd0424878742f221fc90f38826043ea266df52446746762321e27061d855ec2b4616890f4487b742e66564b047985a743d3a1e73042492ac43d929b890ede85b243fe21dd112f26c4662e6615a32d189592bc23315a32b25823cc2d3a9168ff0cc2d84122215f70f0b85f5c121e160f0efb9050417ee8c613d7785ce4101e0d0f05b682834e81a5b8705058cd7c14761e3b069d858ec12760b3b0bc387b9c2d0e2c016a0c820943c4a1ef75a0c85bdd28526d2105218598defd1b4198b0292ad3a83370ad1da58566c17361f0b0b4585dac2db61dcb1a32bffa42dee1605600c87c141226170505e985c942f266ed0e00cc7bdc114a4ab4fff4dc9942cc60be50b44876542cca08490f4e9592befd317330afb8785c2fae090f040787bdcf2ce083b0f1d85cec1876093b0f9d8779c3dce0aa71600823cc17ca9008f1f4f0fa4183e6f9ce1f4c20042dba1fff50348274c14160d430fc18290cdf3a0cd5056a85b543daa09d50bcb85adc3b5e1def0bf78247c1202170104f6b21a42bdeaf6905b0b23a42d12eee90424823443de20853313c829b47abe0a2af774c5ccc3d9208710bc885994f0fa172505f2876542ed61f6b067587c2c1916098b05958226c17b617cb0b8d87d6c18b220d70fe4832b4752a1fcd0678823cc2b4608530af9878741826091305a8858c42d3a0d2f0671bcac57f120c232279823742f2a0c5504939ea1c2c762d94e474c272c2b961f0b064585dac1ab6172b0fd58326cafaa0c590ad189804e3ea163106716bda63f9aa8696c3485c954cd2166360b48272c2b961f0b06458232c12561eab0bb582c6c2d36172b0fd582a241912)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbd040c82c842cea0bfd0686922d43faad22505a8823444bca0849067885e4410e26da51fc18f75ba44b08013912bcd443e161ef10f5482e2c1856f11106458222c1301ac25f3b085ccb984b16dd245a8cf0418061ef8ea12c5ccc6e22e3a90b858222c3e160c8b0f5587eadcec21edd0b99823743f3a1e7314f2876f44c020bfd0618b0096db4a48b4c012c5a243d12b4c5049d878ec3d760ca76f6285b243d92089d0424823443de2dbc51b888222c19160c2b155b76f161002adc50b1d8249d018a082b061587c2c1916164b04658222c12623dd704c8876441762098105908ab335b8b08010600833edc38a1f0b0b85aa7147bae0acb0b458252c126209910ec8b8e049e660980d4e2c200418020bb10538834a413021651133e787162c9608cb04988f75c13220bb171c077b162d121733059482174109217910438a4b143f921e1d046e8789c124e0c3b0b1d85b1c15ce0be765628a7946145cac58f6ea6e243b7a1ff10ee88e243258b080105e587f2c3e16098b0b85876ac6e226da5245aa922417fa09810ba0ab423698b16890f4482bec1a4e1ee757a28dc4412120d090b858222c3e160c8b05e5830ad018a16c9059482174109208dd0bc89ed53018b16890f6482274109208dd0468947135e8b168945a287b24113a0849046e823443de2169d0f54820ac3e16164b0465824c47bae099105d89d4c3168b16890f4485b241652085d0424823742f2208710f0e87f242f960c8b0f258332c1262df851eeb7d51616c20a0d05088cd7c10760a3b0f1d85cec1876163b049d87cec11f60bfb06238789c3bce1e7b0f8385e1c16f616070f7382a9d748a59df1d7087814786a259d21f295f242c961e4b0f858322c2e1609cb0bd582f6c2f966b02dd22c598d8d0a162f682285e542bb2d4456422ac9162d121e89062487b24113a0a090424823743f8a08d10f7885a742f261ea90f15bd1163b161fdb0af9751163d1215cb064585f6d908a0c49044e8282411ba1fc50b4e85e4c2be5c8458f44a21162d92085d5822c23cd22d1d045c9c28272c2b961f0b064587aac2fb6ef857e3077e1616a20cf110f27be163d121edd05ca82054182a490d0b648282522d20a9d0b4e8a7942be61dbd0bc98794c16b217c5245a820e4170a6da504c89d4c3270b16890f44b361411961f0b0415bf184172a08153961a2d842d91cd858b4487a25c30a5875046a87e7416ca08dd0b6487874165208490bc8821c47bae1fc9067885f2df8020c8b05a88792c1261e1858b4487a24102a0c150b64a45a43d92169d0424823443de21ea91eeb820ac17621f0b3a988592cdd69c6858b02b63830d0b1e895e54858bc75c216590ff2913d412760b7b0b038221c2c8e09c70f7382355490a17f505068284466be0a3b069d858ec16761e7b0bc385a1daa4258d131759c0a3490b1e896a909a5f43f460d39241482fe3310b0d550baa9d3d3510b08010b6e82b5413aaf70506aa85d5416162c010b8f87b9c1a86093b4f3c878ec164a335f27af82db50671f705e68282db4183a1df70b8f82c941a860969761c858142e4a833905b08cd7c10760a3b0f1d830ec2c76093b062387c1c16f616070f738b505b1c20d2f0b388244c64edcd05a36f8cd7c3c76093b05bd8b504fd9de505d50287bbdf20aeaa10b8f7e416141685794f3c764163dde89050b8f8282d0af21df6c482e381416da0bed0efb8773412d217e13ada888343bd60beb064585a2c2e36094b1cdf87cc31c0b1dcd0efb825a42fc20af505f585a2c129608eb0bad8302c3e6217cd76d893303540b0c010f4487ffdaaf2083168028250411621eb104d8856c43b6217490fa48305c186e0c7704bb85ddc3b020a496202856dc2fae0c0b22de7101616ea082d440291b7d900a09d30585a46c42fadc805b0ee823db100b0c1d047bbf7e42fadd0058fffb1fe43fae0a8f04c78213c149e094f0fa7a7fe780621d8f47fc830756ff18ff9a36fb9fe56ff30acf0505b39e419ede7f98585a9fe6154a7512e3fcc7b742e661fff46fc82af418e60a730fab859dc11bed3f9427c87a7ba7f30b752acaaf7e4183a1ddf0b07bf7e614168578defcd35741816cdf90eefa15e5fc31cdf98585ba8c31bf31fff7b7c82b7c1aae08770f3787fbc2cbede9954fca27e416eaeef904e9a18c353f30b6d78fca27e618164986f8fcc7ffc16eaeef904e985fb4181e160505528270deaf21fff0b12b6b03ddf31fff0b6f8282d9cf20c0efb7cfabe43cae17b705f782d7d35f20b6d5d2082dd575f3ff210505be5e335f3ec413d777abe610021689727c832c4156217890b9b82adc3aeeacf90fbb8282c81b6573b767c820b49639ecf985b69921359f309d30585a53e416da0c1d385f826db29f317cd38af793e73ef2a0f96c7ca13e618161dcd207d6e3e62dde4d4eec7cc7b742e660c0b68a0a450417c617e30439820b55762e9790bef683e63d2e0b970b6b95c943b9a546f042b67de616daa7790b6b95c9574821dcd060eb5de62bae161773bcc282d9cf1a779fdbc82dd4181693a0fdbce4504183a1fed0ef6a35e4104a16950f4a834543e2ae9794f3c87c7c2fbe16ef052f858943d5e1fcd5370b2ac5e56294296770635e76af2f5798605a1e836af30a0b64bc755e618021e89062083324162ece40c2bcc2c9592f1f979864f8203cebbece797f907a5e613a6ce794f3c725e613a6a5c9206da45e488ba160ec8bce85e42b6ede78d0bcd5cb582f3ce79773c605e63d6e161f673c82fdbbcf3ce790bfb679e7fc32ee98f73cff865dd324140e73cc7ffc164ae2790f2b8213c17de165f0f2f82d7c193e7aef05b6877b4173e445d1da58566c3f361f0b0ec58232c2b1662fcf13cc5b7416661fff475c878f42f861fc3041185d5c3ade0a1f0f6f857743fba1f5f0b4fb86e41a86736f05b6877b43f3e09690b929ebf57242e5b915cb8232c19961ecb0f858322c3b160b2b0bd5829ac3ad60d2b04d5825ac3bb69db976ac8cd7c14761e3b069d858ec12760b3b0bc382dec3dce168716a08b005bb72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1725066cad35410d21f95052a82d5411d22d4105b48b7e43af60b7b0605858ec1276645f0bc382a1c194e637705f68227d39aa0d155c909ebf579aa5a714fb2b3d042e5dbcd585e795eace6e19cd5ad38a7d94af56172f05e785895a8a9b4d586059917cc6ee0b0b05f682074113eb055646a6e35616f6160704438591c3dce5d86e46ac7b742e660d454e2aa955412d2ab555daa969c48646093b0b2387b9c11aa17650f398234c2c660a930ec287e143c720bfb061d82e1c3e4e64d1387d6ed564deab9213d7ea4ea58751ab558b97859c5caaae355137aae484f5fa93a8f1aaee484f5fa93a91b8882f3c2e1616590f85858e411960bfb0f84830ec19e20c8705c39f1abcaab72917f2a6955616c272917f2a85cbc12d22b97046582b2d22aa1f0b0b458272c105608eb6ed464556179e26f50b2c8b97c8bbe6d54ff2ac20042d1216dd0599859c5b8aa0915058a8ae5c11960ccb0f858322c13960a6b044d85f2c12d6290b2ad29c2ac2d0a48b50ffe8200c2fca09f30424859b410da15f10496826043d821fc8ee2ac25a49a119c558b7285e543fca0c1505e7a91542e5ed45584b4ae484f5fa8f40d22ac5ccd70aaff95442a969c370ab0b613948825a572427afd41d498bf310ab093b04498aa5360ab1695068a87c542c4a0c2553ca85cbb00ab7f71041c7fe563dba43230b1985b1415a60cc50f62858e417f60c3b05c387c9c5bca68b0d3cac7a242e66083165ca82f3c4dea2e5f0b2c87f94ce35cb958b9c94ebd75ca1795062aa1a55a32a093b05bd82bec1a4e1ee77aca8dc441516168b0ee585f356989f5958f4485f35698af2a54a8a8272c2b9616630f858322dbd2a0b1b0b4d85f6c18921ec9044eb3c5411b9d1958600878ec3ff6158706538239ddd2a28ad110077a563d120b7b44227ba563dba1ffb0fc38329c11ce0a39044c876f415a61dc50bc2858cb0d2b0b610aec877642f9ab9154a8a8598d692afc95042ea4a541276b044c94ac5ccc14f615873e2a988c46145fc958f4485b243af60b7b0b1d824ec2f0e0ca73158b5b93692b1e89062487b24113a2fcd718a8272c2b961f0b064587aac1636169b0bedb3c55590208dd049d8249c2b0e1f870653858edadca0cc705f3830ccc8aa0c2904a273c562dba17330fff85a743f3a1e7304b98224c1a3a15f30bc98794c2c6648b50fb387ef410fa6da50b1d82ab414621e0970e278c566e2e08d10f78ab7142c761e7b0bc38249d648a08dd4062912c42d3a1e2b0bc9bd1132a2b5c2312ce8592c3e160bdb04799c78b722b1e89057385b9c3dce15e7061d858ec12761f3b043d87a1c3c4e1fa70bc3878ec194e1f7b7d0a896742c96094b0f8585a2c1396082b05659bd546e2e0b290f78a03142d91fa158400830043d1216dd0f6e82ccc2cc609636cf29f1542d92094505948217418660a9317b0823743f8a44b10ede878fc3c3a15a905a082ff43dfe17410510922d419fe0c7d043e820fc187ed5e546f28ff043ea21ef90fef87684167e173f0f9f822fc197e0abf0b5f87afc137e1dbf0bdf821fc14fe1e7f0abf87dfc15fed3e50b1f82bcc1a7e17ff05ff857fc13fe16ff049f823fc2d060b7f051f825fcca95d3e58f6e85dfc3afe097f047f859fc2dfe0c7f0eff87efc127e0bbf0b418cdbb1bcb1791043890b44dea9d5e58b4485eac3f561f0b06458232c2b966f550424767962d121e890f6e831243d92089d046e89d342d3ad6e5061982b4c128a1dbd05d882ef52dca17ab0fd587c2c191608cb0ae58ac547badd6e5a2588fa532dcb16dd245ab30943ffa08d152528dc5b75cb0c010f6e9edec2d9a166304b1a669592ca8f65049d878ec3ff615870fc38329c11cef0e54272876f411320a93041c858cc1ab216c504e282b14168258130eb8956c309cb0c0105ac82b4c107216330f8c85e1416821fa10be27c3963dba17332daaa7d94182a1e730449858cc2d8a0ad316f2820e33ecb1edd2caab700416b26354c7b2c20043d1216dd05bd82bec1a4e1ee75b52bca94139615cb0ee587c2c1916168b05c58232c3f5617db054582e6d9aca0c7d043e9b695e222099104c0857c47bae0bb172927359610021e890b6e922d5984a1ffd05a887d4413020a711eeb833c552ca16c9040abf00352cb089d5ac87259610020c010f6e90c8cb4e2093b05bd82bec2c8e0d270f738205d6d4af2a504e58572c3b961f0b064585a2c171608cb0fd582a2c1736e465245ab309417fa0b510fa8828c413021fb90ba0829c410323dd70f1c833c417f60c3b041d82e1c3e4e0b410ede83564152668b10b198331411aa0b6563007919610021e890b6e87b74177a0c7d043e9b695e22209910518826043df215f104cc8f75c2c720bb105fd9d4c4187616c90f938205410ba1dbd48b482b4c49c1f7a5d442923bcebbe0b6d0ef6a79e5310a083104b48a85c1816ce79052f85c95074a1f95052a82d541aba99d904ae879749402ac80c1d2e1a141a2a1f150b12830943d5ef5450fe6b129489ea5b7720f7a190412761663057d8591c1a4ecee144d2a66966e22e3a90b18abb84111589a5f952ada94139615cb0ee587c2c1916168b0b258232c2e561fab054582e6d164a08d10518a0a958049b6a58b4487a25698a0815060ab86142d929169046587b242d3a1f0b0424820ac11a25d54f952c7aac13561f0b06458272c1996e1855a6260a962dba17330ffe8a28c2d121e89046a82054182a16c948b487b242d3a08495252ca5dc2b95c4a5840085b742f2a0c551d70a9494139615cb0ee587c2c1916168b0b258232c3d56172b0fd585f6c15160b9b1b888bb742cc68b2505a887d441462098136d285d0414e248b51eeb82ff43ffa0cf15684824ec43ca089d2e20ab203164b08010f4485b741262cc250f7c826443b2209dd05de9eee413023dd7059082ec53712093b05bd82bec1a4e1ee77292dd4c51089a5258b4487b742e6680250abd875ec16f61f7b061d858ec12761f3b04a38789c3bce16bb06538579da84aac25046e85a743f3a1e7314f2a5dc53712) (ReplayFast.packedGroup 6 0xc3b0b1d824ec3e760bfb0bb3879ec2f0e1ee7055391cf51b1add590b12822bcc12608935c98858cc1a463accc6c6c5964715a80557360756363ffed48d05088cd7c2fea0a0d041d828ec3c760d3b0b9d830ec2c76093b059d87cec120e0c47046387e9c2ece1de70fdd87c1c2f0e1ec7051382dec2c0e1ee70b4382a9cc5029a8d04178c20c172ab8d50b8285964e1f6d520cd46c5ccc3ffe0c630b3cb75642c4a08af34b9ae4c5791a17656146c79cc114608d31e966f2363d1208d5040a830542d92165d0fe89d5c43b1a1f4cea46c7ffd4c629b0d0b3cb75641a2a1f150b1293a8c115e16cd2191a190483de5a71049d8591c102e808d046aba0d49219808d8f4487b742e660b9505b285d942d921e73052e8234c3fe616330ed182a4c108a1d852c38876f43fe2e349500866c363d1217330fff820bcfd22093b05bd8581c2c8e1ee75a8685894115e2e5f0ff2834e411aa0b650bb285b243ce608d332fe6d4363fca08d50432947f3ca1b1fff05ba97a1c154ae90d232d820bc3ff287f4f486c5fe50fe9a90dc9fab77d5621a0cef4efa6c437181a0b75206da903416160bed57068243d836a17f90ffc90024dbcdae0d8b6e82ccc154afa0d0be18208c3dbe15dd0feeb8cd43ff2fb34fd06e8835641a61875d2085fe43ff22a35232d9b86c2f9db20d862f9b86c546ae20d8502aa813441b1edd0b9982a55836aaa0505f185f8c10260c5f104692c53181b080560da8567c121e0c1d73bc85f7b481b40db0bef969dd8369f80d8fff8770c3eae0c1f04ef8237c140aaa050b07825a4c30e1e9f060e9a2ec3bbdc00df1faa7fd4183e09df52fa8583b3febcff577fac563c119ed9f4e7faf5fd42d6e0b7752fa85f5bafeb1fff75fa8337c2fdea5f520a061fd616ea40db0ee6932942c0a655af5faecfd527ea9df50f71a97d4121db3f58f6bbb7d43c2d93f5848fa77d3c7eb1fff05888305c1a2e0d570fabb77d62dae9df58502b06d3dbeb1fff52fa85e5c2d6e158f0ef785fbc183e091f42fa697d62e4a99f4e2fac281594e985f58502bbcd3f3eb0c0505a1aa813b3eb0a054c7a667d6100a16dd059987ffd31eafef540fa8770c2f860823046b879dd86e981f5df7aaa813fdeb095f653a6fbd63ffecef5063ba5bd4cf1608f6e77ac7ffdcdea08df4b7a99e2c3bbd96f58585b63d3cdeb17330fffad3d5b1ea0b0b04858582c15be0b570f3787fbc3ce61ee7049d878ed99ea2a3505cd87e6c2d161d8b0ee58562c71a221510ee6bc1d399eb1fff28ef8cd7c153db4f58fffbe3d416ae16df05059036c164a8eb8fc7ad9e2c3baeb8f8ec7ac274dd1e998f586a79a1dbd1eb0c010f4487ffd62ea16cd71ba825043d6209b10ad8876c4169217490fa4831dc3cee09770bbb876041492aa050bc182d8db36a15b7236f82d84122209695eda829550b6a16257cda834dc127617bb056387b9c2fce97a0f1bae25d594eaed74e1bac75bc143e1edf0aee87f75f66a1f5ef6bac30043d121fff72ba8590411920b5704eb9ad7bcaeb1fff5cba82b7c3fde1dcd483a6e5d63dba173360da82f8c2fc608733b0a625d619ae1dcd5ee86c5d63dba17330fffa69d4157a1dc30639829cc19ae0977046faa8142f06f67530c387a7beceb1fcd6d3a8300416aa60cf049d878ec3ff60b4719af91c93b4eb77b926ae669d794ea09690418a49d394eb1fff04ab87edc2cbe0b5f60da649d63ffebc750fcb87adc3fde0b1f545a6f1d62e661fff723a821cc13ae1777056f9acc411ce093b0be698153c8ebb0750bf0bc1d42dba0b330be18208c11ae1e770eb7857743fbaab34f83adc1555409b075f7dabfed520eb1fff05ab879bca3be7513054f7fed63d12a8b504649377c18adefb5860087a243ffe09b10ad8876c416921749063b879dc2b6eaa05060591b7c2f060b6142da85895f36a0d37049d87f351d6a17bb056387b9c2fcebdb505aa9558b7b6b85b50b12be6d41a6e093b475a85eec158e1ee70bf39558c852e17950aec8bc3b0b6b89a95ca07e6d62c4a4821069b766d6546a0b9b0fcd85a2c3b161dcb0ac585f5c42a238d150da786d63b9a9a34d0dac77348169c1b5fd5a8795c2f6e084f0ef782fbc3cbe0d5f7620a1ad31d6b1edd0f138349c1876093b0f938239ca1ba4ca8c35aeebe4193dfab58400a2ad43d021fd705478263c2e9e9ff8c55ac5b741666a8b5049e8278c2bc61eb3056b855dc1a3e9cb531838267b396b0b754c5a82f7c1416e8b505b6877b43c1e085f059282f4c2db61ddb0f858762c2e166fdecc5ac3075d16b556f0f076a2d610021689779a87c0419021f110f4b82e5c2eae739b042bb5de416160c1d53fc91b7bde6b16dd0599a8cd42c7a17c30411829dc3ade0a1f0aee87f74141efb35d59a85a7dd66a0c1d2ab77acd7cef215ded59ac2dd481b61dcd04b485f85c66a46d5359a78cd6a59e6606d19aeb4d42e6e1daf05d7857dcc30e1faf322fa8ca35a6b8bd505baaa0d5926a1df755028a8d42b360b9b0fcd87c2c2d161d8b0b258772c2b161dcd3452724d6100216dd30c38335415aa16d504eab64141286171f058582a95dc6a17e1571a7b8d616dada34d71acad7412d20cf50ef582fac1916168b0b8d8252c3e6239bf110682fb5b46b17cd3f2f668d6100216895a1a8f75d786a0a71043887e64130208490eda833d417420d2d1f7a6f0d6100216891eeb829c410e20981042482b44c4f1b4358400878242be23dd504c0828d418a20cf5293c85eb416260cacf41ac224dff29a835840085a242d020cb1055885ac4156e573b550287ddc2f062a3505858566c3b361f0b064582a9411960c9b05ebaef54f0be16cd0bf08cd1cc6f674873bb36ef5616660b6d05f68f75c3b6e1f751fab62f561002168954ea85a0419620ab1055b826dd540a0bd75aea82094164a1f77058583074870e335f236f6d7570baa1f0b0acd8ed2c3eee0c1d26ef617561196e9d505b691b7c16c25f7af4eac25a43e11a9d5c8ea8335413de8c610f8f8282d02f191d5f28285e0def4a1eef247782db42fee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe04cd8e6c5ccc3ffe0c630b6f85fb4181e16250457beb3466be083b0f1d85cec1876093b0f9dae4c42d4e1fa70bb387b9c154e94cd61467eb362e66d195049d82dec138e16270b3387b9c2fce0bcd6c66820ec1476173b061d858ec3e7616a70bb382e9c154e94cd0f398234dd49a0b59053aa6933299b1edd0449858cc15a61dbd044c82cd55c99d8cd8f4487b742e660c630479879cc1126854d05698218d069abb4d0b3abed343b7a1f27061d8251c1a1a974d0fb9856342e9a08cd05d4859732e9b1e89054e826342d921dd104667ed361a46bd48dda6c30043dba0b413fb8828e417f617fb061d858ec3e4e09870f53876f41a4636acc1a6c30043dba1ed906ac82b1416820a450b9a87a1c3b0e0c3b059d87c9c2b4e1dbd0691ad8c30a9b0c010f6e858cc2ece1f670673830ec2c760b3b05c387c9c130e1ea70ba3b39343db20d5905ac8251416821dbd0f10ab9361a461dfce726c30043d12924d0fe282d043fe216750b64859741a1a0a9d2552856343ee59a4d8ed182e0bd49b1edd041d85cec18761f3b0bb382a9c7c59924d8f6e85cd43e320a3905fd8201c180e0c3b059d87cec3e4e0ce70fa3858cc1a1a0a9310d265137889a414104b4a7ea3889b09d30505b05e3f09b1fff041282a94181e16df050582015c4f1884d8fffa81342dbe0a0b0402b81379cf24140d026c7b743ffe09d30bf68270c181e08310502825a5540a0c0b6ac687d543f2a0a5567ec8284466be083b051d878ec2e76) (ReplayFast.packedGroup 3 0xb57046b8335c3dae5e3f7c168315df3ea40db0b218210c546a1dd70acd8766c17361f9b05f687c2c1916168b0ec58785c2cae08cb05e5857ac16360cdb0fc5830ac2e560c9b0ee58562cdc3638d121bb885442c4ae1b4fc16c30743bda1dd70f0b8595c164acfcce416c7ffd379a0c170b5b831dc3cee0b775be6830743bda08f70beb82edc164a08055502b3f3676961f9b130b92b3b6f9b15b7206d823dc17da17d705dbb8835b36a2a35054a9b86b379babcd04afb17d3579b1fff69e687fbc2c3e0b1f4efa74f363ffef80d41e687b8d3bea0cdec1e6c7ffd521a1f5f056f8355c3cde17ef0fff83365ca1a0a9f7c26a21342ff217550bca831543c0a16055502820bc2f06944d0f4aac73413a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x94f0fa7a77d3f25b16890fffb44b411621f89050b820dc10ee16770ebba77d3a25b0b330b59b003416dafe2d068bbbfd3fc5b0c010f4487ffd905a0c410588833242f2e) (ReplayFast.packedGroup 0 0xfffbe4b415d20b17061b8323c149e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 127 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h113, h127, h152, h169, h183, h193, h205, h207]
      rfl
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b63 b76 b84 b91 b96 b102 b103
