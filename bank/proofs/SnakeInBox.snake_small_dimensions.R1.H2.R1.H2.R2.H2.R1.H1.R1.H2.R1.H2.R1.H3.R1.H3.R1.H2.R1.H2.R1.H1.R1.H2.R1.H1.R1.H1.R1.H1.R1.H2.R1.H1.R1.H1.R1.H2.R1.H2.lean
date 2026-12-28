import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 9329238147))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432583))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 48929945346069) (leaf 18143619768329))) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 130304007577741) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299797)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47833655336967)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120437257)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 44535388872717))) (.fork (leaf 59929625468997) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4325721)))) (.fork (.fork (leaf 4342105) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4456921) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cab06418b4a612c63529856e831724a5308e3056e8250c7c5208129094c314412513e298eb28240c19061db90b358a8a62da60c0a9914c200411923a891ef8859243c9238c90b698312c295615eb062e8e72415d616eb0f758274c3ba617d3060d85e2c3a9633889ce4c200411c61e6304b182b7413ba094304098240c16460c8304b58774c2a961fb50a90854d27193080104648238c13161d8b0f25859ac16d61ceb11848258c399215650ef8827c4122a1e810ffc82c4c17620b4104d287b0c3f6a09fd0a9a8320c1496090304e9877ac10252449847182ecc3f660c730b698774c1066166b0e7582aac3fd632f099c4c82243f921df104f887a044b130b411cc4c54d43f692989841c87b62631308010f58856c43d020ad50a9087ed2751308c90fb482da43f9122898a898204a791316b31718876cc71e20833056e827ac12c5208984648238c3e5208a9048a8759410260943150848c26100216b30ec58212c3c961ceb0f318258c64121dd30b2582aac18ba09dd15d887ed26413080104648238c3f660beb0fe487da43c921f290f58856c4122a1e810eb28548410261fb504a182b527be30801053082d843d0125f1847182b4c2ba61fd30b698774c1066166b0e7582fac3d5632f184b18317479e30add04a18d3c6190624f184818204a71e308e30b59826cc3b6616d30ee9820cc295615eb04b5827ac18ba0c8304b18240c4ae3094304094e5c6119216b30e758592412c61f6905a187f2474e30c5d0fd98c9c63ba60aaa9138c26cc3ba6178a9638c23247d821fc90fb4859242d6609b31fd8c5b4c3ba614ab13d8c57ac12d632a095d8c5484676314cd0a9a48ec62d3a163d10584b6c63f7a35b18bde8577a4b6308010bd0879843d0131b18ad9886c62fa61d4a9f58c59245d63243104b54dac61802169d04ea87b543f0214dd0f50826843aea153d0f3c825e43ef215d89058c24f413253f318b6982b4c3d01373184008574c2de62b31959087a02666314ab062e48cc67d8237c116108d4c6166608b30b69820cc295615eb0eb58ca825c630c5d1b18c5b4c29552631948885baa7463154304b14a8c6100215d304d987a042fe20a489a18c7dd43fe924318ee9826ca70631f55062e4a0c63b5e1f230a9f480c67ba21cf29fe8c5ab429c21e6315e885b6277a30a6315e8c7bcc2fa61eea91e8cb74415d53dd18b6982a2a5ba309d305e54d74629c617031ed04e7461806099294e8c316c3e361787054e4fb4618022751134082a7416361d870bc38746c16b6151b0f8d8276c18b609a90f3887e0439c20a31065085d224ea30c011a08823e46aa21ce11ea8c7b845aa339910fc04d5462992225119a0832742e9215870bc38786c3e3608db062d824a410d20a309128c300429922b9104948236c29b61e1b0a8d85e6c2ab60b9b051885d2419421cd095c8c53243cd20a69051885d2410b62591858d82d6a73231d1b14c8c2c6c4d0131918b4e874f42a7a15529748c3004193a15870bc38786c3e360bdb062d855a42e421e309248c236c71231e1b0ac382a72612314c904b482e545e23177b054e8326c3f0d3b11843a8ac4612d61dd30aa548c4618ba1efd04c14b44617ca16d89a88c5b64130639118b798a4463ba6096a9888c734c397d211195c0824a27c230851062882e3a6c2333210b9d4984616363a118ebd82e52542316fd06494c8461696083304f94f046153a3fa10ffa4d04650220a9c9208c254c3c2538118f0d825ea50233fe10a644c04616360b869008c24743c253fe18ac385e1c3f0e1e1b0f8d8326c11b60c5b0bbd824a42c62166905ca4e78629922c0113d08309c124e1e1b064d85e6c2db628e10b184cb8658020a9c9170c5a74148e1fc70a6e8938616c61d3d0fb14a3863cd209289870c7c343bbd20e18e698f5827ec30c8504dd876ec3c360b1b049d87cec3bb217389eb0c30042d3a0a9d0ac38761c170e1e1b0a8d82c6c108e0b070fe387d8c16c61d3d0a6e8295412aa164c9a30c2324122a0ba90fc44a18611c63a4119108260a7f43332106034be8615561dd305f549e863b2a2c010b8e8ce86184e23a18f0d8561a7b430a9305014b68611c60ad310d08df02734308e305d98fb04434316d30abe875f4710136a18b4e85f74147a1f629550c75942b7132a19d208a48245430c5d0a9a8c904395534a18a8482b942ad138a184008d004119130a18ee98574a4143080104308a1025e4315350bda4dc862eea16f49390c7b643fb216d89590c316415b133218a8d8761a4643151b0add4f48610021fff0f1a85484183a1fa89490c238c6c421d7d11108d90410253621847182a0c3d06157d1910c5d4c102522218471875f418b92c2184008232473821e810aa8821843da23741047487f226f8308e305698574c3fa616d30ee9820cc2cd60beb0f558d302738308c90ab08ed046e821fc89f60c238c17661fb3063985b4c3ba608330b3582aac3fd634c19d208204c6c820c5c9460c53242dd209e904944fd061192314104714dd062ed21d510f684ed0611d21d1104e84cd062ab60b5b0f0d82c6c184e0b8716008327252830bc30a6e4c5062fc61fc890a0c232411c60bc904094d9062ea616fd04c14e90616a609030f414c90613a60a4a9120c5d243e920b091a20c2dc43f0124418ab08535418e928418ab087a02608316d30fe54810610021e350e6687f0410e9278184e9879aa77031ed90adc4ae063c3608da99c0c317447031e811ec0c7aac10661fd29ac0c5b4c39d61e629cc0c786c1636161b05ad8fa063f020b090ba44da063dfa0c5c9340c589c580234809540c30043a360b5b0fc0874242e91348185c382a7249031e1b0b0d4e2062cd60a829440c5b142f7a16d89040c7294168a09149780c30043a360b5b0ba487d243a1223018eb887e027a031d7904dc4b4063aca090305dc4940612521f510fc04a40613fa15389880c532439b615db0ebd8589c58020b950a72824a410a2097104d44b006600214e29a00c7a043f9215d31400c774c3f65300184698534c3c25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c90f4089c543fc208110608828442d920ad112548ccd42e860b431294859c42bd616d30a594ccd611c61fff04b1873ac15d616eb0b698274c3ba614ab0af5872cc399616cb04b58a484102616fd1a4a8743413ea16ed044c859c2506b16f90f224c0d6100208c9047187ffc13ba16dd10fc8258c39d60aeb0b7585b4c13a61dd30af5872cc3a560c1b0b9985e2c2d96096b10448320c1206081313aa87a043fc208110b688fd543a1a1f5515024fd5639aa14f51e02859c24eab08010a80827c467c9335584008232411c63c890b24879243d621d4119f2876a42be21df1162a82b742dfa27e504b1892a451b13c55906c8204a58ab359504a18ea543cc6279504818320c12d62f958ee98de562de616d893cac238c10261ca30ef58274c11d53d958be987bcc2db1359584008258c692a09eb0ea0820cc6d493e958ea68b5e43a0e2b8114604ea5639d616eb0b698774c2bd6096b14544d25612c60bdd05758274c2b553095844685d7a412b1fff059f4fc563ffe1567044685b9a4e2b08c90fff872d453ca39150be485b9c16ce30e116124e45643ca3de51bf2820043d020ad30f6985b4c13a614b30f25873ac14961fb50f318258c2a6a174305a187c8c2ce21f691a3c4df963d622be493f2c2b7413fa38b895f2c73bc67cb08c9122487f227bcb08c90ee4891244be23c8919144a7963c1a1efd1e3248796100208c916d287a0445ca1dc905b48f2243c9122e59272873ac2da60c4b18924939611c6096304a182b742bba3c650a86878344cca16b304d985b4c3ba615eb04b58320c1206081304648238c144a1625049287b24754926658f24829242bca1fe50fb48d19278cb0c751632cac441305346584648238c40ca092512248c8a240cb08e31dd285b4c62321de31d524ee96186616330bf987d0474f2159096d2c2b4c3da616d304e985acc3c961ceb05258f914149136a58ed9879224d4b14f104944ea9610020ad30a998302c18961f6b0f408c4943cc60963056e857746a4a2525052487acc13a60a330f1987fcc3e8216390ac84d49616a209b89292c2614394614cd121c4c4963dd609eb0be9820cc3de61d4b0ed987ed42a6a2e79064c8ff42584b080104648238c3ffe25f112248f224645217e10ff082044182209a705338739c2dce09e70bf3858042a0216c91254877a46c8a1e49052487f945a8a252904098258c2dfa1ceb057587bac2da609d30be98312c17961d2b060d8752c19261fb505f6854d43e9a0c4c96a2c57ac3bd616d304e98792c39d60a4b1f22c7ed467621e629b22c5ac4788a16d31522c52cc39d630a904b14f11611c60c0b0625857ac4a52081304b18244c2dfa0aeb0b7587bac13a61dd30be9872cc3fe61d2b0ad58306c2f16096b0f798752c17ba0c830fda854642a6a0b4d1502856342f6217a71882857943fca3d01049c8769c29f20a510ad2821643f4e09c51fb08588c2d8e1ec70a8d82c6c150e08ed13404c41611c616490fa689be415b208930f5c82452540b1fff0b3882fb4780b1ca506494b01611c6090311108e0165f4208129402c5b4c2cd530058e75827ac2da6083305d9876cc63f13bf984008232415021d31059882f2415ae15d7166c4e7e62da60bb31d444c7e675121e4890fcc27742dba09631b7cc98c4130526f985a18258c47a2178c997cc30044d020b1b0e8d87e043f2209310bcd8316c3c361f1b061385e1c65c12779848d8546c3cb52b798f0d8546c17f60c071a184b5e64d021d4d058d85c1a72f31d1b0fc04a5e62da61cf298bcc2fc47cf121798e518798a7cf317f10e514b9e6100214cd1bdc8292274f308010f1c858e43c821fe50f244b1e62da616b29a3cc2acc3d66094b0575859243f6a1e630a66858226f731d410b6c49ee639e616d89ddcc20043c421d2104dc48ee62c4215b89edcc759412060c830b35855ac2da617d305d987e2c751209149b5cc238c2be60bf30b6985f4c2cd617eb1a784b2e611c60b130b528e2e612c61ed90e7585b4c2be53f3984d487e6c2a3609da939cc24a4172a3811046d4cce63c36179a919cc7ffc17961d2b0ff687e324a731f750bfa4e4e63e521fc8949cc238c17660c730b69820cc2cd61ceb0ff58320c12c6090305898204a58730b1b0e8d4d0e658020b94921cc7ed470730b4b0419827cc2db120398f1c826927fb315e505b48ea242f6609d30e998282c16a23d009eecc78cc2ce61ff30e54858e4132129d98464855943dca1fc904548324a6db308e30ec18575c12c63df10e758f3662da60ad2966ccf224149134d99d448592249b31e8104f887f2251b308130e75883662da615ea9facc76a43b712f598f40877c43d621fc89dacc200411c60943056e827742bba1743122c8f7c47b3233990f40854843f6a1e4b0aa58752c2da61dd30be9857ac12d61eeb13cc4916611c60ad30ae985b4c3ba6166b0e7582fac4f330c831dccc798c3b26081299ccc200414023b189eccc238c793216d305d9857ac751208130b24826cc3b661dd30419825ac13d60c830ec98798a793308e30b59859ac39d6164906418798c75121d9306398204c10661fea9d8cc238c47d22c19188c85b4c3c96166b0e7587ed479d20c82988cc232417660c4b1d4487f2417521df1048a85e2c3ba6154b1cc44b06611c61f690f58879242d6609b30b698774c2bd6178b04b58204c122a1f93064148fa611921fe51f7487ca429521e490fa087acc13a60a329f74c238c72d20c83107485b4c3c961ceb0fda8f3a63cc614cd0ec9854d410260a4b04e9877aa41d308c9047182ecc1896086b0fe48540c3be21d930a9a8798c3f6a21b10f754e5a61002166b0f35825ac2da609d30ee9857cc3fe6158b04d982764134a1e490f20878e248d3080104648238c18ba14ab055587aac2da61dd3041985acc3b16084b0f2582dac39d61fb30fe98258c75123df10b248792463121fc905d4827c4122a1e81058987fe417621ec29254c759412063f289454cf3c411c530a985a185d0c2ce13f298edc8302c141616d304e9859ac39d6) (ReplayFast.packedGroup 6 0x23031d114988e632217629d11c30042d3a14e314e1828642c3209190bae8f9f43d122efd058d8589c53fa1e1b04dd8251c178e17050ee18784c3d4617630b81822342cf929c386008ab0c178e17c70f0d8546c2c3609db1aa14ab0e1802169d0a718820c3b861fc3114185d8c60860b1b0aed82e1c2c4e1f1d0f0985874528614dd0b238326c11363543942187e024a8730a105f54e50e500a0bb294a1c30042d3a173d142187e042c36091b0f0d8546c2ab61e5b0bdd859142a8a15050fa482a2250871f7119414c10e1802169d0a718746c12b61fbb04838321c148e2f010fc087a3429ba1f710b9e82cf42a8a0a890416858743c260c270f0d87b6c65070b9104d448a0e2d3a14e30f518568c3c2614dd0b1382c6c148d2083917082d8c16361ea30ed18ec0e130e2b0385c38cc0e3a3a1f1c9181c5a7412ba17c3148182d8c3d4632029481c3004178e17c70f0d8546c2c3615bb0fc087dc45ef93203860085a7429c61f631b50830f467fa1f810fb88321413761dbb0f0d82c6c184e0b271b064cff629c6161b0e8d8786c163615270b138d83253fb0bbb14de8768c2c893efd8f46820b25dfb095b0fdd829142c8a1da305444cbf61802169d14be8586412323abd1f3e82d343d1239bc907ecc0f44d013f7d8ede831725efb1d9906424ddf613e2164893beca2f413053b7d8a7189a04153a0b1b0ac388b843c361dc306138784a52fb0c01054f889f44d013e7d851b825c43e923ebd1d3ec8c843ab52a7d8bb6875b4116d227d858d8746c3f021f7105c8826a43db609db0f0d8546c3b3608db0fcd855ec1462203d0e6848ef63d461e129edec574c3d012dbd8605857ac5a0208129cdece244537b165b05dd82a2414893ebd860085a741432091905824eaf61802169d0b0c824643fee1da30b228a6443f7538bd94c88291a517b08e305a98c882417b15eb05f585b4c3ba61cf31b9882c642db1333d8b698286a467b1e0d05fe8755478c9353d84f887a024a7b313d0a644e4f62b62293d8ef887f22627b09290a6d8546c17361cd09b1ec56c43c91263d863a8e8f663621e48951ec5f4c2b65323d8bf882ec471413c3d8e81831e2587b09290a68878c2487b0c510ffa4e0f64d020975181ec2c6c2bf5203d847c883743c612fdd8eb08318479e927dd8b0e8784a77bb14c90bb6892447dba1f490ba4825c461b925dd8b3085d8442e929dd85298784a63bb16eb0f31487763e923edd92c889a025dbb0c010a648586c11b62add8fc082e44125122dd86008246c2b761f81056087304160928dd85a18317261bb0909049448376299214d10bb2824a43b4a0b949daeca01413052b5d8ee98202a66bb14c90a71853b43b3e1faf059785c742b8a301117804857616da096d0faf4b97610b6365d8e68828c24cbb08c9047485da43f91325d858d8bc0244bb155b1e2ec786c17752c5d84008238c181614ab062e888842efa23b90edc4be7611c6157d0ebe8320a773b0b4306264ae76193216d899cec774c2de5239d8b698792a7b3b3b1104c14b6762d661e489acec5b4c39e60ad89ccec3004184e16270f0d82c6c2f361d1b04988ea763f221f80954ec200412420a211e804f2764dda14e90af282da463da17671f8e4c276153a33a10f094fc7675120bb30bd987ecc10e60c730b698274c3ba617d30419873cc2cd61ceb0e998282c15560bf30ff58258c643a1e9d14544c876100208e313f6855f42a2608130481831742e02272105a8876e25fdb0c9d0f0e824a24fdb0c83064f8888257db14c90a7187d9411ca09290f0985b6c1936092694f6c786c184d31ed840087fa410321ea705808ff624ddb08011e768780416021d9d1e864f3b611c6366d12b68d5b464da1d7d0bbe87a74190639cd0b35825ac2da61dd304d9859243c921eb11d264d5b642da080092b6c200411c6157d1936885b62c021501173a8f4326cdb0801048085c042b3a200c9936cf2242c921e49143687ac45cea39cc9c36c77f41025286d84008238c4c5a2b2d1b56898347b72081312268250c681a1e410ea08f9342be614ab0f6c888842a720c831756c9e043fe536ad84008232459722939122c8dae43f9227550f6c857c43be21e810bec82d0458aa2f2d960283174190628050a554acb611c627e5171687c4c107229890af985b4c13161ceb04d287fe412c52e2d93068b8c46859262d9d668ff344c1a342d0b698e9342dfa29cc9a16c238c3b161ceb048a8258c3aca22889fe6c238c3e2629cd0b6982dac39d609630ffc82b743d860bb11ce64973614421e809ce6cce3479e929cd84648238c176615eb0fe48204c3b5224a89d66c200411922d4d149c87f2413e21da90af8877c47c523b4d0b6982b4c749a1e8105a08cd52769b08e30e758798c12c60b1313ca4b53611c6260d1edc8204c489a09431d268f9362da61d8b048a8559467c93a4d846482ecc181614ab0fe4888842aca3f589226c258c39d60aeb0b7585b4c13a61dd305d98306c2f1629d9048a4ce36100208e3058085c04791a157d0ebe8578c1906166b04b585b4c3ba61f6b04d985bac2c9231790f314f23610020c5d1e44852ac395616490b698274c124217f105f88288439d60a0b04758b40442f13d0d84fb880325a1b16d313dc4d436137615bb0f0d8546c11b60c270abd8a3046871360d84c98784a4c1b08c90af587fac2da608330ec5831cc5ae9340d84718550c16261d431bba859c2401b080104648238c45ea0c810408830443dce16c9062e8f224495214ab0555879242da61dd30a59873ac17d6096304098550c3a861670917ac327c79eb0801047187a0415a625f10b69855f43afa166b06414bdd6667209309bbac232429661cb30b698274c17660b8b16bac7f242aca091492bac238c11261ca50bc6859c242eb080116d087a025ceb1e9d04ce856743b3a1cdd1dfc8f2244be216490f248c0d4756a08010464854042fe20bf113aa87ca4436a09630e7582bac2dd616d304e98774c2bd60c1b0bc588222436b0943056e8ea547b7227950f314ead61002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34bb945d823e429f220ba945dc7834573530bb852c82b6241771edf056f8237c3b1e201b04674ecee29922681054e82c6c2b0e1d870b5d8786c2a361ef9046d8276c45ba09290fb8826a24c771d6d0f36821b43f7a0ac50f6f82b7c2ede1567058f873dc18ae1f5f1ff58237a5fb70c010a648e5ac125208db0a6d8736c2db61e1b0a8d82c6c1936179b0aad826ec12f6158705cd85eec3a36092705ca855e44ed61f8104208bdac79d60a9d0496879b410da175f120d87ef442b61d370adb82edc156e08f90a7c858dc4dd614b70f068e48a42b70ac504fb823e4399e093f0bb3873bc193e385b1b988a0047512305b1c2dc575c29f235ca982dc200441361e490ad88d42c2a7d279b8b598d8c448952b9b84008232442e61cc9056485b243d921f69134d88a6c2fd21df70b6c856c443d5269b840087e542d3e3c9b063a48a6e11f22c9a9e4dc56c474792c9b84008ac6c2b7e1dcf0ad887924413716b30ad985b4c2fa60ad30f798acc25637221b130d856c43c9216b304d9856cc2da61dd30be9852ac2bd6096b0ea58c78a4c370abf0567885d42fe22c70910dc21fc139e2ce30bf8885d248373aeb16398a9cc3c1a3672900dc9fac7fd73f7d107987da46bd527eb9b988774c3f663a891af58912c6c7a388a9af5c52ac41e639eb8b69856c45b3931eb8e9087a0243d71e491f75ca8f43de52eeb8f96872b4157d26eb8fc88d97275d738eb05af87e4411f2365c9e75c75b415392ceb843e831f429b924eb8be18537271d714e10a5b823e43f22253d05184bdae2eda1d710fa449dae1802169d0a71828642c3209190b82859143b8623bc9cb5c54a46a460b79049685db43ada1e6d04368bfcc6c562c6b051b8538415ed2c6b9a45881ac50d6254b04674a1ae3c1a28ca9835c786c3db5206b84008238c56561e0d0f6f82b7c2ede1567058f873dc18ae08b7063087584158a39631c5087a0429f20b690ab282b4c2ba61fd30ec785b4c3ba6083305fe8762c2cd60beb0f558a2f47efa372b848a8320c2d4a24f09595c20043ffe1cb70a70831843ac21567058f873dc18ae1d0d0f408f3641595362b97c5878344cc61fbd0e5b82b142a7e28cb16658e58c29f20801046485d9c117e2dcb0fca821542f2e096f0fda8792c5f461d4a96e5ce52c6b9708010464874c416620ad7058b829245d9716b30ad985b4c2fa614ab0f7988b2e2db23ccb8b8c83172599709a70a8b853dc2e1e394a9465c30042d3a234b0b0c824643dee167714fe823e418a22f7491a5ce58c7a9708f90e674b52e3eee0b4f12a5c23e472c5394b8e7782b1441e6173f1b254f92e15a62c5d0f404d92e1192244b15d18a92e17661fb30b698774c39e6344b8ae98ca2a489716b30ad985b4c2fa60ad31fc5c7bcc65152f8b857b87b7c15be176f0ab382c7c39ee0c57045b8237c158a20f31fbe8e58c29f208f90ec78233c18ba290b0b8c8b4326517080115908f22e18ba2b9d0f404d22e2a1a175e9245c568c29b9388b94858b1e46a15308b84008238c3ffe17f104c487a0411aa1fb50fa688c2e3f1a0c4d0e8987fb26a1716490f24877c46479290b84648238c176615eb0fe48ea24517a1df10ab28592413661dd30bc5825ac122a16a504098240c19063ff384fe831725fe708c910b982bdc3dbe0adf0bb78559c163e1cf7062b822dc11be39630a7c823e43b1e08cf05628cdcc41e63f7d1cd0882f43f923a89062e877c413fa164917588a18241e708c90a5582aac2da61dd30b5987ecc574533738400831843ac21e8110ba87f4c72e71dbd14b9c20cc3d560c5c90b9cfecc58e62a731b39c5384176e0c3719394a9ce29c217369939cf1cc44e714e10b0b4f1ce3f7a34729639c53843a6d34738a70828dc154e3963047c897743c6d3fb38400823244cc63f331c99832042f9209a70f7382f9c11ce39630a7c823e43b4e0ba70fde88acc7e461e4b0aa585b4c3ba627b09159c238c29560aab0b698774c2cd60beb1d208e1b450c13f338400823242d021d31059882b5c2bae16170eab87ef4158a34a305244e4ce48660a37055b85adc3a6e15b70b9b82edc72c608f90f1b87ef44d461e4b1fd88552a486736d3040087ddc12de17ef050f8e58c29f208f90f4782d3c3f7a0ac517518792c169616d3041982b4c13e62b210b6c8bb4e16321e809b69c20046ca61e15060a8ea2417661fb3063985b4c3ba608330f25859ac15561feb16a98cd4c63c61f95042a82ed266a708e30abe875f42d052d538fce85c3c2b7e3963047c8773c3f7a3731046a831d26ca7080104648238c4d261f9d05c185e0c2e1e09e30adf829fc72c608f90ee787ef4158a39131b988774c3f661573045587f242aca1df10b2485acc2da60ad30fe58968c3d023d210b6649a4e100208c9188987fdc10fe1e9f055f8e58c29f208f9042785b3c3f7a0ac5105e8b684734228bd0fe48e44c3d0209f115908bd8c6c621cf29c89c2ec411aa263c9889c2004119238130fca82154176a1e4b0ea585b4c2fa60ac505d9856cc527a16489c09c232411c636e30fe482ecc3f660c730b698774c10661e4b0b3582aac3fd631e30ebe8578c3f7a362098f1cbc8c517a3ee3863a8bb8e594609829b71c77c459c622e30b6985acc6b4522e38a55857ac41c52ce38471855f43afa1fbd05628fac4150520e397918a2f45ec70ac50b24826cc2b661dd30be9825ac3de62d6384c185b644ac71edd062e4e58e172a097b05bd8786c3e362edd062d824c24cc70801046485fa43fd21ea7048b82ddc186e17f70fde82b1439b21cf30f798be8e2da617d305d9856cc57471fc91d44877c42c913da38f798a8f42c9135a38562859224b4708c905d987f2c3f921da90bd482b325d4709ef0b7789a8e10020c75043a8fc8c11aa1e3511c04b28e2dba0c5c9a51c5acc2b6616d30be9852ac3a963f239c18831d25e4715bd062e4dc8e12a21fc89391c2ccc116616d30419857ac3ad6277c9691c7dd418193523997e82a7c6c4539238eaa88cf418ea28bd1f11c83643c952e238b6982eca6c47) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155b04dd8561c3cb609270ba485c14193a16890ee189f7248df306f1d5b823e4644d306f8600853245e5e1f81199b8b2dc2c36091b0e8d85c6c15721665042c8786c2a360b1b0f8d85e6c13760b9b0e6d87aec12521ef918578546429b21cf30b698a8bc2ec22a7d13404c2be29920b0505548d9725e5f08411d97859946ecd3b2f847c853e47a5e20271db34f4be10b22a2f0b69873cc7676176d04368a9f42b6e16370b5b87ef4444e2c2e9517c200415a63e270fe087a02585f0c5d0b8c85362485f2137101782b142e8a3eb69017c300429922a2717bb8c33c2d2e086f0537855dc395e16af0ebb87e0411f2161b0e8d8753c3c360b1b0ac38736c79d609291cc8826bc2a52092d043687ef42f5e20f31b254c33e11923c8718fb8e13c2a2e14f7048785c3c11f214f90b3b831dc2cca0859170b82c6411b21cf30b7985b4c3ba60bb30af58f89c2f163a89145e857c4122a0aa50fe44e13e180214c90fc08586c3a361e1b058d8561c39b63ceb0494898dc2a523e8f1a2387b7c2cca08590fde8863e53ae33b69f47ce644125a086d1a4787ef43b7a0b1f056f8237c41e60c5c9a47cc23c708e1665042c88fda611f08011b1b8a83c15b223f70e7982bcc3de61ee50af2859942da609d30be98911c422e15f30ff9856cc163209d9051c879043c912a0f842c8911c422e0b190b6c873cc15e61ef30b698274c2fa615f30a5587fcc2b6609d9062e827f474f123f7846482b64624e1cf30af885b4c53ef0bb30fe44c7de180208c90471858943c4a1f7704b785fbc143e2d4b0fc0821643a362ca7058d856143fe209ef043689a025eef08c904718ccdc4a0e2cb71f5b8f21c2cca0859056c873cc2da6153305d98302c151633b7193b87894124a1dc913134c9de299231270f788c1dc146e176d0ba48f9f475f530778600853243f021d1b058d8736c1252152916db4cede11c60b830fc1876125b6f08c9189389a042eda086d0b5b820243f913eb78600875dc456e1536935bcf21c416d3ab78600853dc2e6e22b78fc085db473212cb786008ed9c2eda39910fc0823e42ced20b784718599410b23137056c82e0c3f0637fa999bc300429921fbd153e8e6443f023e7d149bc92441251313796b382002426f0c010ac0821045dad36379e438c8da4c6f25070fde8315a546f2edd04d44c8de77ae24471a238845c562e2e170f728579412ca1e65047c8233c3f7a3197056c4ef5e11c61665042c8c75c17061f830f6f876143f7a29d79ace82a2a63af3dfb170b8fb5e3f7a0ade976bcfc9c48ce34d715138e35c4a0e1fbd1d9d875b418ad34d7856285d1451cd38d7986b8f21c2aed30d794ab8297c2d5e38470b32821647676176d0eb6821b42e6e0b1f0f4f87ef43fe2312694abcf39c60ae086f0537823e429f21d4f0b478e15c7676092d0f36821b4175e27eb0bd74e15e3f7a299704d74c15e742e24471a238845c562e2e170f728579412ca1e65047c8c65c15b21fbd04678a65e3ada3b3a98cbc2004119208e30e7982bcc3de616d304e985f4c15a60bb30af9857ac3fe615b30f4087f2413b2081305f8877f43f121729049c4ac5e10020a590f4082b4c3fa616d30419873cc3d563f7d11654845e11f214f906474b85e100229871fbe897ea742f08e30b328216447ce29871efd876f47efa2221142385df43fe215b905058582c13a61dd3048587a2c6c4d23e784008238c17061f830ec282a2c2d1616d304e985acc3da617b30f408ea2417e2164904968ecea79cf376714738bd9c176e20e7051f4a39e2a6e15af1073c5db43f223ed097b3c599456cd37679db389d9e2eda3b3a9db3c23e43c6d2b6784008216468ce1fbd16b3cdcc415b231270ee9873cc2c1616d305698782c15161f6b0f40873e414420c090ec28b40429453467953e8ecea48cf08c90471858943c4a092506338265c16ee096f0bf78287c3b921caf04778b52c3f221745042c8b29c2b0a26a705f8874dc2eda3ed09353c20043d021ed304e9874cc141635249653c2a2c2d1616d304e9873cc39563f7d056c4fc9e71f63b3a9793c200417e215f10f408e28415a61f691cf54f49e15a615d30b698774c2d661fb31a6c4c49e15b229791f13c782c151636278e7c856124c4f3525154e85612544f3d4719034c89e404e17369113c2004395616ab0f558274c2fa60833157d4c09e2da60c2a9013cbdac2ab60b5b0f0d82c6c3b362edd172e4cf1e11c60ad30ae985b4c3ba61d8b0b3587ecc17d63a89145e8dcaa5d8f158905c24db1e10021e81056987b4c2ba60bd30b698274c3ba617d30ec585a2c3f660beb0e858ea24517a1cf9048a85614154a15f11c504f51e100208c904408320410220c110f7382f9c3f4e3f7d047c872ac174e09d3042c85994141609b89623c7f4c3d013447847c8773a488f08f904e74e11e11f21f4e9423c238c530e3f7d111085df42bc615b905058582c13a61dd3048587a2c29d61cf90a5187612530f08010e5585aac3d5609d30be9820cc2d161d0b0fe98bbea450f3e4b04004f21e100208c90bf487fa410320c1905808236411f21cf3053b85b4c2cca1533060582a2c137235250ed4856124a0f0801046482cc42e621697047c87c5c10b21665056c880c42b09320784008232410220c110fd3823e4174e08590b3282b647a022a290e794dfee40621d8493fdc7f4c2da608330e7987aac45953dfb8400821642cca25fb856c873cc2da60ad30f0582a2c5df71e810e7c82fc42b093afb90888556a55f7168b0e8587f4c39f21e8106048561249f714f90b1b4e3ee125a176d0eb6879b410da257b153e874dc2b6e0bb7055b8783429f216370fde8e48a4af7263b18bd4e5ee2fe20bf10bd74c5ee158a2e7b145d85dba5cf7247b1a3d8583c3a1e1cf70efb853e43c1a3923043b4d1ee797637ba923dc7e7c14be169f058f853e43c1a39230ac74deee11922ebb0faf856fc11ce09bf055f8783411f214f9130d82b3c3f1e1cc911598d92a5d7734bb0f7382f9c2ace14f90f068e48c3b4d3cbb862b878347e65) (ReplayFast.packedGroup 6 0x1eeb04b18798cef42081337d0c764c6a520c82bbd0c250c18b957a18b5782714145d47a18bd687eb43ebd5ba18ea19ef02d7433481161c94c82e7430c5b299054e8611c61fb306398774c10660aab0ff59d6864ae20c5caad0d668412c565a184b285c8c6b0277c0acd0c5d0c18b969a18b918798a934314e30ebd8589c84420b94a0d0c5aec3f7616f90b225ba8616261513048a8320c2cca1502a350c844412f57aa1847182ecc18e616d30419859ac39d61feb1dcc87a0ab9437c2104715b2862cf20879045e8740aa94315a90fe4592862992249104948539461225680a450dfc84180170a184718302c2bd678c0a050c2ff4ae417f218f18824c411a23a9ca790ca0143d057721ba60857aaae4309831756858e28e4308c90e758c0142da609b114fb5cc862de614d8a990c30043c624b01046887e02ba4314e50a6882e54b5021e30aa90c2c8c1025652184e987aca8a4308e33e008536439e60af30b698274c181615eb0ff996304102616a5147f5d88629c6155b05ad8786c16360bdb0613875ec2ad20b95048e908863f4a1e12be10c59ac39d609830a898258ae843166b04c15508611c61cf30b7987bcc2da61dd30be9857ac12d61eeb0f419ff06130609630f318764c451177c1847182a2c2bd61d853de0c5c8c10255bc18a7182194978327dd0f8e5cf0618020b950ad2857642cf20aa1063c5b7062d6209710f3b87314bd8165c18600831b473221f8134e0c79c443b949c18a648216c39b62c3cb0e0c750ca98276c104b157b063e866ec184b185814ed830aeb2b60c274c2e1566c1860087a8419421e78ad60c300429921e3104988234429a22adca160c30043c6209310650873043f0174c18b6982c2aa9831cc50ea187294180978c184099630612062aa0b460cc9743af548c1860085d243e921e0911805030612d214c906349bd062e924f4185ad82c6cae830b870f8e59d0612d641410ee982c8c63b96b418400873ac2dd61eeb0b698774c2fa65c40aea0c20042cd6096b0eb585b4c3ba60833056982ecc2a9608b32a205c5061026514197d083172c2830c3d0a6e5050611c6166b04b585b4c3ba615eb0b758e8c4102546418b1087b42f483265d0f685690615a61fd30b69820cc3c96166b0f558bb8c3b695c41856982ecc2e661d4b2a20c7a044142265d043a878843da168418e758fec42dd57041846287c8c3cc560419b50901062a4622e0bfc0c300429926d81059d85cec3c36151b0e7d8756c13f61d87064e8787414d21d4904e0825d49e0214b4b6c0c3004de021dd9338099204a1021e1b0423972043e7217390b6094a02c30314c9134082c6c16b617490534831a4ad030c9d05ca87e1c1936177aad40c2dec3e360c5aa540c5b14298a14aea940c5a7416ea4f010bee85372b9030c010b4e856642b825481a78085372c90314c90afd877ec16361f1b05c385d6cfe0150818a648556c2b0e7f018ea4829a419396f019c48824ea9e03169d04ba82cf416e96701ba80830028e031f5f0e968237ab60309030edc5ac067122161aa580c5e4412617301860082db43e921749064e827042d1217cd04ba5d40639821ec10b9c5940618024e010fc085e441262179b0f0d8532411b62edd0494824c43ce23f38a700c53242c361d1b0f0d82c6c2f361cdb049882144125172018f448f272a4032221064158806100217611ef75f00629f20876ae00c53e4109d6c018f31873ac2da61e0b0545873e43b0978018a7c8769ab00314f9058b5a006594e1584a400c232411c60a250a8f87d4c12293fff840087e8412c21e8093ffc218c5fb60ad11a1f4cffe5dfe0b5a91ffc200411920ad305d9897fe6e461e809cffc2ff4127129ff9fbe85b644ac627229f7fc57ec5dff0b1b05c38f3aa4dff15f10f328561255ff1fbd0bda4cbfe17661fb30b698774c39e60aab1fbe85b6251ff1dfd0b1c4c3fe2ea217290b684fdfe594e297f0b69873cc15b21f031fbe872ac155609d30ee98282c3be63b8094bfc57cc18161e0b0fb58f89c3db21cf90ff8856e43b0a09030a514f1fe17d628bc963fc9efc1191347f8464858cc16661d8b0b688245429521d9097dfc7b4c13a614f293dfc52a42e520915113887e22477f15030b7e8320a5b7f17510b684d6fe15a615d30fe985b4c3ba608330e79859ac17d61eab0b6c8a2f418ba1edd04c14f2fe15a615d30fe985b4c3ba608330b3582fac3d5628bd11884dcfe166627230b6987bf46661333f84008238c173a157d0ebe82a0c2cd6096b0eb585b4c3ba60833056985bcc11662a3f8f4085b64128209d09e1fc75f415052c3f8b2385372687f14c916ef82e546a1a097b05bd8786c3e3608db062d824a472c614c91f5e82aa412612ddf8abc890bc6fde0ac50eb08538418c228df05f48269c2a2e1d770fbb853dc121e170f047c853e42cee279f063b4a37e41be3d5f0e7b4837e643e275f1daf8f57c2acd275f9eaf8315a76bf335f1eaf826ba66bf355f058f8f57e3ada2d5f9d9d8a67a6abf08010f4082b4c3da615d305e987f4c2da609d30ee985f4c106617f30ec582b2c2cd61d33050585a2c3f661df305f58742c3d562b9f1ccf49e7e2cca08591b634ae7e119208e30b12824943b922d4b042c8d492733f1cf918cf4a67e5aa20c0098cfcc47c488e211704ec8fdf45e3e1ee50ef2825943cca3c9f84648238c3ffe08130fe4877f4130609390b48874325e3f08e31d448a2f4122a0c5d055285a9413fa38a104098320c2be21d9305c24c47e11c61665042c856142be226a70bbe8db1c3db1321f840087e7417ce15d705378d11c3d021665042c87b4c676e2fef84e985a2a6fdf0c0117b78fbbc6bde2def117782eda7bdf16610f404b7be6dde3aee9af7c3004186e08f90bb68e644404e1f809f77c300445de0aa69b77c300445de16169d77c300469de1d371177c5db473223b3b0fc04d3be51de16af0ba2891ba51df20ef0ba28c1ba41df153713b38fada5edf0c010a6485a7429c60a19048c828dc2eda3e7d04948236c29b616db0f0d8546c1936)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1b0a8d824ec11760c270b9d8784c11721dd93bc497e2616c617630fee8548aef1314e305518314c16b21e78bdc4c532415521f49054e8c04416b553898e5f98e263f8a1cb6a1c4d0b042e917d898434824a2bb1314c90554927c29b13085112805d626119208e30eda8792c2da60bb30fe5857ac3f92081304048228c3d997e898bb6872fabd131e1b0bcd90b029d1321dd0ba48a744858166898af582fac2da61dd30f258574cc40226a2a944c586c11b62500a144c2f7c296e1e2f3644c5dc412da21dcba44c78343bbd5489b04487c7c147e083f2384905043bfa09fd23f887a0ac1130bfd2f8485cfc8e115f0984718760c17060bff0b3187d4c6df147098fa99050413055b098400823242a7216390ff082762c6130ac50e5b50c2679b26200be84c561c49026808b684c546c12354d09934082c6c3a3615f73b04514262a3616190f0c85d74297614c71e1e5442671220c26b084c59b43ada0bbebf04c22dc2cda0ab6b704d5824ab414e09a3048237aec136809054e55826137a0c5cb304d49c42c2d4609a3d0859b4157d5a0986138589c124e1e1b058d8326c2f361d1b0b6d96b02d8131dd30fd98ea22e81308011802859248e421db11a9e560262a361d26b404c561c2f0e1e1b0f8d8236c18b65ac0bff8c5b542fe95ff1859185c8c2f5d4ff184328264aefe3085b24e083144126147f184719c50411c61d932db052fc6c40208990b6c54fc63e321e80b1f8c5bb4192543f184718302c2bd608130481875943b7155f18400823243a6217310502567c612c676c10502527c653a20930b8f8c5bac3ba60b730bc59dbc2fde308470f0d8251adde32dbd047153bc64ac60c82bb78c232411c61fff0b1287b243b921ce9240052bc6119208e30f1282be2c5e308e30b59826cc3b6616d30ee9820cc2956096b04f59be843cc558f1bc888327ca1e148f190f585b62e1e329d12450543c6c66209630e7582bac2dd61eeb04f585b4c13a61dd30be9820cc15a60bb304798302c3c160a8b0a55821ac2bd61ff30b858562c2f16096b0f79876cc92e20b7917ce525c6100208c90471961c4b8e25271057c82de4d3a20811060885404f9a20c052a6087b9410265b010b2c549c6100208c90e9882cc418915c718ff2991c4d622169704e28325ac8e30af91d4483014f9a15871854290ac418ba1cdd05bc82004119208e314408296410b214e105d0875843d021fe106088269c12ce16c905d38559c7e2a5ab123588738c12ca6eb1048a97ac43b4e09a504fc8209410f60c7b0f0d82c6c2c36085b299057ac613fa1e38b758c7f942f121d890f02873e4170946b1847188efc10255ab18b4e8238c3e4617230a7399cc4102542b18400823242d3a08e30e9882cc42e6215170fcb8292418920ba10af282e1429c21f230b918317418ae1757040987374111a67318fd685bf469023495058d855542bf60a472a4058cc6100208c9047182de4b7a21d31059885cc415ae4031064b827142d2e08592c18831242bca64310b69859ac39d61e630b91948c4102615133bd08320c395609d306358540aa4631deb05f58274c3ba60c6b05558317415ba54318a818320ac8630a8b384885c8c170958318b59876cc2da608333848827acd3414031b688820143fca0c490b59876cc2da608330a55827acab415bd1840090d44fba22f9d2048825ac10422f94bee8c2004d9a27cd134e88ea243f6632ff0ee9820843ac23dbcb4e8c200483a2082104908f68c2db141d184009eb442da61cf31440875845fba1e8117df85962f5a308010569823cc3d0216590eb082ae479d942d1a34882002f9a31fa704e285e9ad9a308010ea185d0ccfc22881041087584100208c904718317439560aab0f558274c3ba608330a7982fac3fa61659040987a04580a1d650408830447e5153518ff285e2410094351852c82164812255510ea185d0ce6215551840082324c0a215e50ff287da416d246510b69873cc51021d611c5087f84182209a704b39f144174d46518f0582a2ce1221cf90b918798c170a1eeb0ec48f652f8a31cf30bf9873ac51020a39382082e8429c21da70a738559c7e2a1fad14e89ae82c0a3080104648238ced221fe10608858042d924d910f31826142e461e85384885b4c2d661d8b062482454548a0b1338a05364611c61ceb057585bac2da609d30ee9852ace1221ff30ac585e2c18ba1ce304b28245415ba2038bb48c2004a5221e632348c73ac3dd616d30be982b4c3de67b10a948c200411c609850b9187a14e12216d30b598762c2c9209150eb082c4c3d02254304095c24611c614ab0af59d682812308010f738be742cd6096b0b698774c15a616f33d88c7a043ac22880b588c2004fa2208c8b988c238cbfc208130b9196d82fa231d310b9882012da230b0b0b8585b4c13a614ab057595682f22308010464908442d021731056b9984416f26e113bf09a842dc2314d90e7985b4c295677a0b308c258c3dd617d30f7990982d4237c610a6c9968439e620d910a050846100208e339f0832043dce4fe105bc8536439e61ef30b6985f4c295615eb0f758258c3cc677a13de057f862bd645e105f553f86f8c277e185bc85364cfc31cf30f7985b4c2fa614ab0f7595682e7c37de105bc8536472222f9cbef0de584c6c20c9f24f08ea2417661fb322f0c5b4c3ba61ceb05559568293c3080104648238c3ffe7b6104b1873ac15d616eb04f585b4c13a61dd3041982b4c17661e730f05852ac2bd6170b0b65825ac3b660af930e083014dd8208130bf287b94294a1db10fe487a0413e2164912d88f7c42f821fa90bc98320c3d0636810e865ed862e864b60adb0c798cd6c32e310e7552d8618ba52610a5554d86474208dab1b0d098411c61cf30f7985b4c2fa615eb0f758258cb7421e62bcb0c238cf8c20b790a6c873cc2de61ef30b698774c2fa60bb30435857ac2f16096b0f758ea2412c61e630b919ba84102552618b69873cc84c30b790a6c5f18611c657a105bc8536439e616f30f7985b4c3ba617d30a55857ac12d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b985ca85dec19361f870f8e536e62d3a45b905b1829742a4545b9abcc9e6e6163657d8acdcc2f1c3f8e08270f0d82c6c1936161b046d85a1c170e1f5b3b5cc7d242e926ad9198151ae6298663f0bd5cc30043e921749356c9376485720ca1053c50ae618021ea10b44572e63d060853199e859aae97314c90fa48741416c60bc70f0d9a2e62c3608db2460824a2a1730c010a648542416120929046d8736c3c360b1b0aad8746c5ed61f80ad9cc53242e92155b0f0d8236c3c0e1f07049487a343c3a0a2ca69cc786c2a3615870f438cc0a8a730c010a64825ec2af61d7b0f0d8546c1636161b046d85b1c16b61fc70fa485d2416c65dd90fc08782412520971391cc55c42a4552398ba48556c3c360abb05dd8a0d2d8731f49321c85d22e87348c104b8824a2c87314c92d6c8aa02f07317090ba4889743c8948398ad285c12e0734bd90f40540e63f921e651040500e62e92225d04a257f6629c60c13198153f665e024a80bbecc5b14b4b157d98a71875ec170e162705ca890443e394bd9840085d8418ea17410b6c50f663e926ad90ba45776616e21d710a9153766180214c9049485a243ce21e5b368487e02d3b3169d0aad87d6c3c360c9b04238209cf7315ed98b4e8586c11361e1b064d82f1c2c8e7b98bd6cca5cc3fa55ad984849e962d5b30c010a6482c24ccb152d986008532429c660d90fc087824161209292a6cc5aa43e3a0b953c6cc254c3a3958d98fad9dd641936087d041385d8ac1b314c90fa485d243ce20929053487c72eeb3169d0aad87d6c3c360c9b04238209c29ba0c7d0bb154d662d3a161b044d8786c19360bc70b238b3ac2ec55559844689a02cab31fc72bcc821f42ec55959860085324184e162704938786c16360c9b0aad8746c2db61f490ba4999663f0215093d2cc79c412515a599fff82b62d4b314c90b0d8746c3c360b1b0aad8736c3e9217490ab88542412515459b54c8238ac8b30b23230c5116616121f80bc2cc532429c61cdb0bed875ec170e16270f09873942c3a34a105ca96f04125157998b4e8291c3f8e7b998a6e85d8c3fba0b62a5ccc53743c360846a9ccc5b54153a15870ec38786c2a360bfb0603894e2ab330c010b6a82dc412ea09a10fc05a6663ffe15fd05fe85fb43d223720a0cccfbac14917e998fe185dc416c61f4904138326c3eb566998422827942f097a998f0d8556ab5331f450ac25aa668c321ce329945ca66299214e3238c854943a4a172505338207c3a3e0b950fa9855ec2a36173b0b628238c8c321ce3299497c648e524118af8cc2bf43dfa09fd0a778263c14a214b8a38cc5d9cf4317b19862e852ac2da6166b0f4185b14b94247f0a18cc200415a61ed30ae987f4cb48216d304e98774c10660c210e758292c17d61eab2fe4831728233272304c18f1942cd616d305d9852acd4325ee8a30cd84a4aa517a198b9f98862b4331ef5041f5a8661002265d2ea08550413a16219b674872fc3ea665e92bf49e064e8330beb0ee98574cc40144198f3287f22f03368193e7498802d03308e32ff485bf415ba08130ec9934a418c55fe9862e87aac10661fd3310055fa6b8d27be9049f51fa65c621e4abdf4c3174295616d30f25859ac39d626a30f41957a411c61ce32e5082314d45155e98b6291fc2cbd356e904c1859ac12d616d30ee9852ac2a966201063a9bba4bdd3383122745bba6d3925d40a774c2d0c17b976e98ba685a32add30ad30ae991ba62da61dd30b3590ba2d5d320a10ab08574cba821dd32174cf1fc13057ce98569962a42ba56ce98ac682b44ee5252690e5f913a6100208c9047187ffc3ea609831ece8f1942cd61e6b04b585b4c13a61dd3056982ecc3ce615f30f6587f2c2e5614ab0fb5872cc3a560c1b0aa585bac151a0c5d0eee8277416aa14d510fc8318c3d020c1504f282f943d8a1cc50462854843a421e210f1a829c4d7921ca30ef69bbc4172609d93de4549a615fa1cbf0fa9991a4b8d316fd0b6e82b7418ea44292854591a6100208c90a648238c18ba14ab0e5582aac2da609d30ee9829cc3c96166b05b5873ac12e61fb305f5831d410ea1e830aaa932a439c615130efe857f42e261f132e508318c8b920c1504f287b14398a08c50aa082d0439526a290fe482334299a15a9187087ea43ca21e310bcd87e6c3c36151b046d8301c12523e110506858fc187e4288a654c238c102647f10ec9873143d860c62ac54c5b4c3ba6166b05f593ca2a1531e4b0aa585b4c3ba615eb04b593ca6517a1e82bb94d1f248e521cbeb394d0c242cd547298fa98238cc25255290e719f4a4a6530c5d23f893c8429557d29ba9482b7412c64d29a184873aaea5324593100554a611c608132e5085b4c29567091062e8258c4c623640b094c57ac17d616d30ee9859ac39d60aab16948260acc53348112c885d22f4531db51f118204ad45308e33a148317439560aab04e98774c11d60beb0e519ff22e85316fd056e89e5418c5442984718792c3a9616d30be9857ac3dd608130ec98318aff932289063157f2611c616fd056e854d410260b23063151f262d8a1cbebde4cf764b7931fa90fe45af26119208e30fff8738c19261ca305f68810439920a1ca6e4d2724102575c9856285b143f6d65c99651831d28b930c75056a8b8c4109569c9922083172939315eb05f585b4c3ba6166b055588c42bd9314c90b4e85c0c123a1e6924d085764d9417ac98f9f8784ab593169d0a718210c1486094ca964c30042d3a17030fc0853742df21e7d226485b942ab20944a264c25643b421fb90b5e5a3261802169d04a687934127a4f4904d485b043bea0834a7a4c538c2d261da50f1159d2629924349149b5ed2616161e04ada4c780c3d056b498b4e9552429c573498a6482f1c8a922110a1a4c30043a360b5b0ba487d243c123440aaa4c210c18860b62a2a4c53243f8e0827058d8326c170e1f5b064e829a42e917e498600853242d3a14e3134082c6c14b60b5b0f1d87b1c3f8e60410ba487d243c120a690484821a42de20c9d0f608561c3b0e) (ReplayFast.packedGroup 6 0xaa90532872e484aa0b830fc1828fc3c9e0a6f05c282ff476ba0a8ab32ac3004299252550fc09625415525ca50fa4549562c364d39048d50956180214c905a685c24161248650fc08586c3c36155b0fed82cec3e9217990b5882aa439727b9527ca85cfcbb294f9584648238c144a0925390a820baf72b1fff0b17876b43b1e0a2b0e8c8229413a6170b0f0257656a32a16610bc78c384ab2b0bfd04c1859ac12d616d30ee9852ac2de622caa8cac5e3cfd2a0bfd18705fa56100209832b74825acc4021e810ee982c646f297a958a718784cc5ca1627283294a5616362a80b14ac2c7c2d3e152d0f4f5725610023fff0f4087c642db15495b0a28825416f27094bc4ada704c0495895860082c24194243a4b84ac3004c62a09810f3887d242ab61d5b0f0d8546c13b62a36b38ac538c182657d8bd8ac270c6d420992b58ac5a742b4617630b9e82512c62b14e33012858349c4a691506099609415467c7904b887d24f3720b5ab48ad3494b14a1ef104fb85d9c117e7615154085c2416363b02bb0ad4194c5ca09130b9f8255c39de6be4b50ac2814dc4a0b84b90ac3004299214e304d182c243f02161b0e8d94d64d4b21e1b058d8556c3fb60b3b0fbd8201c178e17fb0fa485e64186a5ae5055482a4c5a461cb9047787a3c3a3240a0b5f2c2004180252e50fca8215418aa16af2b728268c16121f810b0d94d64d4b21e1b058f85a7c2ab60bc70eda87d24b5ca094b0b588790c13a60bcb062655b96b94a1f490b58855c4b3495ae5927085a72d5cb1f812572c7c744742161aa972d2194e9c962e58a719fd143c26157106139ea643e9174e586008532429c67d6505e087e04cb4a161b352c8268c3c367f4529ac8556c3fb60b3b05e387d242f320b63055482a4c3972175f0b30824fc61c239230bc75f596180214c90a719519413460b093e3c87e042c361d1b352c8786c1636155b0fed82cec178e153b0fa485e6416c616b105548790c15261cb90aec9e194125e64a5049f8c384ac0a178f0eaa82ff4114a5d04aa32c3004cb4a0ca135d25e19613461763043e85d7a90cb17450a6287f3aa0cb14e304b887d242ab61d5b0f0d8546c15760c270add87be43c261dc30f825ae9629925ca50fa482aa4874963a5b252824ba874b0c310bcd8316c3c361f1b0b4385e1c660565a5860087e044ef21688acd2c20043f2a0855062a85a7c3d3e4aa5058f821f4b37217630fb18748c3c8616cd062687f2c2da61dcaa552c238c3b6a75890f25942a42f263c54ae52c556c16b61e1b058d85a1c560564a58400822643e323380ac52c300429c617490aad82d6c3eb61e1b058d8326c2c361e070f8385a1c184e0b87041387e043c261f1d0e8e8268cba4a0b630ae187a32ba4b09a30f9a858b29a4b169d0a6e8211c188e0a470b238786c2a360b1b064d8556c2b0e1e870e6d8226ced716e259ee882c2a9c4b169d052e96094d68a09c33512966e416c56a25a1628da84132633fd0a938749c164e1e1b0a8d82c6c11b609c70ead9b0e4a58a1f48ac12c538c182645b90b298294c87716025860085a7429c67b8917889ac04172a1f811f6e87d242e9209710ab8832843a120b09134082a74163615870ec3830ec148e1ec70ee38786c2a36093b045d859ec2e765ec5052e95e642ca61fa2af62c5a7429c614dd117085e6480820a930e5c8304c2bb26f790f9e9ede2a58b1749356c87e8a858b0c0105e38209c3c360c9b0b0d8271c3eb61f810ba482c243a121fa2a462c21f42ec616bd05e38786c3c8d7f458b4e8538c3c266b4506138589c14ba1e1b058d82b1c80816b4586008538c3c260c2705138589c3c36151b058d8556c2b8e1d1b154095e642e9244590fd15a5162d820a34a4a2c270c18fa1f62a8a2c52f42ae96145b12287d2413ee1fff3b2282cfa9c8b17b90eec5d9167dba160d05bc8327c117e1cef04ab9ca646129724585868777aa48b17432a2c589162d6209710ab88825410021cbf3b4297a14398a45853fc29ea143f2a0c550b4f941163e86096311e883132ff0b08e30fff8760c2f061f830571856fc12c60aeb0b758274c3ba6170b05e5874ac12d60a050626821342fca1fed0a7a82bd4130545858471855f43afa09bf0fa18258c2dd61dd304b59ac1411055e858f9785cbc145e7a84bb42c20042fd20c1936e0877daf50b6b053b0293c14a5094a8584ab9ca16e532175ea942d0a1416f24104a142c2de411c61fff10fc9186439c6092f0ba18258c15d616eb04e98774c127e0bcb0e95825ac149a09830f7e87fb29e0b08c90471828943c4a16ef041787d0cb3e16b058b0697622960b085b0f9d875ec186217390bdc82e52ba0b0bdd0f02876ac2fa6088aaa82c7a0cb9723c550b355e416299216a90bd287d242bb2155b0f0d824ea820b7b190e5f5f81629c60b870b13880443e3976058e62824baac0b14c90414857dcb4097a058b3e85d8ab40b43f90aad8756c16b658d90f0d8546c1636161b06138276c170e0c5d0a5587aac2da608330f2587f4c1002175f3100831d410ea57f905e087a042eaa30e0abfcc200418021f810420879c43d021e350a9f8bb74c7f35bc104d450fe6299214e30fa485d242d621e71055485aa412e2092f3e7c82c6c3e76098705c395f643e3a0c130e8e966e42e120b630ed78790c15260b450a5c831742f1e14ab0452874642da67b48be7cc200418021d1b32ac8aa043f02175f0ed782f04168a0c5d0a5587aac2da608330e798792c3fa67038b7bcc30043a121ea1053c85b92cef31f491d3e87c12f6f30c010b4e8538c3e9217490f38825c42ae21f81054e89a043a121587058d8786c12b61ec70fe395e6411b608bb0b3d85d8c9b72153d3d5c8304c2dc94e798600989e44d020b1b052d82d6cc8f21f493a5c82604ce9216f0b13cc53242d5221dcbe3cde6e416b61ec70fe387d24e4720b62b23cc30042d3a14e30e8d82d6c3d8e1fc72bcc87e043e920b63052e85a4cbbb14fb98a649aee416360b5b0ba4831a414d243b8b5dcc53243af60b8705ca825a43e39))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfb0413943b4172a426d0f389fdb2a1db14e304328a7743e397f6d8a648538c2d521f1d2bec8294c906a5fd8a3b6c53242d3a1f490ba4879c42ae216a927128537410fa796d0f0d87dec3df60bc7051a945142ec5796d86008538c2c3608db0b439ab643f021ea104d0999b43e3a1d1d0f298294c9189666d8ec382e1c2a360b1b047d857ec146a1574a936d89e4f129626da5f88317284db0c010b4e8538c2a2a16530f099251429ba5ae50a5e821f42b86157534a2826a2a0db160d37d68825280db3fff3fd6c5b64bf5b0899062e5beb6c4f278950e5f5deb6299214e32896854542d521da50bd2821943d5279050fa48556c3ab60b5b0fad8786c2a360b1b064d8766c11761e0706138276c11f60b070b638216c170e08270f098564cb55a1cb5104a8c254c4f17aad8b86824c2b55b1fff395696f04167d72ad84c690ab4412962ad841e87d8a855b14e3313c87c742c1a0a530f2990cb4c65a5e2d05bc8200411920c9f379687c04110217c905f391c642acd6f2d8e7787c34f65a09f704ab9e8642ebd7b2d842e82ffc2b7e1e4f0f9787314a911632dafc485a72865b169d0f2682534e49a093d0bb19a764ca5b173d063c830043e1a0c31041a8260439a1512daa4a9d8d4e05a5a2d104a578b6ac5a1e7f046f852b4157d562dbd168577c2a5a0bbebd16c5cb48e015a2da11687d242ae2582cb916c75d412ea083d051a508b62ab60b5b0f0d82c6c2d0e0b872fec95f62c85b1fd70eab874b42ead582d849f872fc905b1d2d0a9f5c0b6169a403529269cf34cf9a0b95104a9b754f96a444d374659f363af66cb5058d879c416b61f48a5e6c750c192573cd8ba48556c3ab60b5b0f0d8546c1636161b0b4d859ec138e09db047d82c1c2d8e1d270ebd82e1c172a0a65104a8fb742c1a66cd338a9f334dd1966cd8a718748c2ca61e13048987c74103a1dcd05e697334f99b1e7119415733618021f812a66872d4d89954cdb926979d4936a617520a6825c4c69a092304c982bf495020b792b748260c2cd6096b0b698774c295616f3064f827dc2ebe1cbf203a83172c69b169d0471829742f46176538a6875e4929a090318708204c193e09f724e452536aa0a08e2b8a6c2b3c119e14ad0be7505362d3a09a93326829742f460c450ee887682cc9b169d0a6e82e8c397a16e5046887682e49b1571346454936184e59590f0d82c242ab61748b626d4e34889a17490ead96024d099444d860082c243f9a6ae4b426c30042d3a155b0ead85d6c7dba1e1b0a8d87c6c161a161b047d877ec3f020b3539ba85374146a1d3d0aba54e363ffe158d0ab8826b43e92092b0ead82d6c1066151b058d827ac160e0b870f8e87734397e094d0f218288c95020a62b746c300429c646f50ba48556c3ab60b5b0bad8786c2a360b1b0f8d8586c2d36093b045d82aec1776167b0f8385a1c3c8e08c706138276c2b7608fb058385b1c3a4e085b05c38751c3f021e132d868327c397e08bf2c8656c3611c61fff0abe875f411fe3edd350685834396a0b3504419d0d412d6158d0ee9858ac1359590d8fff98434141e3edd04469a832c21b169d0fff977d4d41a1cdf0a5687afc2ae243f50a6e87cd42a3a1e2cb506c30047dba1f1d3606826a42ae274350b50830c2d81b0c010a6485a742e060aa90428857648fea74350f9a85a842b4214dd0e81829e42dca40390b7c8308c13261e3d064251fd6d19215cd21fa94b2414461d4d04c982fd4106943f591d88208c3a995df58fff872d4166a74350f16856342ae209ad04d4830ac2c5616d30ee9825ac16f26ef50a8e57bd62baa14dcb77adee24161a160d199896354130546f586008532429c60b090b8487e04b2b2161b048d8746cd4b21e130f0d8546c163609130aad82d1c158e15270f3d87d242dca16b104b882aa4ceea2094b7badddd4d6c20a62bbbac238c2e467140b3bac9a042c1a088d2eba56dd611c61d8305c18298ae6eb169d11d8855d43fba17dd27f8575d6936a5e7530ba9e5d42abe169f0a5682c7af2eb69750f87925d2d2eb717524bac2de4ece971758efb852b439ed617585ff856fc295a1edeaf3ac547c2dde14ad0bb75d9d6d36a092327f882bf4130656e90b35879ac12d616d304e98774c6662170b0ad585bcc8f6a39d1254093ed480ea1f5f0b178763c16860a9904528781280eb14ad0eab8239c97e2152ea7dac7f5c182e15df25f8852ba8f6b17030b019b6d4960a15df0a57878fc177e15190e6182d5417b96db58b818580c960a1519049f852b49dd21cd505af5a6d639ba61b4a4dac57fc15be14ad04df586d611c633310b69859ac39d609830f4182bf49fe21e4325408317415561dd305f58204c3b260a630e5f5f2d629c616532a5a5b2d61802097b1cc0875eaa96b0c010a7198cd42e92155b05ad8786c1636161b0f838216c3af6160705c387e04172a09530f1685a84166a1f1d0b81830c43c620c51064658cd618021fff058487e042c366a590f0d964d42b0e17cd0f8e82cfab26b0c010a719d0d43c36155b04bd85d24172a0b0904a9998d43f017635843190f5441296635848d85c6cd4b2151b0f8d8221c2a0e3efca91ac3004178e08270f0d8326c2c361f5b1f405d0d61802161b0f0387c1c3f021e8d0584858b2906b169d04d190b14f7aa14dca01ac211c148e16470f0d82c6c1936155b0e6d8226c87b17bd584e19a89416c56bd58a7182d6cd3b20b1b0b298e84287ab78950b0691754dbab1e710fa48756c2a3609db19415175629c64e25276a8304cb04a0aa3229c9f1e4172a097104a993d043e914ed5bd4a82de4a5a956d58b4e85d24b14a4b990aad56b56175e152d0bd752b563a5e152d0a9754b569a4a14e32c52827dcb3721ef12d728790c15261dc33baa513563f921e6505c2563563dfa1ddeb46ac24fc2a5a153eb86ac56fc2a5a0a7eb06ac5b3c2a5a0acebfaac2f7c2a5a17deb7aac5bbc2a5a09eebbaac327c12ae176706008532411c6088d0f86999542e120b09243287e042c361e1b0aad87f6c1676097b0fa485e64172a) (ReplayFast.packedGroup 6 0x7d09054e5770e2cca08592d4c5370e91e20c5d2ae1c57743bba0c4ca2e1c200418c21d610f405a70e10021eab1af5820cc18c21d6116235fb0e2d3a14e30ad187a8ced8714dd04e18784acd8715bf0596829faf5874ac3055b822b4157d4ac38e9682ab42d6d52c38a74896c42c9142c38a649cd244d020b1b0e8d8296c16b61dc70fa485d24ce92614306008532429c64e7921a18542491820909053485bc4193a1cc10ec38546c14f66343060985a4cb5ca1fa2b1a1df92418c943438a648538c125208db0a6d8786c2a3615870f43832743f9a0a530e8e5250eb9fa6e430b069c00ac2870b9530c091a82fc8709292f448236adc8776430e5f5390e818214c8bb21c7d4cb10609f72dc185324d8860929046d8736c3c360b1b0aad8746cf7066f82b621d0d2416360b873fc15510e151a09ccb221c238c2cd61e6b0b698274c2bd60c1b0409857f4979940438b96854faff071f1d0f0e9be0e2a7e172d0baf5de0e3dbe172d053f59e0e15be172d043f5ee0e44820c00adc1dba0c2d8a0b7931c1873bc9509638384008238c3f2a085504b787e7c163e1db528548792c2a961d4b0b698774c2fa615eb04b587bacff817e83a7de82e52bd071d3905ca5ba0e11c61f9d0ec182e0c17ce15d70f6f8318c39d61eeb0b6985f4c15a61ef30ea585b1410020b7925ec9880415b21e810e90821d2b107080104718255cf2061f9d042e8760c1706178305f387b7c2b7e61750631873ac15d61eeb0b698274c2fa60ad305e58752c90060a3f0eaa831343b6a0c7506109140e14821e80bc81c5b1413ee0b7927015240e11c609630f319b8243a867e0385918e012bc071fc1041087e129c0708010471873bcc0065e2d394287e5410aa1f9f058f85a7c3d3e1db533a08792c3a9609830b6985f4c2bd61eeb04b18798c2a265520a401c7c34e00774fd13405400e39ba14dcb001c2004180214c934fe8786c2ab61f490ba485ac42a120b0904948736c16361d1b0fc0875c4cbfa1f95062a82c7c2d3e0a2f0a5694112cbfb72850baf852b4127d59fd848993722d3fb14c9046d82f6c12520c010b4e854243c3a17492d9c8556c3c361cfb0f0387c1c138e1e8d0616852f485fa16a1045a50bf62ad234a13bde573f6396a60fcb67ec2234aab274fd858d8746c16b64e88a27ec5d5cc85a64590f315a3f610025a591fff82964547d60fd860085324612a2681058d8746c12b60b5b0b7d857ec3e92174928be87e043c122936a9bec7d4c127e28310ed78733c2a7e1d2d0b3282164d801657d8f41915f6500a3330bcbec74b4ce81597d860085a743f0209a13916545f61802098104e093c0412ea14b50a8485c24d5b253613980519f63e867a7d840985c8c14c56a7da5e08538a94fb17450f375c9f611c646190409874b4939217deae3eda2e429916c7d8a64824242eca2738aa3ec547c13de16ef0fa9874b49e09687d840085fa43fd20c190f3b90984100a5fbdab6082bcadf7b1f1d27dede36429c577bd8fb285e8aaf7b14e52f6487c728f7b4dc904715eef629c6169304a65aef6299208290a949deb416a617530fa987794102a0a150b0a87854a0da209538de872fab37b14c90b5487aa4e83971bda936937b4903a173f3e5e9daf42ebe1767239e5daf610020a810b408575c42820c970af582fac2da61dd3058582aacf1797cbd84b887d242ab60b5b245e8786c16360c2739ae5e2f6d62255f1345ec577418b948bd8aad8756c16b61f5b0f0d8546c16360c9b06138749c170e082722ae51cf6f33a7e5d0fa48556c3ab60b5b0fad8786c2a360b1b064d8766c11761e070613823ec160e1d27042d82e1c104e098d22ae8790ce6ba08bf0a6485a7429c66c3d0f268570c17861f1d2bec8784c29ba15150f549e414a1da1e53329685d8ad87b5add04648238cddba575d2aee8a2f43c4a092504b7877242dde6f550fd891f742da60ad30a5598804c4da32111f9151f7616161e4b06028ba8c2a321d190bac823842cc21e8f135385e9410a24b0505a755776100215eb05f585b4c3ba61cf30f258574c1556626d0fca82154c52a1db4b76ec200411c617e9060c82ddc3cee63ed060256b76100208e33e6e85fa416ee1e7731f687812f9bb575d04008238cf1ba1f95042a825bcc52a7a28bc6ec232411c670dd0f1290d72e1bb08e30409857ac17d616d30ee9873cc2ba60aab313655d7611c6082f0517874bc2a5e4ad533448204ae6bb14e30ed28770c9439435d850282c2c2e1616d304e982b4c29560af33136515762d3a14e32d7282d8c29ba50ed1b509af549fe21e12bf2ec53242d3a16b10f38825c42ae216a927128537439de08e30a7199e74102615eb05f585b4c3ba61cf305858574c2a160aab0497901743c8622e12d7282c6cafb20c132cdc5017610021e05050285fa495e20a8523f6989b2cf3b08e30fff8760c2f061f830f97856fce1aa0a050f858322c3ba60833059585f2c109a0c4d0eaa87fb2f33b14c90b4e8238c29c6524d33e6924742d621e7104b8855c42d520aa92712948d429ba09a32d7285d8cf8f21e43054982cf4182674352b6a8786c3de217090bcd87f6c167615870f86830c42f321f1d0f28872e4103a671d368e9bc7617061f830f979a85414dd671d84648238c3c4a0925041787a3c11de0a0505fe874643e162b5d0b1c5b476119208e30409877ac3fd609d30419825cc18e65bc8a48ec7d242ab61d5b05ad87d6c3c36151b058d8326c2c3609db0e9382e1c104e5bc1390e82e52943b67150f095c876180214e30f8e95f6412a67b15194191164ada9741d8fa48756c16b6151b058d8276c170e63f8a40ec532429c608470623900d43c36151b0aad825ec2b0e1e872a6c87d228fdb08010fca8215412de62950f4f92a942d5d63edbb908204a87db0ad7064b957c4ee422140a6f6c2c34adda084706238291c2c8e1e1b0a8d82c6c1936155b04bd8561c3d0e1cdb044d87d24a5b21748ab76d1db42ab61d5b05ad85d6c3eb658d90f0d8546c16361f1b064d85a1c184e09db047d875ec170e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2705c3877ec125215292de09aef4162a540b0f419902c2cd6096b0b698774c176616eb3d05948e4841609710f469d074f3e60a230ea68264c190a15c1059c82e62f41708c90e918768c929a1e6305b28305c3f91420b860085a74a47215450b16825c4c7e5540b84818f52ac817169d0f41825ac3ba6162b33f98748c17461da305e69253429ba73750eb29e7cc11f2714cb3f9c30042d3a52390aa2825c49be61e8d0b1698fce157a15a10a6e87e0418462f7ca6f9de7cc8de575f38a7487e22abe76a5927a09ee0a8be71f4305315e7ce29921f1d0f0e824a42ae259bd21fa587ce16b65972a0f9c556c3ab61e1b0a8d8781c160e098d0aa659bce3c360bc6a379c30043ffe158d0bb889a04144609ad0ea68264c190a1cb50ae0857d4106974f3840285774140964f38b0b9a3cce1e658f3850a9e9cad1e70849060a82922e1e716b304d9856cc2da61dd30be9852ac12d61d4b1f7155dce3c360bbb0aa251dce2d3a7273044d94d64193615a3161f54dce12521e090fc050dce2d3a58a326b997bd416e94d73860093c04b1461dd50eba9e5ce2e6a1f80acb9dc9ccd2e71f4924b9c55c4ce917173b9399b9caa2e708e30fff85b34399a0b93050e5b9ce7dfe299136395d9ce3a6a0b350a6e82f543f017a738f0a8a2f42bd62c7933045c9ce180216e10af087e0284e70b4332398258ab8e70b1b3639c291c3f8e5ca2ba39c5c6413fa0bdcb239c8f4477394473840082324d1a61e150af287da416d274d33999854c43a620b310b9887cc4394e15170fcb85b5c3bae1697205982e8429c20c57044695acc9b666db3858d955629b6715fb052387f1c18ba14ab0e5585b4c13a60b0b0e7585a2ce0825a990feb85d64b94653510be28325aad671cdd3159823e4b0021f170b8c82164bb862031213058ace2d3a3481058d857ec148e14dd278085554a1661585054585b4c39e61dcb259990982a16708593ee187c5a81670a490b5987acc2b6616d304e985f4c29560bcb0f7983174ab8616d8a599c5774189973338bb39f4caa6671759062e8730c3c097d3384648238cf0661e250b338765c2ade1fef0b0f8778c395e1ff1231982e8429c245c30bb787b4c13a6168b2ee182d3c11f24fa2a319c2004eda66801042c8296418ba7cd30f4082b4c3da616d304e9873cc2cd60c6b0b6c87b74a8617833840082324d9a649d30637859bc3aee1e97043387abc3f9220f31b2582ecc2f661fb3197f8753c2da609d30ee9823e439e61e4b0b35853cc2ba60ad926b187a043a420c5d0eee87ed4cec67062a4e9c200411921ff10fe48f49c176616d30b59873cce5a576d38400852ac3d5616d3041985acc39e61fd33969c292415b20bb12169c29643d017cd385d89066457396cd3863087584714174d3847187f8c3dce0ad717ce8e50c751168d384719d08c9726097d0ebe87f8c3dce15e70f6b8243c18be1eff0f4e85b8c2bc6086f0ff89054c174214e122e182b7c15a61ed305e985b4c13a617d30b5985a2c3a160c490bd8873e4bb86244727d18273a82a708010b248f49c2d661eb304d9856cc2da609d30ee985f4c3c160a8b0f65857ac1796176b04b587bcc3a962f9d1b1082b642db21f530ef28583410b20a5912238273ca0c61e810e7c85b0c1762174105c283134edd21fb5054e82b7c93c67d08a5c9d364cbb2652a32ab187a5c10ce5c12aec9c5f84294e5c12a6c9c200411925a1306308758429c26b130ff898a4c10220c110be49e00411f20ba7042c8599413720a0b0b058274c3ba6090b0f459cc84bb861d190e7c58a4e119208e322e182b4c3da615d305e985b4c13a61dd30be985acc3b16166b0b45831ac17d61d0b0624856c42f6247130f129770c11f20b4ea389c73e4517a72231c505ac4e3f4e1caf047c853e4d38645c30ea785a3c15a615d30b698774c2fe61d8b0565859ac3f660beb145e9f84c2aca3ff319e35f84e11c638a10552824543aca08131e4f877f42d720c82ad09df98c544e5563047c8d7ac3a9e244b1b1e8d92ab8274e6305d09f98cc3c609a704b38279c2fce1fa70ff8859242d6609b30ad9876cc2da61dd30be9820cc2956086b0af5825ac3de609eb145e82b642db24e23042c8305c18ba1cdd044c87b742f4e0983064185f142c1a15030ac98edf293c70c011cc89478e15c26d62b0f1d558c18de166f0ebb87abc6bd66ce31cbd9618c8dc708010569823cc3d020bb10f24856cc4f3617d30f799358c15b16ce38400859247a4e16b304d9856cc4f3616d30ee985f4c11e615eb04b587bcc3a9628bd056c85b649ac61e8133b1c200418020bc10e90831743dba1ddd04c187ed42c1a09af1cc89b58e13c21f80a6b1c2004eac70a010b2c5558e10021ff10b2485acc2b6616d30be982b4c29561ef3223182b62fcc7080104649e98c11c54e6384008232411c652a33c319e98e2c4a1e250633872bc3fe216490b59856cc2da617d3056982a2c29561ef32d4c9118e14b23c8abc31dde8c3b5d58638b6985acc90c7363d1a855c18e9f4609aea831c20042f621e49247885acc3e323f30a7d1c22349a1177a3840087fc42c9216b304d9856cc3b6616d30ee985f4c10660ad30a55857ac12d61ef304f582b642db20a59042c83174573a08990f6e85c643d021da704d38259c2f4e0ba70ad28a2f4e0820983060b858342f8a5d2127009d822a5470c610eb0853842ece68a2ae51c5a74b14665590fb1875d416ea14bd049e85372b1472ceb0b4e5a28e100208c9047187a0415a61ed30ae982f4c2da609d30ee985f4c2d661d8b0b3585a2c18d61fb305f58742cbc4616250f1287ddc2ade1fef0b0f85dbc395e48012aac87fc416360c4905c285ec43a46082f0be299562bc4776230ff8876ba9c4728dd04b15d88e11920c490ad885ec439f228bd0fe4876bce44708e32ee187994170a091504518204c3e265430ba11c2004119215310e9882cc42e621f310e538545c3f2e0ad7330485a5c2d661eb30b698274c151614ab05e59370c174214e1062b82234bb861f1721e1c23e4fb87) (ReplayFast.packedGroup 6 0x1cd9209dc5b14a8417e3b9e6c859aabc77155b0b6d9c56a9c770b793fed5d8ee2992169d0a718586c12361d1b044d8786c2a360b1b064d825ec29761e870a6387c9c39b6153b0b138591c3c2614dd0e729ca6c15461553292d97b2412517fdb84ab93f6c39de6e9aa7eddbb6cf1b65bdb1e5f93a6ce8b6519aadedc2004119208e30b12824943bc647e9063a821d42eaa33310b69859ac13061e8332e4872ac3d5609d304198282c18d61fd30a818eee43d016edb85a985d4c142a7adb0e779c50411c57adb8f7e82d5418ea1e4b0aa582d2c2da61dd3041982b4c2956086b04b5827cc1506328b0a815e36e16aa29e4ac6dc75cc3b1676f0a46dc5dd4c9360c5ca86dc5e6c10b61e1b058d8236c16b6489aa7adc741c160e1e1b0a8d8586c11b61d5b0ec39d96a96b71e1b058d87c6c2c360b5b062d90e243e916d5b92c887d229ab70c010a64824c43c621f510650824a415521548a4adc7bf4a8b1715b84b69226aa2b729ed0bcd5856e299214e30a928749417296e5b8b249696c3c91765b8600853242e921f49306c9bcaab4b708010464826c43b6224d8a92dc5324105217a53f415f16e100208c90bf88bd6298b71e210f405d16e10020c75043a82d542eaa14c50f408748418ba14ab0b6985dcc39e6166b0e6c8260c17fa0998abcdc238c29c60afd0afe8204c2b2649a10f09854542b860992a1cdda66c4cba0bb30fd985b4c3ba61e4b0b3582aac7dc5799b8fa998c6ca8b1699ba14d87b42933714c931958538aa3375e9b310082d54b8d57e9bb18d971aabd370c75374dcf2fcc4014e9b8f258552cad3716d30ee9852acf537096b118856a6ed77a4942b54ddf81412514a9bb5de9d90ae537161d0e7285a8c2aa5429b859985ccc4e4616d30ee9852ac2a9665c8b24dc7bf43de9449b847182b742a061d9305315226eba961f48b84ddaef4b9f9509b858d8746cdcd5409ba4f18fbfcb8e63480b78dc2ccc2e6616d30ee9852ac2de629febd8dc30042c4e5a09058d8278415c23978b18dd346c13063c6504b5877745f294d1b8b6e87b7470720c74b28dc238c3e2615130afe82814171a0ad4b88dc24543d721502b08dc74fc9c360a6704f385f9cabd54e1b84ab9686ce436457d04c182ff4a4355a1b8ac18787c13fe65eab90dd15f48bd5521b84008317429561eab265585b4c10661cf304258792c3fa60ad90b6c929ac3f320b190f40831643a4217b5056a852b4395a152d05779efac3e7e65eabdf5c5a7429c616430b3f859bc179e17ff35a485edc2e12176505e38f174148955eb8bb3997aed9d662eaa2f5c260c18ba0bfd0400852ac3d564cab0b69820cc39e6084b0f2587f4c15b216d9253587464163269ab0f40852b43a420ad50bda58bae412a1f67054f857dc82d56ceb86008532411c615310458852c439621d9705eb915f413061e830efe8b0146b7e0c5d044b852ac155616d30ee9873cc3b161fb305f582b642db24a6b040987e643a320c390f4b87e4c152e09c50bb282454148a1d691d4482eec3c2e1e1b0aad82d2282d71de904ab822fc84d56e6b860087384ccd5766b907085f547d29666b8f7087e028cd71d19045285b64bf7a0c04a535c200415b216d9052c8bb4a84d7457d3635971ae99560c5cb635c260c3d061dfd05fe82004180208e3062e852ac39561eab0b698274c10661cf304258792c18d61fd3056c85b643a320b190f408ac5c17821d21049098aac2f6a1de30ac982b54295a1cad34d5876bc396e754b18708f542d35751ab0f3782714295d51ab8ee285f143f9d41ab8ed782714125d5eab8b4e85ab4395a1f2d05ff856fc14fe7c8b2a958768cb5ca173d2955c7f0c834162ab862c8540a855716f315ce8dcc2b95709fd0b8c8d442995708010a5587aac2da608330e798792c3fa60ad9043a92f6463d560ab8bb193cac3ec57f2b8bb191cac3ec56f2b8ab894dca9e57169d0a7185a8c134676c2a395c5a7429c60bc30ae192cae29ba0aa30f0954cae15fa1cb8b195c7c743c3a161d04948784cb78215c31ce8554ae2d3a0a470fe385d8c3ec609a314a0524ae2cd6096b0b698774c295616f33136578ae119214ab055585b4c3ba61d8b0fd98ea245ae95a2b844685c7ad45714e304328c272e4570b790a7087a0cf9d2582abe15c240cb8571daf0bb28733a98571fd31ef85d0ae3b621e80aa15c7ef4163d642b862687924ca420bcaac15c25ac8796457ca415c72b4127d702b8a7182a742b0e1d870f0d8546c184e1d270f09821942b867b1511705ef2e29561eab0b69820cc16661cf30fe994d2a8797339d31655f72e17661fb30b698774c39e615d305559cb2a8b9714c90e6d872ec125214e50a68859e2a39750b92d9c5872e178e08270f0d8326c2c3608db0fad90f62ad971e7f0fbf87edcf597524d160056b2e2d761dbb0f7c85c12e59745c32965c3174c5970801056c8ae7485a55ccb85d98e9c42da61efd3a105532e2d3a14e3201a94934a1721e130ba48770c2ab61d5b0fad8786c2a360c9b055d856ec104e1ef90fb196b94c2821704b5a5df52c3e914b4b85c787de4299d534b932e9a3f2c69715f30ff996c22fa9774390a645752e299243490ab8824a2ea970a852d45872dc2ece764abca5c2004b4b23fff232085962e2971765363e82e542e9225910ebd5792e4d020b1b05ad9a5caec970c9f04fb9ea2cb495464b8bf487fa429b15a4b9d389312c2b5214c90e67823e4d77a0929046d934e429b54c4b846487f242a5208c904718317429561cab055585aac3d5616d304e98774c2fa608330e798762c2996166b0a79820ac3e9615cb0fe987a0c3b261f930bc9854fc399e17750bb2823e4928642c3367e9da2c61c2175f048a988043a520b29056c85bd42cb21d550f1a9510aed171f250a5282e54d182092ebd45cb014caf95a8b85a694a2c396e170937a054a2e103a1e1d2e45872daf9171da32bcc5722e180214c90a7185c24806a524d0ba48784c2ab61d5b05ad85d6c3c36151b058d87c6c2c3608db05dd8781c3e0e083b0add823ec160e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad30f698574c3fa616d304e98774c1066166b0e75831ac17d61eab145e8fdf43d0609830e5f85b1489367ad8a70bd885cd42e17bd290b8243c103e1eff21f35a85e111e1d1f0bff90f9aa42f1f53360b5885e2b6e1fb70fa985ef4d82f16c5378d96d9c4cba09d10f689005c2cd6096b0b698774c15a616f335f35005e3d0609831adf9af9c39e61ef30b6985f4c2956086b0f759869ad7cf080114409df64a7cf09410b1087a0287cf5ae736b387f7c3c7e083f0fa985ef42d8a5b67378d89974cbf65da725a5856bc2b8a66bb16008309c2c4e09270f0d82c6c1936155b0b6d9b0e2b5cf169d0a71825f411fa1cfd0b09877fc2b9e1f530bde85b14de365b67132e87b44cbf61e512ed38593c18de1f790ae285d942cf208bb0a5d872ec3c36151b058d8556c29b66c38adb3c2ecc3f660c730b698774c1066166b055587fac9ccd6d67ad3382ecc3f660c730b698774c1066166b055587facacce7e670bde857fc7ef97e6784719399cdccf157d1e1f5399e517a7a6704c15599e2d8a1f7f14c89c99af4cf2563197f5699e4cba40a73133872fae4cf1d4527ec929f2c4cf14c90a7187d4c2f7a16c5277d9bc6c13a21ed10a8887944bb4e47a70a7682bb43f5e171d0ae28761c170e151b058d8301c550267a784ea87fd28f4f26811cc89c9ec16360b5b061d857ec148e41a73ed3c57143b5d5da7b67d9ef2c39e616f30f7985b4c3ba617d30435825ac3dd671a78f418260cc34f449b062e5069e2e92178f275387de4399d4ea7b35d85c54192a2c0106138289c3c4e09270f0d8546c3e360c9b059d852ec3a7616db2add9a29c13aa36b10f6a877642f321738b453c5a749e0252810a6e830f4397140a78aff87d4c2f7a16c519a9859ac12d61d6b0b698774c10660ad3047985bcc1166534b3ca550c9ea44e097d0af387b5c121e081f062f855fc3dfe15b70aff820fc3ea60b0d19a98e6442cd61d6b393985b4c106655c7393d82ecc11661ebd132e87b442aa216c5199f5489eff8e1fb70eaf87dfc142e08370447877fc3a3e17ff0f1f82c3473227273393d9cf1c3d7a39a1132e9591aff8f4dc721e389974e78e08c90f688dd042aa21fc923bd8ed04ac122174b9e3cfffc3fa6397316d050f1e166635310b69852acac114dc78fd99271c734155c78aff87d4c66a6166b0b6982b4c7ffd49c7993895822e38f14c90a718734cf10e51470612854943a4a0a670f3382e5c11ee1d6f05b78207c183e1e1f048f853bc166e0b0d0af487f14f1f60b9527a38fffc15a615d30fe985b4c3ba608330b3582fac3d5628bd1fbe8ca84868d4f47a54383054142a6d470599822cc2da608330a55875ac7efa353121a3d1fec2e9e1f7904c75b51e13a21ed133c385d3c3ef2098f34bd96bec2da63f7d0b3591feaa28f6e470b1f85edc161a15e924835b91ee48a1f3f054f9191aac8f353133c387b428c8f77870b4a857a43a6e1e170b9b828dc2b6e0bb7055385a9c518208db0e6d85b6c3c360b1b064d82f1c148e467b32ac8249cb1460ba10fb192a1cfd8617450a9b5de1ee60e15f739c359e1e119237410aa891dec7efa39a13bbd5ce1e3ece7586a9c3c5a74148e1fc732ac9628c2b4624eb0fb15d61eb7f6169d13408e2f4163658a30fe39c9ecc2f60ba12f5d874dc2b6e0bb7055392a1c3a8a17450a62995643ec615372b5d824da950f7b070f0a8997417661fb3197f85b4c3ba6166b05558fdf413061edd1d385e21e299214e30a7682b9c11ae0c0f0ecf875fc2efe1fdf0f5b82c343f8a0b1d0ac39a3ec170d7b07b58396c1e2bd21cb6b583dcc1c2ece5506b983c3004299208b10a588795c3c2e0b0d0fe28cffc169155078fb382a7c820e163f0bdb82c34920f1fc53883dad243f8e0b1b1a405041ea40e08f7060f853bc166e0b0d0fe29e3ecc2b66a0732fd8263ad40f1f790ba79bc6c89f552078e5b87f14e48a0c010b4e99fec143216190f0c8543ccbf66f1b227d831dc13a21ed10b3b854443ca21f792bfd821e42a2a1ce53dfd55fee712208bab3fdc7cfcd97547fb9ff98260af7f742fb325056fee296e6bfb8fe29b2ea97f715eb0ef582fac2da609d30ee9873cc29e615d305558fdf49a7565fba77d8a2f42bd60beb0ff585b4c3ba6083305998574c18e609d1267d87b429df76f1b04e887b44b5f63f7d3d7dd72ac18b95afb855587aac3ba608330fd987f4c99f542fbb51582a746c221738b67dcd6fcd1f94cfb8400823243e220b1112ff513eec1f61ed0bc7dc25ec3af668fb8f0d82c6c2c367273233d583ee119237410aa891dec7efa2a4b3bbdc85d476821fc8b3bdccbfc3f91477b84008232415561eab0ee9820cc3f661fd30fe48ed043d015d7b8a5582aac3d5616d30ee9820cc2d661fb30fe99b96ad2f709d10f6887c44162223feb0bdc53dc3ade085f0b2f87c7c2e6e5ebb393d559ee3f6e0b6d0aef519ee2bf66c72bd3dc5b54153a0b75181e82e1ae4f70b0d1c5e89a0473220b1b0afd996ead8f714e30fb185d8c2b8629dcb23dc532429c6161d0f0e8784c125215c327f8541ee2faa164cb03dc5b542c99407b854e8fe8414195fbb84008fdf4de3614ab0f5587b442da608330b5987f4c4b9a1f88b9ddc238c2cd6096b0b698774c2bd616eb3d3e536ee2daa528129cc556ee178a6b4ab2ddc30042d3a0b750eba87b5413aa79730a6e546ee2ff20914b0ddc2eccf54216d32e5057aeee4e60b0d1cc853aee29921cdb354d55aee2b4624eab35ddc26c953546bb842c87e12f5771ec505de98e0ad5771fbd349d52aee29c21fbd16328abfac57751e3060050aee3c92393d0b24572ee2bd26cbb9cc89c5ca99770801046487b4413a217110448897fab17708013f9d85b6410421e810b208310491b57f3b8bac8f32c65162116a79dd170c15b2753b0b6c59cee10020821228194ccab67708012c799d4ec3f6e17c50ee2824dc2a6e5d3b8f8c90b4ada77088d204d534eed1fa794aba9dc20042c921e490490875043d01593ba32582002d2770c9f04fb938eae2771da90ba8544ee16f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d3041982ec42b620ad305d9876cc3d021fc91d448ddf2d55f0b43123452abe176215b1126c54abef8b61648b157ce644855f5caf3d979c2bab95f1ceb04f58c0142da60833056982ecc3b663a890b249f16ce15f093f0bd6854fac15f7b2f0e75827ac600a16d3041982b4c17661db33e2d8d362f65f09630f3182c8ca74224691d448ed641572326cbe97d34bcbaf655a0b697d491412c54d2f8e75827ac8e4216d3041982da415a61db33a04524be11921d430e52857f4192615ed281c578be9c5e6e2fb6d98746a9c5f75cf25e7980bc11ea092f0fa19240c39d60aeb0b7587bac2da609d30ee985f4c15a614ab0b8585b2c3de6702f0400823243a6217312e675c0be3ffe406d0e86580be125e49030e7582bac2da609d30a55856ac3bbe47cfafd69ef3e18ba1efd0e6a93ba2979f0bc5384d8b004184e09270f0d8326c2ab616db2add5d73e2b2a0b15044a82a5412ae3edd0fa485d242d621ef13c679b33c125e1f432481873ac15d616d304e98782c151614ab0b859733c15f21f2336278845c2cca46baae67d7eb42c096ccf8eb8825c4b8fa1e1b0fbd87becb2f978cf8600823d44d0238bd2bfd82c6c14b6095b0b7d857ecc69e092f1780956ec91822d5f056d8268419421f1b29be9e8dc12e9634f8400830043ffe09f90fa19240c39d60aeb0b698274c15a6170b05e5874aca2fa16f10fc0854a4178209a10f40825d43e3215550f0282934394a1fecad27d183cd9f96a4f8aca82254b72d724f856987f4c2da608330e7987aacff596c4f8452874643c09744f8fff85d9cff1e504f2f16874b4111a1fbea427c99747ffe4cbaa827d925cf01e30e1104a5fe3e3ffe0b3f040082324d61e0ba10ef49263c16621f310e80990b489fa17570e7587bacf2fa64590b6985f4c18961fcb0a55857ac3a9616cd18f1824d2931f470f324b95084c3761ceb0b7587bac13d616d30ee985f4c10660ad30a55825ac3a961db304c199724b11e1de1052b8759c2e3e0af70fb78537c2dbe09df3c47ce644dcd5588fb0479423c2d4e1e173f875423e75124f3ab047c237cce1e08b6bf87c7cdc146e0b370edb85edc3d6e49e2b387cea2490c5470faf168778495855b0fa14b9485ad61f1f670aab9c83cd0822da12a4b9925c89fa5e2d0e9692b0c3fee099f063f85efc2cfe15ef0af49f83c2b2a50f7209b85f7afc1f5559058d8746c16b615fb230790edcd5ed460f8f4a8b00443ba17492f448309ae41f0a9f0afb99bdc3bd2640ebe07c532429c61cdb05c38a30429da0b1cb207c2bbc297e680ebc07c73acad3616eab407dc03c3e7e5bf6b807c532429c614ed0bdf87b3c2e3a6e970ac385e1c189e1e1b0f8d8586ce7415bf7934082c6c3a364ef72f169925c39d616eb0f7585b4c3ba617d30569852ac12d61d4b04c1987dc580241f724ad9fbdac3ef5a090e67507dee1e21ccebf7bc2d7c2cae62011f9153bdeb5ee2c013d8d8733acdef08f9108b9ba5c2d9d5af7bb048733ad5ef684116d09925c3a5a43770bef990b4a1ee66bb0ae282f143a5e45f32ff89c9f42dda15fd0e529910c130550f7ae0082ff445664c9704c1879ac12d609d30ee9856ac2de62c2f0400831643d020c5d0b2082d0ce8e54377860085324dcee0a9526bbd79dc161215090fc099704125208db0a6d8786c2a36155b0f2d82beca2fa1f48af3bcfb742e916e77b35d89a043e2a0bc5058d853ec120e0c87052387a34c4ee6c770eef589de1802169d05ba9d9cc3ae96c77b23b931de13063a410afe91ef2c8ef0c010b4e859ac3cd616d304e9852ac2b5666b70a6e93c04167a1d3d062e85554146a082d05a187bf413021e1d3a3982f74ca020899054750ede2d3a4b3734209925c3a5a54b713409c9ec717a6437367e82c6c2b8a0bc504838321c3d1a46b70547874bc45665e370a6e99ade39ba0c5ca35bc7d0c3b5e0859215b8213c3a325b171c8890982856f169d2f1b8537439ba0c5d115985e3aa96f0c010a6485a7429c61ced0bdf82a742b0e17870f0d87c6c3e0e0847062d996ecf55a5e370fc8853743f021ed5059a825d2966f5337387887b3aa66f6437367e85714178a70f10ea78553c191e1f430e8c96c5c114a166b0f359ceec2da609d30efe98d2a826f0895054a97f5abc6f0c010b4e93c04167a1d3d04ea911642c597a378e9d8dac2b46f0ad9052c97252946f0ad30fe985b4c10661cf30b3587aac5ac56c37854e8561c3c36084726dd590de14a214f914e89eab2b06f1d8b0bc585b4c3ba60ad304d985bcc9e757fd7847c93422bfaf0c9f047187cfcedae1d8305c182f9c2bae0b7f13409c9ec717a0b1b2c518296c16b615fb05ff936ec3ea616c50531856fc39d61eeb04f585b4c2fa60833056982ecc3de61db337ab96e5c176d76d78bb38255c11c677570abe875f42afe0a8313409c9ec717a166b04b582c6cb14616d30ee98296c16b615fb0aff82b4c176609b30b79936ec2d8a09bf37ab96e5c2b6d6f579d4482ab49e7577578a648538c94ae0aed054e8561c3b0e0b870f0d8546c1636161b060382d6c2bf6467b0fbf87d4c2d8a5957047c87b3ab2af0c013420853e4189e22b3264b8cdcc3d6e17490fa4956642d7e64970e9685efc16121f810fc899e9a94af399113409c9ec717a0b1b2c518296c16b615fb26dd9765c5b42684137cb87d4c2d8a5f972a4b9170c29f21f8f3fcbc8acc992d5f97adcb872dadf2f43970a7c8253c45664c9719b987edcb72f1f491f68831443f2216f11c48971f2872f0ac52b3387edabb2f4d97047c85f3a9b2f1f53047c8845c159e16c5204b9ba5c2d9e61970f1b8ea24cd2d6197860085d247da20b091d4e5ba5ef2fa1d2d04c1827f4a8b16697aa4b82ab439d609eb209d85b4c10660ad3314bc76cc9e7542979a988e684e78e60fb3d205325e417a28bd3d7d5525e155a649784b182d0ca8b178978b6982b4c4b6168978a648536c180e0929055482032812f0bb30bd987ecc2da609d30ee9859ac39d60c6b05559c69ab62f09830efe827f4dee97317a70b8fffcab8e) (ReplayFast.packedGroup 6 0x3a890b249f16c14fe17ad2557856fb3103e6014e8085d7b51031e31049887e4418a2b081860094a24299190818600853243f2214c10460a8c059e02089d0f0e85875ee020928e780c561c56f21d86fb80c538dd6021e1b05fd8309c3eea1e130ffa82194140e09a90f8d8776bd60314e30f6d8201cce3e09a90ffd821943e361e270f0968c0611b60adb0f0d87c6c100e1ffb1a186740792020a6105b08255c193e08010f4082b4c2ba61fd30b698774c10661ceb05f587aac517a1cbf12f8a580392037edf04ab8327dbc02a1010e5f966bd9c01a1018fa993ebca5fe0bbf0bd6879fbbc030801050082104df7dae01a5bf957fb9c031f5321576380615723c9cfb00d91fc600a747f4b00da77c12c5e60184008232411c61e6d0436a50042d021d31059887cc4159209c9062b8755c2eae22733479993cc2d661eb30f0685b4c13a61fcb0b9582f2ca2e60ab50fc688ce43a260c4cca00c2004f7fe1f95042a831542d3e0b1f0f4fa000416d23a8905d985ecc2da609d30f25820ac3e561fb50ec4945cb000314e1046487ed43c961d4b0b6985f4c176615b3215d5effed7fe43feadffc78349c756bff8a7085d7a97ff17650b225cffe10021e8104209f77a87ff777f2c7f5f7fe2da609d30b5985eccce1d75ffb2d783002abff08c91b9889e6c3ba61fb30bc5825ac751216490f24877c4f8b61fc9056987f4c3e5216d304198245439e61eab056c85b643d724ef0a97fc7854517a15eb05f587fac2da61dd3041985acc2ba62a31063994abab1ff48ff27d7824fa91ff175f049f9ffbc16d21f691c509c3bc7a4e471f0a9f5ddfe10020a0104209befc2ebd7b7f8aca8b004a2b61630a5bfd3b7c3fca1f692f158d92a86ff0bb304d985bcca11d6d7f8f0a8a2f42bd60beb0b698774c2d661cf30ae993cea92ff08d114e8878c2a2ff58a332dd585fe84fe7ff0a0bfc2a742b0e0b870f0d82c6c2c3608470afd98aec9b757a7f853e879d2b4ff3c9d04675a9fe1802169d0b818289c8a127b1aa13fc301cf8ff3321054e571fe17623005263fd91fc9c45747f93cd8a92c63f1647f8a5582aac2da61dd30b5987ecc63f1707f8b3689a0473220b1b315d857ecd86d6fbf8e5a91efc517a15eb32ef82faa8f7f08013f1f85654112a0a95047c853e4db7e7edf05c7934fc299d6dbf8a648538c11ea433f259f9ecfc3cda0a9d0ec382e1c2f0e151b058d87c6c2b76099b0fe38316cd6924cbf2c5f82c942e9e098f13cd82c6465fe3a890f2485ac43b620c2f0fe187c12997f0c010a64858443c221d8105f0828c2b17f1f3f0aab857dc3a7e178f0e6782c644f3632ff1d44879242d621db13b3587f0c125d7b3f840087e3c9a7e0acea59fd627cd13e486f108b58cfe18a20a30a19fd04fc1002094f0be7934fe163216d9197f873cc13e63a890b69820cc9dbe48f1062582d2c4b11413f9e4e8733afc7f7ddf0e698234c29a641df047a82bbc180214c90a7182a7c987e16110f08878a43bce08170b189456c3c254c3f8f9f874fca87f0c010a648538c2aae14bf0afb872fc3c2659af30578309c124e093f3157854fc3c360c9b0fc085eb42f3616db13d08787412520c510b1882c8412617ddf8f9f87d9c93be3a8905d987ecccbbf16d30ee9873cc15566a5eb4efced6418b949df8aab874fc15de5edf20efc777cfdbf1e0d349d57b7e11ea0a9f256f53b7e100208c913cd859243c921df10ea087ac4cef54adf840083004119214c90a5f857dc8abe1ccf35af9627c127e1e6d1cc882a7496be1f810ac385e1c16421e1b0f8d8236c18b6279b0b188792418a21d410f58824a465fe54a0b5afc9bb4397d4b5f8a6482a7465f215870bc38786c3e3608db062d9d57e3c6209310fa8884a28abf0ab9252f9dfc4fa120b1b0e8d9c3c4bcbe093f0f3695e7abcbf0bb1324f87924db5e15b30a9f85f4c6bd61ef3352fcae7418b94a5fa92f9147c127d525f8600853242b1a579f0f368e644aff60a9d0fc08561c2f0e1f2105908786c3e3608db049d8316c2c620a51062885764125214e5043c55e7ecd3e0c010a64872fc399e093f315787e0411a21721045093a7cf65e1e630a9f8748c2f5a2681054e82c6c2b0e178706438786c3e361e2d046d8316c3c3a21290b1853a7e100230050ea090b42cd3f1cbf0e67824fcc55e70f10bd6854fcf65e1ceb04f58c0142da60833056982ecc3b6652aeb24fce44c3c1a59af0e5f5627e9ede689f8fb48ea2417661fb30b698774c2d661e4b0ee5854ac2ba609cb390f59c7e3eea243ca38fc20043d027fef0bf882da475120bb30bd987ecc2da609d30ee98792c10561f2b26d78a8c28a3f0801260f87da475120bb30fd985b4c3ba616b30e798792c3b96152b0ae98272c1556721f0f4082b643a4275ef062e5c87e11c61fff05d8823541492308b0b4688c2a983f08013ff78280417621e490b59856cc2da617d30569852ac8dc61ef339655ffbe10024cef2af785acc3d6615b30b698274c2fa60ad30a5587dcc3de61d4b0f4085b6415b2626d0e9082664ebdf1f550fda557be100208c90f24859242f6215b117938d42ce1de46e30f408e2842da60bd305d4852cc2ee61cf304c58762c3b9617d3048a85b642b9609a504cc85a3411861f5512ba533be10022ecb0f24859242b622f27387791b8c4ff61e80b877c20041192092104f882b643f922e230e7953dbe100208c9047182804176208d50f2485acc3d6609b30ad985b4c13a61dd30be9854cc176615f30625852ac14661e330ff98562c1796178b0ea587ed4d8de1ed9062e9c9bc3f9215910ab287d04122a15dd0f4c8269411260a4cb937c232439920b5121f8827b411860a4cb637c54d471160c5d0552832442d322900bc37c2004127209410b1c521be17620b192478541be15a615d30b698774c2d661fb3338753ebe100208c90f0a8a2f42bd60beb0ff585b4c3ba608330b598574c18e61e49255785922db5f086d054e536be3c6a51730ec687ed2cb5f0be10fc0892043d3559af840082324d55e09630e75827ac600a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c50bff76787adc215950e698234c29a6b1e10b628757b63c30c010a648538d6dc21e130b1382c6c3a36eee10b0887844f6fdeee1fb709d7259dc36e6b0b628223bedc315f766b06db862d8a1f7eeb70c532429c6a2e10a7682b9c181e1d9f044e8561c3c36161b457082b143d6d8ae1b735853142d8a17450fbf85db466b9a2e1b184853142d8a17450fb382a7df1c2f4e104bb8223c77ba1d76fa70dfa244d024803058d822547da21f911540876bbf1c31ce10f70857dc18021f813f448e64391c314c90ac385e1c3c361f1b046d8316cc67e0928e070c5d9c3ece15576fb06fd863f8a0b48efb0c2de43a7e1cef45b06bd8618020c51054e85e1d9e021f1b0a608316c3f020b210b1861d8616c61e5929556ed862d3a161d0b51820b42ec60b3d2bcc62d8778c21d53064a87a542b2a1cd304698534d0ac20ba10577857dd5ac20a9f66b06b5863e7ec560e6b0c5324184e09271cce8786c1936179b0b6d9d57b8ac314bf16006158612ae0a9f58b082bbc297e14e30f9f872fc2beeaa610f096c586622214e30577a99843e7e1cb70a5fbe0843c26f6013057950fc184e16b10a9f87e443c3617ad0f6d826a473c1a661fd30857dcdcd586618ab8826a3f4c314e30e8d82c6c2c4e14bf3d646a986184e09272d048e674c3ee1e1b064d9c8042f36155b0b6d9356c396dbc61d2d082e85cb42f7a10acb823dc16de0c1f048f85384c4020b3705698574c3fa616d30ee9820cc1356166b05f587aac517a9d810e8f87f15ef8208f90a7c85d3c131e2da10f5a8317439ba747361c08790c41c21eeefbd0c2a7c3e7e09570afb852fc73222681058d82d6c29c217610b309880415a615d30fe985b4c3ba6083304d5859ac17d61eab145ea7604397ec1a10e5b885d43f8a1eb534b9824fc900614f94a5085e3bcb43f181442069687c2420957495082bbcfd120a9f0afbaa683d3435141145e6a6863e7e14bf1cc889a04dcd60b1b60d08296c16b6fea0e0d0c733c11f241f6ff50e6a84517a1cbf0fe29a5cc3e92093f24018225429f23ed10bc787e4418a282a1154085bc43b5e09f9135b66a862bd60beb0b698774d15431cf305558d12b65436e6b21ec74a86d69217fec950c2bbc153ee4a178c0872db054308d5058c85b6439e60af30b7985b4c13a61dd30a55856ac12d694a1e1c083173c94388a10f0a8a2f42bd60beb0b698774c2d661cf30ae993cec396d88a1fe9082a5411f215f70e5bb7804397e1f3f0a5f8733c4f36eb4157008a92ce8fe3a890b589ffbc2c92093f5d909d9ac3f865a5b049761c866d4235d111706ec8611920ad30f6985b4c13a614b30e7982acc15b216d91590821642c1264a50e64859c3fa430c010afb87cfc396e14bf1cc8a24843f020bc139ff82b4c2da61cf30b6c92d7c153a0b210bc387c6c18b616310528a46042f1d8921860087e4493e214c1678082a73c24308630fa9a76059f820aef4f1082a7ddc419e21f8c0b6d03dc4315f74610823e429f209577c1082a742b0e1d870f0d8546c2c360c07058385d1d3f821cb70400830042d3ade014700bd8043d0215cf0b5882f043f021f910fea8fa54141a0a3d1ae86b08639e21fd50ea66308788420a9d0ac385e1c3c361f1b062daa2038843d82104abbe086396e59af049f76086153a15870ec38786c2a36161b05838255c18029fc10f9f872dcc15e73ff0a9f82f0521021f80cfe0c5edcb59216b17b0073f063d120aef7de07df06c2b6e7c104bd89204dcd5e7c1b0ad825ec3af64b5b05bd7ef063e7e85c104b682a742b0e1d8705c38786c2a360b1b0b0d8236c180e0b070ba382d6d5b8215f737359c56c152a89c0d6e0c30042d3a0a550f2a825543cba17f50ffa8593414a235d0c2e0fc705f6823481058d8746c153e15f73735a2706297e4b5ef8e0c2254152a08f90a7ca0b0418da3481058d8746c16b60c3b0edd8255d91826b6104b18790c153e86c10fa182fdc3b7e6e6b30cb61b061802169d5560828641232170504bb6ab062d3a14e337359865c3e9216430b2e822bc3ae20b990b8260b06100208c95460874c416621f3104e485d5c3aae799b79c0873ac15d616d304e987f2c2e5614ab05e5945cc18ba0ab51dce6a307e182c8c1daa0a2504159df0c1b5b08798c12c6af41055f82b3c3f1e0b23062e9c245d68216d3058c89ee35e83080179c085b3c18ba333175a085b4c140208d50f2588a843f69fb41eda085d9c83bddb41847ab8d052681eb418400852ac3d5616d30419873cc3fa62b30c9a0dfa24396de3418400823253b02b6416f20872dc12daf5410e9887cc43aae1f5521397d506127eb541840087d54168609630e7587bac2da617d30a5587bcc3a966a5f056c8c7ac3f698941a1558774c12d60beb14548258c39d61eeb0b6985f4c29563f8aef20eb904396e096d049f6b906d6c2f3810e5b831b42a7db6418400823243ffe1f010b0085b242b920aa704b6831b411ce14e73cbebce0439d60aeb0b7587bac2da609d30ee985f4c2956086b0e5982f2c3a560b730bc587bcc39d216d9056c8317411c61fff0faa82d0c3dba08990641821c4149a1fed0e718224ce23588418bb3b41042eda1cb6e820e160500821f530feb9d06451798041d1c08200411921d31059887cc413921fd70b0b825b418da1d570babbce0439d60aeb0b698274c3f96172b0a5582f2ca2e60c5d0b5a8ee73e70308e304b18798c9c4615433f0168e07db021cbee1c0c238c13fa747306418230c49e19d81e6c09eb63db035fe93100b360615a61fd30b69820cc39d61eab04b19de8415ba2458c2c0c74dcb1b6151f04b685b4c3ea616ef0a559c7c49c45f1818f44873bd8301d1818ff88561323030801058c85c646701c18184fbafa03030308f92290829db7d03173f0bb38238d31021f9d0ec182e0c2f0615d70f6fbf20417fe1e6d0436856fc14fe14e10400941bd25021e810bf8878d42d9a1fcb3eff820ab25030bb1046a83134c85639f90ee57f206100208c90fa996dd46db21ceb04f58c0142da60833056982ecc3b66) (ReplayFast.packedGroup 6 0x16550f2e82d74f4fe171edf58e5044b46ddeb1848487d941489eeb18af582fac2da61dd30e798574dca61d6b185d7978bc2f5de6b18e7582bac2dd616d304e98774c15a60bb30bd585ccc12d64cbb34bda52c36563080104e8a54c43da1e2b18b9987ecc3f560a6b04b5827443da22c21265d933ec2ffa150305417d2c6100209d129f387b43296317fd04c1792c7c4226d7f4718712c6a586ddd10f247e2c63b1678977b98762c73b0254216498986eca11dc8b1cec08fffb116372450baf7c2c6bc060800d858c2b4c3fa616d304198792c2cd61eab1f717fcc615ee0b0d0f7b77cc6797e8f310b6982cccb9964cbac798c2ecdf1a1f7318ec585e2c3f1616d30ee985f4c15a609b30f998592516621e48cd98c232411c61625240072cc6b06e0914c598c200413a21ed10f208973326631ec564988312346630b1b0fe387d8c2ec617c30ee188a0b3a631ceb0f75827ac2da617d3041982b4c3de66296ca98c550498b5e531855594b2b4a631f533c079925b0a6317650aa282e5470220bbacc98c23243f921d1116df724c62d661db30b69820cc13d6096331789c243426308c90f24859242b6209f10fe482ecc2da62a45062e738c7a5a29430c718c2324121ad2d14a18ab8044f3680110b24a08c46e62eb410ee98a92c126617335118aec8499de15b10fe4876443b5216d0d118c20059da2ef50c118c200411921d410f2087ac42db232ff0fe485bcc3b521dd30b9985b432863080143e885acc3d6609b30ad985b4c13a61dd30be982b4c2a6608f30a55821ac3c661f730b9987bcce59616d9056ca9744eac6080104718bb2c3d0209990b1087b742da20c830ec88540c3f262c7ec3e8c20043c9216496ee882b4c3da615d30b698274c3ba61cf30a7987ecc2db20ad94ce88750412422f270b2c7774610024f3b0e7985bcc2da61dd305d985ccd33a2ced105d8bbd434ba308010464824843d020941389d85b4333a308010464879242c9296d10b6982b4ca11e0af30b798274c3ba61cb30b99b3b443f9216710ed4879042da1ced18400823242e521eb112e685b432da30801046482ccc29661cf3284785b6415b21ed30ea08248413a616710e998732461fdd2d1840082324baf6a0d16a68879242c9209b10ed89c3bc3d0238a10569876a4175216d31a3f753462d6615b30b6985f4c15a61ef320367e3466e7e4cbadc68c5f0c3b864b2acc68c59ac3ad616d30419822ccd2f5f0d1860085a7414aa165504ba85c7b41a31d190b6c8cbfc39e616d3176582b4cdcb5ef51b87787a035ea30ad15688857ddeea30957045f82a7dcea197518ef08e0f3cea3b7910ea282a543e2a175f0446a19442e7e1cef58a882de526a21de10e5b6cd46295616f3296564d46aab20b1b0e8dbc544a7129d814a08872dc178a092f46a89f70c399d8d5184008300415720859213087c643a321e810bc782f04ca027f810fc0665462bfa1ca5235c6a5463f8a1cbee4a8c54dc3b8a1fb6f8a8df69c396db1518f4482de493c65559058d8746c2bf60a474728872fcb1e29d8173c897eb54ca18e518ee29628c86e662770a9f911cc127da651a0d5b1947282272cac328c7d4c2c2a1e150b9fa71442a3e1fc50ee2874dc93c65559058d8746c2bf60a472c5190dccc4ee16ef3469827bb38a328bd0af582fac2da61dd30b59873cc2ba60aab36bfb614417421de1056c96cec2db1d851aaac82c6c3a3663896ac885714178a1e6f6028852bb20a30ad90b6c82964c949c051840083004bf5a14d9042c829642f9e1e810420925fc3f01f7918548872a36f23831105bca4e451b21e7918a5582aac2da61dd30b59873cc3f66508ecdc8c2aac6515eb9184469278b5723166b04b585b4c3ba614ab0b798ca2b27236d3b0baf78e4629926a593dc18556c3c3608db05ed824a429ca14d10f0eba0431b23175f04469278dcb21d5918fa99b5fc3f6de5918e77aa6434b23166b04b585b4c3ba60ad30a5585bcdd32345c319456a6471322c9918fa9872fb13231cbf0b9fa760559220801060085a75a522b4913feb878dc299e45c31c5e8e644e4f6417f134082b3c16365c7f054d857ec3d020bc10fc0827543f224f010a6e87374187a6b610ee085ac498fdd2918f449c26df9221dded148c9a0416361d1b30f97f24682fe2681058d8296c16b66a4ed648ec245e9227fd70e677d2472922b4918e5bb52465fba8e00ca48c7a24e13614f90bc782ff5d1222f2d05a185d0d9121e8918aa18750d9123093f0497b0c444d01b09184b1873ac15d616eb0f75827acf01e16d304e98774c2fa6083305d9852ac2bd61ff30ad5825ac3de61db32847a8c4411f214f90e6785e3c11c60bfd06418240c444208133a3985c642d4a1cf50a9c68c46d9fa1cb6e188c5dc4dab58311856285b14397edd11984a872dcd976175ed688c72d4117ed210c688c7c344d01f5119f6889a043f225294ca88cb00439a60c270b138249c17fe1e1b058d8326c3d8a1cc50aad8746c2db60bb70f97b3b84ab75e1118b4e8768cf9160b630bb182cf4d62a162d0b7c87f0c3d19ce118b32a18431c2315e51d4482e145fde17b2cb08c768d0ec27c8ad308c7c3414a249f0c308c2164431dfa118ad293ee3742314c9042d8736c3af645cb04948534429ca5e830618748462e7ecc10c908e60442db1e2118b35825ac2da61dd3056990dfb7823ec111b9882794450dec11858c8b444f0ddcc11cff08825318230c59062ea46045a1a14aaca08c73cc3de616d30be987bac12c61e630b919c24330235d3b056c7a0462a121568d408cb8c439e5c81186138249c3c360c9b04bd85b6dffc20b94d008c26a460d60c26c008d91fce8fdffe18a6487ba415d20928cff0c77a56fc2160d0f8685d9c9c761ddedbf0e2f842ece5bff0eef79f8629921e890bb69aef4cc5221dd134090b0c16360c690e8d9f90b17c30c010a64823d581c21d455af0822c429620c2905148275c2fae16c50562820dc3c2e176d1f6e82d236bc30aef0f9fb678573c21cd37cf082b142f6df9e18bb69c41b73c3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15fb0eef873bd65121cb74a64b73258992153f5148b66c43e460859054a87c54125eb9894964a3543c793898937178777d7b926db30afd6f72611c614e30e77824fc396e780f35879abdd53121ccf054a82f15e2a27b1b3e84824bc193a45f30b0e85c8cb3fa1e12e4e4c58350b1208f54a24856344d020b1b0e8d82d6c2bf61cef6264a9325b99294c90542821642a7e1cb71418b66c54522092f054a87c55731292c946a882b4c3da60bd30b698274c2fa61ceb0b458742d399192c98e7985bcc2da61dd30a55825ac6d025200ee64d0f0c399d9cc9ca64821642cca1f2321308298c3b0a0bf90e7c65326396ef151514869326115a153ee264c2004119208e305a690f0c399ee24952c8a65255a929d490b6985acc13161d8b0a65873adc6921cab055587aac13a61dd3041982acc3f661f4b0fe98ea242eea45c375a085b6456421f190ea082c642e8209410fc4858243992346104d287c4c112609f4f1a4fa6443da615d304e98774c11d60beb52a46752615a614ab74c86b52639e61ef30b6985f4c29561f6b0af587bad4a933681064188884120628a90e518298b329308e3042c85994fb963a897324873cc15e616f30b698274c3ba60ad30a55857ac1836178b22e18da04122a0c8304818204c925e1ea511fb7992684c20ad922e182e2415a61ed305e985b4c13a617d30ec585a2c3a1609152ee1857e439f1e2498fff872dc135aa9896cd8830ac3c560a950f8abc544125e16d30be982b4c3de68d50ca24c73bc41fa39915644b3224127e1cb754c482a543e2a0bc578a8824bca2121f4371c4a4e242da60ad30545857adef120af30f798274c2fa60c1b0f1587baddb11f78984718538d1aa252cb0e679a024193a161d0f098244c1026172304b28298de1620aeb04e9992942b567bcec9c4c26ac8f9de3898a5582aac2da61dd30615873ac10360beb76c4c238c3ffecc8905a6826b4396ea98905e2bc544125e9951233e61627d312707f0eef6e626113217431de890983d31389890eef6a62618024d770a64626261802169d13409c9ec732238bd058d857ec120e0c8725af87a34152afc913d61aea2429ba4f010e9e82cf413aa162d0fc087c241942c8e1054e6ea261802169d0bee820f412ea0b350fc087e4480f5b2898e778f2fba5131e953d6564a263d2a2c0106138589c124e1e1b058d8326cbc759c89ad2cbd2c42db1ac898556824fb9913482d049f632275ea21d530b8a87a542b2a2c010e698234c184e0a270b138249c3c36151b058d8326c2f36155b0f7d8251c2f761d1b052385b6d07e2160d710485de42a1add0978688255c397e173f0afb85b14117ec7090e77b22c38e131cef6498a76056612ab09361c956ed0c11ab09845b853a51c027d2f62586cc27a4121e8929269b0e4e2b655bb6b58a5044b46e092eee84c2e85636215f7040082325f2121d31059882f2415ae15d70febb26c5fde21616fc84ec42417fe15ff0a8fab5c43d1214e93ae4b88451c61b109df0485b158c121edf2dba9c9cc176e14e94e986f8265f3a0adf0b35825ace4e616d30ee9856dc2d8a0ad304d985bcc29d24f3ae304ee8242ebd860984d7afac42c5dba0984648238ce4e616c56904828942c4a1d370a74b2cc3a4131cb70a74b92c3c413c2095688ac6c38413095705bc8532570121f770b878223d5a220af7353f859ddd1e209310f1885b1591e221dd0ba482aa4fb11b809fbf882e85a012f009568898aedc01215def804eb444c5761edee804eb444c5760adef004eb444c5766e6b0bb7822dc2d8a5a7f4ec0b24c5cf22c65153f8826bbefe308bf18889183c396e1ec551f869fc737e23a8905d98cbfc2da61ceb78d866fc62d3a9d310b2493cec3cc61ef10e91855143cb25003540868fc639ded49130fb60fc611c681f10ec182e0c17c617e30aeb85c3c3cbe099d057182ffc18c61ceb0b6982b4c1766e1f15688a54443dbe62bb6fb882234b4120bb70ee78ea243af29d30f0f8c5de44cba3fff7358607c612aebef0ff78c53a52661bef18471b4bc42afa1d7d0ff18243c18be15ff0441859ac12d616d30ee982b4c176609b30b7982b455a220adf315db7dc42b6e1ec505bc9423ba5e30b7947b8873bdf9e2ad112d15ac6c3f9e388f10447ab44415ee088d353f859dc5b4239a13420ba3c42d8a413b64989423cc92e6d2f051b82fdcd9120976f478c77842d8ac8f1ea48828db11e3c0f1315db48442bbe6e6b045b9d725b161c0f1cfb887a255a22ae716fb8c2234b49d9f718e5b872fc3d8ad8b0e7b8c54f43a058f71c9b887ddc2ade151f7db8874dc29d21ec57c58a6cc3f6e38b710fa494934ab76715b7ed885ac4a8f98b7185d09c9cc2ede16c53f4d64dc742e2f47146b882a7d62e2e5715138ab5c5f8e216c561d86b5c63f6e72730aef635c6153eb1714ab8872d53ce19571d738b95c68536b0b16dd889975c0e2e3b10b698552c29561dd304b58260d20e21cbed8b8c53a4158a42977108b38c342e30ba16ad8a69c43ec2fa715738a79c6864e88b1398b6b9c615ee08b70aef94934d87255bb38ad826bc2c5e1f5f05a29d13bf4e320a1357490c64397d9a71860085a7414aa1655044f8757db8e2171f105090c64d5d1a271857b9c71c111efc71a1939485b78e3d5b17a38771c6161a383cce38c200415a6153305d9a64c43d01f4719e5fb61c43c2a28bd0af587fac2da608330599831cc9975d871ef989732c4cb9e8718a648556c3c3608db7d08824a360e30c150ba2b01c320e35c69062e781c616661e4b71d8701c61002564721cd90a6dc7621e4b0aa582d2c2da61dd30419823cc2956096b04f98260c18ba1edd0e6c858842cb1dbb185d987ecc18e616d30ee9820cc3c96166b055587fac63c5e3b1863aacac410e9c3b1bf4d96c3c2bbdfdb1846287314395e2f0104177b6c615a61fd30b69820cc2cd61eab23fd756c6797e3ffecad8c8cc411c25b67132e9fa6cde364bfb145e766c6178aa2910fa49b33c2e91c9b18fcb9c9cc18adf1b1b45e8258b63630c010b4e85c0c14aa) (ReplayFast.packedGroup 6 0x14df3c4385ef43efdbf99f3cc85d7bbf330af77f9887784f4f5af998bb3874fc3ece9798fbccc759c2daa0b0d1e0865e6615decb98f3ccc2c34153a158705c38786c1636161b0423857ece4e64dbae5ccc30042d3ac5997accbf6651b320a550b2a85c7c3bc2dc70feccc5a7429c6084305218277cc0f60b0d618c636662beed998faccc5a7429c61f7d0a7e85b7c161a617ee2ccc72d43e7e09f7064fac663b3331f0d4688a3a6416364b5f05ad82a54d2e5b1998a5f82a7c2bee8c897f4cbba655d32d698ff4cc7f143e1a8e992f2567a6680861cbef74cdde0c17fdae99b3c1857fb9d33507b117063a663e1a6b0137356da663ea6a518eb4cc2b455a22f09905d0a6a638d3314c92ba08787412520865433066a668f921cef0f9f8255d93221cbf0b96857dc396e6e6b0e8d82c6d59320bc546889d224125ed11978a86b26629c6153f13408583410620bd11870ac2646b7eb1190bc78733cf0b20c130fd29268462025c2b688c824bbe13315f7684c6c267db62d318e84cd1f243e7ec9916a8c682662bd60beb775885b4c3ba68aa10ea767c662d5ad210f78cc5a7429c6170304838321c2a8e1fc70bb187f742cfa155d059e858b43c5a1e8d0b0e8570c6139ab1985b187f1c1636f31985c39b6bb66336a593dc174c66c402f018c98cc2ab54a61e319858d8551c14f9c319be3f82c1b06336bfb056885d7de832ad10ce8cc30042992161b046d94dcb1a33215d3f047d4662d3a170367b87546612ae9519c674873bd4a3308bf7c8c714663f66265d71587e4662ebe173f548c7646639a6d2894944978b35233aae96e0c8218d6c321cb6d88ceae4498edd119f7589c93c925609830f41a414439e61ef3615485b4c2fa614ab043587bac6542449adb0cea8643e1a3991134082c6c16b64b5f044a82a54c32e1f4924b9978b354337489680c96a6c2b8a0bc50eef8f2fcc402092f0ed7a0866925609830f7ea13a3b833b0190b06ae064112a0a950e5bbd066d6025e4b3a4489a041636093f05ad854b4c32e153edc0cc72dd52a29819f3f096a6bd03315a528e59c52c2d4654caf80cd72acc235b019c00cb40667a96901996d09880429f27f970bc7600676fd22da13100872dd57224c770e5f8777c3f8a4802fbf4e5fa42d6db7e98e5fb9fa4396d97e98a9682adbcfd31fc52d4d9aef5cfc230e11e5f8733cc40255950bc7b27a5c72283e905adba1c41636092f5d08924acb69183e9860085d243e92177105b8824bc92561e830f01ae84416361d1b38ad90d243f0208db0a6d8786c2a3615870a5d87a1cdf7a66c0e4f4c300429c682e9049f82c6c2a5a1d1b052d82d6c120e0c870fe3854fc2e921f490f4694934a1726ad95db085bc4125e08db0f0987b043982492b0f0d87e9413060b3b29956aba63d2a1cd3717495b2c3f6e0b4d4944958b3c5d314ad049fa4a24396d82e98a648736c2a761cbb05c38731caf7a0928e674c594418618ce9845f9affdc9d2175f0b56872fbc9d308630e69873bd71d184e9e154a4143f1d317654b086e3a7e8d2160d0b9f85d7c395a1f2d68749d2247322c1a0e874c9e6d4b22bf690ff287da475125e2b15256fda7e2d21cdd21558774c3be6178b05f5a4da415b21cf30b69a89a43b5e169d0ee29d224717a248b0b4e8e2f44d02c3690a6e82c6c2e7a1fc70bb164da63f3208593a44b0da62d3a38bd1cc889a0429ba0b1b0b5d87eec120e0c870fe3876bc3b8a15a30a9fa95a61802e1110444832243f021f9124f882c54112a41a104fc89ffbe2d3080149348216418b28c116154831742db2eb41325287504d3561f890f789d2244d02ca69058d85aec3f760907064387f1c2a7ee11104d187f3c2d1e0baf4f9485d8b94d32681058db49a5c4d2168ee934df22c2a7d9269e15482b63c4d314f95308689a611c608590b328245598d2081338508240c53120c82e634c82042d4a3f7efa34c5d7c395a1f2d78349d34c946e3a8905d987ecc65fe16d30ee9873cc15560ad956d483173e0d3173f5fd46c1a61002bc111b988293c2e8209410a7ca9844b431bfa9c4d485b6415b2efa9a51bb56a55b520c5d0a55872ac2da609d30b5985dcc3b16084b0f25859ac14960c6b04c1a2ea53b5217b4c5d4c200411c617410f4082b55d682092105fe8540c3f1209990fc9946eb3b5308010e90854d35b5308010f6e87774193231eb255d756a61002722b0f41942a42cd6a5910b69823cc2956165974d4c31743a42c9a98eee85ed313531cf30b7987bcc13e616d30ee985f4c10660bb30f398312c2956086b0af585e2c12d615b305a58260c3d0632a104008232411c6c2a90a8185b743f2617930bda824542a6a1e210a9087e243f523938c954c5b6415b20a5931d270aa639e616f30b698774c2956096b17ce83173595308010464a1ca4163616bb0edd87f1caa56c7294f94829bc3df21f2f052cbdca43d021ed30ae98274c3ba6168b0fd98ea250152158904d89135301531f890502857c4294a3f40cf94c5a743f8615a56794c8b84187a5acafb94c54643e321f2f0fe1920e3ce530a5905f899a638e5317652f5561ca639b616270593991ecae819b298e5aba4a5a651ab29840085f143b8a172f2e9d821bba65331110446b0ca3c65315a5130894e1b86531cbf35fda74a3fa5372cb22e19feb43f9d9d29aaac82c6c3a3615fb05239628c86e61cb7049f989dc165a153ee294c9a041636467b0e5f6e4a62eae0b2d0eab664a61636467af494c218c16f2173f045f8255d08521e950aca8b004184e162704938786c16360c9b0bcd8556c3a3616db66148583439de0c010a64b3585bee209310f18987dc3bbe1cb752c8a6524115aad494ea485b4c39d6e3490f55820cc3fa645c30b6c82b65d6820c994608821049b12178ee614ed0a4111acd610eef6d0a6111a1cef6fb8987dc396ea591263b610a79392088d64146e0a629920a230f8e832143c3a26a4e414e7f24115a0aad0e77824fc2a7e2681383f8e64416361ddf05ad857ed89919fc9f1e4856344d02707f058d8746c16b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f9145e92bc483421e8304c19946cf85647bd0bfe70816295615eb613c8a2f49d361ddece02c73cc2da615eb145ea5fe3180b080104648238dfbf21daf7758a3fe4144a16250f1287b8c2ede1d370e5685bbcaa569f290417ac016e49e90510e7982bcc2da609d3054585c2c2ed68b390ed8856243d020a590ac263fe66b7e28bd4bfca6fe42ebd97f98e7985bcc2da61dd30a55825ac130636810eef66fe6100216d9056c94b2c14b214ab0e5587a042da609d30ba08792c14962f20fefcc73bc6b7ea5f904d785a3de03228bd0af582fac2da61dd30e7982aac4595a5f9f7588a2f573f24a6b0bc76e7e639e616f30b698774c2956096b23fd85e3be3f30b9d056f856ddba728c890562872b42cd6096b04df85b4c3ba6552b056985bcc2db20ad9537c821bdd5f24a6b052769be61802e1110644be3a43f0209cf04208dcc3d5f308010437a7ca414b253f10b976cbe610021e89447c82e74103e0adf6e9cbbee5fcf2166b04b5821bc2da61dd30ba282b4c2de616d9056c929ac10b20a59108b8293cdcd609cf0f409aef5d0321f190b97623e6193e0c01373585d243e927b830f7885c24161216b10f4687e0576c208410eb88730490ca1f0d0577a32252a326ad948bc82d4c2ea61de5040a8236c15b61e1b0f8d85e6c1676097b0e9dac5e57af214f90fd299c04172a4e4506186f5e6119208e37abc87894395e1e8f158b9a003eaf308e30409857ac2fd6a099775885b4c2fa60ab90fe785a3c2b5e17f305f98746417fa5b08f8bcc53e43971b17984718760cde3991798a71949343c25a1798b4e8770c174acf28ff3cc5c25c221be798a648309c124e1e1b064d8561c2db62fecfb3cc5ef42d8ad679f494a32232cf31cd335fd799e63bd249e2d33cd19ec16367c0ec33cce645e63262bb058d857ec148e58a3313b729e64d020b1b0e8d857ec148e62bb21b9789e736528c88d13cc2ef53e31c279f4d48200304f314ab0f5585b4c10661fd370387b1e74662b878d63cc2884ebe5cc798400a91e41191f479cc6891feb68f317630fb1982ac8e562eead23cc7f243b221da90f209d7cb70f37c0f1340761e615de1d3f1460a546350f33cbf12d8b7cc310f30bb30fd985b4c3ba6166b0555958248ff5c079cad8ac2c560e1ffb9859e858b37f73524d201a9872cc155efb98ac685d9c15deb7b8c7dcc5dc43f866778dbdcc7cfd8fb29289599c87ef51b728bb90ea2a6ee413eecfd8cddcc5e7415ae15ff57eca322317735a9b6edc822fd9fb208010bf487fa410320b770f8785b150301ddb98bce82b5c2bfe8c890fa9bbf631b7308630fe29792ca1b685b90bce82b5d8b7367296e9c616e61002a4b90bf487fa410320b770e878780411c21f0d0b7b9a4ec136a92b96f5c853142e8a1e77681c855dbbd7381812c9d9aef49eb61cf3057985bcd787216d304e98774c3e92174b0af5878cc39961d2b04b585ac42ee228bd0f3b9a1f4130614a534cc64ae63ffe0b4d2926acc642b5a155b0ead830ac2c561e1b0a8d85b4c3ba608db0e93857ac12d628bd419c692e7191208bf04ab823242d3a08e30fff85c0cc402176105698574c2da61dd30a5982c2c18560b6b05f5856b4169ac8396a8c85d4c102a28bd0f1287b2418e28b39041785dc4fd321fc30fa4907cc2eb6ed39041e87c6c3a7a1d470b3e62ce6e9e60ac321ae6cce613eec039043187f153a725e4ae19cc2b4d8a31833984c182bf4c8f655f2ee9cdb99c11c59d398fdea54e3da73155b0fad8786c1936084706138209cfe559539c64485cfc117e1cef5c9c8255d6c71b9398fff82d34a49ab3190ad68756c16b60c2b0b158546c163616d30ee98749c295615eb04b58a2f48ff632a104c18c3842f1e21172bcd6d8e63ffea839050a8a2f46b7e15eb0ef582faddd6216d304e98774c39e61e4b0615853cc155616d9056c8ca2c2b5a1659062e878d59351bc398a648556c3ab60b5b0f0d8546c163608db0f038566c1252098d272193ee5d0720b714e8cac204ec42cce8f41cdeef49d75a839ca8cb20e6298a17450ed7824bda07317713f4c87d243d46ecd8e01cf3f6415ae15ff0fa982ef51912efd98b62a54635fb31f534a8c73f6611c61fbd6b4ca32242fc615d705ff85b156d31c7d9c6ecbcf645802bbd9a84d8589bb7b308e30ec18238c3f061f2f23358793be7b3add90a719b9ac2c361d1b1cc88786c16361fd10f6d8736c2c4ec6990f096b7662c3a4ae537356376753b2160f0e8785fdd8bb21cd30fe2afb638bb31f0f0fa982ef42e5a7edf0b7bbf96502b1a9d9e8ec87a543f8a82d950ecb1d63a3b381d95e6cbfb6543b30bff774ca136303b382d97f6cc734d7db38159373587b842c36091b0e8d85c6c3c36151b058d87c6c2ab61f7b0e838561c128e0bc70b1d852ec2f7614c70ae38736c2a761627134087aec2a0e083104c6a1d6305b315ff574ca136379b39cd90e69aa96339b381597c6c7b36629c6155b0ead8786c2a361e07061382c1c131a1e130ae18253309b30bbd46447e366dcd61ee10b0d8246c3a36171b0f0d8546c16361f1b0aad87dec3a0e158704a382f1c2c7614bb0bdd8531c2b8e1cdb0a9d8589c4d021ebb0a83820c4131a875963acc7ef5ad318759e5ac8252536b208350f2666d662d3a0bc331568553396b314c90b4e85c0d7ec21571049487c749d766c7b04b497b24123a15c30eec82c0cb5ca164d041e853242e061ee10e70859f4106a17630fb187e8c3f8616f960acafd842ae209290f8e82a743ecadeb10f34820c42cf21d58e0acc25243c998159847aab163fcb30801432caa9642fd21fe905bb85ddc2c1e1d0f0bfb87c3d25120bbd0b9682e84a2758659852f87a7c2abe0bbd0b9685b14c705aa59c52c82bbd25118a5985d0a7164184a1597040f8787c2bde1d1f05de85cb53fc22331290b671665b629e9946446b1675f321ebd5a2c87ef5fb31b45986008532508b21611048887ef5ef3184598f9f830042d3a9059052a8595416de1d9f582c87ef42e3db0598586883f43ce990598fdeb7e657f32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9365ceb28318c39d616eb35a085b4c3ba61561619c67596125a16ad30babbee4176d8d65cf928563beacb16ad3d5d6d59798f21cc90b94ab1e538e1a5658b4e8768c2e128965373585d257f72155b34ec85cf4aee589658b4e8586c12365ed90f0d8546c14ba155b05e385eed078a0b490a829ac53dccb9bf97b328abfc16aac2a8fb32d60ac13061efd1150b0aa46175a6658ae19ec55078986658486853a550f1ba658486af1c3b4cba2650456a74c592629d8104b18798c9e760b230e7985b4ce121a2659d44822b4176616d30e758258c3cc60b2329d06b1963ba615d322e163196100208c90ed8826c43d021fc9052c89bfc3bf208d8fc32c30043c8a16450f5087563d0cb80656832b819439a681a50b4aa99e3a0cb0a670eb7a3e93c0cbc1a50aaf8305d1f4980658bbb8203d3f4ac1a50f8767e9639a681a55c3c85a5532518fa5eed282bbdf74a1d450b62b1e9439a683a4e3d2dd7242bd24396fdd2e3a95974a169540d2b06943efe93a4e5d2e0e95834a1f7f0fdb857a5274b727b0f5ea322593229b28c1d2de21c8cf60b1b5c3c77696158a0aef62d27b6962b661f8905f8857c43d021fc90f8c85294122a16850402716971d4ae1a50b4a9f03c16361d1b0afd8291c3f8e5ca332dd87af4397e1f53455278697034a1cbf60d2c7d4d8d4981a5854e8561c170e1e1b058d8586c108e15fb28bf63a963aa61d950e69b1a943efe727b0f5eb89e38d4b17bd455261a962992c8e104949a25c2ba209a8f552c2cb4d385aaa5b6049a70b954b17bd0eff62a963a7e0c9f04fb830042d3acca5052a8595416de1e5d05ae877a42e062681718cac163994b16c50577857ddc14a15574c5265296155ac9314ec0820048b86e7912e3faa2943d0198a58bb3877a5acf1a8a5d09887da416d23a89387782ecc2da63970f052c555dccf1a0a5ff9282db418da08deff92c22dc3f5a16b6ef92c2db4396d9f2584fb8327c2ecead110a86a21e5db620957132e8828504f2f478e392c218c12ae80c5058d8736c2bb6153b0f9d875ec170e1f470b1382c9c114e9bc505e385f1c104e1e1b0a8d8326c2c36083b0add82c1c3eb695250fde85d7baa4b1fbd0bb7654962ece0aef05bc8555c2ebe1cef064fa32242e7e08e352128760c17061f83595082edc29c21cad0562856fd784afec50a6485a7429c61e132ba087874c8f60929057e87a4d0c4a1e3d0401ae0a5b7b186258b818580c29f2085105ca826a411e214f10bcc87cbc2e721dd90bb2829bdc90aa28504c19f8eda109bc258a71b409493361f1d6dec85874c8f6ac210f0987a4c3ffa0b995c1469097704a0ba10a7090f64396db8258a71b80956542f0250f098570d104b482b0e5b7c09629c60c13353e7409629c615c325e0780963e1a6a7d595098c246b7e14c96de2824a4b7824ff1057ea70142db2fbc529658317465161719108b970ac1729fbc58a5591ba41555dbc58f0e95d03378b17670aab873bc2ebe0aef0fde82de42e7e08bf064fa32243e1ac5c4c1e2c7d8cb5cad0c4dee2c57ac3bd60beb0b698274c3ba61cf30a7982aac2db20ad91945b09e42cb1c5c58b4e8538c61c23cbf3100a23142ec60b630feeb43142e7a153d5f62872dc395a093f0ae18784dfd8b161d2ba06fb1629c61e896e62876bc2e1296c50f098770d4d8a14c5049765b162c3a08e518c869b16299214e3054985a4c3b861f1d049787874925609295e6287764399e4c77480c8a2f4d77a20bd0fe8852e42f1dbcc5847ca14c3b98b14e30ba2bbac4517ad879588cac265a0326e6b0f7087f44399e178f0b0d9d8ec3f4a1e1b05498770c3fb6179978bc623163b461daf0ba2b0313a18b169d0b8185374fde2167ce062fbac51ff180c58e8d82d6c2d761dbb0fdd8241c2e0e0c87052387f1c16f2169d432287af4aa5617630fb18268c3b461e430a6e85f0ca856f34545a2c7ef43dbdf3459f6b830042992a5450458852c4294e1d97052b82d5c3d2e0a975fb08bc8c168a1e170f55872b42f6208332615991fb4a8b1fbd0fb78559c2ede1f5f04d7858bc168ad6451fbe852ac155616d30ee985acc16161fb35f22822dcdcd6bfb8df22c23242f623a890fc4857c417e21fc93252852943c09d64585d0afee4116e3f7d1ec09170b0c8b17674fc282e85d88a1f6f058f87b7c15be176f052ba32243ffe1f0d418882d7d2a323cbf145e9170c2bd630270ed67b116193ec5b9045f8232411c662010a70859843da609d3055985a2c11d680456022830942c4a1e250ee48778c3a6efe790504872bc2e8a14a305c270116797e30e0c022c3004299208b10fa48785b3f0b0c010a6485a75a70a08b10a5882ac43b2e08570f6b82f5c14aebf610f0b82b15e70a0b572a95a6d6429ba09a37fdc7ce16395a4faf3f4d74e1765f2e384c9c2c207de3f1e3858f8682bbde3f20c9f464498c241802169d04718538d160a1d8305c187e0c2fc61edf05db872b42b7e552b678287be414dece110ee78d11d0d0adbd90fe1a85e445c20b63061e85a8cb59608850f098545439e20c2705138789c3f021e1b0a8d87c6c12f614bb0a63874edea3273c0c342e7ca43e5ee485514285b6415b2d085056985b4c2d660b0b0b358260c15faaca8d142c200439e60af30f7985b4c13a617d3056982ecc1516170b0ad98ea250152e7293a15792163bca1e154842b421439e60af30f7985b4c13a617d305d982a2c2e1615b357827421724220800c842c2b4c3da615d30b698274c3ba616b3058585a2c3f66af059763a02a39e0b0c010a7197aac3b46e11106448545411ca0b630fc08570c3f862bed0f09b6f6410a208f1500862c1610020c010b4ea3014150a1da33e45b84441912176305b185cf43f0208410e778d6fc3d029c050b6c82b6456421d215482ae4153c0ae905584c6e41616be1d8f2acaba4162e32e9a0d482c538c17b214f94f028233df1d24bff0bb287a342df209055db08770d90221e12cf02f08142da6177305858212c3c960bab0b35b09e455fe0aab0b55877743ba617d304cc82fac3a16) (ReplayFast.packedGroup 6 0x3f7d569a9170dd32272cb3fd6af4d42db1ab358a6492d7c153a15870f0d8236d5ec290815840824a4ebfe1e1d17486f4d6a3563ccb4e9ac845c3bd29a54d69ae14d43bd26201313694b2c2db2328b28d5a695479962116c29ac7ffc3bd28c8905d6a44d43f8a17c564a8824dddd62673b2fd685363226bdd11060085a7414aa16557cf287cdb7c6b169d0a7182a742b0e1d870f0d8546c11b60bfb061385c9c13b60c070ba38749c3eea8721533285fd4101a1e130bea85f4445c214dd435291cac123a2622d11ac77142f8a1e97054bb50d47efafd29775885bcc517a1dd33d4d7d0d63fa639731e5f750d629561cab055587aac2da609d30ee9820cc2d660a730e79830ac2d161fb30fe9b0d53606b08c90471a8f54144a16250f128319c2cce09970ecb82ddc12de17ef050f87b8c2ede1de965ea875143f8a1dc50be2874dc395e082f6a92853855a221cad7f0a72f57542ad5256cf2ab4442dde1f2d470a874db47ab09f70bb3a27543a8a0c9f62ea87d9c158a1de966eaf07956baa0a5741886d7563f7ad2110aab9a3551c2a1cb6e2eac7f9c17ae1edf0ef4b079414fed9e50562b5b542b7d89d58471af3543f3a1d8305c187e0c3fce15d705eb87b7c3bd296d560f2829fd168ad9e55688856fc3e5ad6d5c70a82edb2dab08c90fe2877142f8a0bb7053787cbd168a14e15142ab445a10a0ad30ae985b4c3ba616b3058587ecc751280a97f2aa421379ab0c9f0471bfd542afa0b7d0bbe8579c15ae1ed70f4e82b7c3bd21fbd6e9c859ac3cd6096b0b698274c3ba60ad30ff98732c2de662010b6c82b6556529a551223820c560d1ff558baf87ef412aed75518707bd571c2ac1e53faa73d563e5abe950ee2b03142b5dd755847a938ec797e62015d4a87d9c2aaebb558ef4acd55380a1cb75f4a877142f8a92a90ed76cd563f8a8e1557cab079411f260d4e1aac200411921fff2ebda31943f1215f105f887fc43f921e810f5687bb4294af790f2aac3004299216750fb182f1c104e1e1b064d8586c3eb672730458852c57ec1b155b3798586ba2ab1f67104a82bbd42ab088d733c70557752a5595108b7f95613624418df2adbc6c89f6c254cf2ac7f14b975ee55c90a8218c117e9a54c72ac538ce4e647730b0d8746ca6b21e1b058d87a8c178e162724a28784b34ab09f7064f82de594ab1cef054fbc9562beee254d92ac5c0c128e0bc73d02789577f2a9390d12afaa947ef9c2558464bb7943ec26f1b04e887b44cbf6b8551fbe852ac155616d30ee9858cc2d661fb3663c8ed042e525fbadc2ac200411925b671adfa722439e60af30f7985b4c13a617d30f19856cd6ac9c0558b4eae34429c5ff95850a93ebb7f2b1cb5518aa6e542eceaf95fdcab9e5583ca399163ca9b9ac3d7abfb8f3cac7ef4d1aa8c88e3cac9a04a136e7e0fdcae20951a29bb958f86bb1e3b72b2eeb7bf466e562b1a8e1558cabd6543dce0ad70adb87ef519121f2d043f8538583ca3991134082c6c2d761fbb04838321c3f8e9384facac5d9c396e14e104ab87ef51912f1950f96b07944d020b1b0fe3954adae2a4b5f0562a3013e32b919546446c6561742e194e8cac72dd232b1f2d0a9f786562ece9e950fdea3224396ebe958f96b1c942a7d9e95934082c6c3a360a5b0b5d87eec120e170706438291c3f8e8d15798abca54396dba95d88c8a2f42bd60beb0b698774c39e69b90f94ac7cb43f7a84952a95b5c55b92aaf150ad78595c3e8ac0c4ee4ac30055ec20a9d4840af9e43b0e1f810a8d85c84180e1d277b0a8558dde3184958a6485a7429c6098d778aabd84153ace990ac38570c17861e1b0a6e8236c184e17270494a87943c26091d05728c643de2b17df578acf2fd93ca153f04ab8ea258e29d7158b4e8768cf916be15558c71c56158a9c05460282b642db20a8577d48a2f42bd6239d5ee27cc5615ae15b70f9687ef5270a087ed18ac58343c1a2681058d8746c14b60a470fe385d9dea2a8d158fdea3223ea2b15b5728a87a24dcd69818f28ae20950a2a4b5f0eef61456396e1f2d0a9f83004e912af615f3c82a7521021d870fc08546c2e420c070e93bd8548e56ef18ff0aec0141001be158b9e8570c3f8641a115f682394e0558e158f44b8793ec2b0c010a7188b855632766b1b5085f542d460a0d0f0987305a3ca0ba53d8a6a8578e4a09eee50ac762c2f1616d30ee982b4d66a19215ca0a857dc397eec156e0a6085610020c8154f28559bb82b0c9f54f285d7bd82b1cb575c8968ac4d020b1b0afd8551d636194158afb827ddafca8fe5400a825bc3f3e0a5f0aaf82c7c3ea60bbd05bcb4054b5361736e80ac5ab5eaca8d650f06a98443e3d80158e5f87d4d53ca156705bc85b145b62e9e4e7f2f546519118fe58bca85c7d53ca1d5eebf2c72d5d7ca93e54df2aef95b7ca6cfd05536ef96d9fa1fb6edf2c7d4decf19be5b67e85cdbd7cb1e8979f28757c111ac528f9f2c7d4c2ecea3e549f2c300587ca169cd1f2c327d7bc9c3e5852a85954b456383cdef2dd7242f7ad678cef2c23d5d0c9ede5dd328fdf429560aab0f5585b4c3ba60833059987ecc3fa6484ec2f2daaec3e3df9e58b8f968ad2ea1d9e58fde854b55ea1e9e5ea8cabd4353cb1cb57f727279618e65ccb041987fac5179d1e58a6482aa415e1e1e584b6bbee343cb092d5a3c70796169ac724c0f2f46042aedfee5843187d4c177a09f7047187ffda9ca15830ec182e0c17c617e305f387f9c2bae0bd70b878787c3cbe0b7f04ff8267415c609e30e7fb3394176e15e97672ab444125aee9930baacd95e7b20b7967ec7b3962ef2150d49b2733963d8a16ad7e40877a51911d4e58fffb7d9412fa1ee70af382b5c3dae090f040f8317c2afe1eff047fac3959eca15b6d872c57a415a2ad110496926d55d32b36579ec82de5dfb1df65e7b287ffc167e1d3f47b273d9615a2a278c7b2c5d7cb60e0aef05bc872dc3ece155743b271d9653a21630c3b2c52fc2ece0a9f45b2857dc3e7e8c8959b2b5a6316cb092d79b2c2b453fc1b3659600aef65b231))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9519584c82e84171e14f9712a87f143b8a14b70ad787cb58189db4d9e5fb4c33369b399145a687a24dcd6b018c5a6ecd35729ad194d9a6f4065e4a9d34de7f29d2251a2239911c5e82c6cdcd61fc74412872dc3e5a153f5ca6bc954162a08950a7caf8d32a9b1cb542a687c3c3adaa5b4c2a6ff234125ab18cdca6c2a543a2aab34cca6c20043ffe160d0bb3a8534150215170acb8535c111af24cd0a6c57dc15de20950ef4822343e1a09f74726ac6350bca0b1ec726c24b4193e1cbf0e6982a7db49a14bf184aac06410626389772a76936297e30950a708d6fd9eaab1195daa7c936100216810fcb8775c3fae9b0d0e69824b56069fc4d864faa794153e8c4d046b875fd109aa84cc626c555da899f44d85b68778516e9d44d8bafb1135b4ca1f3f6c2671136412a1f3f4426a8295bb19d84d904ab7c954feafc8cd426c5dfd5b1a14dec426c7ffc3d8aef8d0e738203c3b3e097f0abf85dfc29bee1b50b36b06d42d7def8d8fffb8e342f3a1ee7040f8317c3dfe1e9d047f82b7c2f7a2f9d3a69b0aa42cd6096b0b698774c15a609b3279d822b4111a9d8d043f78e3613ee20950bde85d9de91a092d6ec6c52fdf9199d8d8fd6b99e516e9ad8d8e7387d5c3bded58cfac6c75bde41a1d1eeac6c7ffc11aecff504bf696362d3a1cbf0e69875b5e31a08dd695085edd16ea0bc712409c9cbe31b0a9f79066c6377d1a1cb50aab87ffd031af3650a6b60636412a14bf6b866fa362ece09570afbaf2342aae0a9f0f9f872fc29c61fff65468284c15fe1cd30eb6a2dd5e91a17b70fe29c9cd62aad2a0e546fca35e91a928cf946c7ffc12fef20d0fbf64a36397e1fff4a7aad3d43ada09b6fe46c2a7dc369bc8d8fff8737c2e3e16df0a6f8295c13bebb0cfa46eac34dafe988d104a852fdae1a1cb56c46bdc34153ea1b4ec46c747d0119988d8fff8218dc11a0b6f05f78247dae1aad110eb6a6dd3c11b1fff7f8682bfd011b1de94f867fc37be1aaf0d104a77c363bd22094cf86c72fc297eaf0dc644875b5ae198f0d8eb6872fbee1bc1b56d3291823ae1bf3650b8f85b7c29be0af70ab382de5761ba1b56d86c24b5d6199b0dd6888315bd61bb30d0baf6ac3629d21f610562b92c57ca9b30d8568ab443a61b0aef0e5fb02d439a64e9b5a868f7c43e5a1de96686b2954158ac154e686c75143b8aee650ed76d4363bd2c10d3100ae4343a8a17c564a8a0864126db90de52aa783449f63b670a6288acc126e88250fe1b37544d020b1b335b88b83821b1fc577dcb2954162ace0d4f06d8805752a55954e9a738362e8a14c50ed79a3554aca092ecb06c2a7c12aec60cd306f29e57251c60df2fa9e03c2aaef00d0e6987cfc3eceb20d0bbf8537de41b1d6d70da6c8362d3a14e34406a6dd5036a877504218310c148609df05d0b9fd4751262bb0b0d82b143c361d0705e39ad243ac61dc50be2829d42cde08af765a85ac42f62154d0edf62036125ae4f4f806fffd43ace16df04ef8537c2bbee1b54afaa3d93ffeb1cbf65faa1fd5efea1d7f0bbfb3fd63d6e0b6d70da7dfd7afea092d587a75fd736ea1f3f73fae06d54feb8b750ef085edb0feb14c90f148779c102e16a705b687785e6e9cbf58600853243d8a95f55afa858443c2216290f148779c102e088d79ba877a417427b7f5d4a95654422ec764dafac52fc3e7ee1b4cafac24b5e1e9e5f58ea987d4c142a1e15145e857ac17d617eb0b698774c2fa61cf30a6582aac11969ef5041b8285c2bbe8cf50496959ed916a6108cf7ac5325c5ea0a2904eb85f5c14ae1d6d45ba82e843bd21de10f0bb16d5752aeeb10b6c82b64ff5a08970f4b8f32cb1760a970bb2b8ca42e2de2f5de7a8759d19ea092d36bf8a9f379eb14c90eb6a33d43c521de7040ba53d319eb9b755dbaba2d369eb1cb50fb6a53d7a2aa8b74f27aec3d50cca3a895688bc3d4397e1d6d0f36821b43ebe08df0562b7dd3e1eb1ec577ba6c3d781ea80f50fdb959ec16dab0b4e07ad38ec54f980f5d4f2a34642d8a6496efbaf8844d3862310f7bae4c643cc647a1322c93823eeeb1d3f43baaa79415de1cbf0a5f8734ddca98775f0daa2dd413bdbb758ebf85dfdc3699b758fff82fbc183e091f74da62dd6297ef375c8da873bc11c61fff673a87e7410ba0b830bc187e0c17ce1fe70aeb82f5c3c3e1cff0ef4b6f9417fe1cd34f2a82edc158a8679653c829fccd8615bf464487af4dce61dc50be289a0414de1f2f058d87fc42f6215fb4708875d4189216350b598c1042d99ce758b9f87ffd6b6a1d5305a985d4c3ea61de5040a828542c2a1e15145e857ac3bd60beb0b698274c3ba616b30e7985fcc16160c2b05b585a2c2ba60aab463a8299c3cce0b9774da82fbb18eb0801104aa1ed42aae88750ff4830642b4e1f0f4f2a830dc3bd2409b433c8771503ca17f6c43ac77a4193e17670e5f820041192c7b50e9882cc42e621ca7772a9afec3b8a17c50b0b85a5c192e43ed0fc485614e9e65333056171ed63ecea734c3dac2654152a09f769da854c4294e085744da8fdf5d32208f9044b74ed6193e1f674ef2853e53b6aa1b5373987f5b7b6bca795c948585b3b6b0801046487f8418220b671cff8769b6b6b0b790fb385d9c412aa5b58aabbe6d38b6bf43522e1a88d3f36be9b504fb8327c12aebeb4f4dac565c2eee1d6f70da626d63ffe1cd740228cffc106d91b5844688253c36b1d3f50dac2bbd0369c1b58bdea5293036be8b5184aafad7896a175f0562b99e43bd2f679713c872fc7efa1cd34fd282aac3d561dd3041987ecc3fa63a8922e1b4ad594f286793739877142f8ac2b4e95af29e50cf20bdf512a85f7b856bdcb5512a85ebda86a1d2eee5ac2ebda86a152ef65ac20041192ca1548289c93c15e61ef304e985f4c2e16eda4e25ac77a42ebe49e37b3c872fd2cf21cb6f45ac7d4d8169a8b58bde872fb916b28bd7fcaab19417d5b0b5c85a8b6c5a42190b58a868b6c411c2c078e05ac754c102a0a15145e857ac17d616d30ee9873cc16160c2b0ae982aac397ee7358f9fa9cd6297e) (ReplayFast.packedGroup 5 0x8170fdeaa1b3e8db1fff723682bfc2f3ea46cf236c52fd90d9a46d8fde87ffd29ea1cdefc36c7ffc15ce08d704bf85dfd90d9a86dca7a8759b90dbbfad0e7387d5c101e159f0ecf855fc16fed4ad0fdea52b429bdbfad84fb822fc1002c7ad06408299c12ce1ee76a5687ef42ace832d0bde8305b8f5b173f45d68565c3ade0b6f6a5687ef43ede17bd7ac662eb7a75a0c9f59d6c7ef5a959d3ad840082325155a16810e9882cc42e621f97062bb52b5ed5a161705b6857a516ea72730bde8fdf43a36089b0feb852ac39560b1b064d8734c3f8a9e55472a85b4c13a616270b23b9554a6b21697058585a2c3a46c0550ba299a64170a0c970fac87b94d621f6ad856285ef47efa1fd70a55875b42da68b750b5982e843f1268f30eb4822353b1aa60cc556c2a7d695a8cad058fa86d4125accad16d88fdf410da1e6d056282aac11beaaa50faf732b654fa35b0c656c327de41aa8b4da56c327da95b1f676256652b7e51a1f534896692b63ea6884ce256c2b45125a1d530fa982054142a28bd0af582fac2da61dd30e7982c2c185615d305558555d6e5a09f75688824b4412a1cbf0bb38255c15de1d3f739a6dcb63ffeab2d0a7f82bfc2dce14d7050785e7c12fe1cdf4a7a824b59519ab2d8ef4964ed7a5a0a6704b38739c13ce17e7060b8559d065b1d6d50aaa2dd37a5b169d469687d742dae16df5e7a877fb1a5be52d6a96a3c357919d52dc67a8257df919e52d8acb87e5c3eae1dd70feb8315c3ada088d7a26a76357b6af750c496c255c2aae1f3f0e9fb04b3225b14df5426a2135e519c12ddee6b73343a8a09f7104a877a42ecec3cd5e46aa795031a092d054f8532429c6fc2d0a9287494164a1d1f0e6982b142e8a14c5059b82abc185e6b013735a3ee43dde152d0af78768cf071fc2d8e5f8734c297e169d5fca82b142e8a14c5058a8225429f2c02d0be8a80b51a2238bd1f6882c6c126e153704838321c3f8ebe356dca87a3576c27c8b052e8edf3405b788f7fe6700b7ef9adfcd7fe6e7b343c1a14b6efe6d792d0632db4d0f17856bd4aca7f54fbe6e3444732238bd058d82d6c2d761fbb04838321c3f8ebe3565e69865dea225ad4e5e6c5a74126e15376dcaaee54f9161da30b9ea95a3879b1cb50b6282b154b19bdcd8b0685d9dc59a1d4504fb882543bd2088d0f86acb3553ca818d049682a7db39a091f6da6853bbb39b1cbf0e6985a7429c6becd0418a69541886165d0eaeac9543c360ac50b0d9b9ac2f6dbecdd76682b153d9b17b76da6852db5d9b1e897b66858fddea9f6cd8b4e8538c797ef775608682c5411f20c430b21859743abab2550ba28786c2cde0a3b05ddbe193659b0b5f64f28f2fd2c19e2cd8fffa633553cafc4d05078223439eddccdf666827ddf199eccd840087ffc3e020a6704b385b9c13ce88cd54f2a2135042af44d05537e33612aefc4d0f9fa6337329a09570afb82bbd119b20950ef482a7c297e1767064fa553413eed70d6d86a1534397e1cd369a6a6d35b69a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb6d0bc0828a4294e08570e6b87b5c17aeeb6d0e5a875b416da08370f0b87d4c3d8a0b790bdea3133d6db0a570fdebcd9396db1fff4f36a4db42b06b26d0e7f64db63ffed96d047f85b9c173e0b794936b52b439be17bd1fbe85bfc15560a6d0ab687db43ba61fbf0f5f826dc3f660ac51d44baa93b2dbf26d48b6b49b416f2c86d04ef85edc3adaa4ad0bff645b62eda0b6d5f3682b7c13be2db16b866f9b753ca17ff5936679b63ffe097d042f827fc29fe0b796a56a49b42dbe1d6d6552699b63e7e15f76d368215c17aee26ced36c7ffd94da1cff05cfb89b394db1f670a5fac9b3e4db165f5936c2de590d9d26d8b9fa49b616f2b3acf136c2de42bee15570f9fbe1b42e7e0c016a56bd1b41702) (ReplayFast.packedGroup 1 0xfffbe3b417d215a70e8b82ddc141e1e0f0587ac9b3f1db08c90fffb43b42a620bc90e538545c29ae16d70eebac9b3a1db1cef5336824b42bee1f670600853243ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [23, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 102, 113, 145, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 102 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h102 : (2 ^ 102 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h78, h90, h99, h102, h113, h145, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103 b110
