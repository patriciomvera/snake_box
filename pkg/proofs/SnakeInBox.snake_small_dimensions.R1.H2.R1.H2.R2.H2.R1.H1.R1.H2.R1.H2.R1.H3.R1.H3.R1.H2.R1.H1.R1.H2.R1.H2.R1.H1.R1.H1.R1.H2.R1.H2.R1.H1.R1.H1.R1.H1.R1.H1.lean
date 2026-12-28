import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 1155085) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702949702855835786) (leaf 103915460010125))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65425170161687))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556295) (leaf 43435743043599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129722695761)) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4489729) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6515548354c16a62da911d4c242c7b530d9b1e544b6a63cba1fcb0f1582cac1a360b5b041e87d8c4c420923068987e645f812aa98f2d8caa63e16179b1e54c348c51912ca98400822243cba3d491c44858243c123d2904858346c16b6083d18e48797477920cd29e94c22242f4a0cd30bd5831ac14b6258905a982a24114a0ae5063c826cc3f892a298f2e8334c16961f4b06658242c3e160a8b06cd8296c2e360cdb12844bf262e523e609be4cb1242c4630c89de4c2d4c2f7a087d0fb182f4c12461ea30bcd8e7263e160b6b15444c7262cb61e5b04ad82c2c3e16088b0b6d829ac2ed63789042485ec41b021dc115444e3263e1a0c0c9464c7c34174530c986698292c3c960d4b048587c2c15160b5b0bcd8356c74913d49844485e9414d20c6904244e52619a60b4b06658242c15160d9b052d8336c74931ea31524c354c16a61e131e24c5acc17a52c498f2e8292c5ae21e5d06a58b824151617bd06ad82d4a6f1308890bd28334c3d9209c905728329417a61f6316a8496263cba0a4b06b58296c16a632890f8585c6c107a087d1544c7c3413693289844485e943e9608490534892263c621e089c44c20043cc20d6106c0482263cba0cd30f0585c2c1916090b0f8582a2c1b360a5b0fad8226c4a130b53041e8a4262f7a1f631084c7a8c7c13092305e94b8263cba0cd305258792c1a96090b0f8582a2c1a360b5b0bcd8356c107a1ea305a98248c5fe31f6305e94dfc6111217a50f2e8292c14b6160905a9829a415c60849041e87d2c63e31f0b0b8d487c615ca1e4b0f85829aa6de30b191fb849bc612161f0b068d82d6c2f3637609e78c25742efa38f09a78c252c1116176a9c78c23f43ce528f1847185eca61e31dc3064c820e27ee3095d0f6c8280c3eb127719ee087d6276e3095d0faa87c642bea167d0f6c4b5c6107a357184858346a4ae31ea31cb8cab443cb52971847182d4a62e30c090f858792a7ce33a710b2d4b9c612160a5a9b38c296c121609aa9d38c2c2c3fd52a718add8d544147615ed1638c2e9c2cb9347186008c6c43bda35910b2e820ec134e0ba70fed879ec2fb60a3b057d856ec12521f310460823843ea209a10b844c6c618020c891e588238413c208c10fed8d0c46563083b0fbd82b2279630c8915988f48414ba17090f5382e9c3bb60a3b05bd856ec15923b318b5487d4256630c010644898c415920b7b0bbd8776c2fb616bb053d832ec3ea2170904d0825424c630c8905d4826a43ea2170904dd8b0c610761e7a9a18c2b4c2bb61fdb0eed820ec3d4e081711c88d6426fa31ea1056849f463f4a0ad305bd833ec3bb61e3b05c387a9c142e0a150b2e829742bda24509f68c7ad45da3179b0f8582daa4da3083d1d68c2b0c2f452ad18f8585e6a65a327c1056448b4619121fa5056987dec3f0e0da7040b8d64415920a5d0bd482274142a167306594ad4613220d910bd748d4610761f87050a4b546198617b29aa8c322415a616bb0add8776c14760b7b0bf382e9c15920cb3044e8297264a3090b0f1582cac7cc12c51841d826ea68a317db0ee34914613e60cb29c28c32243f4a0ad3044e85ea419660a150bf38776c170d2b91841d87e1a6723083b06d348e4614ba15ed16c8c22741965359186d38205c73233c010b2e4a64617520ac898c8c20ec190d21918f7c87c1c190e1ddb041d8301c1a0e32918aec85f6245230c010fd28257417d20d970b5b8333c105e090f0f5c87f8465821f591d88c20ec2ff52b11841d8aa0266230c0104ae859743d4e09a706d38776c2fb6083b0fd38309c2bce08d30ba98200c137a1715064a87d3278230d230eea87e64127124118bd282c94130a1ff89808c300412ba09e70ef38776c147615db0fd387fec137a2121062c85b644bc30ce10af08230253c31e95047a4c7861616172b049c4fb862e361f0b0fad4db864ec21fa49370c5f9c75c31ddb0f534ab8615660cb29970c797419a61e0b187089e8269c31e5d066982d2c434230e184858590c3c86244097b0c3294127137619610899824ec317711db0c36943f512b6184008d004111123618f8585c2a7ac30d230eea8268c156a160d14b0c25d414e93161851c885862fb609069f30c276416712e618bed8269a6cc317db0443499863cba0cd316308790c7f42322105e94b1862f4a1e5d06698268c174616431030c5fcc17a53fa18f2e8334c3c863f2093d0c5e943cba0cd30f0585c2c1916090b0f8582a2c1b361f5b044d89282434317a50f2e8334c16961f4b06658242c3e160a8b06cd85c6c19b624a1961082f4c2fe6322105d18fc862c46083c9790c576418713721864487e941ad21f6905644cc861112362106694f48614f61e7b0eed820ec2fce0da71890cf00414b9212184ae85e0c130609bc9b10c574c1091262184448334c2f120bd29910c5e942fe60cc30bd14b0862f4a0bf3049182e8a704317090f84823c4404316b104604ff061216081a97e0c2764127137c18628836024f831ddb05bd4ef06107a2bc186c08226c15160c8a9ee0c300412ba0a5905018230418421ed898e0c2b0c3ee921c18614859727d831ddb041d8576c3cf63ac18460823c42e1132c1840b8f00451813cc1860087f6c3cf608c10fb885c22518309bb0fbd8369c7e8316d105688322414ba165d05d4858a415912341864487e94104a1e191540820ec3ef60a07068387e1c102e15d91e0085f64142a09910f5282b22788308c1053d8d1063bb615da9220c366c1345384186be87d62508317a505e287a1415c93f81860087f6c3cf617090f8487dc467030ab1046048e0619121dfb0ffd8776c14760b7b04bd82b2416e217089f40c5e9411721e389b40c5e94194a3a81849185ce255030c0104ae87f6c2ff6170706438319c3eb21ed90501826f43cfa1ef9067c82ac43b722b01842c8230266030c010644825741632171904de87e9c18ce0a670eed820ec3c7616bb0fbd858ec15a2320185648794411813c018fd28900415a534019400836024803080b0605832ca5003170b0f8587d2c1091) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5f05b782ba452ea23a915da4a5d62b7a217498bacec4413752175955482d4c2ec61fa504ae85abc3d72164505c887864104a16d110c885aec13761ddb041d8576c3f4e17fb13b8826f2776b0ca1049c4aed63cba0b2b068d820f47f42093905fe8aaa41aa529b5840087e943cba1fff1cd287854122a0b150fee82d5c3eae167704bb85a7c17be1fdf061f828fc127e0d3f0fae85b743ede0ae91cca8b55469aa3235131a8a4d412161e9b0f614a4d62f4a0cd305a582d6c7a92391505e9498d67a2a09d917ca85faa646b17a5181a8242c16963d491b3282b942c722254981ac5e9418d60d9b0f51858e415ca3d4904658222c1a5609d89eeac5e94194a09230f518366c3f36090b044582d2c2cd63d49057249b5619a61e2b06958242c11160d9b046d8842269ab08891c2a8ad5451ca08490f6482f2413b21e2b048585fac2c992b5584ec87b0c3c56090b0f4d4b5562f4a1fa50694831a4114a23951c2a8a954118609af0b5c82e4459292a559bca8248c44ab1ea30bcd87c2c16d61f0d065a4e15619a609b305a98276414b62f958485878aa6f2b3169066949e562da209290f5d85f6c15f523958bd282b9418d635958485896563c5609d89ccac9c54522929958eed85aea632b0aed0b264865615a60b7b067d8776c3c761617050b8f004196615ed0f394b256191216d10b5d87aec3bb617db05bd8771c15921ded05fa49c564b4a0b0b0ff58266c3d863d15866985acc2b660a4c928acd1443d75391586528b992522b3e151ea48a1942e953e158669885942b8a28e51a72834a473ca33e5100a82c2c3fd6175b05e9826cc602b0bb30526480562c960c5b0b2d830241aa61fb104388324a67cb088904918f9a43d46172918b885e6a73cb0c3104d7832243f4a16b905c885b442d761ebb0eed85f6c16f60afb169282b2269cb088916b287b24109128e5866982d2c1996090b05458366c14b60cdb0f5182d4c46cb092304d982f4a5acb2865044485d2c3fd6084918b2c2f242c9921658bd28a9945ccb0ae51b32c59ac11161f9b1e544a9962f4a0d25059289194183d2c65841d87f6a68cb1eb90fd2491963f4a1eb918324a196161625a49832c7e94135e0b910412821142da216bb0add8776c147617e704238d69678020a1492d2c2e6c795139a5840085e943cba0cd31712827a42bd21e4f0b1782cbc55520b530691885a46e4a1ea306cd8242c1656093906528bc9611c60bd29b92c5e9419a616b305e983294127223a905954b4963bda09289a92c31e43f892525844485e94114a08650424827242f652e258400822243f4a1fff175c8d3143c2209110fcb85f5c3c6e20190b1182ba45f8a1eb918e24bf163cba0cd306a982d4c17fa1e13069c82cac2e56090b05858b1e42eb63c4898e2c7e943cb61f0b0bcd87a8c11860b9705c885b44104a1e1918b087aea698b088917c28b1144a722e451c44826242b6e16231554879743ffe0d5305898784c3bfa3da9048587dac13d61e1b053a82c7471912e4586698782c2e16090b0f858296c58f21f5b15244b1163cba0cd304318203c16a63889052d8242c3c152f858f2e8334c610a2d85129c8218c101e2a8505a94b616100208890f2e82b745d0a09d10adb8fa166f920a089742c7974490a09fd06a98aa1614b60d5b048582a2c16960d4b144249216729230c91442cf5242c1130858400822243cba15d11afc894e463f2360504858292c1ad60a5b06a982d4c13fa1dfd1ca485ad47a920c4d0f044d81619a61e0b05a582d6c3db63d4911bc8c3243c122a49044485e9419a61e5b0f85829ac3c6208490f94822a415ca1db31efcc2f4c3c260cf29afcc797419a6086314fcc8da417dd31f9844485e9419a62539183c8b1e412161e0b05a58f52446f21ea3186485e6c3f361e090f858222c3cb6166b0f1882d4c109209b30f9482b9246f308010444879742bfa09fd06a98256c1ab6088b054585dac1a9616b50f048770464f31e31113cc36042f620848963cc79741b360a5b0f518a1e613fa0d52983cc797419a63db90f51827f418460d5315dcc2f4c14b623b9848582d6a7b730cd306cd85e6c12161f0b05ad8796c17a61e1306a94bae611121e5d06698590c3c860d43041b877dc2bde1ea306cd85e6c12161f0b0f0582d2c16561e4b1c448f5242c121e090f18821243e5235398b9482ce24a730cd3100c87e5c2b6e3519101c82d4c14b61e5b048587c2c16b6179b14648788c17a61f0d19104e0e61b020871051882122407308010f2e8334c3ec617bd043e831f42dc622d91c448dd6460b20d810b5085ad41ad60b6b0bb58242c3e16088b05ad85e6c12b620d8916cc334c3c16170b048587c2c1b360a5b0fad883663d460d5306b982f4a6eb30cd31b2c8242c16960b5b1ea482f4c2c121e4b06a587c2c1516179b06ad87a8c1ae60d529b2cc334c14960d9b052d858243d460d531ea4835cc19960bd305458336a60b3349912cc89e6412160d6b154449e66111217a505a58f52410921f2905728e72414d525998bd28334c14d20a310f048292c3c96090b0f8582d6c14d6179b05e982b943ee61ea29a4cc22242f4a09651d8c87b242b921e0905e08592c1616168a9d8cc8c643e1a17a2998cc2c2c2eb5231985cd8f46616161fab0fe24d466100208890f2e820f41a36171b044d8242c3e160a8b052587d2c19163d491c448b0662c121e09120cc78c4703308490bd88c0661a620d80900cca8a46f92208910f44dfa62d761ebb0eed85f6c180e090719484f7a62f4a0ca504918eba24bd33a81068987e6253d31e5d14848334a43d3080104448f1a43c22091113b44eba63cba0b39059585cac12160b0b06cd8296c16361ea31874c2d4c41d317bd041e4fda6172216bb0b684dda61b220ac893b4c797444d2083d16b488da655520b529eb4c310c3db12d698f2e8334c2f7a1f631f348c5a617a6216991d482d6a7cd317a506528248c3d460b391534c366c64d3090b0595489a647520d1a9e34c2004111217a51654827442ba20b0105048302416c2) (ReplayFast.packedGroup 6 0xd0114368810c2c462fc5052d8796c12b6090b0f858222c16560b5b124685e6c2ed60d39065282e8c2ffa0bd3058685b0c15d21eb90b6b8c71418220cd7184685ad25dc708010f2e8785412021f010fae85b7463b93ce384008df242c121e0916b1828c450da2ca30b118b9141b020aa104508e1b412160b2b12ca834e25ac717a51c318f98c62c63bc312ca4c58e70aa26d504ec4f98e19a634630ed9827643c56090b0bd58296c3f8a0c7905a94d18e67ba359513d14e18e764635a319ee89e8c121623c306618d28a4f4717a50669831ac14b60ae505a983294789135a384008797419a61db31a518242c14b60b530bde88a341a622ca317228bf1411420d809651c930c5eb934a384448797419a60b4b05ad88f0c10920bd306ae85ca47bd13b238400822243cba38231472821242f6217290fd8821c47cd2322304858782c47860d8106ae877045f99322386698296c58f20d5305a9826cc619938238bd28334c67ba3dd505e98870c3ec623c31de1c242c18d62c79152648f0e111217a505a582cac1a3608491fd0822946a7121c38bd282d4c14b6165b0f2d8242c16161f0b05a585b6c14d6252505724930e10021e5d066985c043e0231430b218790c3da61ea306cd85e6c12161f0b042d8792c3cb61609137a8354a628708010f2e820f46f920d1b058d8582412160b0b0550829c418e208a1052d85cac18b636811d7a4810e10021e5d11fe8785453062f5d04f4857a4132e1f4f0b17878bc5d7a2dbd19414a60e10021e5d0640820dc107a37c9068d878241216380c9941c20042f4a1e5d066987ffc5eba09e90af482adc3f9e0c2f0b1785cbc5d7a3bbd069283294164a0d4f10818a5f416a616b305e988ee470d9210386698880c661a1e0905a98292c12160b5b17924880e11121fa5061882724108a30030bb18c9f260070cd305a98296c2cb6090b058582d6c2db617b305e948ff6100217a50fd2879743ffe31dd04f4857a42d2e0997055b87d3c3f9e0c2f0b17878bc2e5e2ebd16de8eef41a4a0ca505928353c7afa090b05258296c3c120b53061885d8c2c8a227c9ebec334c16b60bd310be82d4c52fb1e3119864c5f670fa1fa490bec7e9419a617630b59821144d3a0c31193ec7e9444fb0a4f041282ae43c321ef91c3ec7c1c110e1ddb0bed82dec2fce17871b908d692777b17a50572831ac12160b2b17464b6f6111217a50669821943d9217c50f048f0f414952ebd844485e947e7a0b53052d8356c12160a8b05a582cac1a9608490b04822942e521e389f9ec22242f4a0cd3171e8782414961e4b048587c2c16960b2b05ad829ac109208a5049c88d9415c92e3d8bd28334c11c6283d0432831e4707a3c3d848582cac16b63e09049c4e0f62f561fc4941ec5e9419a633dd05e98329412460ae5049c8c9a418d533dd844485e9416b60cdb048582a2c18d60ccb194e4c776100208890f2e8334c7eba0a810f0882444106e083d1ef48346c2e36090b0f858296c3eb620dd979282d4a7ebb255d17aec20043cba0cd306c08782c4112090b0b218790c1b361ea292aec2004111217a50f2e8334c162a0c3f1a768aa7411c6386d048587f2c3c560b2b05ad82f4c194a09231f4e82b943d921dc519868782413b20d530b258252c12720d1305858222c3f3217cb0b158586416b13e9d853587c2c3c962488934ec78246c5a1e4a954ec238c7939329d84248229415c93c9d84448334c563a0bd305ad8336c12160a8b05258296c199616091e368354a563b17a506528248c5fda330d0f048354c1496164b0f258252c1a26090b058587c2c11161fcb0f1582cac3f560a6b0b1582b9413b209390fcc82d6410f21fc497f6c5e9467da090b0bd5831ac48d933ed844482d2c3c560b2b0424822242f4a26ed0572829ac3e161e4b17e4858224ddb0889063c82764167217290b048f4642c9534ed844485e9419a60b53052d8596c3cb60d5b19868242c16161f0b054582d2c3c560b2b05ad87fac14d60d4b0b04878c4109208a50b9482b9444da0bd304918f98244db301506694f1b610921fb104388c33248db352505724e1b6149624889436c79741aba0b5d0bae87d7411ba390d1624882242c121e0917968200411120d010538831c4545a1ec9125682d4c14b6165b0f2d8242c16161f0b05ad85b6c14d637889256c79743ec617bd14268f754619a0d529796c200411120d810f08824447bd20ae3066982d4c14b61e5b048587c2c16b6179b05e98330c7459362d8f8585e6c745b0d230f514a8b610020d010bd88d632785b15db0fed8776c10761ea7040b8c482605b0b531ef48aee27f9b23b905e94bf36111217a50f2e89d34449a1f63063e8b1246eb2284d0f048354c1462358d045285ca43f62087118668248c3d460d9b0bcd8242c3e161fcb0595828ac16b225e89866c334c17a60c930bad82c2c18b5274d8bd2879742f7a0cc305a98596c3cb60d5b058587c2c15161fab05358352c3c120a31049887f14549b0ae504528d632449b080105a989e341ab615c105458fa32509b0a5b0f2d8242c3e160b5b0bcd8a7a24f1b0b53053e8596c16160a9a91c6c7ffc19ae1e8d0beb4d63611122a2904244e636111a0ac318c6c26d45da217a29f46c352c3c112e8d8691824e26d1b0d231d7449a3614b60ae305a94aa36451a2fc51d7448a3619a609231fd08d2367dc20bd29246c2cac1a363fa1059c4c2363cba380d04858346c107a3fa115548bf12561b090b06cd4cc3614b60d5b048582a2c16960d4b19064e436100208890b40827442ba217890efb8203c7d093a0d9ca48c324641b3d490f04488363cba087d0fde82d4c481b39710bd14e03614b60c4d05a94c03645ea29b49006c354c3ffa0a5b048585a6a4feb0c011ac8820ec3fb608c10f4885b442d7615bb0eed828ec2fce0ba71cc84fbd617b62ef58bed821ea6deb0b79064249bd618e22af49d7ac324c1aa52af585388324a65eb090b052548bd611121fa5066987ffc168a1f4506628255c18ee174f04678327c153e0a5f0f2f8257c2ebe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36878fd68b0ea4d0f0801044487c34795234e1197085e6c7a9208491c4487c2c3c960b6b0f0487ad4146227078eea83602760f084719ed828ec2c5a1fad0f56856ec2dbe1ddf196d82b42620f0c890bd287e943fe61f850f5c8fdec18161ee50af28202c7802317d0bf387f9c142e1ddb0bed878ec2d761dbb0ba38239c197616870b73833ec15a228fb127d82b242d5208ef045c8e0ec2dbe2c3b0b5682eb42f6a17930509836c4150a17590f7c493ee19120c4904a84a3ee16060a830bda85b7a7ef717a50477822e472f60b03054185b7c2f6a0ac70f1d8201c74d5257b862185b6272f708ef1c1d85b7c58760bad0b568b1ec49760b7b0bbd8c9ee3bb617db0b5d89cea58f70c890fd2831243d4a37bb183dc20941b5d207b8b688945413e92fbb8f18830226f770c890fd282b4c142a317d0bc38211c188e17db051d878ec17761f270add85e9c1b620ad10b6882ea418ba0daf05c887864183a0c730f7c492ee19121fa505648309476761ddb0b5d8dcee4a5616d0939dc32ec78753b3b8fd282b4c11760ca70bf38a8ec142a09a5065982fb4787615bb051d82e9c6c770a9d062e498ee3c3217d89d1dc364413e92a3b8423828ec2b763c3b84a882b42587732c105da890ee107608c69c1dc32b443b60d610f308e2245c8a2f5c9bedc25842cc22f5d17228360267b70b8704238311c3bb60a3b0f1d82dec2b7617a71fa04876e4ae608ee9f6dc5c7419652edb8fd287ae445b526db8f8485c241162298a996dc21445e3522db864485c8c49563c6b04488ee6c16e20ac905bd833ec3bb61e3b0efd82e1c2e8e166704f38285c7802215b104d8e4aa72b71f0d04ea8f86c1745215b8b9182424176a266b0fd28b16c142a3953058282f8c2ea52c5b8fd282b4c144a1f79065982a4c2ea5205b85698234c3ea60c730b79832ca773717a50ff985e944536392b0684858b410da09ad0f3d85b7c3bbe083b0541826ec15a2085104778ca6e11722f1a914dc5c8c18622a1b0eed829ec3bf616670b848826e10da0c6d13354bc6e11de1f0d04ea8348c79520d9b0bcd8242c3e161f6b04f582dac2c1a0cb50b4a829d27c370d9b048587dac13d63a1b853a8583254370c890fd282dec2df60a870bf382b2478020d290f5288fac17522ff30436831b42dbe1f0d05418bbaa47d71fa5056982b443f5215bb044e828ec196608470512828525dd70889064485e943f4a085105d4823bc117234e106918f2a410920d9b05cd8242c16160b2b0b658f9ac10761f8706d38285418ba15c506bc85db42f921705053285a642e713e6b8b9185fec12ce266b86218e9ae3db21e1906d74c9ae3e16226b8f2d8354a78d70c890fd282b4c2e4616d10b5d87aec137615bb0eed85f6c10760a3b05bd85f9c3b8e1f2706b3879ec108e0ba705648f0043d4a0b71050a83424104a0a250f58832cc3f86089d0afa8307418b924ab8fd282b4c11620c25129585b442d761ebb0add8776c2fb60a3b0bf382bec108e3c011ec5494ae13220dae9c95c7c24586232c09895c5c641379212b8f1d8299a7c570c0106448576c16f608c1054882b22645715db0eed87c1a785708f9057c85c641425242b860082f6c110e08c10fe085f0411f12fcb86448257415920b7b0bbd8776c2fb60a7b0efd85a1c1a121f590b6c82de466023ecb8401832125d97095d056885aec13761ddb041d834ec128e17fb063085b64180609349465c7f8c13861e729065c3004191216bb04dd8776c107615db05bd879ec11820a910be08e62a4a970a1504d2832ca52970ae3041e4c52e18020c890fd282b4c2da216bb0f5d826ec2b761ddb0bed820ec147615db05bd85f9c15f61e7b04238230478020ab1068482dc415920c251ec5c2854125209a512c5c2fb41965398b86848a62e16e20ac898c5c7c2c16d60cb49f45c309414292e8b853e8326c1536090b058582d6c173621089e45c300412ba17230fed879ec2ff60c8704b38230416320ab10f6c8fdc43eb20d090621824145a171e7d0b7c4d42e19121fa50569879b412da17df068f87e74148a33911fc04e82e18020c890fd285f443fa20b090f5c8902e3cf6380b841d8a02e137616d09805c29ec3bb60a869ff9c33c45fe73d210b844dfce4be6080093f9c20043cba0cd305958346c107a3fa106a1897ce776a0b389cf9c797419a616430f2187a8a7de70ae304a64bbce7ee209bc9b79c20042c121e09137a8c06265e7090b06b548bce7da217a29e79c7b647ee234f38fc1826f249e70bad06aa82ed251e73fc1052d4c3ce14760ba69079c77b454e13f73842c85c643eb13773860085f9c102e1ddb041d85aec3fb616d11ab9c7a44118125738400822242f4a1e5d06698c14c10d20a6506348c94c5d660a810f0882444106e2bb31039835742f7a0cc31816481ce19a6248d04858296c16a616b315464aece5366248d04858366c14b61ea305a98238c451929b38f2e835746d1921b39370832ca7d670d8304de4bace3cba3d4905a585d2c3e9608cb06658242c16161f0b044582a2c14960c2b06b58366c14b60c4b041585cac2e360d2b066d8354c16a61763149982d7453d129338400832243f4a1e5d066982b4c3ffe3a2d0b2185acc17a609730f098b0841a260913041e82c34183e15df0f0a824543eae09770b4f82f7c3fbe0a3f069f87c042d6a0971056f828242d5a0c3104ec8ba343f32170d05ac87b7c1832084511a9832cc2fce0a170eed878ec3e0e1ea7067d87be42bca0c2515a9c29743e3a0ac891a9c7e942bda0a251ac88c6443df13953864487e9415a61ea504d282b2419660cfb0f1d8285a54a71ddb0bf34c94e10021e5d04f4857a42d2e3d4906918c7842e95305384008797457261e010b80823743dba204295c9c797419a62ee31d898b24c79c61e4306a182d7419ba1ea316518366c2f36090b0f858792c2c121e09051888f0a592708010444878441222083705008340450da20430b11895c45f893b138400822242f4a1fa50f2e8334c3ffe16431be48f38c3c121e11048885f5c1402) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d0fed85fec18ce08c10f6c85b64763f0a5918954ac7e3f4a1df3060587b942bca17e5040a8202c1b3a221e988fc973c3edd211f84ea8973a7c3f092104604b87e14b626f10f2d4987e15620d089d0fc5e941b0a1f1306a94887e18020c890569881bc43de2bef065985f9c3bb616bb053d82b442da216a91a274afbe12ba0ad305a187d0c4bde166e9af7c5f6c3d7525ef9fa785a443d762161061c487be2f4a095d1477822f4197a0a43061b828fc1afe1ebf115782a0c10a221af0ef74a3be1802095d0569832cc62fa17e7040b8776c107616bb0ba38239c3fb60ad10428879444cde08c105f4820643c7a0a13067c499be180217a504ae858542e2a1f150bab858fc11de16df0eef8a3ec6535206f8bd28257415a60abd0b5e824cc126e0d3f05ff85dfc2b7e0a83105788abc10a217ef10d7c348c13aa1f0d045c8e56c1746169518c585e6a455f0c01056885aec3bb615db0b7d823041ae21fa89057c25bc7e9e16910b5d87aec3bb617db06038241c445d3d2f864487e9445a2083b0f3d85c2413521ea9052e828546c5f17a70f1d8311a745f3f710f6c8b73c3fb1222f8aec824642fb12c2f864487e9415a60a07068387e1c1b4e08170aec87f64142a17a906d28317414e60cb29ee7c7c4c2b992dcf8b3e826f26b9f09a9052e4973e196a32a905b54a73e12ba0bb50601831d27d9f095b05a94bb3e3c5a08be9b67cb914411126cf86448576c3fb61ddb041d829ec3d4e1f7b0f84897dc2cb928cf8bec830e4419f1f7d0be14fd3e2d2216d097a7c7c245862359093a7ca6dc3f493b4f8600821b43e121709052e8288417e21dcd05da4e53e3f4a0ad305bd85dec3bb617db05c387a9c1b0e0a15052e827cc17493c4f862c8fb2c2db1344f8be083422489f09071c27c5f6c17f5284f86448576c3fb61ddb041d85aec3ef616d104c882b22671f0c89056987f6c785a083b0b8e87dec102e359112c582b227d1f37db04004ba3e1aa60a5b0485822ac135609b90bfc48a3e111217a5066985d143fe60ae49c47c7c9417a5288f8ba38231c198e1ddb041d828ec3f4e17e706d38779c7ced230f8511820f27a1f1f5b186b4b43e3bf617fb0ffd8776c10760a3b0bf38369c6b221de71cfb4983e3cba1efd0bcc4a83e3c16170b06458242c3e160a8b06cd87d6c113630d713684803e12ba163b14fb878ec17061e830533826f267ef080106c087d845bef1e0b048587a2a4bef0c2905644e7de40b60a5c94fbc576c3fb63c2d0eed820ec13ce0817102d8d64255ef1fa50b5c832ba45ef08010bd2831c43f620d8115b08782c14d22176907bc7a641b013f77861a821d25eef0801058d87c6c11360b0b044582a2c1b560aab06458e5da4aef3c7704004e5de1b0209b9063882fe242ef090b1c364f9de12ba1fad0b2e8297440b62a778f4182e0c13792277855887c2278ef1e0b13f98360268ef16090f04821c4684d287784448346c2e36090b0f858292c3e963db69ddbc2a2c576f089b041e4cede1a620b9511134f6de10923d490438858224b6f0ab905274e6de584e160894dbc2ae4175d31b78400826d43d6a22b705ca85f5457813ab78fde857f4107932b785ca83602456f1e5d04da87ad41b2a0bd5041e4e2de1a460b6e945bc300412ba0be90bf487d625e6f23b906b54dcde12160b4a939bc2fb4466d3b3791b087d6a566f2b0d05a54ccde15220928919bc2a7410b93d37844c823025a6f09ed0f4e82e342f993937846082a643df131378bd885822426f090b058582d6c173630d70bd14e8de10760816951bc5f9c196532378487822c43e1228371b30859ea486f0c6d0fd685a3a506f0c0104ae82fa4103208f897ebc30043f4a095d0fff858542e2a1f15044a832543d7a17570f3b82b3c153e1e9f041f858fc3c7e0b3f0b9f831043c82163d059e8bb6c151e3107050587ae46ead30d78bd28334c17e6206097abc242c3db53757844487e943cba36870b6f8e49c3e5a36170f568777c532e2e17050a834943d4a24c70477821445b2e0c830f81820f41636171b058587c2c3d96172b0fa5824ac7a9233970b648212410e21e1d05544ce5e72a60ab311468f9825b2f0c890bd28f59c2eca2e2694cbc5e1c3f0e08470bed820ec1476173b0bfd856ec15a216d10428894ac3cba08ef0f86827541a46311705818320c3e06083d0f6c82c6c2e361e19058587c2c3f2215eb0475879d4743531178bd28f59c2eca32da970bcc1ec3f493617864487e9415a6172319608cf6c107617bb0bfd8321c2bce31e7050a83094144a355105688cc9c17520a5d0f538776c2ece17e7048b82c8c19660a930af94c79e3f4a16e504d2823bc69ce22e7058187d4c1a0a16d89173c5e947ace176510734d39e72a60be31d53836c43dda33109073c322415a620270b6887f242c523aa70b2e82f8c43653d678bd28334c624e0bf30bf98339417a60b5b0bad87d6c11b60cdb048582c2c3e16088b05458292c1ad60d9b0af585c2c19d60ccb1c448200411121fa50f04858241862232719608cf6c10760c870af38ca9c2dca3aa705f18e54c2d9238189353c5ec41b013aa78ba98781415f132a78400822243f4a0a150612828946aa20ad10428823bc664e0d290424828c43e1a3d6106c04cc9e4c4e0c889193c22243d5a1ddf0f18821c4109139278bd28a49e117208ee9893cb91c498e0c891713c23bc704e2627856485dec2fb60cbb04a84889e136a34f10f044b09e1116094a9a13c29c41a622b609c13c7e94184a373b1013c7e9415a616bb0f5d856ec3bb617db051d85f9c3b8e1e17042382e9c142a09a5065982fb417c6165d1d1d879cc2c5a09df0461822342d2a32e11c448c632498f0c890fd282b4c15a216bb0add8776c14760b7b065385f9c108e0ba7056483094142a09a5065982fb42cba0c5d0f5682a725c8f0c890fd282b4c2e460d290f528ec1c142a0a2511c382b442d761ddb0b7d85d9c2fce091711f5832cc13520a930591857ca470f0c8905d485aa411de26870b16834b465821ddf041d8249c3f99) (ReplayFast.packedGroup 6 0xcd2b608cb9c41a354c1184448334c3ffe1f450f44836242cd2228eb408c2a3c3fc22fd6b808c79741a9630c90545827f41ab60d52b7f0c797419a60d730adb9478493c2090b0f3585fac2c360d9b05d187a8c2f7a083d058d82c2c10561f9905b0967842c9a0d75062a567863ffe0b750576527863cba0d1b14a554786bdc2090b0f1582764be815ee18fff87a2c185617eb0b0d8366c12b20ba30fb0822d4111a3194b970c797419a60a4b0f258352c12161f0b05458346c2f360d5b30b08354af1c30ba7052e563861002088904e885744181150e185258352c12160a8b2bb08356ca7414f618fe282b92eec33b3705e955d863cba0cd3068d82d6cc8c15b61840087974107a0b1b0585820ac17321f990b908930adac30801052d8356c12160a8b0fe58352c2f321721055085822e2c33ae105bd5458694c20800b0b0c35cc3c2620e90f51579863cba0cd30b5987d8c673e1ea2b330c2b4c2fce0917380056986671e1f1d1e1652986146217c9056087822c4c31e5d066987d2c19961f0b054585c6c19b6646197f8820f288c31e13041e5e18610021e5d0b74827a42bd21de90b4b822dc159e162f0f0085c04854216c93ad09ee828f430bed0f395ee862f4a0bb920009f684c7421e4ea9d0c344c1aa563a1941f8f52450797da1a6d097d043c9d6da1846187a8a9b43090b1c1e5d686111217a506699fa8410ca09b305a98296c12160b4b04248b37c3c9d7ea1844485e94c00262a1048582d2c7a920849255082b94114a1e4ea550c29ac3e161e5b14b858a8614b62970a150c5e9480026ca0ae50c978418016ca1ba50932862c8a1fa4ba50c22242f4a0cd30f27895cc14c26f4122909e304ce4208650be2876cc136628e505a982124587e0a5ab390c5e943f4a0b0d14b88296c3cb6090b0f8582d2c14d63d4905728293c1a4a082527405548619660da5050a51486180217a504ae8a0fcbe823d4904858292c18d60d9b052d82d4c1aa617630b099e304161a22d1041d87f6c2ff61e87063393f0415ca283d069282c943c620d4f060482ec4150a0859062c82304137a0b192f8087b643d9e097d04468c0342b9d4fc18bd28334c2b8a08653ae082f4c2eb61f5b058587c2c2e563e81042891c0415a2088d15388573aeb830c890fd2825cc5dbe092306898244c3e561ea306a782f3c3e1608c33d60828543d4a0ac910ca8573c111a4700bd60c3224170e0c470eed878ec16f617a715a950b0665a20b86be60caffc19a55cc1866985dcc3ee60d531cb882e8ac9830a4b1c0687822f1831fa50f278857c3f4a4c4106918285417460d2525a057d06b8820cd2b7a0dbc049f021e4f17ff8f5242d1a15cf18af9cd04149d4b419534824e2e6830889064485e943f4a4c41050a83494cc820ac9069487a9410920d4f3f2085f142d860ae50bd1859ac11161f9abf20ca5fc46fe0bcf048585ab41b3624deb320c2dec3ef608fb0eed820ec14761dfb0f038319c2c0e7c418aec90102b8830b2b05ad8ef7a98830b870bc387e1c3bb617db041d8301c3f4e09070bfd85764149e4041ae0082572ff031e5b05a957e0616b66f81958682e8a9f03315f27408293ccf030c010644878649b021ddb0b5d877ec15a23f4f0fac836a41b42284f04605360619121fa504ae82dec160e1fa7056487a94585e1db9041d85fec190e3f710f6c9820419f14e818600832243f4a095d050a8c5f4170e1f8704238776c10760a3b0aed82dec3f4e17fb0add82b2415a216d10f28823043f8217c11fb887b643df260818f3e826f2810325730f275fc063cfa0cf8af80d040412b96f01864482c34dc020ac935808293a8e030d8b0515825643ec16b0198ff87e9415a60b910b6885aec3d7615bb0eed85f6c14760c070bf38241c108e15d904128285418720da505e1832ca820317fb06338f3cabc0334f30f6c5b8063f4a095d05bd87dec11f61ddb041d828ec3bf61e0706338581c2bb20a4f0412970063c323a2eb600c334c16960ccb048582a2c14b60cdb05a98354c11c65000b800c57cc19655001848982f4ac00317a52000c22e43c9d3fff8f0c87f625fff0cd305a58a0fc12162bff86cd8296c2f4616b305a94b7fe18020be10b708230273ff1fa512db8bbfa63ff170d0ae7487fe4b6e1fa49f7fc366c2f452eff8bd28793c11721fe1179f4abfe102e32ff92c58d64245ff1e29050a4f3fe19a60c2b0515858ac12161f0b044582d6c2f36095b05d189dfe2f460b5306a98cdfe1ae63c4891bfc334c13560b5b0bfc8344c17a5397f9f6d8217252ff17a5066987c4c743e0a5b0485826ac16b6388f0bfc4c9fe15920b7b0fbd8776c10760a7b0fed89afa50ff08b10f844c1fe18020ad304d68ce3c11821f310f848bd3c14f63d2105f68776c2e3a2a3692dfc90ac125139bf860087f6c3cf6261f04604fafe104a0a14975fc2854144a0cb2935fc89dc11813abf84d58b9c4743d32bf866982754196a0d6b05b58242c3e160b5b0bcd82f4c3c460ba2979fc793c71be0b0d1a1f8f0042fce08170eed820ec2d760a7b0fed890fc2e121f091f1fc300415a216d104d085f0411812a3f8bd282e1419c60bc5053c4b0fe12162cde9a1fcaf7c487f086d0f8687b3a507f0cd30ba58332c16160a8b0b958336c77bf2edf05e94af7e47be08b11c9548f7e19121fa51168820ec3fb61e7b1fc08d57c1592215f1ca74bb7e2f4a092317b049b7e3f4a08250f0c8aa0265bf0b910b6848b7e2b7630f30b2e4b37e16560a511f404937e79521ece9c6fc5e941a460ba306cd8242c16562e8d05928353c46820a4e99afc26b410da17ad05ce8ac7a6abf0c010b8487c241ae2338098afc7e9442bf082505274f97e19121fa5056987aa41b4a1709053d879ec3bb6083b0bf38369c19661eed042e4c17e3f4a1e1904128ac44585d379f8bcd8f67c3e16091311354ce7e13fa083c91cfcfb8410793d9f86698366c2f36090b0f8582d6c3cb620dc90cfc79743c160c8b048582a2c1ad60d9b044d832d42f461fbd041e4d27e17a6322111874e27e1802)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd85050f9a0442d1a09df39689df262d860bd2abe4dd2c417464789065a8366c12ea090b0fb5829d2a79308010f2e87cd43baa09d533649d2c4fb620ba306c08366c173616c1048582c2c3ed61deb068d82d6c3fd60a9b06c6820f48ce217bd04a659b26100217a50f1185fd4d1920d811c4482b04b1920d85050f9a8c4d02217a30b4682e6c13be0b0b0b75823d2b193653139985a32619a61e0b0b85981c412161f0b26b897d263eb60bd2b7a4d0d243c465b490f2e88bcc3d6a56b13d1856d2613aa45b10bd29a8c4c5e20d85399850d2610021e5d3a589f6c4174609b50f5a8366c3baa090b06c08346c2f2a083cb8a4c5e943cba0cd335c48290c2c861e4304a1824bc17fe09a30ff98366c1736179b048582c2c3e161e0b0b7582daca89209b50f5a90ec410015449840087e947112178f23c487cd43e4209d506c0825fc158209ad047a829bc3f7e082505c885a3468e147898400832d4138257d0b5c4c5e943cba0cd30ff99e5c4bde2728905ad87d6c12161f0b0f4d8366c14b6171b05d19da24107a65310fde8330c2f7a0d850529835cc657e5430bb44c797419a60d5d0afe827f414a616b336d887b0ae5134289344454a26164209c106c050a26100215d505119d2c417460cb506cd82704121657d10fb58a582d11308010f2e93424e9627db105d18366c1736179b048582c2c3e161deb068d87fac3cb6083d0fde85ef4196a0a530f90941c41b0216c104a65342619a608233f78820043cba0cd3041e8346c1636171b044d8242c16161f0b0545835ac2fd60a5b0b95857ac125608eb0645930243e6a1f2106c085b04f6220cd30b59856cc1a994c0984008334c196a09c10b4a8360414ea0921069085c84f62217a5066982acc2d664d713e608294c13b23a1f06328584c3c720aef0506828742d1a1def04a78ddcc2fde1fa50569832cc8be209a506b7517c6180266610af98776c1a2e16bb0bed85b4417b63572bf78c330cf6215ef1ab5898bc4c9e14ef18f2e8334c2bfa09fd061187ad417a6176b0b598222c12b60a52b178c2d6c3eb6090b0f85835ac1b36171b2a78d2744174564f18f2e8334cdee21eb506b585dace962090b04458346c12b65c71041e5bdc610021e5d35b887f542bfa74b13ed88cadc13696b71840087974107a0d1b044d8242c15160d6b064598ec29ae317a5066985b4cf9820d8535185e5c6c0e217a306cd82e6c2f36090b058587c2c3ed60d1b05ad82a6c16d61e5b22d8919c63cba0cd32a38832d42d2a0b9506ca829d4107a57d12e38c308c13fa4c7185e98238c14a554718400879743e6a1f2106c087b04cb620ae3053e541c63d9a0d8cb038c782c2e16090b0f858366c7a1e17a2bbd8c7d6c113648d0b3d8c35ac16d674b1048587c2c1a360b5b0bcd92342c76309b521d8c2e544e0d7db18f0592ac42e156db18b6185a54196a6e313a58596c62baa083ca2d8c20042f4a1e5d0ff985e8c45e6318d06cd8242c3c160d1b0aea820f4ed631795138355ac63cba0cc30fde85ef4136a58313a5852ac612161f0b06cd87d6cd16142b18b8d9f2c63e161f5b3d885b2c6e9624cb18aea87ad2e9630d6b05b58242c3e160b5b0bcd9a2c661ae0ba2a458c200415861e9504d1832d42fea1f21047a82b041b0177319edc93e42ae63083d2d889be041a357b318bde96cc69da20b52b598c222416521650b998c797419a60bd33e608242c1a365761041e82d4c72e23220b298c797416b61f5b048587c2c1b360a5b0b8d8c3a42f4541318f11833cafc6328c1161885c22dc631e5d0669857f418460cb5179b82f4af463083d1ab8835aad4631e5d0669950c4107a0b1b0b8d82c2c3e160c5b0fad8324cdfa154318f2e8330c2f7a30cd0529560c619a60d6b0bb58242c11160b5b04ad82f4c1ae60a52b7e8cf12414a54fd185118788cd3a157d1840082e8c1b36090b0f05827ac1b020d210b0654f461802095d0f84829ec2cf61ddb0bed8576c3f4e093b0460826f415321e20b4e8dcb4417a549d18f2e826d4756e1eb4b0e8c20f418460bd2bf68c5e943f0a0d850b8753b4614b61e5b048587c2c1a360b5b0bcd9a342d5a33db92568c288c174572d18f2e82d6c3eb6090b0f858366c2e3626d0a668c36141aa574d184ae82b4c3cc60d6304665e346107a0c2305d15a346174648d18f2e8334c3c46349eb068c25143f4940d1862c826f2fea30c010fed879ec2e121f0906b888082cea3515105e951d4642421ed8bda8c87043e115b51856985f4c17da363ab9a8c5aa415915351864487f248c214351856885b447e9e099119005354618020b030f6c9f1442db20919056883684118149518eed85aec7c7d51518b6185e8ac2a30c891c9585c2410523e3f0569856ec6aa20a3b0b398b1c2f4a3082506875694610020d23108f8e56c172a37c0b128c576c16f63200be28c300412ba16bb04dd8776c107615db0fd385fec2db21ed9068c82464137a0a590460501463db231750b6857e46195a092d04c753e46b6220ba2bbc8c5e943cba0cd304318318c12a61ff3120652e462f4a1ff31ecf85e8ac7233d49060450e46107617fb145b576462fce0a170eed878ec2d761ea7067d8fd02f3231e5d052d8796c9323090b0f858346c2f3617a305d182b0c461d6e918b38830129d2308010bd282f1419c60b530f2985a0c11061f130adc8a8fc2cf215c1050c5f246c9221e5cae48c344c3f621e53060487ee43ff16491844185c0c10797891ac7085cdab1231dfb145b5a2463f861df4a448c200416621e7906a687b0418a97f118bed8785abe230a550b7687bd29e231ea70b2e5dc467ed20caeab88c571415c967118fd2824948f417b118f1182f4ab6231e5d06699d44417a60b5b0fad8242c3e160a5b0b8d8ce7c1aa575118f2e8334c18460d73041e9b0441aa569118b61924463eda17b2b888c5e9419a60b2b05ad82f4c12460ca5059c538463d160d9b1e5487d82cc23388912b951846185222df0b68568463cb61f0b0ae5829ac98215211860087b642db21fc11580570465d16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc590bd08f4dc155d520584128786411f142058bd283614d5715c058b7e85c4ce8094c058f8c82302e80b537934025501615a61f7b0fc38205ccdf20cb2b402c257419a60b130f0982f4c156668f9217c9dfe4b9f21708bbfcc3004191265f921fc8247c3ee20b710460830843e6232b12f8050fe618024a79047887dec1182083b061097c02cbf30c8905698576c3fb61ddb041d82e1c3d4e1f7b040b832cccdf2091f0b8e85dc44bee085cb37cc32243f4a0b7104d282b2410520a14b97cc2694110a0d79050a50be612ba1f092e7cc29ec12f61ddb051d87e9c3ff644f984de9e3e63f0617190f6c5a3e618021fa505698587c117e0cf10b84829ec3bb60a8704a38589c2fce0cb30b8e82694145a0a850430834d2a6f317353af458de610761fdb1f1f5f5e6424216d8aebcc7e9415a61f8706d38205c142a2451042e5e5e610021e5d04fe877f4e9620cb504e087ad282f316bb3e288776c3f4e2120a73cc7c2494f21708ab3cc797419167db10545827f4576d6a7985b89fae294f30c010644823c4c3716279bf5c8230284f309f3054e5f1e611620ac8ae3cc334c15a6082306b9857ccc8f32ae105e9511e619121fa5056987c242e1216b10f9882b243d5209a9050a821749f731673060e5dee63cba0b5b0fad8242c3e160d9b0b8d8ce7c174573b98f468cb02a7730a8d196f58ee62bce7b590f4187d4abb730c01064485f9c102e0a170eed820ec3c760a7b0fed833ec3e12170930dcc23042ee27eb98f9882b22bd7308890bd282f14508215e30afc85c942cf2173104245aae62e266438a55cc32242bb61fdb0eed820ec14f61f7b0f8485c24196217710564592e6100208890fff827442ba21dd105e882e24196e16f704fb82fdc181e1601058082624f0b20b77359c93284f2716b398bd285ab410da0cf70b9b87e14c8727731221c8de7c1aa617a30b2d8e9c4fcb17939ac1c8f0042fce08170eed820ec14f672390b84958e4c8727a393b1cd3b441aa556398bd2836147f020bb6bd1cc5c4c16260bb70678833dae47317a50f2e85cdc3f0a4ed106a9990e413fa1e1333ac82e8ac8737c990669510e6162609132c64560e63cba7d5905d18366c2f36090b0f85878ac165609ab04f58206c3c360d1b05ad87b6c3c961e5b041e9d364dbb217372eec8354afbb3083b1460577663f0a17a4b6ecc7a34ebb14dd9ab2c85e92ebb30cd3266c85b4cfdb20cf70bd29ab4418ca0d85067982edc143a3ff2bf6cc30043cba0cd30ae6827343daa17fd050e823cc14ba3d2105028369c3e120bb7041d8231c79820a2105da5336698e20cd2ba6cc797419a61fff0efe82ff4aeb21e8d0f0982c4c17a60b1d05598243410a20ad11c9594d446aa15759ba2c98d62ceb317a50fc28f67af6b3095d06338579c137a1f530f3e85d4ac6b309d9222c50d663bb61fa6beacdc5642f4665590f2e88c3c85620cd2b2acc79741446083d068d8242c2fd67e58b8acc79741b36090b068d88c3afcb34e590669579663c4677c8b72cc2f4c9cb315b30b5987932acb30a050632820128cb316273d2cc776c14f55a5984ae91d4442420cfd0469549662f061719051d9b162f8b317a504c282fe2d8b31ffb0f6c531666722085cba2cc5e9418ca0a653c4851166127215b6bc2cc334cd9325199282c9b064ee6150598bd287e142f0a4ed10669976642d66639905e98308ce9620ba30bcd87c2c1b1615d50bb087ad2c7330b5b04858366c95a15d998f2e8334c14a609fd0f0982e8c1b360b9b048582c2c16b61feb314c546663cba083d068d85c6c12161f0b0bf58366c14b61f5b05d18334c953216b33d8852a6619a60a5306b998a6617a615b30f265f266b19216d338745b2663cba17a306cd85e6c12161f0b068d8362c1456083d0bd2958643f0a17850bb08575445e56f19841d8281c1a0e57198aec87f62ce3323410f5b51c663cba0cd31e7f95864b19216d32e609c3a4441a4ed106a982d4c1ae60d130bde85b8c18fa0ba318c682e6c3f360b0b044587eac3b96166b37f085e943ffe166927b0558663cba0cd306ae9c044ee6216d33e608242c3f160b2b04f58786cf0326c198b59856cc16a6165b058587fac3c9978198f2e87ffc2f460b9b0bcd82c2c3e1617cb06c58796c1aa60b530efe827f416260bfd067188bcc163a090d0b2890fa42c320958a1f4c5e942ec225952c70829945d1975e9864485e943f4a1e5d0569925a4158a16c50f6282714199e1e9f06af82d7c19be0a150ff982e1c2f0e1f870eed85f6c10760a870fd38241c2ff650e9367483574f6d16ce98669963242da670e93274d23a42f46179b0f8582b8cff0148e9bd9887972e1d357310f2e543a62f4a095d0fc283614aad2088f040f826f479160c590fb885c12f6d3095d066985bf4137a55693b9885b4c972208c30b6185e7c3d5e0b91061c555a62f4a1f8506c28223c103e3f731e45525a6100208890bd287974da521e110488834442eae0837061b824dc14020d010ff995ea41aba64690bd18366c2f36090b0f858796ca8d20c6537d4551a652e27730b234c334c9f5248693b9885accb66148698bd2831943f0a17850bb087a2c12166fa9924687e5a9f5362f127789b2c2af5317a50f2e9a6a4f352083d068d82c6c12160b0b06cd820ac2e560ba33294831941b0a17850fcc878e43f2d79a9ab5883654631969a98bd29aaa42f460d9b0bcd8242c3e1609eb06c58796cfa520cd32c648354c1ae60b730f065aaa6118617a50f2e91ca43f7a0ac3066185ef42dae0b970b4682e442da216bb0f5d8776c2fb616c70ee393b44657e167505a98275c3bea1f850ef68325c135a2a70a394c5e943cba083d068d8242c3d160d9b05d1994a4fa531f850bc285d82da5317a538a4858fc3fe64528b294df304b6214529a7689e8a4144615d53a589f6c417461eb506cd82e6c8512090b058587dac1a360b5b054d919c2f4536f4929e48867c711258290bd18366c1736179b048582c2c3e161f6b068d82d6c15360b6b2338560a62f4a0cd32be48788cb192) (ReplayFast.packedGroup 6 0xaeea8dac5e943ffe1eff0aff827dc14be1fdf279a8797415a61fff285a8296c3cb6090b0f858346c2f3617a305d1922d41aba0ac32c6485efc18de09730bc8832cc103a0928a45ac7ffc7f4209eea85ac2d4c1aa616e3276a5fcd63caa08c0af9ac5e943ffe4f35845c827baee6b64b9276a9d8e2ce6b75e9045f87cfc6f3e3ad0b59ac222419a6793505d18366c12160b4b05ad87b6c109279d505e9554d6174651d51fe68366af26b4fd10669564d63f063eb2b49ac5e941b0a3f813fc2544d615a60da7040b8b64410b95e35bb98990e2dc6b0ad3053d879ec7a421ddb041d827cc2fce32feb51ac32243f0e0c47041d878ec3cf617a73da8570d62daa0bb4b61ad309447014c35864487e94a06a083b0f3d85c243d5209a9050a8d8bc10b95035864487e943f0e0da7050a85ea410b94fd5864487e9470a275d5041d879ecfea217090f54828542f0e0c470bed878ec3e4e17a7060e82172ebab1fa5056987e1c102e5520bceac5e94154a0d1d0679527562bc64910b8ead33442f4951d585d1833cc5eae0d9abf6ac576c16f6355f056453b5612ba0ad30fff8584cc1a277b931aa832f416861f43061b827fcacf270d5210285c7ad9ab0c890b84829ec3bb60b7b0be38589c15920b8d246ac7c74105970d5bbaa87e94feaa08250b375fd567f02083b06838fffc2cdd77558669821b4135a1ebf06bf9e5c412260bd30b61969443bdd63558fd296d943dca15e52df2955529aab1f093eca85c22aaab0c89056987ffcacf2745504b6835b4105e1f7f2592908141a3e46550589859fc19e21709232c820b28cab1e5d0669820f41a36090b1a858366c2f460ba306b982f4c2d86168d05df5d1561802095d0fff97e542fd2081905178f0043fce42050bed82d3c2d0e1f04afcac3224ae2a5d951e0085f9c102e0a170eed820ec3c760a7b0fed833ec3e1243959aaf9f1e2fb2b77150644576563cba1fff210282c7cdd2a083d068d8242c1b363f810bd1820ec11860a070683831bc3c325718b74ac300412ba0cd3056987ffc2dfa0b130f09879fc17a60cf1055985c2414f6167b0eed85f6c2bb60a870be38589c3f4e17e7044382a14137a0cb30579820b4145a0b8d04308304c3d623936bb8ada9e4798157158f2e8214c840a461504fe877f416260ba33a588366c1736179b048582c2c3e161f6b068d82a6c3cb66e151e00821b4135a1fe7040b8247c2fb6083b0b4395f92dc2b1fff0beb879fc1b5a4aa5055f518563cba0cd30fff820f41a36090b06cd85e8c174608c306b982f4c2d8670150bdf831bc4dbe1e19041d8341c17220a38b80acf00410da1fe7040b85f6c107616872bf289b7c155d57e5a3f287dc4791547e5854282164737d5be584ae8334c15a61fff0b5e8798c16c60d33049b877fc840a089f2b72821b4135a0b9d0adf85dfcf2e2091305e985b0c12de0a7f05c89be942da235ef044355b9695ca0b130bbf833c42e12300b044252b9619121e5d0669820f41a36090b06cd8fe042f460ba3041d8230c1ae61f7b068382f4c2d86096f053f87864df4a0a390f838221c2f221ddb0bed82b242bb6167b1aaf56d963cba095d056987ffcf74a16bd05b1834cc126e1dff2bd29b994107a0d1b04858366c2f4608c304b787e94840a089f1fc087864104a6f18b732c222419121fa50f2e827f417fa0ba306cd8242c16960b2b210282c4c113e177f067885c2414f61ddb05bd82a1c110a0d250f5282b242fde16c90b9c82944109140658bed8221c12de6fa58fd287864104a0cf8abd2c21b418da53790adf5ee963ffe7e2525929f6943d2e0a2f04369c524139d7da58fff959e4914a17d70f2e87ffc840a0b1f2952827f43bfa0b1305d19d2c43cfe0d9b05cd85e6c1b5a090b058587c2c157e1f6b068d82a6c3cb64aa58f5a90a248ce152a58fd28797419a60ad30fff820f41a36090b06cd82e8c1ae60bd3055996c9418dd48a58fd28334c15a6086d04d6831b4a6f242050b0f822fc12260bd3055982ebcb64b0825282289b7a964b1e5d066987ffc105e1f7f04d6859fc12260b1305e9820f41a36090b06cd85e8c2d86086f05df89b7c1722168d1c055f89619120ad30fff948943cda096d041787dfc10ba0da7041d908147f020d1ea912de094e84a420505a75f096196617e70eed96242984b44250fd25d0963f4a28b711c091096184a3236bc12c25743ffe08533b2285f5cacf24205058f987142e120a7b0f3d825ec3bb6083b051d82dec150e1fa70bf387e1c3ff671c52ee285bf489f15dc5864487e9412ba5f45056487a94110a0a85050a825e418b25e00b8e2c7ffcd58a0abeb0e2c32243ffe0b710678879fc16263f81041d87dec3f0e08172fa282b22d58b08010600832242e120a7b0b3d879ec3bb617db041d8576c16f61fa70bf3824ec3f0e4145056497d14f2f2634506c087cc47c3d5f458fd28797419a60ad3041e8346c12160d9b061282e8c142a0d7304d2991e2c68b080106008797412ba16fd04fe877f4f2f209bd3a58832d41b020a9504908f8ac11821f190f10505163f4a1fff0f5282854104a0c6ebb22c797419a65c05041e8346c1636090b05858366c18b617a305d1835ccbf0a42053fc287e9419a60ad329bc82f4c15660baf04128fe04a08b083b0fc38205c4a957f85baf48587abf0b1fa5066982b4cc90a1709053d859ec3cf61ddb0bed820ec16f60b0705438329c2fce0917044387e1c1b4e4205064985b34c50a0bd30559832cc830a1db9290282aba830b0c890fd295a14134a0ac9044e971e2ad0b0c890fd282b4c189272850659826947d157285856985f4c4e6d62858fd28334c15a60bd3055985b0c196672f92d8259216d20a4205066982f4c156616c32e829dc1416f61f7b0eed820ec3bf60c6727025dc1618020c892d8282dc43ee26278ad82c32243f4a1e1f0557822c4191a08251e9782b22ba0b0c890fed820ec3ef654050f0f822c4191a343105645a4163e120a7b04bd8776c147615db0fd387fec840a4e05860082574f1f209bd1fb88360c2db2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x559d864487e9412ba0ad30b9197274191a749d050a82e1c2f0e1f8706238776c2fb6083b0f1d8301c194e090706b3879ec2f4e1f09042e87f24153a17d33c4e572763f4a6a35264ec2854e93b689d143f5527610ea0bb504be85b52f13b15d9146798c72d13b0c89053d859ec3cf66e350eed85f6c10760c8d06038329c120e0d6706d39ca14baf216290aec95bd4c639531d8f16833dac63b1e2d0fd750c763ffe1e2d0f3f574763f4a1fff29269eab4e1da08f1067891074142a511d2d769c074ac99511d85699b0743e621f090b3d879ec2fb6083b057d8369cc43a721d05f6832cc3de65fecb90ec2174179a5fecb10ec2b4c8dda48ed0f79832cad83b0ad33866940b419660bed2c96510763f0e60cd041d87cc43cf61f08b80ec2b4ce19a732d065994ab4a0595fed983f9f7b415a60cb3281682fb43e621f09053d859ec3bb617db058382bec3b7225bebef6c2b4c2fa670cd0f9887c2414f61e7b04bd8776c10760a3b04fd85f1c2c4e5d790ffd8b4dc186a1db50b2c85b62eddb0cd305e988a34bf0146edae769c334b5db1f310f84829ec3cf61ddb041d822ec1376606cae76c2b4c3ffe0cb3281687cc43e12167b0bed82becac9a48ed85f68ccdae1db1fa5056985c2414f6167b0f3d825ec3bb617db041d828ec2f8e1627065382b9c15f60c270f0b87e1c1b4e1ffb050a83494a8da6e350586979b492da0cb3281682fb4d4d9496d856985f4c13e65d790416827b417195e6d85698584c3de60cb3055982fb410ba0a1d25369a9b63e623336a536d34b4d19a48cd2c6685e94e8da08b90691954d419a5746d8b96833baa8db1fff0f7f857fc2fae09f706178297c3fbe406d2b26581b61522584ca036dd6b4df5a70cd28165beb615a61f3123d6828b413e60c9ca3d6c257415a60c3504de98eb413e67fb5041658eb615a60cb3064e820b4171a1fed35665d6b62f4a0ad30fff8584c3de60cb3055994ab43e624ead0494820742f7e170d279a9acd29d5b0c010fe08fdc43eb20d050fc95eab62fce5db90eed823c4e55b0a7b0b8454ab61802095d2b9685c2414f6167b0eed85f6c2bb609870be38589c194e0c270460828d4193a1fcd05c6832c43fda6acd04de82e4c1749572d8600823c419e208c105ed85f6c1b0e0ba4b996c30042c2e1e170eed85f6c2bb6167b1d60534b617da422d2c9685c242cf67f113896564b6180208f105e692132e25b0c0104ae829ec2cf6097b371a8776c2fb60a3b06468576c2c8e0cc70460828d4e99a09bd0b6a8200c3f69422d84ae832c43e12167b04bd85f6c14760c270f0b87fecd59a09bd04018240c2db1502d860082b4c829a1709053d859ec3cf61ddb0bed820ec2bb617e7057d8221c2c8e0c270f0b826ec11820cb30fff98b34ac9a0c0105f69273412520cb1332682e842ea149cd8644825743f9256cd3326878d4137a1fe30f3987df43df156cdb5668204c159a1e730b7a83352d59b3cf10bf182b32e59b0a230aea83032c59b0a350bc699932f99b1e5d06698218c18c61652ba66c257479e21fb50f3e859f4ce2158cd8b96826fad19b172d04cf523362e5a16beb866c2b4c3de65f4cb066c3004170e3ec10fc357d3618021fa50569905342e120a7b0f3d8776c107615db0be38589c13761f8705e38369c11820a1504f9820b4145a0b8d05d0828d4929a09ed042e525362e4617510568836441319414d8600823c4118215db0eed829ec50fd564d8b9682afacc9b0c010aed85f1c2c4e08c105c6823c41859524d8fd38319c14ce1ddb041d878ec14f61f7b0b1d939e2c89b2a0f0f2e511362e4a1ff8bc26dfa34c919584d84a885d42d09b161d28ea521361182085d1d708576ac09b15db0b1d8776c3c761dfb04f390632ef1b0c0104608fbd417e1478d844485e9419a60b4b05ad87b6c10920bd30b928247482615d8d8600830ec3ff608c1052c85b62cb1b32f3065a516361076798d8bfd8319c9d19698d85c387e1c3bb6083b0fd39ba32831b0a673e465fa361162668caf46dda3419a56e8d8bfd93a362bce7c8cbb46c5c2cf9627db0b346c7c248d1b0a7b04bd835ec3bb60a3b0f1d87e9c3ff60be73e46c257442425a590fa985b64120609bcb246c5e943f4a1fff045887c2414f6167b0f3d825ec3bb617db041d828ec180e0b070fd385f9c15f6090704438359c19ce1e170fc38369c3ff60a150692960341aca590d0aec9010418dd450d8fac8581411f1590db71a82c342f4a0d853d0693834dc1a15d92020879badc1b540d2b06538362bb240410b5755836841a15d92020826baf41b1fa5056982fb413da0cb304d2876e47855420d84949d034a6f209910f4682ebae81b671905db5503610021e5d04f4857a45e7d580d8400879743ffe7ff504f4857a473fe0c2ebffac7ffc95ea1eff0aff827dc14be1fdf2f9a9e7d42e1a17bf29fa83644125153f58fd28257415a6081d0bf6832cc134a1db9057c823e419fa0a12bcfac2b4ca36a71f5303a832cae3eb1fa50fff825cc134a58c9058f827bc2e260999174755bd612ba0ad30b91830e42fb20a73106752bd62f4a6e3505869d5d4117269b50af782fbc3cea1f6f2c7a824a491ea09910b57563d62bb25fb50657523d61252085d2ebc8287415667b7505a985d8c3ce60caf04ae82f642b862ef2bdbac334c14b61e5b048587c2c16b6179b05e99b5d43c4616a2b6bac2b0c114675b4babade5d4193e0c3f049f9eed2f2eb41753bc88230cc2ea092904c8879bac2eb6db50f37505d6bcea5c74bf3ad53c42f455e758f2f989d412525d793d3a82e7c2f2216aebd3ade64416a617630f3987be417b216aeb13ac77b42bb25fb50b57571d6a8ea1df729bc9cee42d7d54758f2e82b4ca0ea0bed0659825ccb1920d5d3b9a541d6baf260758559993a4bc697fb58bc682e32bf6b0c8904ae85c8c17da162936da8833c2fb17bb585699f6d417da0cb304b992e4411866db504d75f6d61252099104d75b6d61912162917905d6d63cba0cd3068d82d6c3db63df9041e5a6d6e36a2b5104945c6d63bda) (ReplayFast.packedGroup 6 0x1f0b04458346c2f36176b3f3a5a68e2f4a1f8525915c68e161a42a30b9b9ba8c18221f0d05bb5ba8e2f4a1f0d05bb87fcc3f0a095d2c51820ec118e0c6704de8a73c152a6522a151c5e943e1a0b77050887fccb146083b0463958e492466522ac51c7e943d7273b8a451c3224e4460ad2a851c7ae4a8ba45bca051c2e8c2f463221056187ddc191a0b7731788788c4c417b238564835c411816b238b1a823029647220d2b588c632a6470c35051a826f416aa08c0ae91c5e9419ca30d705ad8cbd4f121652385719708c16a57923841d8319c2bce5022a491c2574152a1f9514e787ddcfc4709bd2f11c322415a61fa706338776c10761ea70fbd8205c6b220a5d3911c77b42bda2d9105645088e3fe617a4be11cde7c74595c239f388fbcad8470cd30ee9820dc3bee39f3159b8f522f0470c0110079a08e15c21de104605c08e49123476a811c2574af8663b90469821d418ea1e03047e826f2af872a7704ae59f0e3cba0d5305a982c4c52956bc384008598412c20d80a9e1c257415a616930549826f43bc60cb2a6e1c2224133e0b77066b821228b87367126ec5e70e3c5a08ad04c75a70e3e261e52a4e1c300412ba0c59042c9301413797ec384ae82c642e325c5ca761dcb74c9860b0d1168820ec3fb61e7b0f8485c24d9860c890fd298544142a3d2f21605b30e19121ea905649254416f564c38bd287fccb9fa08010f2e9d5f4ca864b82a861c300419120ad329269eab495726b83053d879ec3bb6083b05bd85bec2c4e091706d388b44159217710f8e8f97c10ba1fa90f769310c1965654386449650caf060ac8aca1c30043f4a0ad33fa8820ec3df60da7040b82c5c45a27783312e85b948086524d255c85dc43e3a6b830fd48217414f61eed0eed832cc2c4e4c43bc21879441aa208c10b589c10af087095d04c9857cc2c060a2cb821c2574137a08d529e85010e3f4a08253dc157e0e2f460ba30b619e4d2ef0716ed300155e0e16f61ddb053d96b72f7071faf049682ebad7073821060052e0ed5fa5ffd3f4154e0e10021e5d066987854122a0c9f061f82b7c196a74b106b582dac2ed6090b0f858222c16b6179b04ad89dfafd0708010f2e8334cb80668830f0a82454193e0c3f065a835ac16d6176b048587c2c11160b5b0bcd8256c16a60d533c419d2c466fe17a2bc41c5e94b10708b90fb75a20e2f4a65030f2f9020cc10708b905b75020e8b7a0c01064482e7c9a060ac905bd87dec3bb6083b053d87f6c3e1217090b5882304798208f10ff79d1743f3d4d03b62e98972ea071dcb0b3593042ca070c890fd282b4c3d621f09053d879ec3bb6083b05bd85f9c159260030b7687bb4c4ba0cb30412825cc14de17a52901822e4195d52038f2e94de4b1920d5d325c5700e19121fa50f5887c2414f61e7b0eed820ec16f60ac9300185bb4dbfa625cb001c7e94a26a0a25261a57ff6191217a50fd2835941b0a7efd26fe82b7c16ee69350b0f820ec3ef61f87056487a94142a6dfd841282eba9bfb0c890fd2907f4183e3f81041d87dec3f0e0ac90f5282854104a09aea0fedd034a6f17efd864487e943fde3f81041d87dec3f0e0ac90f529317414296afda2de832243f4a1e6f041298974cc820ac8ae7ec20043cba0cd321ee9f5f417ba17dd04318318c14c61e3704df9633414a60a5b0b2d8256c12160b0b04458782c3fd6176b22de831fc2d2a094d065a826d43e4216c106c05f5f610021e5d259e995f4eafb09e90af48e7facafb17a5383e822e419721f6f05b7833bc9d7a6b9d0af7916f4dcf95e7d84898d232dcfb16ef0fcb949f416a60d5305778244c162609d50b4a99634aec1527d84008256c11160b8b0bb58c6dc88fa176104e0991f613aa0cb4a23ec5f54196a169505775a1f61642172106025c1f610021e5d0669972f49d7a6b9d3ade87854122a0c3f056f8577c196a379f06b585dac2f46090b044582d6c12b60b5306a985acca00175bdbfce916f4e37965bda21c9d8e28b7b168d11689f8c472562a7131bc5c6f692d216bf0f9f8de7cce6a17a3375ec5b0cbc694ebd860083224f97a1ddb053d87c242e121771047882b243ef6083b0fed8ce02f97b68bd0644572f619120c9f04cf9a334a17a56dd0b84829ec3bb668bd85bd85bec987a0ac8a85edfe748e7a22d13f188e4ac10761fdb0f3d8f8fc532a615ca39ec5a34173e5b3d8b4a8847c16dd4b3d864485e943f4a0d6506c292974d27a1fef1fc0820ec3ef61f87045388b44c47a0ac8b49ec20043cba5e3d0f0a8245415be172d188f578f619121fa523ee820ec3ef61efb0fc38229c45a20ac9261e9ae74ff0a623d8f5282854144a51350b469f172987b0c0104ae85dc43e3a1709366a829ec3bb609470be38589c15ce0b8d0fe68780cefba0ba1069a5df763f4a1fa91b70949728fbb0c010fed879ec3e121709349a9ae7411e23380a1eec2004111217a50b4087a0413a20bd105c485e243bee080f0b0082c042d12098905bb85cb4ddba0d853a065bb762f4a47193b6ec22e42b6d56dd8600832242ee208f1193f56b763d621f08b56ec2e8c1a460beeb96ec7a3445a2083b0fed831ec3cf61e4705a38231c3e1217092c6e9dd72f1bb1e2d1bcf5637618020c890b589fd4411820ac90fd082dec176a1ddb0ba693c42eebb0c01064494d74daba08c106b882b244fa217792f8054d76daba0c0104ae823043f42549cb6aec300417020a2114e782ed4166a17710678929e4e2c23b4eb8aec2b4c183a397eb0aedfb541911415d840087974122a0b150aef8307c3c5a1f131d0f8a3cc2b995a5d8b6185ecad4bb42790569529762f4a1ff32a06549763d4a1f92b12ed3f543dda4c34be2ed3ee415a55c5daec6826f2d8bb1fa5262ec20942d5d745dbcc88e87aa8bb0c890bd2831242d921ff3282e5a17612ba167d0fbe87b62a0bb1fa5061295e7280bb0a8d0b685fe76179e08bf0fcf82dfc19ee5378abcede134fd1a5d1d218e94e74d73b739d0b96822fae73b092d176754e7619121fa52ace830a43e121e7b041d87e1c9939)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d0b065a9942ca0655d0b840087c849ee616c105609142aca1708b905875142e2f4a1e5d0587822e4423e15d52fc18366c1736090b0585878ac3bd60d1b0b7587fac13b20d8d041e82534158629e104f187fd4e221420b9c44835843c160c8b048582a2c2f160d6b05758366c113616952405c32d43cba15d5041e82b0cf76617f50b515bfcea3a616eea7f9c32243f4a0ad3056287b14138a0d57053b8333c3d3e0b5f061982ba43d7217a50ff99cbcc2d0a0d650fc283614a066088f38f98207a93e708030f825c7ce2d2a0cb53c798fe0410760d0705b387abcede7095d0b91878643fb217c32db982df4d8e60bfab979c2004a7661695065a87c848ee6088f040085fc49ee61ec1347985dbaf1e709ad04ea8217ad1e717a5045c983cc15866ebcb079c334c972216d32f1a82b8cb8214f73840085d845bee0d80b3b9c22e42edd47739c449bccc8b655b738b919a1742f854b73848c85a442fb153738bd293ecc11ca0d652d39575ce54a616bab6b9c5a54136a0d6b0bb58242c11161e0b05a58252c88e54973864487e9415a60ac50b6282852fce70c890569879b412da0bd7041785f7c19fe16ff3539569cea7665232b539c21743d4e0da70eed820ec2bb65ca13cc6571ce10760d06b639c5f6c110e6fa4ba39c5d4458a2798cb239c7f84e6254473a43985822f0e708010444829c4707148738400822243c121e3119db889e2ff670995041e87f541b014fb3b3d8948caef67169504da55ece107608a706d398ecaf767088905618c70453c21dc9064854eced7a61e5cb1d9c300419122dff3099951742e1244793d91556ce3d6a15d537a4516ce3cba1e0b0b858322c12161f0b05458366c14b61f5b044d8354ccba6083cbb59d32842f4a5ab30b9b87e14ca455ab38ff09a04c135a51d3067b54ace91661e5cb159d72ccbd1a0cc33038572ce71124932b659c5e94996708b905775d2ce3cba6f3320998242c1ad65f331c44922ce1a160c8b058582a2c2bd6089b371957ccec98209b4b799c797419a60d5d36998242c1ad60d9b052d82d4c3ec617bd043e85a8c136a1e233bb08e222da671e0b1c44924cc16d6176b0f858222c2f36095b3809524ce100209b53b5887ad2c2670c6d2346504ce3cba09eb068d9b8ce9326083ca719c79743c160d0b06458242c16160a8b0575857ac11364832a919c20043cba09b50f5a87a54132a71d2a619d81c42d860cd30b8599134fb621f0b061197d229067499338495c0ce3fc27148a819c797419a60d6b05b59d2c412161f0b068d82d6c2f3647d38bd182b0c2d8661d0b5e9c35ac16d6176b048587c2c11160d1b05ad85e6c12b60d5324e99974e3cba0cd304fe8784cef9216a2a4e9dc04c107971d38eea9874aa3a71695323e5874e2baa3bc0a0e9c2004111217a50fff8220419020a810b088784412221f890f8b87a5c3cae17570eeb85f5c186e0937304985e94d3267f930ff985e94eaa643530b169bd4c19ae086d0b568325c13ae1f8532de5bd4e99426b53064b925a478020817041d89b7c172d6b538bd287e5c3f0a4ed1212958d4e82f232dea1a9d314c2e6a4ca135299954c192d75538fd282ae4172d65538fd287ae410a671531e009254ea8ba64c2b8a9c5f9c102e0a173d568776c10761e3b04eb829ec19f6092d276893554743e0c56b529c5e943f0a0cad276887e5c84a70d2317e28f7a4b1916c53b4d194e4a98a77853066b5d14e12ba66630fc182bf418e978538fd287ae4471a73b9041d93284be02171933315fe4e14c2422321c999e4c195a1fe1064b59e4e2f4a1fe1064b93b443f0a69a306a994e4ec87277b93ec950e4e18220cd6bec9c79748b2674b105d187ad42f361dfd19355164e3cba4ef10afe88bcad3270ae90fd25264e144615d50b065464ea8ba72dcb0c9c20ec3fb66692bf49de08c511e7923146053a4e91460a5cbb49c776c2b8e15f4b349c300411c209e1046056a4e9e260ac8b549c7f6c5bfe798cb949d6984b941529394fb97284a925429384448d3841746084906cd8294464a15493a2c68cb02c927172113075124eef920da2bc49c7a342dbd58938bd29a24e11720ceea449d270c2db17093841e82b0c53c16093845c87e5a812717a50fb28f524566e0ba2a789cabfc15a577138bdc826e2ae2708b904a759c4e2e4617fb04b3895eab6277aad1e005ac4e2c76212b04de5cc4ea8ba6d12a989c31c42f31631385a59704c12160ac31f7f5b44e68ca411327615d44e3c46684caa89de754100209b93c0985fe415421e70a489c2dec3ef61ddb041d9a84a82273c010bf38205c142e1ddb041d878ec14f61fdb067d9684ea4261f08b509c77ec13ce0c673e465484e872a0c88b109d4c74c971421396108ac34e2215c138f2e82d2c3e96090b0f858366c2e3678d0bc09c5e943e4a1ff8b409c5e94edba4fe2b809c797419a60d5305a985ef4aec20d730b5153f8e3f4a095d22f19978cabc608151e00992e42fce08170ade8776c10761dfb0633826f47ee21e190f5b5578eadc67ee2b2f1d4e8c2f4945e3a0f1877cc780208173d56820ec19ee563932de5078eadc65ee2bf71dcb8cc9715ee38bd287e943fe65563325c55b8e2b7a1e5938d194d8cfec654e329719ad8ae5c755630fd254b8e8e3217a50fd287e141b0a173705db9558cce3154e385309028c2f361f0b0f2582dacc7461737050882ddc1b2a09b4bfb1c5e942eca30d72e9182d6c2fe2090b0f45835ac96c66b638f4682dda96c70d950bb0826d2a6c717a53a319658c1076666305bb87fcccac64718aab1c2ae43d6d65638bd2958e4f2c71f850b9b5658e3ef60da7040b8d64414ba176d245187ddc15861f950b2685fac426e1feab331c300412ba1fdb0bfd8231c18ce09bd14e78360c10ea16350681823042c420ad8ba31c5e9414c2506305bb828442e6e1ff30fc288834ca455063add18b7fc3fb63c2d041d87dec102e35912451836543eee42231cc656e8e2f4a173731d19768ca74717652e9158e8e2f4a080905b282822bb470a4b0f258252c1216) (ReplayFast.packedGroup 6 0x83b04dd87dec18020c89202e82b441b221e91056482dc43ca23c410b8450cee2f4a1f39045c877bcc3b54d3b8fd2924ecaa771fe5040a8779415725a5b0b379d96a92771fa504ae82b4cc3b60a4305a185d0c2e661e2f051f82ba43f4a16450bd287fcc191245db0fc7877bc5c3e603b0aed82f6c3fb61ddb0bed820ec2d760a7b065d87dec15a2738b226d85aa412a1603bb7ed95d6c1afe1e2d24ed5bf6e18020c89053d879ec3bb6083b05bd826ec2da20ad139edc36443d223200b1eddf76487b70c010fed85fec118e16d9043a831d410c27f34a2edc77bc5c3e69daacedc2e84118169db84569276e16a608e30571978d2c3b70c890fd282b4ce5b61e6d04b69eb6cb4b61f9d0bf290d6af5b71fa5060a82f9486b6179cb96dc7e94f9b60be5372d8dc82f9b71fa504ae9d96cdab617e506c187e0cfc4544db8fd2833a4128a1708b46dc29ec12f61ddb051d8576c3f4e0cc72b4d57d6e3c5a65bcb7adc322414ba09a9136755d6e2e121f090600823c494f208c105bd879542f827692b1add816ca325435bb44d8369afab708172f2d5756ed62608c0b6addb66c93363c010bf38205c3bb6083b0ba38319cf535495b85da85d1c118e1ddb041d85f9cbcb73c012e4d5b96e16f6539b0fbd5d96e9336585aab2dc2b4c199e082f04579f092b4b70c890569879b412da082f067f85bfc177e085d064687a9c1b4e1ddb041d8576c3f4e505aac2dd816cb9365e23041d9416e118e569ab02dd6e6c3f49405b8fa58c7c4f9215f9ba4689f6c2df371fa50fff82ae418dd579ba8008794acf370c8f05419fc6af7370ab90b2756e6e102a3c010bf38205ca7371ddb041d85d1ca1357d9b8b8e87c74b5256d9b86469788cb936499b041d8231cf535799b8b76829543e99699bbe4d9266e3fb63c2d041d87dec102e48a31ac857a6e9d361fa4b74ddda6c3f494e9b852293552ed371e452d0955a6e12ba7c9b2c9a9ea6e1802095d063a821d42caa1e55314ddac8c1379429b8b3890572f9375f1b06005726e3ef60da7040b93a4c6b21549ba8c99254ac93717a50fc282a0ca705589b99609a26e1076489b84639426ae137682306005426ee8a65f00b04dc2e8cbcb217a2bf8dc21b415bd5f1b8f7085f8411814f1ba78988b42ee376bc306ac82d64100216090f0482a842b820d80b98dc20043cba1ee93c3050c6e100217a50f2e9846c3c2a0915064f826d41ad6090b05ad8c35cb1060cd3260d88bcac237741b0ba79286c61ae0b5b0485835acef65561b8bd29686c3f0a2f3f0f075686e73fe78610f075286e19a6169504da835ac12160b5b30008c63498375e593a585d06e2f4a1fff22f5827dc14be5feb0f4a826d41ad6090b05ad8c35c9e6a54eaaff5d9fac2f4a0bf30bf982394d7d567eb8bd287ffca4664f3528195afae10021e5d066982f4c98660b5b0fad8242c3e160d6b0b8d826d4ff661eb4a2f5c7964f4d60b4504ab87edc18ee08cf054f8317c12be1f5f0bd287e9415d21eb92335923ac3fe664eaad75c79741ad60b6b0bb58242c3e16088b068d85e6c12b6083d143c82e8aa9d71e951cc6593ae3cba523306b59264416d568eb9c278221a91d70a610bd28797410a61ff331b58e2243f0a1e0b06458242c15160d9b052d8226c2f460ba306a982b0c673d636b8bd287e943e1e094524b5836143fde796b04d696cf43f3d796ba4a98fe04d2d73a371e00525aeacd6090b0f05827ac1a367503044585dac3dd61f9b2695559ae13960c6b2608519aec10617a4bd35c2004111217a50fd2986ac3da209d10ae882f44112e0cb7043b879dc2dee0bf70607858041602168904c491eac2fe265e3057487ae4edba5ba3281982984c9721e953b5951eae3f4a17370674825142f4a1e5d0ff09a04c135a1ff33545833dc2d2a09b5065a85d8417aa1e8b04c58242c16160d1b0ff596a2ac3571fa529b9829849fe61eb9255553aae10021e9504ca895dc7f424f7306cc834842e714aab8600832242f4a1fa505749bcac2fa21fd104189e2ac71124c330472938aaf1571fa50f9b825141a12167b0bed8221c815709b73f95d48143f495f2bbea587e92de5717a520958239461ae4c3305ad85d6c3eb63889048582c2c3e160d6b05758366c2bd6171b2695c20043cba48b1041e8575414460cb504d18265412ea4f7306909264a82571fa50b2285e34f7956e2bb28585e929c5717a50f2e8334c71121e6106b08782c1a16170b0645930cc12160b0b0f8582a2c1172178b06b582bac1b36084b0af587d6c1136480b0f4a87cd4107a0a230b5185b0c2eea097505e9938cc181a0d1d0b285ef2e10024b0b0bf898b2c2d2a39272819832d43e424f730b6082b043cba0cd32fc1827542baa0d9b05cd9cb4412160b0b0f15877ac1a3616eb0ff5827641b1a083d04a682b0c53c209e30ffa82f4c842608eea965c78643db162cb86008322410a66a8b2aa582504162217110f88823242c6e0b370b2485d442d2a16bb0f5d826ec2b760cb50eed85f6c10760a3b0fd385f9c120e1f270bfd82e9c780209d50aeb9752c2f2d7d4b841290102ba971fa504d69c5743c4a4040aaa5dd22ceb16694aa2a5c24642d220a38aca5c2c645501694b840087e9412ba0ad30b9185a54196a1f2127b9833042d82644b382582d0c3e860c3d049e9512cebd215e50b37878643fb209070bed82fec3cce3d68aa25dbc2c2f49644b84ea85e942baa7e8b2fc19212e117217eeb825c3004a5163c010bf38205c142e1ddb041d878ec2d760a7b0fed833ec1182738b05ce9684ae7170c01064485b4415a21e5104d082b243f920d08bac5c20042d2a0cb50f9093dcc2d8217a504ea85754fd165f8320c5c22e43ddd7e8b8f2e8366c1736090b0585877ac1a361feb06c696a2e7de6083cb545c5e94a0660d6529d954a2e2f4a75e924a9822e41aca09ad29d99bfcae9170c010bd2825742fd2082f0697822bc3c7a173d3389820ec102e3c012b899d7a2de1708b90ef753c2e3f4a0a0b06369aa4cd31a491330269f9ccaf654b0ba10585a542f4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a2931c852a5e3f4a0d910612826c44f294297864487e9415a216bb0add8776c14760b7b0b7d8329c2fce084705d383174fe2e0ac9352e8fa2afe2f0c890bd4826a447d54f1785309169aee2f1e910baa8578440f616d10b5d8776c2d8e1674b98bd169c14c254170b369805c2d3a15ed0ef69d85c3d2216d10b5d87aec13761ddb0bed820ec2d8e1fa70ee385fec2cea1fa50b229329aec2f7a170eed85aecc4ce16d0bd0bc300419121fa505698576c16f616fb0bf39739c11820ac9065985bc476c15417869382c9c3bb6083b04dd9a05e15a216d1380bc7a441b225ce6b00bc200418020c890fd282b4c2d9a0cef1b678348c2c8a4ce7056885b443d220d912e738776c3bf60a470ae387a9c2c2e0c5d0f8e85c741592177b047d833ec2fb60a3b0f1d832ec138e0a1704a8859d41966092106d0828941b021f591465834c413823301056a85bf43dea7e8b36d05739e1802625106445339e2d761ebb04dd856ec3bb617db041d828ec16f616c70fd385f9c2c8e1dc70f0b85fec174e1675265396a1acecf088b0bde8fb3af6cf17a526b3879841ac27d672cb382004bcce0d80beb3c20043d0265e323435359e100245670f409978cadf545678bd29259cb2cf1ff30f869926a92cf68a724635c59e2f4a0ce51ea48acdcff4d7e678446917aabccf1e0b0b858322c12161f0b05458366c3eb6089b0f8697e6a94cf1f0d33d89129aa4cf3b1f04605899e17220baea133c7e943d720d4529498848418ce0a67041d878ec6582163b2e505a19e3f4a08151e00975cc19a160678430821d280cf3d493b8d5fe9e2e1a5f82afd3c5c34cb796fa7856a85df43be977a7af888771c5cc2165ca3d3c34c4661a7da70f2e82d4c15c608e3041e96c4474197da7868d85c6c12161f0b052587d2c641965a7a9dc8593a8b4f257306775e69e111a431aacd3c32242cba27f50f5382e9c3bb60a3b05bd856ecdd4f0ad10b68879446ed156a786a290a9acd4f0801044482a842f620d5904248dcdc185552a784608d1042d7542a7b1a9832baf94f0d6b2f995729e2fce1ddb3b885329e12ba1e91058c8edc45de544a78f86877543d6958a7a4cd97282d14f0801044485e9419ca30d705ad87d6c19b6090b0f8582a2c1496170b06658b062f64f0c8905698214cc9f6178d2f13879b416da1fcf041782f7c11fe0aff2e509b3ec2bb60bbf0eed821bc148e15c705c8877d413ea1dc3056a5789e2f4a72270521830dc17ee1e2f051f85ffc3f1e1f8537859231ae44f6d073e139b71c165e5afabe13c200411121e5d066987854122a0d1505ab859dc187e093f064785ad41ad6176b04858222c169609eb05ad8252c12b63d490f048582416a60d530f188238c10920bd30b94822a41ae60d0cb6e3c2004ed8e1e3704079f334109e0a5b06ad8cc3412160a8b0698878c43c160b4b06a58cc84ba8e0d80bb63c797419a654873a6390b1c3c8608370efb87efc111a409336b950b1e2f4a6cfb0fbb85b5c996648c6ba63d431cb9421fdb041d8205c93f63c0135235231e10024f4704445431e1802095d05f487fa43d2e0cb738a353d1eda8e0b532ba3c296c1ab6330d048582a2c1a621e310f0582d2c1a960d8104249751e7a923136b6a3c2004111208e3057196c446a322e451d068e52448322e84b8a3c7e942c9e0b9131fd85914104a17630bec82d4c1a0e330d041d830c4190e2836b523c797419a60ad30aed87f6c93361ddb041d8291c2b8e0d270f538585c3ef61ec7040b859b4b50e176d0af6832cc12e643870b218790c106e1df70f869024c2d460d9b0bcd8242c3e161e0b05a58792c88e543878bd291a1c3eca1e653f4382d4c60060a5b06ad82a8c12160a8b20e98782c16960d4b3c48911cafd0f0cd3047182f4c16b6090b06b587c34be654687bd7d87c3493b55a87864487e9415a60c5d0f8e85c742cea0ac906598e8ec124a3cf1056a5521e189e090f0bc797284d9f615db0fed87a3c3bb6083b3ead8571c1a4e1ea70fbd87b1c102e166d1e009b8ac3f4a1645064487e94bff61ded0af682b24f4a275d4b683c32242f4a0ad30b9185a141aca1f853f688323c189e090f0f0785e3c109e5ca1367d8576c17b61fdb0f478776c2fb6083b3ead8571c1a4e1ea70b4387d9c1a2e1f7b0f638205c2cda3c012ffd85a743bda15ed0564832cc72a61ef106c982a142be60c59059157fee19120c5d0f8e859d415921f0d33d88e8ec152a09b4b5fdc7c3413aa67b10f5a54feef0e61608b1fdc30043f4a095d05f487fa41032164f0b229be94104a0b910643971cc2fb149fb8fd28257415a616bd0f3182d8c12de5ca10b228c8acdf4956fbbd7d8354c3e1a6c52bd7dc7c349da15afb8b7487f3c3c5e172f0f079cc6ca9f65ca0be7dc22e42bdd5cfb8f869074ad9f71e7504469074c8bd554fbb4b587f6ac9f7162d065697e443f1e0c4f06c78243ce52550fb86088367ac1f70c1104e7503ee158e1e3b040357dee3ffe477b21dd9ae743c5a1e8d0f3f51dee3ffe6b7b2fad879fad6f7737b21bd52dee7a927022b9bdd0eecd73a0a113ce150deedaf64d7b2fad82bdadaf75f5b0aeb535ee3f4a767b170f9a76c93b66b9d0f169e70c2f9e1ddf06bf859fc2efe085f0674991ec15721faebb3dd99ecbeb61ddeb33dde9ecbeb617cebd3dcabdc3f4a0ae9363d529ee19120ad30fbd8369c6e421e6d04b685e72d8f7747b2fad8217ae8f76fbb2fad85dfac8f71fa504a298d6af0f71e5d06698296c3cb6090b0f858346c16b6179b23e982e8adf771eef2bdd97d6c1afd57bb9960820ec118e6bbb35ce90eead77755bb3edd8f00493765f5b0edf50eee9da249dabeddc5f9c3bb60aef0b5d94ee4195d55bb8b779e374bf0545bb86008257418ea5323043a526ee3cea5abb30dd546ee15ea165cb0ddc7e94a5761eb9064487e9415a60ac50b628223c128a2351284d56aeea5760b4534ed8b87c2edd52bb8fd290cecaa7617a50fd282b4cc3b6173304af85ffc9a761685385d833a43f0a1f8eb85dc5e943f0a0d850fc785c7c7f02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d0aed82f6c2c761ddb0bed878ec3bf61f070b438299ce0de09bd062c927cc2db1706fbcdb82572a0df0c010fd28282c68ca497305c387e1c108e1ddb041d828ec11761fa70bfd856ec15a2095106d09f5e2875f1f0d33d89dababb5f56af05fb8257c2f4a178506c2877bc3e1a67b11e548348c1b36090b0fe5878ac16561f6b053a9e2bced5f4cb128db55abe915e0c0f0faf85e942f0a0d850bf787c34a16e3ca9069199ec4b95f0d9b048587f2c3c560b2b0fb5829d4f15f47892c57c575413b23c10a457c5e943f4a782f040a8202c1816672f046b85f7c3f0a0d8527a759cbe18020c890569914bc19660817041d87f6cba5e0b110b889a19aba5f652f0ff097284ea5f17a50fc28243aca5f45b721db514be100217a5066982f5c2dee082f062f87e142f0a0d8506c787f846a1609ad0b3f9afec13aa1f0d3d7d99ec4196a0d9505ca93b549ee60a533a8982c843f1a08e30ae682f4c66320c1abc17c32242f4a0ad328e7879b412da0bd70b7b820bc18be17df05a4831743d4e0da705d38776c10760a3b0aed822ec3cf615bb2ee787e141b1d5dcfb34987e943d720ad10f86825443dde27a135279694489b609ad0b3f5473e18020c890fd29453c2fe274cf04a083504162217110f8887ae43fc20cd10b5d87aec13761ddb0bed820ec3f4e09070bfd9193ae99f17a50fd28214c1b0a4f4f0ff09033c196e08cf0f5c87c34da5140cf8fd29428c135a17ad3ba753d3ed0220a1ebba7c7f843e1a1fa50f5c9fe7413aa594f0ff79b53c629620cb05688e2dc10a2395ab6a7c300417021f71042c9fcdc5d961e5117e55653eda5267b13109836541969514faeec85cdc3e1e0a970f869d93c14c248b6bb27c7e943d726d28b327d9ec4f49d464faf9585e5af49f7ab705ca826d2d49f0c0104d08df42e49f5cfb0600832243f4a730f3e8787b442fa21fd1041885d243e920c770ffb8583cbf1e17e51e0085f9c3bb61f07205557e3e2f4a1ff338c785e94e71e4b8f0f9b90adc11721f65328752e3e3fc2438eb9c7c2984fb1e1f3721c7dac3c74157d8f8bd28798471120d0b0b858322c8a6e0b0b0f8582a2c11721f6526475c63e2f4a708f05308d194e36e08b90fb2826dc172216d104dd820ec3cf6470f0f9b8798471120d0b0b858322c16161f0b05459323e109615eb04758226c14ea08890f2e87c34de66480eb847c5e9468ca64b7045c87d94ca1e09b70f9b82e443fc2240b2387c7e94128a1fe106845ac3e172209b6a587c22e43b6d730f84ab8215c2f4a430f845c90adafa1f17a52a3b87ce4117208e504779283aca1f08010444879743e1a6f333e538242c3f161f6b04f58346c14ea083d3a599cb342baa0ca90f5a859442ed608a11cdb5283e129e1eef0ef78322415a652f72ffb9003c158a09c50f5797284172215db0eed8781c4c75480f841e9d2cce59a0ca90b285003e3fc20b6f2a5b57fde2ede17ef2a0b9729cf96e3c013e7b832bcb7ef0c890fd28257415a60b910b6899adc2d761ebb04dd8776c2fb6083b05bd8301c2d8e1fa7057d8241c3b8e17fb0b3a905dc2bda1ded0b769228c2bb20cb3056483694e2ee30f125b9826f413ca36f0a97bc2984b9ee17ef3e7bd5a9c3f495cf78bf7832243f4a095d0569989dc195e176f05c89505cb94e7cb7335b85b442d761ebb04dd8776c2fb6083b05bd8301c2d8e1fa7057d8241c3b8e17fb0aec859d482ee15ed0ef685bb491460cb3056483694e2ee4b73048c8c3c413ca2ef2b8bbd739cf42e22af0b36505de18020c890fd282b4c13ea0c5d0efa82f0c1966089d05648589412520a2105a69fcdac4ef0caf05c885b442d761ddb0bf385dbc78015477a23b8317c856d447784448334c856e0b450fa287edc119e0a9f04af87d7cef6e63b70ff087c3aef6f1fa53ddb82054876e3c00bddbc7e94c76e1f0f231b82514a1461fa4b1dbd40dc2f4943b7864485f9c142e37730eed878ec2d760cfb3753516de1a5e565abcdbc5c64fe021ed8b4dbc7f84a96d49b78bd085962e36f7c37319b546de3cba0d23197090d249266239f186b53adecd264e78bb5bc7e942c4a17d8b35bc5b4441e659a6bd5bc20043cba1f0d33d89299cc56661d30f5a50adefa6e17a4be5bc7a9c174e1ddb051d856ecd02d54b78af09ec9ac96f1f0d3d7d92f5cde9158b7a0e9822342dad48b7864b85cdca16f1f0d3d7d99ec4ab657f3786c885b442d761ebb0eed85f6c2d8e16470ee3859d412ba1ded06c89be9c747563378bd2918dcfa6f1ff32343574de19a60b5306a999f0c11c65e7cb29bc7c34a6f14537a49b8797419162e451ddb524de3cba1e0b06458242c15160d9b052d8226c1aa60b532f3085ef445b146378bd287c3cacd609ad048587fcc3f3e0d1b2d0899f0af86f08890bd28334c2fe24cd70fa28595c3f6e174f064f8797c2ebe099f281bc7fcc3cba1f0d24eb90f5c12161e0b068d92f5c107a4933110685daccece318ca5ebc79741aba15d52d7587ad287af080106b58366c136a1eb5225382e8c441a0b950bfa82034a5660d80a4ebc797416c21e6106b08e2243c160d0b0b859b3ec12160b0b0f85831ac1b360a5b27088212c11d6228f0bd182d4cd6620a750bde94aca99af08010f2e93d5c3dd20ab70fa787f3c3c5e0b2f0b979035aa1af17a50ff99cc6a81af17a50fd287fccdeaf1eb93c3053d5e3cba0cd324ab827742bba08370efb833743da616bf0bd287fccd84639f306cd85e6c12161f0b0f058216c3c961e5b1c448dbcc1aa54957a0ab878dc83a61f0d066b5055e3cba4a5705ee8203cacae09bebb2bc2874139956578400822242f4a1ff33e668b114ae8d4a578bd28214cf6ce0adf05bb8367c197e1ebf0adf8273c2eee16df0ff98d194a0ae68578f9f9215e2e1a799124ed5415e10020c01064487e9415a67317055685bb4117e7717278b9169c19de37c91f4785914852e4a972e738776c3bf61ea7062e82ea41592177b0bed832ec2d0e0aa704a882a74d4ba092106d0826842de633f70fac82a142d8233010b0f85bf42ce2) (ReplayFast.packedGroup 6 0x17a57a40822e59902dc81356f833bbb90317355640983ec516dac81be4dac20399030c01724082573e9030c0104aeb42050902e4818b8a87c549d7e9000c240f6205f1034ebf5c40d83ecacb5d881ae509ba6d11024ebf584085a3b110317a50fc290eeb61031e8d302d74206119e0a9f275f9d3fb410309cf374d85a3b0103439142807fc06191a495adf80c2d2c19966313048582a2c1b360cdb33a87dc061a460d38db80c32242bb626cf1e168776c135272acc380c334cbd72089305e976c06111217a5066982b942e4a1f25042482f4c19da5a5cc980da1f41001e30186a582a2c1ab60d53470082d4b7a031e0b0b858322cfb62090b0f8582a2c1b3677b0da80c5e943f0af6010604794070a02a501841d87f6d620185018fc38369c6b220a5d064487e9415a64f1b1168827cc45fdb101be4d9226ba20366ff22dd644062f4a1ff33c3d9276b82030c010fed85fec118e0c673a2982304cdfe6067056c638062e2650e0fb00c292c1a967011048582a2c1ab60b53397095d83f40308890f2e878242c121e310bd8821241696090b052d89a341aa6083d04fe8e52384030c0104ae85c543e2a0bb50b6f670065a1e08d8f600d3afdb00209cf0fd2983ec3d7273b9041d85fec994228b6e200d4ee417221ebb10b085f63b003a8010f3b986fc16eda801860082574e37e7fff0b8a87c55200378930b6f87e943d720c11161d5fffe994246feafffc5e942d860bc524ea5dffe1802095d39dc820ec3fb617fb04638319ccdfe53ff863a821d4dbfe1621057e98a6adbff0c0120ff8336410c208c0b2ffdfe9c2e1a799106cd9c75416a6090b212f547fe743e1f1322e1507fe12ba66ff063a821d419b20b552b7fc340c137966ffac9a825728dff17a535bf9cbfc11725d7f06775cbfe10a664fea97fc346c2e36090b0f858292c18561f4b20335d3febafe099eaa7fd75fc2d7d64ff8bd287e94bafe099f0b5f87fcc3d727b7f32bf93c5cbb2228c1041d82c9c90ae1f3f3e5b96fdc175d7b7f8b469a15ab6ff48570f475adfe2f4a0d650bb2831942cca457f36bf975fe3d1a7ebeb6bfc5e943f4a1f850f5c995fec8e6168ea2bfc5e943f4a0cd305699e1fc133e16bf21339a1fc2d1a1eb93faf85d8c3e7e168f3fd3826141b360b9b0b0f8242c1616603f05f182d6c2db65ca13b0f820ec102e0cb304b99a44417a5787f8f468d194fd25687f8bd287e94133e16bf213382c342d1a1eb93faf87cfc2d1e7fa704c28366c2c3e090b301f82d6cb942761f041d8205ceb7e17530ef394964602175bf866982b4c2c261e930549822fc19667513274f5c6fe167e09bf30dfc7a3499427ebf8fd287ae41822589aa75fc7e943cba0cd30fff85cd4d5be1fa304318318c14c609d30f1b834dc101e0a0f0f978237c167e0aff0bff857fc15d21eb9245f5a2fe2d1a7d5aa45fc5e94e3be168506b285d94e47e0a61229f9acfcce7e73df042759cfe71121e0b04858366cadbd6b3f8bd294cfc3f0a084ea99fc26b416fe0a53052d8256c1216088b0f058206c2ed67edea29fc30042f4a1fa50af28f004c7be0b9d0bf38205c142e1ddb041d878ec3f0a16bb053d87f6c19f6084f39c59652c1181723fa41f97764109e09ad05bf8294c14b6095b04858222c3c16176b20ef82fbc3e1a5a50a41fc5e94c7be1f8535ef580fe2bb61fdb0b1d8776c10761e3b04f38205c14ce2121046994f0c3ea56bdf842787f84e7bf545d3faf93b0ac7bf17a51e0085f9c102e0a170eed820ec3c761f85053d87f6c19f6084f0ff09ba6ae3bf7adf0bd287fcc53f141df84469decafdbf08010f8682754196a52890ae655b7e79520beeb36fc5a34172266b6bd6fc5e94b5bf08b905f75ab7e2f4a1fa5066987ffcecbe0a430ee9820dc146e1df70bfb824bc1abe163f047f82ffc3dfe0ae93e7d9437e2bde17a50ff99bd7afebf1fa50f5c9f97adebf39f306cd8242c3c161fa5053785ae486be1fa50ff08251482be6d5f1e0050d7e2f4a178f0fc299842dabf17e7040b8305c3bb6083b051d877ec3c0e1fdb06338581cb94215d92f955057e3e1a7148bf2fc5fc418da1fe126cf93c2aecbf1fff3b4f85f5c13ee0a5f2f9a85e943fe6525eb92fd6c447291525fa1cf85fc4b8bd425f8b898344caec15c5f8f2c9117ca16d4c5f8600825742e320b192ead5117e2f4a1fff0f8699ec4856e0c6506c29ae7c2f7e7fa706cd8242c3f961e2b05958346c13de4eab2c57832d2d73f1fff0f3a827bc79520d232e5750e7e2f4a1fff05c787e14856d4d9f860083224c09a49132346951742e120ac906b885aa411821e913a395067e19121fa50bb4825a415914e9f855982f4aed3f17a50fd282ba4da3e0b0d0b469074c8bd677ef04ef829fc3eee1dcf0bcf821fc177e0b9f0f6b9ac7c78020b9d0bf38205c142e1ddb041d878ec14f61fdb067d932cc2f4a42b70fc2836143d1e1e1f2e5097a6ad63f17a50fd29b2cc856e16850fc287a3c3d727032b68fc7e94cfde77ef2c5b9f99c13be0a7f0fbb8773c2f3e087f05df82e7c3dae16450fd287ae410a65a1ebb0fc7f6c2ff60c673ebc9270c8ea15a1f8bd287fcca43e0a6134db5487effde1e1f0bd29b2ccca6e3c010bf38205c142e6fef0eed820ec3c761f850b5d829ec19f61e8f39c58f22affdf17a506c29bfbe2f4a430f05775dfbe3e2e7e67047b59fbe18020c890bd287e9412ba1e75392785a141aca17650632973ec89de0b410ba087b442fa21fd10418831dc3fee160f0f5c933bc3f0a0d850f9b85edc8e1e0a7b0b3d825ec3bb617db051d82a1c3f4e08870ffd90bbc789e09bca177c25742e322d0b0f6c5b3bed1d61ed8a677c29843fc21f370f869993a89df0c890569976bc168a0ac50b6287b141aae0877066787a7c16be0cdf06a49edbc14c243af0bb75edbe180217a50fd2941bc3f0a178506c28223c103e1eb9293787c34cf626e6f04d68217cf1e66bfb065a82e549ee609211e458230410761e9114055b9be18023f81041d82aec13760ad104a883684d49e170518059136aa4df))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db05da821ec3b9a09f0c2f0c3004191217a50aed87eec16f609fb060382a1c2d8e16277e7082b242d92aee104608f8ada4420a7f045685c3490969100d770c30042f4a17230fd085e84d49e1f050f5d8227c2be217db0be68241c3b8e0d6704ce859d5718217ef0aec82c941a4682e1053f836444c766890c170c5c348525fce184008222419120d29062485aa413520ad10f5d826ec2b7617db041d828ec110e1dc7061387c9c1ace17fb05d387e751ec209210b7882bc42efe089f05968e87dc6020a5b04858782c16960d811ea48212414620c08c7b0c30041182e36163b0877c43e0a1759067c71d862e4617cd0f78856d42cea8b610f48857d4df4a1fc2c5b0c3004183a0ccd0610859643eb1e361f9108300346c30c01064487e941606a1610af285f94102ae561062485aa531420ad16710b3284a54de561d4b085d1c118e1ddb041d822ec13760ad135278254352c30c016710b3284118215db47a08776c3e0e0af8d0b0c300419121fa545308312554c208750fd0a59843bb616bb0f53859742c52ea60cb30c7e943f763e2b04f88773414ba0ba7051d856edd4c31eb90b686a9863f4aee410463629863f4ad2610f5ca6283a4c30c010644831d410ea1fa17a308776c3d4e0a5d04d487734159209f1177a85debe8c30c0106448576c16f60947046082b25938208211d986e1863f4a1eb974306618615ea1f90f430c7e95074215db05ed87f6c3bb617db041d85aec2e8e1ea70b438351c3c4e1f7b146082b442da21df30f7285f94110a089f3f68b1e841322096ee3d0c32242f4a0ac90bf787944175208b9041687e742efe0b35059682ed410ea0af50581997fc14fd83a18600832242f4a1fa54e10877cc3dca15e50bf287e15ae4298a14550823059c42cea1053fa06842d761ddb05bd85bec150e5ce70564822143f52b8c10f8e8227c2efe0b2d32ff6068615a216d12e738776c16761f0737d287e439d430c017d5082b44b9ce0ba10eed82ed43b761f07052ab2a83f5431ebb0bed82eec110e0c273ccdb2a861b620af8c550c300419120b814a50879543d220bb50b6885aec3bb60b7b04a38589c159248d5059a7328618020b03063a820842c424050ca50c5c8ddd821ebb0bed8241c1ace17c322a5825bb31430c01064485d1c3e8e08c70eed85f6c10760b7b061387c9c13760da7056482b442da25ce705d4820843d2217c10fce833341839d721860083224189216c9619085d1c118e1ddb041d822ec2c4e0ca704dd8369c15a216d104a882e842c520c2d67a070c86180208890bd2a98841182ce21429085b441b2217ef053f85c3411720d23482082124114a4292c290c5aec3d7615bb0eed85f6c1476162706538591c184e0ba77090826c50981e1218456b78843bda1f9d5de0830b41539de21853f85b54176a0a3576607388618020b03043a82e8410c20ad118ba85b634c430a910b6885aec3d761ddb0bed85b1c120e088706b3b48854441f221863a858843db1d2218ef6879542cea207ad110c5c8c2f860af9060083085b8430a3904b767086191217a51460820ec2ff60c870f438791c168e08c70513932843fe61f856660822b5b7820c4929a8a130500420a910b68856ec14760ba70b2e878a415f180218600823059f820ad10b6882e841b225c34e7e0c5aec2b761ddb051d8329c174e0a5d0b2e877b42daa0bb55de0c28d41539dbc18600822241912aec154e082305cb8216bb0add8776c14760b7b05d382b2414ba0d290f8e85ea42efe088536008227c7a9208497180859c45f75e5c1860082b442da25ce705d08776c176a1ea728dd85b535383eec164e0c32242d761ebb0add8776c2fb60a3b05bd87c9c174e0ac9052e859743e3ad8c0f760cfd3c12ddaec186009e66c14fed2c1056885b454d820d55626069b0618020c8904609739c1b421e510eed832143eb20ac91ca782cec3bb21f90e960c32242d7615bb0eed828ec16f60ba70564829743e3aecc18bbfae304bf4dccc1860082c0de9830c75043a85b643db208610b1082303898317c106666130613da74d0fc60c2cb4bf4db8c1a42585e93b1830c0105c082cd5518324f305da879541839f0c18fd2825143f4af9410af282055a682fb417fa0c7c251e823e3f0b5d8776c16f66e9ae7a0c2a743f398f4186448576c3fb61ddb041d85aec3ef60ad15b4085b43f6830c89053d879ec3bb6083b04dd82b442da26a4f0b548f8aba6831709053d859ec3cf61ddb0bed820ec2bb6173b0443826ecdfb616d1067c82be4df4a0b19045887e43ca830c01063a821d4104259dafca0c7e9532821eb93f18665063f4ad6416f2087c259c821fa50f8487ae419123e3f29a8856ec15920a3b04d49e383bc831fa50f3dbb90610761eb914607390616f61ddb0b5d87ae47c7dd6418aed8eb84deb5e6418fd287ffc128a0b8ec320c244cea25fa418b61b160374831dfb0bfd87fec3bb6083b051d8576c16f60da704bd85cb4dd360c89056987ffc3cda096d0fbf832fc3d1a1f9cd620c7e94161a9441040a8f0043e1aa680ca20c7e943e1a1eb90b8687cfdb0826b9cdc20e1604d739d841856997644f96e59a7052e857b47db5f041865682cb4117dd0418f46b81032083bf010669781063f4a804104a29fafb00830c897bc0820ec3ef60da7040b8f00414ba7d9b3ce17de063fb608c7063399bfc8b7679c2d3c0c2004111217a50f2e8348c164a0ae504ec8dfcc1672093906c08294413320849041e82f242b920ac3042a833d37b0348930f6c776062ff60c672f8099bfc9125cd818fd2820550d023c00dac0c5e8c58420ac30b619dbb34b03781305e9716063eda28f0c2c0c7e942fca5b12dcc0c7f6cd2d6b700ccc0c7e95d8021df30bf2820547802080b060585f9c102e0a170eed820ec3c760a7b0efd87f6c19f6ba810586b3205f102d680db40c7f24e6a1d681ae509816dcd034ebf5340d0edd8d03170d0f9f61a06876e170d063f6ea07e5021f2f059f93afcbafe09bee540c24641a325c5cf940f8a04125e163f275f953fbc503) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82510f5282b2417da1e8d60c8831742d5a6a5cead8c322415a61e190bec87f643f9208730f7c87c1c110e1ddb0bed8576c17f67c9b29086c6c75662087ee8d8c7864104a1ed9122787f6383631e1936779fcabfd6317a50b3882c9443e20c08f758c7e943ffeb2b105c787ae53562e6412926b44042e8e0cc70eed828ec16f6097b275b66ac62bb61ddb053db99042e128f410f846cac62e1a799134ed64ac699426f9b5e589226c10761f7b20cf6f2c69136083b04ddb82c5be62163b0eed878ec3bf617470533b92c612ba66ff063a821d42db216552b7f762c7fe821708cc58cf524165a0b4b04858296c16a60d53048982c4cc4c1e0b184dd87dec18020c8905689cf6c80b9df3185689c05c80b9ef31864487e958e620cc96b988282dfba1d7318fd282ba43d7290d0d398c2c0d7d21c731dd9887e943fca61dadd98e6cc4b4b67cdacd98c7e94102a61dad598c7e9412ba0ad30fff8290c168617430b9987ccc186e0bf70f178257c147e17ff061e824f41066163304ff90cec15d2b7d10fc793285c062e6317be8a64c41086efd0cc98c3004191217a50fd287fcc3f0a1eb94d189f2dc5182165d052e820ec3bda17a90fed8791c168e08c70564b3f4416f608c10eed85aedcb81e6318bd287e943be61ee5040a8282c3f0a9a31860085e34115af60178a8914dc7a9299516fe8820ec3fb617fb0f4387f1c124e1ee705c6b50c411821e550f48857d44a2a405cea18c200412420d810b60830241762c83106bf85e4c2ce2171f042c82a1390630a35061687e4c10b21f590f0c859bbc0631fa50581bbf44102a43db041db7f46137653b90b377bf463f4a1eb931ed73f4793821e91202e7df462ddaa890dbe8c7e94128a1eb975e89bf6c89b61f091f1f85aec3bb60b7b29097af462bb67a590fd285c243e12d641040aa3d0327a31fa50fce830542f39c3d1d528a4944f9b5fdd18fd2b57441aee1e9f0608baa4584020c15121d929eb6ba30a110b9b7574619121fa50569b0344158a16c50f62829dc199e1e4906a4830cc3c660ae9287d87e943d72c1d0c8e8c22b5ec0245375728707463f4a68db686885f949136083b055d826ec2d4e0da7202e82b443d22b4d10eed877ec3e0e17470473a2b442dda0a550fce82ed577820950c568e3344111e1f090b848f8fcd49e706f0b1d949bc14261e3b3bc6833e414ce4c5f337f8fddb19a317f13837a634369a30c010aed87e9de1a208c1337f82b1c1b421e3b040385b6331a31dbb0f838239c1b620a13057c7c3462bb61fa72b4d743463f4a90d18b22925cc5722489ae068c30043f4a095d5da882fa42fd216b70608a5d44182a0be50ff290e4494f59751bead820ec2ff61fa50f5c859143eb1bb518600832243f4a0c114b288290412920ae90fd287ae586a21fa7193d8219b86a366ff66a885d1c118edd518eed820ec1176ad5184dd8f0eb9aa3095d063a821d42caa09bd0681932842db217fb041d826ec6b220af50b68665461002088923d38782464f21608f8a8c797416961f4b048587c2c1b360a5b0b8d8354c16a60ae32f309c97c1079ae51840085e94d78652ff23d3a99441b0196518fd282ba4f9b5a651fd00829a418d23d49335382d2c5d0a090b1bf86a9463f4a699b060a929ec1076d2518fed9f26b24a31fe5396d78946cdfefa912f80709462ce27812c128c7e9415a650455a287714610da09cece28f314410da09ad045f731462d1e16ad04c77d146161a43bada28c7f6cf936dd80ca28d0a6c183de451af8099bfcfd85c4518fd28251473fdf8518fd282b4c2bb61fdb0eed820ec170e08171e008bafb60a3095d0fed879ec2ff61e8706338f22d1f22bd810fb88216410063f711b7a834231f23095d0fed85fec18ce3c8b5ec0826f410b23840c3c8c5c843f31fb918541b764410da0baecdc8c5e9412260ca5564872e46180285015cc0820ec3cf615fb0bfd8319c89b61f090b6caf6058921dd91e0c882ebb3b230a8348487b6461506172d4cc0736463e5a769ec6c8c7e942d725718dac8c3004191217d10f8487cdb4b231fa504ae87ae43ea216bb04dd8776c10761fa70bfd97c04cdfe1719206885b6323231fa5057496984e135c1918fd282ba4bafdfe918b388f73b7d23d0414cc077a463fb6dd80cf48c782c1916090b05458296c113667c2db48c2a0d8121d691844485b243bda0849062e821c4ecadfa91e5408257375231dc523c676a4611c609b952c07aa461802095d0b8a87c542fbe1e3f04efbfc042dbde2918f16b72434523605b728070a4619a616d304719a70c2d49dc91866987b8da921ec918f11ab2462c3a0cf2e648c32243f4a1e6905b482b23a9234e912bcd652463cba0bbd0ede879e389233dc124db612463cba0cd304a1829d3b1231fa504a287ae4e625a89184ae82b4c168617430f5f83234ef4d9091841b878dc83a5a0918b46b610381230cad356f6024612ba0ad30fd18798c12c60d6305b1824cc126e0c0f0b9787d7c1a7e0bff051e834f43fa60a335588856fc1506eb118b9693afb56230c890fd2bc304189eb86105d8a8d855222174704638776c107608bb05bd826ec1b4eb5114c5082b24102a35ceda88c300419121fa50624a644413426a4f0fa8820542c52165ccc88cf8ac12a21f50d488c32243f4ae7e1760883125a4221eb90600832242e4628c1041d87f6c18f608c104f882a442da216bb0f5d856ec3bb617db051d85b1c120e0d6705d3829742cbad2210ee6878a42f860bb50b10b7083642308ad48807484618020b811a328a304a6a2083b0fed8791c144e84c140107b04619121fa5620885aa413520a5d05d3828ec2b761eb905687104618020c890fd282b2416f6177b0fbd8776c2fb6083b059d85aec2e4e1ea7043d87f6c14ba165d7bf082e043f4209a1352782ed43ea216b94c307df86180209f10460877355181e7e1864485e943f4a1df30f72857942fca08150fc2a17843bb616bb05238209c3d4e0ad10b689a93c2d5226270600832242c520a9106c887f243f3a08c1426082f6c2daa) (ReplayFast.packedGroup 6 0x86d05d685ab4121e17cf25bd829843d1a0ae90f5c833643bf60bfb0bfd8201c3bb617db041d878ec16f609470bf38591c13760da705638f00415a216d1059a85ed42daa0af506c88a64418b987c98fd287a35a5921de505f2983ece7723b11066c62f262f4a1fa50b429d4bddc121f8506c2833a4139e0b4f0436bb323bb93d5c956e467727a592ee0965a46b7263f4aee0904e787a342c8ad2c8eae4c58b5e59217a50fd287fcddc1245377b008273c10da16ad048785f3d31626c0134c9974dd2f1278dd052d829843d72090b04558346c16b6cec9636482d3b9d9308010b38ad4041a620b3106c0826e42e4251fee364c7e94188a28b70bfd820ec1376094f1bb085c34cb4e1dcef964dd4bddc12dc50e964c7e95f992081506058202ddc12b880fe64f33243f4a69933dcdb0d23d9930a11361a82b6399931fa5057487ae51691b4c984ae82b4c2e46087305be85f0b89931fb12226613262da20ad12908903edca8198c98fff82c7ccbfeba410fff97deca49a66ff588487b63c1930a7b04bd8776c147615db0fd387feccdfebd80f7a4c5b4415a2d7490f8485c251e823e3eeba4c29ec12f61ddb051d8576c3f4e0cc7337fb9503b6933d494bc466d263ffeee09055f6ad2610a6c348e5a4c7a34139d8b499148b8d24139e9c010581b3423c69308434e0068d26a7f67da6e1a4f6e2414c2fb8966a48327c153eee0953c48267b9a9308010bd287fcd8a9209810567bb8254f121ecee2a4c7975d2920bdd059fbb8254f1209bef4a4c7975a29215dd0b1fbb8254f1216bee8a4c3045ea12de4940a4af9243dbd8149f70487cfd7c93168d2c53779263ceab648cf24c20041502ee09066b7392610021e81770482ddb6c93fa4905ab82b7c3fc20a830647832b4f34dfa498bd2bb82419ae0b770ff0972842d1e15db0fed87e143bb6083b0f0382e1c140e85010b8682d45909268932619a4104ff4ed90938b38366c17361f9b048582c2c11161e2b059585bac2cd60cef53c0b4bc42c3dc8498bd29f2441a36171b048587c2c18d60d9b0fa58f524b1260cef0aec8348c1b460baf0461ade24ae220c38dbc4c7e941a4a3ebecbc4c2cb4a7f61e08d3c4c7a34e1362c6542807ee262d9eee09307d76e27171216cf77048273c3d1a8080c5c4c2005871209810567bb82583221eced1c4d826c19a5c3898bd2b5425ea12c589049f82b7c3fe60a830bd2a9624b106f77104d782234cdbe1eded2c4f6244191dc5898bd287fcddc1216bf066b82ddc137e099f2c49833bd83121f8535bfb37c42d1e0b035c84706262f4a0cd30691bd2242d1ed8917dc882c0cf92266df3e28b2e441a360b1b0b8d87cfc161a090b058587c2c1b36172b04ed824ac3eb60da304ec85b0c17a60ca54dc88bb7c167208bf0b4c821442db217510efd826443bb650c33e5e7d2262f4a0cd37d8482c0cf9220d1b058d85c6c12160b0b0f85831ac1b36172b0fa5824ac3eb63d494b8487cfc2e1a0da3046185b0c175e09d905e9832945dbe0ae50b4c857142db21dfb408482feb2e13168d345f99adc10761e911c4f7ec2733028d095e808d385e0820ba320498366c17361f9b048582c2c11161e2b05958346c2dd6166b7684a82443e7ded09d3c0bcdc42c3dcd098f96a66031a13ac414cc07d4262c2aee090b6f754262e6ac1910600825742e2a1f153c498b0eb72130b0d65c8764261a36171b048587c2c1b361f5b186b9fe9b62131e190637744262f4a09855c049f69b421317a505328c94b02131ddb0bed87864180e090746c87b826100217a50fd2879743ffe1ff30541bac442dd209e90af48265c156e174f0fa782b3c3f9e0c2f0f1782cbc2e5e0ae90bd2b11443c1e1f85065687e9468ca0a4f398d857942fca3c010bf38205c182e1ddb041d828ec3bf61e0706338581cb5f67c40dc04c58241a6222f6cc04ea0259011e809c8f89fb435013172d3b4f720263f4a168f0f5f85ddc139e16df0adf8367c15ae099f067485e94d1261fa50f5c87e956be2c3f10bf28f0042fce1fe7040b8285c3bb617db041d878ec2d760a7b065d87f6c19f666935040858b4173a0ad139c58cd7c12a1c3f1b068b37c53be2162d0ff09526b3be399814e2893b44ba6dcdf18bd28361523e2161edaf8c7e94161ae9f10b16ae7c4128a731330c9a140373e33c015c209864c102de9f18ff0b9a0478020baf63409505cf96e5bf6c8f8c32243f4a0ad35578879b412da1fcf05ef823fc15fe86f1065f82a0d9b220d8f06749da7c3fc2162d262cac1430de31fa55a28820ec1b4e1e8d05748317355e31fa57e389088d2ee20ae96978c797519e209dd0aee877743bee16bf5b4882a0c2f1e50df0ff0858b492a58cf1840085e943cbaf0f10f74827a42bd20b2f0f6782a0dd1e21f8506569435bd1e31e0f0ff09254c2c5a561af878c797419a6b7710541a7dc417ba086306318298c101e58cd245f67dc7cee2f771064787f84468209aefbb8c32b4c935b77184df82b7dcee19771cec88335bcee317a544b882ddde6e20a610ff085a3c3f0a08ad05d7aa5c4160645a6f9b8f75c42d1a1f3f0bd282ebc4682a9710b4782c0d7ae31f855908775c62f4a1fa505d7820943c3223410b4787e1552e20b0364b88cf6d0a020a15041d99e042ff60c8729a89143352e3f27168b8725c62c5a4956c4b8c2a0ced3e162d76c8745c619121fa5041287864142a1ea57338972842bb61fdb0eed820ec3c0e1f7b050382b242bb209913b5b799c619121ed93320877ec17f60ac90eed85f6c13220c07048385764ed6df27185c387e1c3bb6083b0aed87e9c2ff65ca15ec07f1c768a2083b04dd87dec3f0e08a70b538369c102e37217038751c619121fa50569820943c320a15412887a942bb20ac90fec85f643f92d5b1043987be4cdfe43590f83781c619121fa50569a0ec4184a0a250564832cc113aafb18f46b064418220ad10f2885b4418ba0bad0b569f175c162df31057a82f6c2c761ddb0bed878ec3bf6174706a38299ccdfe17b50b6c83164166983b1864487e94142a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8d0574a02439cb31fff538cbe964168a0957063b85d3c193e0a5f478ca44a3f4b31fff552c834dc141ed9690aff6a9663cba1fff512c857743bba0a370bfbabda43dfda2598bd287fcc2f4a34656a2c822e4be6a08570fd285dbc15d21db72650a8a43a8b30c010644b8164162217110bc09328550b29a99041d826ec11a1a859846885aec13761ddb041d87e9de1328c98f02cc7ffdee32c19904fb857dc185e165f0fefb3c64107609bb0fbd8281c1a0e4ca1495887ffc2f7ebb9905c7b3245de91bb998bd287ffc3f0a419f0b68a6665f3320b033e488346c12160d9b0bc6bf6659b320b1efeccc5c351032b5e8eeccc59c43e268aa93249937639b330c014264a8da42bb608210eed877ec148e1ed90b8c85b53f3331fff7758be3043cfd99999ea482d2c3e960ccb048587c2c15160d9b0b8d8336cf922af18e0ccc30041912a6e90be887f4410620ab704bb87e0414820a4904a4b2a6411ee4ca10fd282ba53532083b04dd94ee4136d9a998bfd8231c18cee4b0e54cc7e943cea0ae90bd2ab2642d0a1f850f9bad6447416167b0bed85cec110e7f2b0fc86b267e932170d4c4c63266cdfea498fa4cc7e9416061645644ca22654933095d0f238231cbe020c75057e85b533133787b6f8c9a76c3e6dc899f84ca22661076bf18f84cc25742ff608c7063399bfc10ea0c750b6c82554adfdbf19855dab543be330b09053db75443cf5af198b86a8e239e331fdb4b8c63c678ad21fa4fb8cc7ffc3e2ea6e90beb65c66118e0c67437469c663ffe0b0d5d8c87a342bedbb198bd287ffd463208b90f46827bb9633095d0bfd8319ccdfe09bd068c83363c6331fff418c68c663ffefd19418cc7a3414bdfd198bd287e943ffe81e90f4687bfc2fae1fd704fb830bc2cbe1fdf054687fcc2f7e8fe9448c85a143f0a0d8505c782c7c3d72bee8c48cc2ee43f4a1fff690c82e3c11d21e450fd287ffc3d72bee9058f827bc2f4a0d230592ad864f92298c8db0cc334c1a360b1b0f8d8242c1616088b06cd8312c1b5609db05558368cef921e230689ae3a4aa25d219ee0c8f52480b67166d10cc7dec11f68219841d828ec18cee450ee0cc7e943ffe1eb90b22b3fa4163eb451041d8281c1a0eb81959086906615a61e196a3887ecc3fb1b819be488346c12160c6b06cda0065103315c50fff827bc2bb20d2306d1831bd803308c31fff600662f4a0cd30fff82b9413de0d2306529124b9fd309f963f463fa616b61f5b048587c2c1b36171b3e489fe9b8fd3b5e90ae2bafa412160d1b3e48ac843d7d31fff06cd9fe9c16060c6f0f0c97c043db2083b0efd82fec140e0d0705b38776c2fb60b070443876e4df4ab4c92b8c6d7a62f4a1fff7cf48242c18d60ae50592827bbf3d31fff0f0582d2c3c560b2b068d9f244ff4e0b9b0fcd82c2c111616eb0b35a9e0413dd81e98fff87a342bfdbee98644ad145c192083b0fbdb32444db58ee9e64887dec11f6083b051d8319dc4a1a6e9e574b83a4197d86e98fd299bfdfc520c750ef2b040416aa6662e574ecba5c1d20d9ef974c5a0d23a1b2e9f07487e94d326e4e90bf282054780217e7040b8305c3bb6083b051d877ec3c0e1fdb06338581cb94284e8f274c7e942c8a274f55a4613a62bb25f2b05d76e3a61126ec90ec74c300412ba1fff0b8a87c543d3e17df041fb43a63f4a0ae94800783a7dad2df69287d87a3502d21e7577b477da7ded2a5690fd27bda69942cf68d7b4c357dd2d1cf69e0c8832243f4a0ad3056287b14138a1e4906a4830cca1f60ae90f4687ae49136083b0f9d82aec13760d0705b382b45fad216d0d1b4c31d5099234410ba37f5a61802095105c09dbcc3f21ed69864487e9415a61e6d04b682ba43d1aa26964b487e734ad30c8d61e8715a617ca1fa50ff2a940522d1d969846f82bfde2d1e9698fd282ba52251c9698f53a25a686b266fef8b4ee1a43f49b169bed3878c450ed91698fd28305494f5a1698ffc94c4c2ff18169f79885e7bfcd30c890569879b412da17df067f85bfc197e16833e488346c1636171b0f8d8226c12160b0b0f858222c15160a4b052d836ac3e961f5b05558322c7a92bc695134c7e9418221e8d0f5cb51a378d30cd30b1685ab42cfe16710f89a8d25a152da910f29751a727a21ea706d38776c107615db7f147e1a6115ad868dc34c59158321d8698400822242f4a7c91068d82c6c2e361f1b044d8242c16161f0b044582a2c14960acb063585fac14b60adb06d5857ac12361f4b047587d6c15560beb06458f525db520c710b3887ec41b020d8d0424828c4fb4e09c171d48c59415c9e3a98bd28334c10ca1f250efc9458417a61eb30f297b6a6100208890bd28334c3ffe1609060485b041b0217210690afaa410ca1f250b9282f4c1092163104e4826e49bb21f13062982c742f66db01065187c8d09221e0cdf54cbddc111217a506699f2441a360b1b0b8d8242c16161f0b0525831ac14b60dab0fa587d6c15ca28410ee282f4cb9220848c554df24416361f1b05858222c1b560aab04dca92a3055308010444b442569520b210ff887ec41b02084904e08c5936953080106049f1641a6220f6d254c59c43e262410c254c229c2d4e0da7040b82b442da23c0162948312414525b514128742a6111217a5066982cc546520c0905258592c3c96090b058587c2c16961fcb04d587aac12d61feb0b6d829ad0e02b329043287c942e4a949105e982124bffe15e30476922436653930113079ba43265316d9058c9499b465317a5066982cc41812feb105258792c178a090b0f8582f4c14d60d130bd282c95fd6228415d48714a619121fa5056487a941752afb1050a7a4a6107609bb0fc38229c2d4e0da7040bb81c322531fa50f4687ae41822a7316f147f8a61802f62904ae778a61802095d06088cb0410761fdb7b14c5fec118e0c6729ff658a61802095d0fff87d0417d217e906cb85adc199e082f0517834bc115e08410b20878f42e7addc90581a2f2419121fa577049f244139e0d1b0b8d8242c3e160a4b0fa5a1f242c5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0304b787864d9de6fa4ee82c7e943ffecd050574877fb9a0b1fa50fffb541415d21f7eea82c7e943ffe86b905748597b8a0bacf90f46bc2e414ddb9058644ad145e4e2083b04dd87ded0951890584ae8576c2c761ddb0f1d877ec14ce1ed90b6c8346481a1be058fff85fc54c0af6050521823fd2df21efefb02c7ffd740a0c9f0fef828fd27f1a6058fff82bfc2ffe96f90aff6e81615a61fff4902ba81615a61fff049987d7d27f21dfed902c2b4c3ffe9205c10285ccc13fe086d7b6c608163ffe8cf970ac821b42cbe17a50fffb85642c5a086d05368297c3fe6e4058fd287ffc18de0ab959fca3ba42f4a1fa50fff94ee42f7ea2190f0c820944dbe083b05038341c3f0e17177bfc859941b0a0b1f6a38a3fe42e1a98d8c7fcc7ffdaff1f7f98fff9215daff30b033e4887b641a361dfb04858776c1b3615db6aac82c3413decbf9869185765d9f20da2d9fcc5aed12d27c50c9fcff7e410dae6f97b7ca1be5c2b1fdf98bd287e94189e0d8f044782a3c191e0a970f9bb85643fe6162d4e288343c157269930f46bbce416064ca13e2885b447e9e0ad104c89739c3bb61dfb2965787e61a36171b0f8d8242c3e16088b05e585aac14b61f5b0555b8a431df30a110fc77dbe6191208c9054ba5be610dae158f37cc235c1aee173f6e7c61be62dfe8cf8fd7cc5e94164a16717f488206c18360a1b048582c2c15160a4b0635832ac17560c0905729dc4d4951bcf98b9ab8b63b9f3d8e9043682a3bd9f308c30fec6b3e63f4a08155e5c633e63ffe1ef748ec87dfba9f31fa50ff2a88646e41a4f98b16bf36389f317a50fc2b43e3f1f3d8f96cec6e3e614221f36ec7cc7eb5b1d198f98fff82afc2dbe1ebf065f85ddc2b7e8938e87cc5e9410a61ff37704bd8048a6e88794fbc856fd0a719f7984ae82b4d8af20abd0f3182d8c3f4a0c11057487a343d72e1590b5685dfd3162f1513c6e974dd32a20a5b0485878ac11560d1b05ad87b6d9d92089f062285fbd3af240650f5d675e619a60ad10428be1e47f429b910f5182f4c2d86096f29dc829fb8af30c010fd2825756cf217150f8a87a7c18821e410b1e82cf5b1d216ad0eefa62c5e2a25d374ca8bd14418220a5b05748242c1156cec9473cc287c188a3106db3cf2ba42d5a1fa5066987ae418220ae90f46baae410be98b178a89e374ba6e9951052d8242c3c5608ab068d82d6c3db6cec9040f8311568a2083b04dd82b4410a2176f7c3c8fe843d469b9105e985b0c3d5e53b90bcf7e1e63cba0d5d743c827647bd1e879866982f4c19867c22c43cc334c3ffe1dff0b2f820fd3692cbb9068d82c6c2e36090b058587c2c14b6172b0fa5824ac3eb60b5306a98f52411c60ae305e996c442ee61e13068996d8413b2093904f772ee63f4a1eb90608a9ae53b72179b0f858796c16a60d530f2e8f67c15c64460cedcc79743ffe4ca174dc82d6c12160a5b05a98354cd3b60ae30586820f42e260b1f5a28820ed7d71e9b98600825743ffe09ef1bb082c357d72083b0fed85fec18ce5f01337fa4ca37d731fff05038341df57215d90aed858ec3bb61e3b0efd8299cbe560c6ed35cc7e9417ca86b9d10c9067bf5731fff70589fe9c2f7d9ab98b1bb88e3d57317a50ff987e15ec02453778a88f52532a20a611a3287e95b97217e55e5ce92e47801dcb98fd2859154432f0b90fd7974dc14b6090b0455b3b250972a4b9840ba0864182d84b98557be2e768a233915a28820ec13761f87045385a9dc0e1f0b98fd2820943c325f01041db5564585e284ec05cc7e94172253b90412878646fd1ef398fd287ae418226e2b7d9c85f947802081721db820ecb6fede913f687ece6161ecb390b429fb4568a2a219749472ce6f1ba5d37052d8242c1a360b5b0f6d8797419a60d232dbfa6e443d460d0f05e98330ca772083d04dd85bf416260835041db2c642d32200cc29cc5e94ed3e16df0f5f832fc139e0cd73449a24e795d29139058685a35e47191398b16a04e43cbe769f04cf604e62f4a9e39045c93afc19dd9e398bd287e949d7e16df06cf8273c2d7e0cd7591c85fc415d21f851a329295c78020817041d87f6cb942a68121dbbc8e79bb21f3ed91cc5e94486e1ff34c04788e618020c890fff825041a821611058885c44112e09570feb828dc1a6e0b376dec858b52fb284390b9a9da7b087317a50fd282b5c2d5a086d0aeb82a5c3fe61f852e9b9b0053d2298b1052d8356c12160a8b04558352db6920a610574adf659d920a570622a96436fb317a5045c8215b2fb30b0d63ec87a3415adc7d98b9a85a348bd61ed6ddecfb82415addbd9f704b4b6415adebd98bd2b376411ae0d770f1f85cfc2dbed8e90436af5c4151dc3d9f0acad7443f4a1e8d0574a464533020b2d067b73766191242233c3dae7643e921ff70bbba5d643e6e85d9843682045c2b1b9d98429a6763b3b31fad53746676793b20cbf4baca602393b397594d6ca876419fe16ff48ecc363c10daa6e8d0ecfdb642c5a086d59ac8223c93b61685060887e941a1e0ab973ac7db663f4acd597d6c87e3c19d208110f46932858ab1fad9d974b856410220c4ecd6cc322411921637059b82a5c10da0811672c74b66166e0c11672c78b663f5afcd8d16cc7ffc145e083f5e6c7f3661822e158de6cc5e943fe69b493c3da33643f0a69dac66cc7ffc171e94d90408a0d6329b317a50fff858b41b5a1e7f24ed831942cca9f58cc6cc334c3ffe172304f7857656b02a41906cd82e6c2c16090b0585825cc16b616db7d2082f4b3eb30cd33fd3a3fa50c820b9b05e982c2c2db6fa40cbacef5c42f49e759c5acbb82530129c5104369276c743e170f0627ba024d2d6de90c5acc7eb48bd62436d9acc5e9410dabd710fc778d67899217a4d1acc5bfddc12a6e8c1ace6d242e6abd598fff827fc3bfe1f7f672c82afb9ab31fff0b2f82d7c19bea6e8eaacc3004191209bb0fbd90d438ab31fa50fc787ae42cded8b1053d879ec3bb6083b04dd85b4415a23f4f04c89739bc2b30ad30fffb396416660b370b07877fc3f4a) (ReplayFast.packedGroup 6 0xdf650581b639415becae9437285fc43cb217a50ff985e9410a61f8564a261b962f4a1fa50b47833a4f9221ff304a28346c12160d9b0fd287f843d72cce51e0082e742fce08170eed820ec3bf61fdb26a882ebb99cb1fa57dc8820943c3226df7338833bc1076305f05038341c161acbf8ec72f2395b3b299255472d088dfc49c8e58bd287e95f9b2162d043699e6c3f0a1ff30b4182ba43d7216456fc277d9706ca0adf0bd287fcd3cca9924c7b2c5e943f4a0adf042987fcdbaca9e6506c285a14191e0c1f0674b8d943dca081504058f005f0a2081716ff820ed60a1e3658fd287ae43e1ad2f0c1b2fb5951ac9fd658ff9a89937acb1ff37f12775962f4a1ff35d527b596191208c904cba6ae31acb42230bd287ffd52ca1ed10f3b85bdc13ee0bf7770482ddc3d1a85d93cb1b6e9352cb0c01064487ffd5cca17410fa487c5c156e15f70ffbbb8242eee85d90f9ba79962f4a1f855d526b99612ba0ad30fffa29943e7a08bd0b99878bc13feee090f5f87a35b74a16850bd287e143f1e8ef95902629963ffefc650bef87dfc2dfeee095132c32fd824ad9d97f127f1962f4a1fff6fd2b6e942d0ae4650567830bddc121ecf42ec87e143c1de4658bd2ac195d0ca17572e7d8335d0bb21f85064b7a19790caee094c7c721962e6a08537f12a649360cb1fff0eff820fd369217350429a0197fc4a0b8f0608a0813bf4b1fff0586a42458f4ad7a54da482a3545b217beebd2c7a342d1aee0975ec87cfb8f4b1fff0617bb8243d1a1eceedd2c7ffd874ab5a5045b82b3c185e1e2f770487b3d0bb208537f128783b874b08010fff822042eae17d7061b8214ddc12fe254f24bd6970bb20c96dad2e56943ceebaa4cad2c200411121fff5b52858b49d7e9aa55d528274417a2087704fb82fdc181e9745067b9e374ba6e0a5b0b2d8242c16160b5b0f6d87fac2b6e0cd30691a6e44dcb21ea2db52c7ffd754a087704fb82fdc181eee0961eca6a93754b0853555276a962e6aa4f8cd52c214d9c92aaa58fd287ffdb14a161504bb85a7c17be1fdf051f834fc15d2eca50b9a85cb43e1a5382f652c2b7d0bb21e8d4ba28323c2bbe0b2d0fd2879643d720c113bffb7e14188a9450ec52c7e9412ba0ad30fffbb825ca4a9b250f9e87d0c3fee09ff0f5fb7c9418221f8f04a2af813be4b0c110fd282ba43d1a1eb97392835fc2d5ab1b10b86a5d63ce4b0b2d242b821fc3f4a166f04128786588019b258fffbcc942eee0abf065fb6493e64b1fff5192857dc3efefe25749268c9619121fa56a9285d243e920ae90f5c83045c2b2162d242b823dd017209b6ea92ff895824ae924f292c7ffc1aee083f0f1f85b7dfc4ae6f8ec92ff895901199258608a4fe3d24b1fa50fff83045c2b2ea0549fc858b42cbe0b8f04a2b9013824b16ff467c832fbfc4b0c890bd287e9415a61fff0bf887e15178a1e6d04b6822cc3bae1fcf0bef87dfc11fe16ff065fa9ba42c5a16ad0b3fbcba5c04a45372e9bbd145ec0298b13c6ebc545b6920a5b05308242c15d21eb90f15822ac1a360b5b67648347c188ab451041d826ec140e0d0706d382b4418ba08510af2857643ddef8791fd087a8d8032086ef012c7e94160617033e48bf9a41636171b58b48347c16161f0b0530831141056172b0495a911415d21e8d0f5cad144107609bb05688214413b2f7010f7762f163ffe9dc506af858fc17fe1eff0b5f932843f4a0ae90f5c830458a099dc58400879743ffec4c50f74827a43bd216970fa782b3c185e172f0f67bbb143f4ab1c50b168591481020a616a7cab3e4deadb1c5f0ac82984f9361fdb10ff820ec3ef608171b908f0049942cd48f762c2c0c3f4a16455362830458322162d0b56b1b14179da6c5d0848793b8d8b08890fd28334c2c8ad4f96a62859c43e264dd904d5836ac1756090b058582a2c14960a5b0ba585d6c14360c090f29878c4109a08e3042482734123a0bd2ea62c7e941a9e1eb90f46ae413898b1fff6ba2877fc2fae165f041f82afc3cb28f453e4885c6c3e161f4b1ea482ee43f4a16450fd287ae41822e159510ca92e5ba0a162d554263d1789f2162d0608af563ae8b1e5953a265d162d5a919170ac69d1610021fa564a28795c2eae093705008340419ae0ae90f4687ae4182277ff0b1685ab413ae4ca142a282c6c3e360b0b0445836ac15560bb9567ca8865497209b90fcbbc2e5f172a4a9055761516f92267c304ad8222c17161f6112b987e5b928b095d0569a3914157a0b330adf87e9415d21e8d0f5c830450122162d7582b13e4188af869044f639163f4a0ae94fc2830043f4a095d492285c543e2a0c410f20858f4167a16df6c749e24c1822162d627cbe1a51cf192458fd2b2ba42c5ac4f9634282c0df0d20d1b0b8d8226c12161f0b05458292c3e960c8b1ea487ae58889a445c3c882003888b1fa50b22b7e142c3ee0450530ac11410761fdb0bfd8319d7b01b045840b8f00552e20baef022c2004fb4e16090f18834c44d4e4dc2efc2c304583099f85864487e9419a60ad3056285b143d8a1e9f06cfb35642d5a162d060887ae43d1a085f627cb1a1416061703068d82c6c2e361f1b048582c2c3e16088b052d820ac1b56086b0fad82aadc3f209b90b22be614103e8aa90f89a85a584a2e359614882f4bf30bb4512937820ec137616d12908877ec17f61ddb0bed82a1c48560859352785c13830b1fff05dca88654972aa851ea485d2c3e960b0b0f858306c2e36c6850fef85ab5360a8684e342df24589f18685840087974122a0b150aefbfa44183daa858400879743ffebc85048a82c543fbe16ad4d828577c183efaf90fb76f21789f20b033e488346c1636171b0f8d8226c12160b0b0f858222c15160a4b063585fac1b561f4b0fad82aac17d60c8b04dcb3c15810aacf90f46bc2e5f0d20aaee042c5e943ffe0b1f04f7a2aa4164a0d8d415482b939e0bb451041d8281c1a0e9b050fff831bc3ffe80b9448285efdaab20b0d5c0c66c1759f2f8b8f582c257415a61e6305b1824dc181e1f5f069f8313d89f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x17ff712a87e3ddc121ebf040885e943f4a09453785ae813c2ab1fff6f2a82f5c3dee082f05efa0e53bcab17a5472abb9562d9e1f2f2b89b3c531cab0c017d2a85d0412ee0a0f712abb8242eeeb8f970ac7e9563ffea2550aff87f7c107ee25505c7ac955e4ab17354da46c9563ffebd59040882afbc4ab17f15bca689561802cc5506a087d5c1a6eac557704a176415adac55d02a82a5b98ab0c0104aebd6542f4af795622ab91561a7e5883498a71157f0aaee090adf7e1562f4a9315045cbb82419dde8558bd287ffc2c221f170f4b85f5c186e9055849b9824d2629a0558bd287ffd6f2a1f5704bb85b3c17be1fdf051f834fcb1068014fbcac5cd5f9b1b795a650830042f4a095d0fffbe6541172d39505f485fa41b2e16b70667820bc145e0d2f0457a7723a72b1def0fffaf65417ae1ef741cac5f7d46b21f7edecac7ffc13de1db7042b8300412bac5957acac5c543e2a1e9f0b9fb43a42e6af508e2cafb825f9b20ceefccac7ffd9e2ab19544ca8290c146e17f77b8a6265706ca0b0368ca6c65619fecb14e8cac3005432a1741478a686562f4a1fa504ae82b4c3ffea895045e87ccc2c6e09ff2111bb8243f0a7c910f5fbe1a41636171b0b8f82c2c3e16172b0495a4a543d1a9715060887ae5992a2c65146064a563f4a0815060a87a341822cc950aed8776c3bf616d90b4cb1253992b0c014264826ec107617fb046385b65c6c22b00e24ac576c3bb616bb0568821443bde09d97b806a25610a617a50fffa82543fae1ff3770487e153b89a095860085e943fe6ee090fc285a0d4e8a0ad706a0b4b639e2b092f4b1463c563feeeb14fb8ac58fc17fef7e50f7f65c5618021fa50ff2a45a410761fdb0bfd8231cf936f4c0f58afb825f9b21776e58ac7ffc17ae1ef70fbf85bfd262bdd150b7b82f7c2fbe0aff7704bf5942f49dd158400a9454130208b7056782cbddc121ecf42ec8783d79f2a8e4d28ac797419a6e81505ee8218c18c60a630b31878dc101e08df059f82b75c22aee0904df784562f4a1fa50ff9b65a42c5a086d0b568213c16fe1f850f298296c3cb60d5b048587c2c15161e0b05a5826ac1036179b06a592dec7a920a6135e1a07a415d21eb92650b0855782a0b03356e708579b02ec150581af05617dea4a95c8287c7bd82b170d063f9f2ddad22a4150f8f859c549526d6128ff6905768a2083b04dd87dec3f0e08a7629482b43d02b0801400a822041502175777048335c10a617a50ff9bf895eb4980158f2eb9f942bba1df70b1fbdf942f1eee0942ec85afbefcbee090b5faa3943f5ae0e8f3f2f0f9410ee169f0f4fa0d95a7ca17f1770485e941b3ef8f90ff985a0c3f0a8e44e9f2c223ddc120d9f0436b356387cbede50b9ab3925dc1216150541a3d93dbcb08010444b87943d0209d10ae8879dc2c020b0105bba0d9533ca17370436ad745c2b199e58f2ca279412160d1b3e48627963d160a4b48f2858b54dd191e58fb098e8bc3cb17a56f72858542dbef8f90ff9b9493bdcb) (ReplayFast.packedGroup 4 0xb0b06d582ba43f4ae3190f5ca5d1418221f9f0b22a92e544329b0505b7a92a43fddac35ed5287e953302086d0b5687c3c3f3e16450fd287ae41822a4b9510ca6c1416de1fef1d5fa92a3906b17a55aaa858b5206a1e97772a640d618020c890fffb37541a821611058885c4411921f570feb828dc2c6e0d37059bb88e577b217a50fd2821b42d5a0a970aeb87fcc3f0a16833e4882c6c3e36b16905858222c14c2082b06d582aac15d21e8d70fc826e42c8aa5914f6a8295b9bab0c01064485e943ffeaed50be8820c43e2e09770afb85fdc141eeed5043685ab43e6e0af70fc285e94961e1fa541b282c0cf922b169053087ae42c8ac1b104db67b57bb320800f76afb8242eedaed58bd2adb5419fe418b658a6db562f4a1fff7d6a820fc3c7e173f1493a4c53f5ab17a50fffbdd5515aa1fa30aff96b7d26298ad58fffb33543dfe1dff0fef87ffde4aa0abf265085e943ffe08530ff993cd43ffe8064e66ac5e95c8aa17a5482a85e9589aa0cdf33b9a4c5389abdf55770485e9591aa93150adf8313c3f5abd64e46ac5e943e7208b9067787e9415d21e8d060885fbc99420caf567cbc2e3beab17a50436bb8242d7e15bf3449b8793eeab095d056987ffc3e7a0a4305a187d0c186e0a3f0bff827fd96aa086d46aaa14e396ab17a50fc79bc2d06ca0b03770485e943f4a1ebf0ff987e15f0d20c110f5c85c7c188ad1b10b376355610da0a830f5f6d55612bae85570aa822f4197a0a430b1b87fdc147e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab70ba7830bc3c5e172f2000a4c539a6b08890bd287ffdb26a1ed10bc48225c196e09f705fb8303cedba9314ec9ac222419a61fff641a82d14118a0957063b8233c193e0a9f062f8297c3cbe095f0baf87d7d5c6aee0904cf6b8d62e6a85d90f87a98d42f4a1ff3751a9f2455869a6358fd282f943fca37210fbd820eda4a2d504f51ac7e941636) (ReplayFast.packedGroup 0 0x2f4a1fff669a85ba4132e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 113, 121, 145, 169, 174, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h85, h90, h113, h121, h145, h169, h174, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b87 b90 b103
