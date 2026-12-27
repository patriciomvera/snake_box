import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 8247209713667)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44532435656719) (leaf 44532435656713))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 88520417992841))) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 31338833174565) (.fork (leaf 31338833174537) (leaf 31338833158153)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933703852103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 48933703852101)) (.fork (leaf 44535120437257) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 130305886871749) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232238784527)) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48933972287513) (leaf 103972048137830297584173080))) (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 61030211084387))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227361) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506033)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xaa28fff3018a13381d140770078f81e690f380f3ebe43049e42a8a3ffcc04c88e7025303a181dbe0781478381e1af90c12790aa2865047ff97f1914d605360537014e00e980e9b077781e440f9007c903e703e7d0fa207d203ea03ea8094404a4273003e5d1f5c867a050f13d340aa2dfec2ffca29680a5c0a5f07bf21ed913340b7e2a5022ad8a3420eca677c1019481641545bfba8aaf04cd17f31157e5fee076522ce88c4485b4a93152cc42da2759843b010e410d60eca44cd02df814d454a0428883d6980c8988c4371026fca6123dfabfb688779301099a2fe622afcbf9e88cb0288866f91eb4dfc9461d096352b5c64561d948b7e277c4983ad64a16d014d552826b30be64431248bdafcaa16d0bf848744bef90fff2fdca1d401d5c875903ae17ee8be403a9a16f61d7a1ffe5fac477b01e090f080f0e02df015451df486112f40b4b30143e3afe0aa28fff2fce97e990c625f210ff30fff2fcf83fbc0fbc5f2007e7a2dd87fb42df81ffd7caa1ffe0c2a03f001ff00ff0df2003f4a2dec7fdc2efd0ca28fff2f9497dfd0be205f20615032fc0cc0075a078501f800ff807f844cd17c800fd2cfa16d71a8c8d0cf4d82abefa8799be3d5f7a479383cfef8dc3ffcbee08ef603c121e101e1c099a2f9003be9b6e01e261ffe5f5c07f781fe40ff40eae03ef03ef8bec40ed66f9003ffcb46a84411f9f055147ff8287cbd0286112db78fcf82a8b7cf8be8c5f5547e301d99143f7c560aa28bbf4328b7ca90c620c6a0635832f81fee0edb450f97a050c220fd66d0c5a168200a209c0ea00eba2d53a18441d4cdba70ebd04016f9ba209c0ea05aa7430896e1475341545be688fc6be43055145dfb7ca917cc063107fb82878bd0286112dc28fd68a1f5f1582a8a3ffc110c074203a201d590eb00eb7050f5f1582a8a287af51c15451fcc0a1ebe350f3ab1690fff075581e000fe08feb2f86a3cbc0fb80fbb03f903fa8bd028611b70704006f83a20681e4c5b672dd40794af7823eac1f8e56ae03f521ff90cf4099a05bf029a8ad3485514308901910dc4530903e3214b8a932186f5f11a10e410d664520800dee4440b03a681d3e0eaf2f40a18440ea48ebb433d02deeb57c2ef90ca0deb342f301858185c0f0607d301f840bc20bc704cd17ad11ff4867a05bf029a8ac7a8abb2f6722ce86be63b5e0aa28611062f236991b4e86d446d5a33dc19f4067e03409019119ec069006c5834bc1a6e0d17037106720a6120f8a429709b5c44b48512a7555b740fd15eac477701f281f2c5e81430896de03e657a890afc5ea52f51a2ef915940bc6bd1f0400420601846f40d7a710ef4077c42df01e210cf55abeb7125e956f4b01f60b3c485b9291f5e93b6d75e8143ec23f290cf40b7b2b685a2a83ec23f290cf405b92f4301d9913360a6a1c97569aa73a02ce813340a6a25e04d2f8200a24f91ffe5d742eba979c911dc08ef04ab0255c0f048f0a078781e2514d56d4a1ffe5e6943c803c981e5e079a43ce03cf8b6cf6e06127c8bbf4328a3ffc18ac4e742f1aa17c00be20cbf033001d601e0e0bd605ed819700ff0876c6f1c96b3d0fd285b4059d050f4b2c85a1647b33551c0cf44df643d4a1b8814d4099a2691014400dc206f1039081c980e5c1da3459f018505b16b33e67a613cc89d0c16f89f428ffb433d5b0d87ff978640ff4075603c081f401f7c07f0076b370ac0aa28fff273a03f3dad928b3a055382aac155c0aaf0b39b375c0db086da467b819f80d340cfbb229093e4328b77ad170e0b8a033081d501dfc0fbb07f581da9bc1485b42d67a15fadc1c15459ce859e642bf02ce8287a0fee433d166391c9c872846df01b8813340a6a072501ba49ab28432269d9551cbbe4852e1c2d0f87a73a0b85c6480159f25420235d0895383a093cddda44a583bb80ef40786075f21e210cf434d62eef95ad43be415f814d4099a043b13c9e4c2c2efd0ca2dd7e2ec2976350afc5d8e433d177350c680c6a065f029aa6f9c15459ce85dbe4557059cdb2c886d8436d23b2d19ee067e059d01a681acc0cfbb49b4e742ed923b2d167417b12aa383d6d0f4885100535026685802b062bb540ece04cd029a80aa2cefb24c3214ba454539d0167417b12aa39769014d5767e1e9487ae4288029a8133559fe10ec5d916cc5242550dc40de7437b21c840e4c0e6b06df037281c9c0e76a01d4df4437113c966acc3ebecc4c2efd0ca2dae26d70a31a818d60cbe2db50ffe874d03a7c1d6e4bb243a022ce8ad441d4a0b685d7a475b816fad67d75d90afc5acf45bf0ffe82df5ae18465dd6f8200a24f90824095a07455ada8200a24f90aa28fff273a1731919d40aae0557859cd0db086da467b819f80d340d6606bf833ec1b1c5d3644150239c12ac095703a101dc00f048f0a078781e2513365d4c42da02dec7cad6b86ba7a0efa6d0a210c8915a419f0bf1813b913bc8eea533e81dd91dced8c80288da428ce405f8c09dc89de4773b63200a22e0c29ce85cef42bf14e9c7cac85b42e80a266cba505d2303c403aec1f5e0feeb3130651465f819800eb00f07b2c95d1e474d03a7c0ea80eb7b77b06516e8c174550cbc0cbe03c3596483bd03e581f7764c2ba228eee077f06d127a7424f90ca2dd082c9822e1c0b880b8b065d032ee96bc29a8339004ee44ef25f88b19018a5580f0fff03fc01fe80eac078103e803ef80fe00ff64266029a81ffe589f4ce41283809dcbe7f0bf1505787ff973900ff007fa03ab01e040f3407d007df01fc0b6d83f3e58965cd9474d03a7c0ea80758075b83aed0ea48b7b2d94da2a85dfb734d0be20f0703f4b69007fdd732cb99a85b42d70b6b6416f76c1ab47287e4b5c50eee03bd03bf80f0c5b800ef9040047ff972a9102e08e7077701de81dfc0781478381e1813365cb82dc2877c82a8a15f89e9e87886e0aa16d00cf40a5a2af6a2ad80a5c0a5f0775b46843ba41005127c8fff2e4ba20a812ae077003c123c2813365c9842bf14b310f1285b4033d15c0573521bc6b70a3bea177e865147ff971b10be20cbf033001e7017ac0bdb03fc2266cb90c07e947fda2dec08833e860afc52cc47fda16d00cf45c7f452d5c2aae152154518ac052e052f83e2d1ef4dc6d46df01b781bce275716a3b29280de48dc7072f01852ae9c192aaefc24f90ca28fff2e2e22e1c0b880b8b079783eec0fe08cba065d8266cb706857e296c52cc87ff970a914b45c564793170943cd570bd133638542e1996b85b69085b42d26024f90aa286516e1f214e814ec07d607d7a19e80a5c0a5f07bfa3db9a356275703252004acc4a19e8b21454b2455d970dd11bc503a6370ad58037101bc5968c15f8b6305b6543eb5b7887ff81fe80eac07d0b71d057eb6df0fff2e11a3c980f34879c2db396e143ca5707d0ef40f9603f15be3add2819451ffe5c15433001fe11ff6899b033d029a9b01d6e90b82284ce03a25b7587ff939d0b7c68e9a03c801f281f2c07d043eb03ebdb6b6899b2dd336ea80cf405b405350d5790a22051207ada1e9194e08581057f82c186b3096701ad001a691a6e8f9b467b819f81b1606cc036a0d368667cc8bd48688f5980e5086020607a1b89f3a43ffcb7be07fa03ab5b9084cd96f5915940f2603f203f2db6b6867a02da385885dfa1945b78a8c6a079f03f1817ae05ee07ff36d6d0cf405b425b5b6e1414d427574818d5df820036edd08140816075db6d6d0cf405b418dc2b560362206e20378829a9afdd6eb91f94867a05bf0b56054ea0a6a13ab8e4ba803539d0b75453e02d5cdb9182bf16e990f428a6ab6ed5ae242da5b5b8200212791ffe081702060252c1dbe0eee03bd01e050f0c07886dada266c0cf405b416ac08c1c68f229b3930d079a03ef03ef8ad928ff66dada29aadb443ffc1f7c87e22dbd87d982df01106d1543facb6fc3f3aad5c1e520b704e61b4550754077f01f3adb942b280ea20ef7b63107ca2d218faf85bdda368793d8b482df0b4f6d1543ffc0f016ba20cf4bd021ffe078203e816bd87fb416e2cf1419e816f7685e0b6968da9ce8057ea74f0bbf6d71a19e816f65b5c45f308005b454cf6c0e695aeab4870fff2d9ba15f8b67a5b50447381e09a5985b3e1d7f099a05bf382787ff96d211ddc0efe03c0a3c1c0f0c34d69cbf0fff2c5a16d000ff007fa03e803ef80fe15b26b59ecbb6459d5abc820023ffc0812074203ab23aded63c3ffcb650874203a203a681d3e075403ab21d601d6e0752475da19e816f75ad69cc21d02127c8fff2d7a962d0b5c2db1c44ab81e090f12867a05bd826697a043ffcb62e8fbe43f101f92d75c2efd0ca28fff2d85218640c3407f847fda19e81334d23a464686e143714df687ff96c141fdc0ff647d7dae38328a3ffcb5f4865e03fd219e816f65a2a453508c8dadf880061ffe5ae92d2181f4014d56b9a1ffe08e7077703bf80f028f0703c301df10f108b7b9cbf0fcb45bdd9cc87ff81fc1b4863fba1ffe5a3707fb2b636cc4d6732cf343ffc1f9e87d903f483f381df40fd6b591075ab54f0fff03c003eec0fe08fe607f583fb90ed4dacf5f2b5a43ad6381f640fd20fce079501d4ad6456ae643ad6ae6cf154b30b5804bc103a012f080ed45ab99cbf0551450f82ce897644e74043b11da66c5416d0b56c85b91f5d143e2d5881df00fd00752b5514e742d5523abcb55688cb059d45559f2b0ed79a6b0ae280b73661a0802893e47ff82098104e088604470223c089204ac074303a6c1d5c875903ae03ae8b52a85b90ebd0551450f16a19b512857e059d01d790e82867a04cd829a8b4aae0521d4cda146cef075ead3f03a99b454da81433d075e83af2c21008821d060afc075e433d026689ce80a6a2d38a672110ec120003a0a1d210a22e0a69ce85a6e6d2e48fda73a169819a76143d2aa38c118b4b82e1719200567ca4ce0c5f4311017442cd539d00e82da5c2d2a5a5882a8a14b81d2ecef49ebb4e74249e83a390a24e0a22ce686d8436d233dc0cfc069a06b30363ac4fc1d441dee0f9607dd81f901f968ece433d0266eaf742deecf341530915e3b9a127c8b7b2d1ca25680eb40eba2cef5a2aad17168c2cb242dfcadf768aa1ffe07f803fd01fc0b4283f3e1fcc0febb3cd0fff03e823e9c0fad67b2177e865147ff9685118d40c6b065f03ae81e1e0bd702f701fe9b4368ac72526b303ad0c14b4c18ad3e2e0cf44a4d9bed075e03c459898200a24f91ffe5a0c44478112409584f651d5d0fff2d0481e0acf4c1005127ccfca4477811e412ac59f842b0015840f12cf5d680382efd9eba86e2038d01cb27e1d67d90cf41e260f12ad85437101ce4b3d08aef115cab0651cae86e01c970eee03c801f2acf341f42804c2bbc9fa01622b3c48fce67e533db6cc7567750f98cfca47d7a29aab7dc2668b3a62d5818dc21b880de25989433d029a8a94acb66637086e2038d01c840e4c072c2042d9898200a2efd1ffe0acf02b4015a41f2c0fbb07df2207c082205ec05ef01f6513344e742cc9337855ab031b8421901b881bbc06f106fd837fc1c2c0e1b038801c680e580e6b27aba2c390cf40a6a060d8cc506878b04607272393d1b7c06e00398837bc86ca560621bc2567d0d24d5d00cc5b3fd40cfc09aa2213233ee026c3b397d3a84410563165f849f21945170e05c49edf0ac766070ffe07e583feecb9539d01faed9794b39a1b690cfc0cfb06c705ea8a598076e459d043c23b2d65d80edc86117c274e74059d0523c10ed362a1334596e42bf0b562c9d43f5d287c5964296a01db90c2208762b56ac87d14b53a6e0aa2ce74067502a9c15560aae0557859cd9bae06d8436d233dc0cfc069a06b3035fc19f60d8e2c9803fec1ffc0fcb2ca116511133617d82ca41627c7ebd65180882fa0e157e4f55b26f076e56c7d914862d8266890ead93903b722ce86c140fd760ca4fcaac9a8e1210a2217e31ed50432058303f5d3eea8abf7d070bbf4328b644d0c300619030d030d82fb059244ce402668691c1fa62fc63e7f24568277909dc8f6647c5a3de9135409be2c64015300f52851002a084c8c4fbc66f244542efd0ca2d8f745f3031a80c6c590544cd829a84002873446df01b784eaf294e1db68a6a1000a1cd11b7c0e1e0bec066f066141fa45f3f81ed1137c349c1f1d17d82c633637c45703e5e125b922b413bc84ee533d16320b1c258e30c5403b3d1d9c07644763b5bfd35cabe029ce856ca9a77099b0c52d67f8a4d939d06912d89f512a0f9fc13bc84ee5f2f02da81674267a2c64062a0acfe8ab704cd8cc0d1d9c076443b421b880c955ae60800ce63177d040045df362dd133419c82c4fa89507cfe09de427725f8c1674267a2b3fb398cc54426681ffe05b690eb040145dfa3ffc105604d204d30269c09a80e8b03b881e480f320f36479d81e80103c041005ed02f7cb1368b7e0f454e740ce4013b97cff529eb1328a6a0f45201803d121545b1228a1a050f959fd13361d86b0ae0f2a4308962211334162f20328386c0e2154c618ac4e742c3081d8573f0899b2aee214480a220f1643c63619515fe058105830d6612ce02c62434d234d92ce606e2067b833e80e5c0e6b06c581b300d940614064fa327918dc0c86117d50c5a73a048002f9419c865934e74059d05ec410ec4d3b249e81e311e2c899a028855dc82bf137d10dc40dde03788386c0e20071a0735826680aa2d5dc574e82ad8157657df42191610514be052e078dafe1c78f424f90aa2ce742c0481e310a22051003b0a3c596108b3141a1e239391c9e8dbe0370037d81cde0def070396078b0480f1e4294a12300928095b614ba2abeac8424f99ce8419f0b3995640a5ac256e127c8651460d85f6118b40c9f46c5a363919ee067e069f81a7809e0580b078da31e8147c86624483574382a8a14f16a2c27f8affc89e62c02011043b0c315811960a264384a371c0e52d0f29ce80f16428901d856108b3141a1e239391c9e8dbe0370039bc1bde0e072bf183c79137e1a472bf39574094dc159f0b39c1c183160316cab9c88cea8d9093e4294a1230af652a160b2033141a1e239391c9e872946df01b801b8e0e6f070381c700e600709219c15eac1e2c8510028901e310ec2d5d4243aa15451274893b424415ec81e3c8a8e04df8691c148ed7b80513a61dd1a9699bc467f8cfea73a0b74c9fea16730acf939560e0c24f90ca2d5d202460198912b686202f070fff062b02798aee289fe05132232caf3a064e6b8da32181676893a4244578082a8a3ffc9ce82093460d8193090ea852a078f22a38137e5782049d2fb280910578b082d087dc2db43ffc9ce80b3b435ca33dc1b1606d80c3aa59ce7e243ffc9ce93fde0d7286ba46bb233dc19f4067e067b01a900d520d8b06a7034dc916017d81f5bb59883c6214440ec2849e449f215450ca08651673a024e91276847a2ba00327d147e0c1b078da14f05ba64ff52b50859cc2b3e05586ba803c79aba4048c03312256d198c04ae0d9e0cb6824f224f90aa286504328b39d00a900a8f065b212a5198c04ae03312256d0c5204645f430651463705068ae548c1b2b9a03c6d33728c7a0232019890c52be86664086a646a72855519ee0cfa0433033d81b160d36915b0588464f2b610ae4285160487b3dc116560b2a5f430651478da66e518f4046424e5866282a8b39d00c9c8c9f451f8321818360f1b4be50297c6592893a5f6501220926a91916b84a26fe79ac1b610db48cf7033f01a680d4c0cfb06a53eb78200b5bf849f44256b3fc23b811dee0aa48741b7a0802893e47ff95b65111c088f0224812b01d5c867a04cd0c6ed608c06e2039607eb180ce8bbf4328b5b74adbe0bea463b82b780bfc066242c733d98737c19450ce55b6a177e8578060b85998338859a8328a3ffcada2867a033c033b80fa04f540cc556cfad99099a59d1232344cd0cbb036f43ffc0fa15b169f21539e1ffe4e7407e7b4b2d0e9d4025464686e1437221b881b940739072d0874d5ac422b90535407685dfa39ac3f0ca642193d4df4437101c680e4207260396408585352c6a82dc56a2a73a03f5d291e0b3a043b02668578885b424ba33c9d0ac32b369ed13f2a1ab686ae467b819f819ec0d8b069ba24c85df21941a900d67f45e7817a018cc0c67032b03ad81e1605e202f20329819543e41076d35a1ca92e1faa0afc0b3a273a0184410ec4efb10079359d97c41001177cd6432b1f22b2815960566056703a780ef20f2703e403efc080a040805e302f280aa28a1e2b3401d99558054b00fb108cb2a5f015459ce807d8527d0184410ec058446b32359d0d688d6b4f8fa33dc19f4067e034081a180d200698036c034281a5e0d4e034501ab80da80d3a0acf859cc11ac88d743182b2cc592e853059cb4e74026703c7c1e4c5497a7c1143e0200a2efda94055ed4567815a00ad2056a02fa03a7c0ef407e1040f810440bd80bde2afeb01610dc406f106fd837fc1c360710038d01c98ac428b3aabdd07d95fcd22c3908640c1b273a011041d9cb43c598a0c1181c9c8e4f4395236f80dc00dca0398839bc1bde071c071710d94ac0c43784acfb5742b02d0e3c49f41eb90ca2ac0c1a45ad2390cc48a0f1a4d8564aafc01f659bc2844118a88ecea73a015f8abdc88cb0bd881eb980b0d461437101ba42214e16076741005177ed4c0426902698134e04d403a203b7c1e74081e020802f6817bf577218ac0e5b039a2087a02c21b880dd206f1070d81c400e5c0e6bab870c1b4127064a193d0c8f054d852a83492525cbf7c306c2fb08c9e46c5a363d190c0cf7067f81a681ab60d4baabb554f42bf1555dab788441049d3554449dc1d855d3a33141a1e354c41c9c8e4f46df01b801cde0def07039561490eace5502a8b39d0ab4e8aaf0b39b0aa614bc1279127c8551673a1564012b684b82158156181e3cca6e03c635214137e0a8e027721a6919ee06900acf812a50ab0853e83834e742ac5a567d9fea55291e374e74214bb0aa485ae42f01e3d054e3def0651673a0306c2fb08c5b064f2327d1b1686c646c72363d0d908c86067b833e80cfc0cff034081a681a7e0d5b035501a480d3c06da06a581a002b3e19bc032503c79aaba078c427806f200cc48c7a2a9f03c6d83323c5a0aa289bf05470149109d8c8a20ab155554220d552849d224edaaa2319d0ec31c931fa453d7a73a03ca9aa780761459d05ec40f188442a8c14e74295d2567d0d2086924693a33dc0cfc068191570544031009f7862b018440c28162f064f2327d190c55202a98954a108654f62127c855142970297c1e3c8f1b61580256d120d09669ce848fd2a57139d0927a0f16653b24e19a1e412790aa286504328a3ffc9ce80b372a520ba7468788e4e4727a1ca50e548dbe03700371c1b940e6f0703837681c5c43381a2081e316c38869a469b234dd19ee0cfa033f036281b1606d806dd81a800d5c06d40b398d8780ac88546067301989198c0c7a0334032d91e3689f7062583c590ce0853c284b225d82e841001093c855145df339d0154e0aab062d859cd9bae06d8436ca1b6919ee0cfa033f01a101a36069a0687033ec1b1c04ee44ef353107fca48a0441b8206d109e09c70234217a512be09ae9ccf0400424f211d011d52282a96c5497a95f2307118c10161457206e207359019da91e7eb280b086e2037089d5e9e6415f8a95e86117bcf4efba7cb1673436c3067c19ee069a06b3013b913bcc8cb9e9327579df70b070583121d51d5f3d4a0f2207c92a4b952641d949b4427a6ce17846593becfb1d0161332e06e20396039ac80ce9fac515c82efd4ace86480737a2fa91b7c0bff072702c3916b62eee1ab686ae467b819f819ecfa16a8e0843203d1015451f9407a1075d83f2c0ffc0a1e2a3a129e83b74232ca8e2148f9d37057e8e3707a22a3683f2e9e6c15faa31415459ce80aa60acfa1a451a4c8cfa067f835181a7c4dce9bc322229ce80bbe6a2621798179c0eaf078303ce80fc20ff702f082f1c1ff48551563501fa1929c0a1e03089361ca7983b5ea7ba4d360200a1545177ed40544158133809a409a604d381d101dbe0f2705ed02f7c0ec28a1f2a1121e89127cb15156312d0f15d3a1b11037101ca90de20dca049d238b8a850095b42a7025f8284424f90954206f02b221530153c93e20ca28c56079522ce80f449b11202c32928687886e207272184410ec06f10397036f80c28093a47378327d193caf9f0de40c9000cc4959f0663031e85bf83c6e0802855145dfb4f9515940acf02b4015a41d3e077a079303b39143e53e603eca2ce8608c1b111a1e239391c9e8dbe0370039bc0e3853b629e103d290c220876269dd2ba82bf4de1a9f108abd0ab2824a127c84aa448b0400440d14e9c3ca534d80802d3ce440f01e89a78810434fd1a7c592bde86e2048d0724c1bbc3f41121f53ca58f1148f57814d25460db9e98200a2efd0ad0056907e5a1185a45c1724a5a4177a0ca2d3bd431481989172f393a127c85994597a1190483e095b422b0b1b82a8a2abc2b3e86904349233dc0cfc0da606c705ea818bec7a10c610bbe43d401ea82f4c1001177c8fff026702678133e04d0074383a281dbc077003c803c981e5e079a479b81e700f3c0f3e040781e850cf4061102a8a50f8a7108aae0b39a1b6119ee069a5897099a02a8a29a8a6748abb05bf14d710aac052e03c734ded167435f30ec14d220795b4dd95ab027577c890760443b0276d1a6e8d3a433f01a040d1406d406b58235d11ac8c5f431821128115c0622061b94c11123c5309437101ca00e720e7f26b7533e9625b4ced0d348d37469d22ce810ec0cf7033f01a049a440690034501ab80da80d6b0795a567c11ae88d6462fa18c108942e38045701888186e078a6982214401e2e94a8084911e19a5c0760a99c0f7a03b0415451674087604eda1a691a6e8d3a467b819f80d020690036c01a280d5c06d406b58567c11ae88d6462fa18c1089408ae0311030dc16fc52fb42a9014b80f1cd304448f14c250dc40dea037e01c040e080e2b039401ce47c74855902a603c5d09e41aa825ed0e16038801c840e4c0e6b9e5d093e42c322c2d15ac0574198a0c118166c90975abf093e571c14b780f14d2e6294ea15910dc40714471521b840de20dbe03700379c0e000e0e0703827e909e4d27976d9049e42a8a29dc0a82226442ac2257c12f412a60aa2865042a3015610ccc251d196d05b41beb8bb782eb02468d315387253d4158669b439390e508dbe03710379c0de32e261196e7e20aa28fff28e903b59287a0b3a25dc01ec514d4528a42ab14ae81e9e85102958a150414be3dde8ac010f027062362d1b1c8cf7033f01a200d24b82a0aa28fff2947021d89b14852e052f816d00f888f77694ea1b881c2c0710039081c981cd64f2e694c82b1e6ea437a81c56073926ed3a1d870b01c400e420726073593cb9158e2d6267990192870ba56760aa28fff02a6014b83e254a210b69150aa4aa855c055f02b18158e2d624737a1ce10e728dbe037001b881c0c0e0f0370d275846b2235d115c044aa4bb0fff26ea210c88ac63240170b923f41e9e959f046b2235d115c044a292ea36991b4e86d4467b833e80cfc069806c5834bc1a6eb18608028630462fa30dc0c4404fe450ba20fa79b5494109880ab702af0158a821c12790aa286504328a3ffc8a84887622b18c9005c2e48fd07a7a567c11ac88d742880b88c115c044a28ef13751a3ce493f07ed347f4a41c8a7702a0815101eeea53b16eb2317d0d348d37469d2188819ee067e0340835680d620d8b036801ab81ad64f2d42ac2194812f40a974627214880c0452110d9d219890dc4073846ff81b809e700e0f142f0c8e281026dfcfc342efd0ca28564438a238a91c568dbe037001b881c1c0e56073781cf81c0e0e6b2810140912b3c15450ca08fff02a3015300f88ade1528181a691a6e8d3a467b819f80d0206b1035701b501ad6055843182317d0ccd3cb61afe86c04361233dc19f40cff034c0362c1a5f01061ffe0b6a07ed340710dc40dea071581ce41cf40e7f2824a15668474232c7cac85b4053514629a3922d620266146a68e0439bd0e728e7646df01b881b940ddf037081bda82c546c4127c855147ff814b814be07c447bba9d5c2058a2440371037a812b68a9aa343055147ff814b814be07c447bba1928123d465e0aa28fff056302ad80a5c0a5f03e223ddd177e864a048f1465c4eae093a6692a377d3fae8c1648190bbf436f236fd3fa08dbe0370017a81bbe0734070f93d2d09388a3a41e70fff2844a2c1815fe0581026614579158c0ab60288814480f628f4f5acc259c00d348d36469ba1a7119ee0cfa033f033fc1b1606cc036501ab80da806c228b083f6916d434ca0868922f57acc4a4243010303d4eae8c863fa10b3f07ff942a45b5d45695ac4873954f1b79787ff942cca2080fda683c224f9177e8651436f236fd0dc28dc64372236f80dc006e206e3837281bac0e06038a01cd01bee0e3f072581cc80e020739039103968668ca567459f144b108d808a604ada24680bac144408b70261d17d4866242ac81539d48c2efd0ca28fff0238a4c7d115c0461025701ec509e4511807a7aeccc13f485644310030fc0cc48bea4673cf30824f215456b309670034d234d91a6e8cf7067d019f80d2006a206c581b280da804a95a650152421a23d660a0d0fff2831142d50dbc8dbf4370a1b911b7c06e00371037281bac0dee038881c501c6e0e5f039a039dc1bee0dfe0707839f80e020e5a19a3221e8a18407b1686c94190263e8f4f42e70241c6b30896f434d2156419ee3b3146c581b32864c24f91ffe08a7045303d3d12b6b598434d233dc1b1606cc2864819390c780c7e0dd9a0628643095549e968beb0868922f57acc303e177e84612858811c5743805644453013c47662a4c142842305ca0aa13a64eae2c359ffb0de75bc38dea849f219450ab2054e054f0256d0cc485cea08b05515acc259c00d348d36467b833e80d200d8b035001b281b5c149f284b229f80a780c76117d0f59a479415450ca0855842a5032d91876062e4c8b10d1849f219450ac8854e054f501f8266142115ac4873954f1a00f87ff9412094e00f4f4453941e991facd2842190e83283bc6720a0e6275728032cb1c1bac904b6bf70fff036f21b851b7c06e206eb038180e0204715d99811840f6284f21f39929c84fd44c7d7666ee361cde8739473b236f80dc40dca06ef81b840dec2757571927579fdb07c443d8a1928123c054c282689d5c448820315016247786dfa7f410dc00e1f301d502036750fff0289129c07a7c18f041eb3d2e1ffe0b3a2696a3fd91ffe4dda46f3a1bd11bd486f646df01b800dc40dca07030383c1cfc072c073b021d88ac62e1707a7a235911ae88ae022502efd0ca2ce5e6810137f00cc48bea431031cd86474ff384ada19890b9c953e1ffe0e6b12a7323d0916a07c447bba92854a060d365fd4033e832fa0d0a9c21065142e882ed90b920b9791a10fff27f90ff68bc5a2b98200a11c911cccffd445f0379d082c8dbe021033238200a24f908e488e64230022f8af3cf9981676cb7a0d20a26f0d250bab9bf74fe316b113fb90ac13f729fab3f6e0802893e42a8a3ffc9bb42d47049d224ed1eee8a5b9fad0e6f439ca36f80dc40719037081cb1a3dc29a893b02d8564e501b881bd47f263fee1f12158e056016c2a1b881bd5376a0e328e3646df0371c1cac07364acf4fc044cd03ebd0cf40a6a1cd4ad8584d5bef282c4a162115bc87129f484fb242b00cc0d0dc406e1038d01c840e4c072c073588b045a888fee9ed54fa5449f2194581088b8702ef239390e508dbe037101b781cac071a68f70fee912f0ac7033d03fba44442efd0ca28fff030c018640c340cbf033002f5817b607f867c7a42550de886e0071f82bbcb32c16726eb431589f0c85610535137d96c1406e2038d01cba525d3e049f04867a195a4df6a6f4b2b2849f21b791b7e86e146df01b800dc40ddf071b838fc1bd4093a449db3dc012b684c004bf059a995b093e85dba2b1c5db439391b7c06de46472d46059f4f5984cd0b561191c36f871bc26689ec430469ebd100d439c21b801c7e05d168f90651439401ce491ea4cb2177e8aef65bb071a039743da82191f75839ca52f5191d2ec9167439de0e813e561d7d2757930b06111f2f4eaf345f0c9f5070cf3c836c21b650db48cf7067d019f80d34069906c70277909dc97e2270b09ca85dfa315817d49b7e0c290401442d04e9842d041682a8a2a9c421859ce120c054299290bbf432420a8848f3e35820021941196ca624462302b5e47e53a6d0cf53bee9ce806e10374837780de20dfb06ff838581c3607100396039ac0aa2cef807cb86c44881cae9d0291014b86878b04607272393d0e548dbe0370037281bec0700073781cf81bde0e07038e01cc00e780e2e210a2567d0d24916a809b4064662093bd2776c2ce89a444eed6032224780dc40e16038801c840e4c0e6b7c6b040145dfa194518ac40644da201b881bbc06f1070b0386c0e420726039601cb81cce0e6b051582cf86f5e4eaf275d294a89d848e4e4727a36f80dc00e6f06f781cf04ace866245cd083d40c28932943240182894caa162424a020ec4b7c24f90bbc8bbb45cd025a80938cc9405af21fc849f219459d38095b52b3a19891bce8dbe0727017790cd93aa608028ba6048d0e0a90b62841e7c49040145dfa19450bbc8bbb433484ca50c9c8bfb05af028fc7054841e121f2c7e127d093e47fd01e201fae87f607d702ce89a444d3b18dc2b560662806e2037881c840e4c05d1273d089a4557a4acd592001570201acca04acf81ce10b9808d643700256d115c0df776690401459f024780938ac19420f498787ff817001d540eff03cc03e781f6e0fba07efa1fc40fe84e4d273007e682002206d113c084f08d109ae026b22c384cdbe5782dc4e5084cd487586f3a37a90dec8dbe0371037280e68072c073b256787ff810e8337885b64c380cf684cd08dc24444188058d415450afc099a270f01da5143e0b3a02dd134880fec8a6a033d01005127c8bbf42e887d8d3622257a6713b38c52112041e041d820fc17ee382a6254ad5f85dfa174480c8a307037102fa90e4207260324015f0bc1410053ec6cbe4603222be8085806e2039081c9a027538649c30900d439caa78d5c6c2df83fb4a75e53d49d5dcf4c1001177c885604e3816110bf417a60800cdfa093d079907ddce079fd10c565603c08d6571f08d7849f22efd0ca28b8702e202e2c0f608f4e45db239396fd8393e77202efe0c5219d20952889e44bb81066450424f91bd537ae6606c6e2127c867a032721cd11cd68dbe03710379c0e50330321330c5606efa1bc91b7c0dc7036f038d81cbd292e08028bbf4567815a01f7607e218d707d9849f21324132c256e32ba15468f36c79c3379057e2696a18444026055147ff821d89a76200f2692b37110a5c07c4448f019280a9934fe0802849e449f215451ffe3240247e929c05c2e159f07a7a235d11ac85100457089109b2e093a448d01238123c095b43e221bd11bd4a273437001b880d348d3746ff0383c0dc20cf7033f06f44082c86ae036a020b818be99ad4311012c43660285e127c8ddf4378a36f80dc40de706fb01bf81c1c073e07158256d0a9ce8720aa2c5426040476b82002154599b08da646d3a1b511b568cf7067d019f80d020cf6034801a601a5e0d37068b843c02b3e1ff5446b30434109e09de429709ca8328a174491e605dc43312910517346bee0aa28488048f01f190a5c4977455382abc149486aa46ab233e80cfc067c82b3093e4328a9089170e05c405c581005176e8e4e4727a1ca11b7c06e0037101b781c7c071c0378824e91276cd42020b21080e9941005085c04300b31093a4feba377d2b04603a0aa28ceb033b02ab8155f189e0ca28fff032f01fe91ffc867a25251e0287e5219e8fb1c3ffc1fde07f903c085ec43d8c3ffc0ff212000f63200f106c880012b3d34810c232eca127c86516671a29ac0a72053a053b03bb80f200f9e07d303eac1f5e867a0535133990864061102a8b33d81d96943107ada41451c9c87284395236f80dc40dca036f038780de24c9f071703dfd0ac8852e20cf814402ce64a700f49055153aba1b791b7c070c038a015910a22051207ada1e912f9432c9452f83db91216d1b220a28e4e56100728a5f113290913e4cda666e129e810ec1dba14d42c6820a34cc4265e4cd685df2c88c32843fe894f4061107d71331d0aa28a5a03ff1261919d60676055781db90fec07888c4f4a514378a1b891db41001177c899e04cf83c7c1e5c0f3703cf4cbb85352472830881e8514d42c681007929451bbe86f046df01b801bce073c04eda17240d348d3742ee233dc0cfc2d7a436c01b50186e5c6a08644c41264ea17240ba2494e123c4c95811929b303088172497584c8d663c8296814cf31ea12141272080286f1024e210b0123c4be4441f100c82e492efc975806112637017711c9c8e4f4394236f80dc006e2036f0391c0e6006f1263c9139434684c4d989d0bbe432822f380c2c0c2e032c019641e0c0ed743d42c69062f410050aa28bbe43282b2090dc406e1037881c90988e890a0485810593468084a262693139179c06160617030bc0cb00659078303b5d327087bc43d4231791554098b04d59a7d83d0cc4a85df219410c65311a0f1007f607d74bb5a61f840185df2194118ce0f7b536e07aa833d029aa61dc127116b4042c0f1bcbe48200a24f9177e865166030a6cc488886e2037081bc40e4807260735895390ba24c160331217280c7805dc4994a39391c9e8bfa06df01b80581c8de706fb01cf0120e090a0fe3083d512b6cbe442aca4288200a24f91cde8e7646df037281c9c06f602ee22e5812b6891a1c1522428169c44a497c90651465b832380ba429b3203281005127c8bbf4393039ac4a9cb7af4fc3219390c10060a05a78169816ce85dc448d010b01c9c8e4f65f2236f80dc0083b06f386d1d1bde095b42ac896f8200acce822142efd0ca28618030c8186817ac0bdb07fda19e814d40c5602e48174420a2ad8947272393d0dc40dbe037001bc40e5c0e6b071f01c700c280c9e4597a2c69193e8b5f02d4849c9cfc076c9cfc0ecb82192d9198dc32eb80dc43439437882afc8ad224ee8f3810f08f3739f81db7055165d5219da566c127909500eaf075b2bbe93aba83802ef52c84450d2e960aa2cacd467582abc8c4e1dba0802893e45dfb2ca11b7c06de06fb039281cde4b884567815a00ad44b8b65c782d591c8e8724437001b881c9e06f8962f093e424a0241c2aa416c697128a6a1f971f91127d093e65b508a1d0ab44b7802ee2393d0e5086e00371037bc9596095b448d0261d118d26320802893e45d30256d120e4acb449ba1be1091c0b5a0371010590e4878de94a63b6e464627570a1f12cfd157e055a055d029a814ce0498024b0523c1ff60ffe0200a24f90ca2948e65a1a2e980ba4095b43312115895968620037c21be50df486e206e3837281bf607240382839ec09fca1d2041f04de849f32a2824f01a6212b74af0259892c5518540758078381e700fa407e003f881ff00ed887e94a1c8f66831883adc0f0c0f3e07d503f180fe80ff7259287b4849f237b81c9d2c5e4646275707eb250e476dc24f91bbe86f04378a36f80dc006e206f3837bc0e504acb0aa905dc8200a24f9960c4b0e02ee22e9895d4256e127c8e4f439421b800dc40def037892b2e53bc1005127c841e024a0241c12b68ba602ee239391c9e8dbe037001b781c94073c020b2216c10ae05b16565049f5169e50620802893e656fa2e9812b689072565a37b91bde86f846df01b800dc406de037801c90958e12720802893e42ee239391c9e872846df01b800dc406de06fb037bc0de24acb04ada24680a9c1a644d072e1703c44ac98483c25a8543ca7ba53812b143b74123816b4defe080286514a1c0c9001ed4b31407aba567c6c14304616412d0f15d3a230702880235d11ac86e207272393d0e54844a0457037ec1b7c06e006e5037d80e000e6f039f037bc1c0e071c039e038b80ba21174254812a510ab20a9e0d972198912debab5031002418083c8956127c85644a3682a1e035c24f90ab40aba024c0125812de575a0802893e422b022ac34ca256e84b4256e080288ae042b82359088497a6441d820fc186eb56e0a8849f694e28ffb03d12c448d59849c9a0a2229c7ce604fc461b863083d14a6fa2b04a4e87fdc947836c21b69833e0cf7033f01eb10d340cfb06c717e385dfa194518ac0721039301cb81cd60c9e42fe0185117b6060a05b322d9d167c85d2031e01698aaac801494a07d723f348a1e157e4a4a400319c8927b06e2039332a98613b2fc849f239ad1cdc9e004371037280e500de63a730fff03fd01d580f024a0824f3259cd1fec86d8436ca1b6993ce0cf7067d019f80d3406aa067d83638941c0fcf56c2a1b881bd407392510024e994460ed664f60b74c7bbc3ffc0a224a1d0f630ddf46df01b7a4efc1220943449df43e90fff036f21b913f688dbe06e5032180e680e5a245808ae481041f121ffe0b3a0ce403b592fc605110f63093e42a8a3ffc0a5c0a5f07fb21f111eeec9e7081621b880dd80dea037e127b01dac962346efa36f80e400e4a1e3682cf8123c064a100d32645165c2d9a1ffe0b3a07e7b27609394b51e1fff278e1ffe0ff664e2216d016fe0fcf459d498d86efa1bc91b7c0dc7072b038d84572fe56177e86de437227ed11b7c0dca038c839684572058942c422b780c182faa0ce2be861bbe86f246df0371c1cac0e3668f70fff106c926dc1f9ead85515c81b8880ec0dea1977238d91b8e06f23f930bbe432823ffc16740ed642888f9590a2407b1458302bfc0b020f4f5acc259c00d348d37434e233dc0cfc0cff06c581b300da806c205b5ad3680bd2bd660868818b9181e8c3b065b26c95190e09e71e5d87c4849f211c1114c3a0d12b73e561dad0401437081bc4082c890a126f0afa082d498355c687e20fb1d25dd571a49783ec7055147ff8672110ec0cf6467b81a581ab656b614d43eba92e8ab8d1f2c1f6385df2194191f0c94b430b030bc0cb005e105e3855c1917a0da646d3a1b511b568cf7067d019f80d020cf6034801a601a5e06a0068b867207be604ee44ef3253892a20ed755c69254065ac90762b3f0436219c48ce1daf0b3a076bb2285eeed25210fec867a91ed48fa928d49433eb94937459d12509157e7dd63eea8a6a1a9e876e87ff82cfc5b5c2ef90ca089e61f36896285304a5b692688abf3ec717ca4b11492f44ff07d8d14d4353d291d1f5c2494a21d81d8c876e45354566970b923f408028bbf4fb1a2ae814d40a6703b721ef98ac632400acf8235d11ac9b111a1e294ec1eae844a04570c6e11c9c8e4f431821b881b7c06e0061b837ec0e300df607378381c09fcc90102e8845d05ab686013eab05c916ada15c80ae2137a91842efa25fa84280b090561033d24bb95c683f5d14d47d8e3cd22eee0a98f85e0c52ae920aa284ee434d234dd917a8cf7033f018901a7606a20366036bc0db006ae03172303d91ba0c8a42a506ac5294c15620aa2865044df82a380ab0c8d3065b26c95189614a60c5d05514817829f8cbbc1989167cdebe7b7e07a842893e15820022ef90c080c0e04e387c983e3e0584420e081b867b27c99328e8cf70302150a85df21a691a6e8cf7033f0362c0da815700bd30bbf463f0150426528bfb497533210aa3054109c2af8084ef32290277436981b1c0db762b307644ff5014c8401ecbe20800a2c5177d0a2e144f0ac6571324470aa305610806a39bd0e728e7646df01b881b94b0f2910e1b4405dfa174417768e4e4394236f80dc407200725039580e3512723f48c10d13bd48806441240351cde8dbe038cad4691db21b89a36c2efd15de31ae58dc2c6dd17f406e2039081c980e580b3e65b747eb467502af80ac20ac60806a19e81cde8738439ca39d91b7c06e00371037281bac0ddf038c8396c1c7e06e1037b1210d90a68b3a242a8fe68401e8bbf462b02f6817be825687b407a28329482d049f3211d0ec2be5607952110411cc84724af7a24e912ce72d6401e876e5f2b0b1bc7ebc1ff80f1007f602a8a194190608659079d01f84906888cb050f915540fd0a323401f0ed75f2b01fa158decc7e287c48252415a3b397cad0f6a0f44200f5191920997c261dba4eae3b3e11960fae23f992035902447fa240e91f360ca415450afc2bfd6040119082b3e46e8467b81e888b6285548e2f040145dfa15a00ad247b087b5040145dfb2015159e056802b48c6b88f601f660f444556049f31fbd57422bfd6040119082b3e08d758f6c7ee82a8a263c0aa2853019668f7b480d300fe08640fcb043b115581e54803e1eae9ee842551ef68200a1545177ebf7f048f906088a7447cb23aea2698134e0edf03c881e601e740761450f91f615d3abf0a5d3a47cd4a1e91d9457422bfd604001e31115c464223d4afa187952c6743d1410050aa28bbf4567815a00ad2077a03e483ee80fc20ece450f8c118362231b85a1e21b881c9c8e4f438d036f80dc00e6f038e11e988f60479d0fb3476515d08aff5810008ae2321016652b3e06220f8fc63182190fe6921e09f2e4f93230dc0c440b1a520f8b2f98ce8fcba03c8bbea3bf91c8080ea040045df2fe7411ac8459045b0b6e08f068cf706d30317d3dae8c47036ca36dd0bd28cfa03408af5c1a1c0d278ed90400467b01a180d211db208008551433b02abc2ce6a0c21fce81b610db28db7467b833e80d02068806870349c11ac8459045b1011c40dc15580a5d1afe0aa28aae0557918880aa28aaf0b39a1b610db48cf7033f033ee37441545177c943e22d5a10c88b604733076503af80ed246760767a8c1c5ab031b84371037780de20e160388039ac8e768aae0b39a96140db08cf7034d0359813bc9fe002c322c2d0bf501860aa2abc4452d014b80edc87645a1e2cc52204c15458cfe8a5a02ab02ab80aa846a3238d014b88e36a30716ac0c6e10dc40dde0378838580e200e6b881d0688468ba33dc0d020dab80d52ce81faf40802374233dc093c85514328214b814be46f242e081708128c0ca703fb21ee94df007ec63820161916169fd8056bac3985df2359d0d688cfa033f034681afc0d9e06d701b500c60c6f645f7017d82d1418790c741f0b047f8b47824f219418d7e85380251019501f5c87b6637309be07cd41a201acd18c6177c8d8b236c21a291a2e867e034081ad01b5605864585a7f600c608bee58730bbe446bb18c51ace86b446b5a33e80cfc06810685035f81b0e0d9e036a034e80c608c5f6361018790bd284f6030209db85df217d856de7ca208008bbe58168aff55742463146b32359d0d688d6b4f8fa33dc19f4067e034081a601b160d2f036a034e80c60c6a542f002fbc13b6884f13950bbe4ccc9ff58200212790aa284740475023ac08ec04a604a70201c09402420052f81e2158d2077c55d08235d8d068cf703420357c1acc06be06c3036980dac089e42c3218c11876063a3eb70bbe46c5817a50c048e1e093cc67b425302539ab4412798c5e8946233a81f9958868c8e0aa2a58511838b560637086e206ef01bc41c2c0710073581fd914d4465b4557915ec8b028cf7067b104511a6e8d3a433f01a040d140d6b8c632a3f20400a89d6878b31407272393d0e548dbe0370037281bec0e6f06f781cc00e780e2e211d03e197cfea491069d2317d0d020d6b3e27040045df21a410d228692467b833e80cfc0d6606d301ac81b1c0b0b60408317d180e042815dd058660ae0b0b82a8b183d19d6067605579189d1f5cae248c450650570b8cb34196cae155c470400424f212881f2ea58522bd9160519ee0cf6208a315c91a6e8d3a433f01a040d140d6b046ba20d82c341279177c865062da116f158d245e74537029bc1f2ea30716ac0c6e14b0a2a3f0371017a51bbc06f1070b01c401cd6405d1a1e2cc501c9c8e4f4395236f80dc00dca06fb039bc1bde0730039e038b884740f7e44e3405995e20c9008ac632cd0acf83d791e9685101f36101616878b046198a08c1c5d3a06e207272393d0e5486e906ef01bc41bf60dff070b0386c0e200e6b06df01b801b94440e46fb01c001cde073e06f78381c0e380730039e038b80a4508521f5c45631966916c51eae8f6a5191a1441f36429a859d00fae15e20fd78328219600cb24555167407e885df219413eea8a5a0535014c88b1c86160617019600cb20f0602f083b5d1f148c5e46d32369d0da88dab467b833e80cfc0681067b01a401a5e0d37068ba0e583b721001093c87f622c2211d011d408eb023b01299ab043eb88a8432e11faf0684034401a681acc08d74ff0089e8c93115c919ec8cf7034d0359813bc8b0b44d7406182003045110368d37469d219f80d02068a06b59a5e82e4892153694177a448822af42ac9b2ea2b0066f06480cb4e19ec8cfb434027ccd19ee067e0340836980db406c8622131cc654d0bbe432821858185c0f06076ba31791b4c86d446d5a69d119ee067e0340821b80d2006b4068b87d182c3450c410ec32400acf8af115c2e2e1517119673963121b880dc206e906ef01bc41bf60dff070b0386c0e200718038d01c840e480726039601cb81cce0e6b0a1f0154589300eca075f03b380ec2449e174e8c1186628343c47272393d0e548dbe0370037280dd40df6038001cc41cde073e06f781c700e60073c07171127d08644502452d014b80edcc23a0ec90401626b03b1d14ce44e5059f1129c0802893e4328a1271085804164417020ec107c076e611d0d2d40ec8900c4331263580ab2054205d383b1912b6846428db04014485817240938842c020b2d5bd1076083e041f819045ab6891e0a0d2150480641005127c851603b7229a8896485c912b2b1309083c049404838105912b6885b042b81750166c898742a734688200a24f9177e86515c1529bcd08582555031e07e190cc4860a05d3848292790897e410d0401449f22cf88950382a421601059107644a342e61ab38200a107809280416442dac199ac88b56d6b02862034a1233a0edd232315c5876e859f0caa565dc86093f010b3a223f1124d1dbe079888f5448c6247111e91f7423230fcd077a1191877c9fcd11209890c447a43be2ae2d90341f9966282b8b16a7a269a240311083f3511e91e0cd5a20f2207c907cba8c8e221410058882843204678fe6888888f3a040f010401e54b31403d1224f914d4093b449d266f108f40cf6467da33f919ee067e067f8356c0d7c0d86034901b681af6167316a31115c1e3689063567093e428b0243d09544451048f18e5824f215451ffe07964487a12b809528aef054781678161e902f056b14d8919d03f5d87a4cbf20aa2c3e64557815582b3e86904349233dc0cfc069a06d3033ec1b1c157021fe910b487b4404d11260f9fa0cac29a813bc84ee4bf110134449809aa0200a2efd0ca2c40e42b4015a408220bde1fcd21f050f7087ae58230cc5068788e4e46df01cc41cde43571a5a81989174e0629165f23ad03e12cc506878ad4f47272393d0e548dbe0370037281bec0e6f06f781cc00e780e2e8475040145dfa269809a833141a1e239391b7c0e6f03d1229a809dc97e22026889300f188f1e478da1530856042ae0bfe3096515450eb10ab40aba053510f680f4443c8198a0d0f11c9e86e006f7c3d18200a2efd18ac0acf02b4017b017bc34760fb32d4665d541940200a24f9126e891a04ada173012de88aa359f049804950fe6887660401449f2cc506878895b47272393d0ba80dbe0370037d80e380987446301059084014377ced040142410241c082c8b3e07eba15e560cc1005127c8bbf462b10d2d159e056802b4817d00fc2081f0208817b017bc07d95fcd22c39608c33141a1e239391c9e8c2746df01b800e620def21b290de10928438b04ada259c9b8424f90ca28c5602ea02cbd0b308622045701190098207ae4274018a90ce2052c03e0a26fc09dc984a3f53093e424e30dc812b685d404bf05988328212b80b98425a07a5226ec2cc48cc61a5a81ee15ba6167321620cb6849f215450a5c0a5f03e0a1ee186ae049c42460256d0b98425a04dd8d2d4b31424f918ac0906024a0256d0ba80a9a0597a166108c804e81a5b062a8200a2efd84b084d204d30269c09a80f3a198a0d0f15d3a0e4e4727a36f80dc00e6f06f78381c865c893e42a8a14b814be07a2478f23c6d856042ae212c895b849f21e89852e847a2154859cc85ae0f1e61780256d09704306078da242c0f2cc30a618e092484ef412790aa28650434d234d91a6e8cf7067d019f80d200d2a0357012a50a7c044c02ac225990a9101021e2cc1c102a08c0dc3c6412790aa2b31e1970301340d348d36469ba12a519ee0cfa033f029e81a7606a00357015610a8c0a8e03c6213c008c9098e093c893e42a8a19410ca284ae04830259c09680f1b598f0cb81809a0d374254a19f8151e06ae081781561196c853c066d83c59858a198a127c86504328b0ab81e36c2b004ada12b812ce04b4215d014a9191e06624663032d985880f16431009fb824f215450a7809ab04ef2662c1a6e84a9433f02a58d5fc15450a8c0ab61abc83c590a7809ab02ac227792ad61aba09180a9a0a53093e44830580812b68a9a2ff9093e436c21b695ba6419f067b819f81e368f1e434d033ec1b1c09060b010cc2812b697fc42a7078c849f212710910428d4b39ab74c833e0f1b478f30964ad8415450ca2891e078f3067c84fa0f1b4b58ad2d41576055903312fe200f188a8e04df9877824f224f90aa2b31e1970301340d348d36469ba33dc19f4067e069d81a800d5c426104ada12e012fc097f0254a29e80ab08a8e03c6213c00a10c1997f27049e42a8a12b884b404a9478b22a3d6acc115a0c441508b58d09550fd0a3233eeb055160caab1a45d3a3046198a0d0f11c9c8e4f4395236f80dc00dca06fb01c001cde073e06f78381c0e380730039e038b83eeac23a03e1214ba10a41005127cc22f420f020ec107e418f024e2d604091810965ab7040145dfa10591236085a042b8127184460a2a210f283cc23502faa127c8906210aa256d156c4eba0ca28a2a20462295d15363e2b115a81989375a243e830c24fa145607c260cf859cc84028cf6598f033dc0f72869a04ef213b9135409bf0271027181ebcb4bc20c98f4b820021005127cc1da024e210b00884882e041d820fc103684e2027721a691a6e8cf7033f0362c0da841e344f30d6045ab685cc120f8256d12fc097f0a368d6347af424f91e96c1c107af214408310095b42a7025f9d0e410010802893e4328a1078082c884a042b8216c1036c1b707a5b07041ebcb498028801989172e062002a2083d42f401b2e426f0259c27f426fc09dc869a469ba33dc0cfc0d3b035101ab813becc3a0aa286504328a27984dae8897026b0d6041a6c8d37467d019f80d4006ae080c032d919b60548033121561172e0a77029e05e803dcc1b610db48cf7033f01a6819f701220aa28650429e026ae0c247dd546463f5e0a820a3e428802418d9741005127c883b020f012710918095b42e602a1c4b7c2418206457d20ab099843331055145df219410c640c66063381958195c0caf078583cfc1f8e05e202f20329819540eda450f9058d14b4055143ff214b814be07c647bdac6e14df006e2039081c99f14d057508643e5803ff221d846ba1faa7cb10522080088d7602788d682002343c0d14069206cf81b480da808d7446b243385b96061e062f27e64189c881b512b4047a07583ded8210413c563122ce80dc407ea437081bc436222ce8494505516094a2abc2b3e86904348a1a4919ee0cfa033f01ff90d340d6606d301b4418bec0865f108f704627504294b0a07fe608a21a691a6c8d37469d233dc19f4067e034081a400da00d9e034501b501ad626f116d20187862f4100113bc84ee6086a1a290cfc06b44af90400446bac90c46b41fa9633a1ffa0800849e467b219f119f68cf7067d019f80d100d2e034d01a640d54069204ef213b92b3e07fe60438235d11ac841a0427826dd32c02dae44e5225dc12f4292a08008516136e1032119ec867c467da33dc19f4067e034201a200d3406a606d301b440d2409de42772567c135e07fe60438235d11ac884f20679032428cc154515560a7a062fa83b00a04313a3022127a093c855143ff3021c815e8aab0557902198162869a469b234dd19ee0cfa033f035380d140518428ca235d11ac89af04af99ad907cb0270200502a52b3e8690467b81b381b4d027e810ca585204f084051a6c8d37467d019f81b3c06d4030f063082002100a04c413b95bac08560a1388d682002206d34e80c5f4318218790d9c8d9e467b833e80da0068944e90401420b241051236085a0a530b3a163487ea915cad5296bfa8c1d15cc8ad464fcd6505df433d90d008cf70340835981b4c06c8414d06804f932af5db844f9d4fda4567d0d2086924693a33dc0cfc068106d3036381b6e7be2130e256e6550317e1f5c34895d9d072c0735a3b78371037a80e500739667b0bbe42f4ab0e5181c5446177c8c06030308a2062fc6218292438ac0e50132c45dda24f90ca2ac6b49caa339cd78420d95ff42cf960cc1a410d248cf7033f01a681b1cf9fe093c84a9444b0423d08d0859c1175069c58c30b8e196d3fb80200212790aa28bbe4328300191a36868e468f2347d19ee0cfa033f033fc19ec0686034c0362c0da00d0a0697836780d1406ae034e092dc13bc84ee5ff2900510804041a0ab601358139484684302022e90c5c897a030f219982ac41001177c865059dc8206d136e89c7042782fbc08d0862e444f2313919be655a08008bbe4493a24997fe08cf6433e233ed19ee0cfa033f034b80d34069903490277909dcbfdf441b810a430fe33da694b0400563021a691a6e8cf7033f01a400d143fdf5fe6023edfc4c1001093c8429040da1068588a11a20800849e4493a24997f8e8cf7067b0cc251a6c8d37467d019f81a34068a1fe6012a509028977020c846882002127912be08f60a9f04688200212790d10068c034d0cc2513bc84ee433e220dc08520cfa0240a3438127e65fe0800849e56d68fe487f5009274493223dc11f433c0040da45b119ec8977025e033dccaa4346d1a3e8cf7067f833d80d3889321b4c8dab467b81a041a2eb6920b3808b70a1708d68200a2efd159e0568058787d982c4af9e42c44144078b426ac13bc953c4cc581a6911f40cf719dc833d960a4cf0040dc18a4284cd0f163708e4e4371036f81c360710073797fc8200a2efd11963e561f51220ac134c04d4076f81e440f300f3a079f8207808200bda05ef83ca97eb48a5a02a8a11040a5c0a5f03d123c791e369ff90f000fd79156c0abb1f663eab8b2d06f3c2bde96073e2d0551450f0247c08823f400821a1b881bbc071a0397031587e9a8a6a7d4715ef4f8b2724c7e903f44121f093e4dc6a6d0012fc11ca7d9607a24fd1a2a18c82410010aa28ab6055d82afc0a22051203c623c597d50beca1f8ea2a9c2ce686d8436ca1b691b6c9670467b833e80cfc0cff034d01a981a8c0cfb06a5036381a7c3eb744df86d2509ac1f1858bb040042a8a2ef97d9c89ab029e0fb6c4b10bef2078f2fb307e108cf7068381a681a7e1b4944ef2138009c23ef70879040045df233d80d481b5a1f7b235391a9e8cfa033f034d80d421b4944ef2138009c2081b5dc705e98517a11e81276983a33c1055145df22a38137e1b49434d234dd19ee067e0351036ec1aec3edc4313018b93f528a07461d055190b2205e94643867087ff8b3b86c5a363d0d908cf7067f81a040d3406a606a581a00369289de44dfbeb7878dafb2ccdcc1231f55468c58dc415451b4c8da7436a233dc19f4067e067b01a901b160d4e069b85f8d7d6e8a8e04df86d2509ac09ab31df040042a8a3c7936b43eaa42460faad1356053c0da4a28bd09c08a1230423c6e127495830a530c56163121b880e34072e0613a0938200a2efd7d128acf02b401f65127c84410587a597d0e32871a471b22afc1b7c06e206e38379c1cde0728099621bc81776893b44b5167693aca2afc7cecbe677d070d8b069bbe7f8821a1b880dc2071a7cf924b5177d053205338f6b8200ad5e17cbad0e608028bbf42bc22ec85350fd783242d6d86431f8686d321b5119ee067e06c5834dcbf1c962936941b850dc42c6b49caa2a78d7bcb10d637c1ae57cc635da7accde9e19ee067e067b0362c1a6e22b82fc705cc02c601144282632b8161f0a6a0ffd1b4458df0fff02bf0f84d0c62075c078703cfc1f560fc707f501ff00ff2899b1f20a2b18157e07fe42dca7598a072c6e108a2840a709085610806a1ce50dc406e113abb78f849f2159135d2095b45d3098785dfa19284686864e464f2182841e68b664515231f859f42a681536f8a2167ce16a127cb9f21cf9a94409d0c216c20b41545151cf852080086904349233dc0cfc069a06b3033ec3fc0334d1037064a1bd8a3438453b57884df98eb82a8a2ef90ca08fff1edba30a80c2c0c2e061783abc0eb20f0603c203ce81f4c07e103f903fdc0bc20bc707f7a266c143c3de60c3681ec97090900d439ca1b880dc22757378304004533814c80f788f8a5dc609de86d321b5119ee067e067b348885bf0b111cf4c15457ba68cea055382ab81ff4bdd71eee02df8725ce12214cc0f8a44df813b93094281e08640a6a05bf0e4b9cf4c55c11b4c8da7436a233dc19f4067e067b01a801a6e19c81edf81ea10a240ffa433d02df814d4f7023fc0510e588874c60aa2bdbb0a21a1548c30c154509ac334b42aa09de87ff8e7e00ff007fa03ab03ab80f020782079b03e7c0fa00fbe07ef81fc0287c3b9342b102b18156c0abb055f814440a2407b147a7af3a479c8843213aba21e8734e06de46dfa1b850dc88dbe037001b881b940734073b837f81c3e0e7e039c839681fec849e42a8a2ef90ca0bd181eb0059c016ee26d21eb3013b90d348d37467b819f80d0c0d8b0366036ec0d5c10d102f4a18b90c040c3b0fe8232d9364a8c8602a50538c0ce0a46e44bb055885df2138409c005e95a5e054886c5c1545177c86504328a3ffc0aa4052e052f81f111eeebd331ea12138409c005e946c5a363919ee067e06d301b680c5c8c37061d832d919b606624bd022e6c79783f6a7a4009db426b0f4c91b4c8cf7036606185587206020607a13a0190c052c44971fd09e528651820022ef90c5c8c5f5e50235191a8e8cfa033f019f00d8c0d9b040da17a50aec06020607a3219d5b42ef90d348cf706c5817a50c040b7703251fd082a8a2efd1ffe0beb061d026b817d4bcff42aa014b814be07c447bba19247a0209db434d233dc0db03c8707ed22de818fc8386137c091e0a5906504b38027794b1a8b77069b219f841c28cfa068581a840d8806d406dd031b80d94062e45fb2312c15b40ad70f8a0cb682a8a2ab82ce686da4fa0361482a8a3ffc77c23c6c42a90155076ee052e052f83fd90f888f775e3683f69734a3cc3436c21b650db48cf7067d019f80d340d3f06d3035181b1c3c73461d026b8322a862e44ff89db9e438f26c79663cbb42708138070f6119071ab0bbe44eda1a6919ee0d8b02f4a180816eef27209d40b770328a40b10dc40739073f8f27d0d8c97ca467d035187940062e431105461198c06624647ba3e862ba42185df217a50c04091e48870bbe46d321b5119ee067e06c581b301a6e10d102f4a180809c209db426b0b0e4181e8c8605bb824783fae24ea177c85e0061d026b815ae15215e3aa369d0da89567467d019f80d400d370c8aa276d13fe04e0714f34ca5c6d862e85df243440bd2862e4270890844edc2de9e20c1941789699c84435833d90cf88cfb43402431119ee0cfa033f01a04166e0582034d034fc0d920da60687035180db406c81b8d230e8135c22fa431726d25189609ff065b2332827c459c0734e0fff07fb22ddc783a0f775e1b01f117880864a3ee1091e0325024e93fae8ddf42be036f80e400e4a059f0b6682a8a3ffc151c18e344df813b9310c069a469ba34e919ee067e034081a180d4406a406c50362c1b7606d406b58289c6b5e05244fb88fda8200212790aa28fff029e026ac13bc869a469b234dd19ee0cfa033f01a180d480d8b0366034280d400d4e035701b5077d607c44547026fc0ab0bbf8461d840610c5c895e0868a226d15b40638020ca0a0820021279177c86504d92a6de5196c84ba022e214040850062e561d17d9829106d684db88a2f4637011e812768de646e5039b8c04415451ffe0530043b8ec3943a698171b0a011e876d4342607ed2ef241eee853c047d026ac11ee14434cc5842890cfc149f02a49abf824f215451ffe0516063f0ee600f88864a032721cd11cd48dbe0370038781c34052144d5027793316069a469b234dd1a74949f067b833e80cfc06810493233d80d4006b0036e01ab81ad604880296226f8773c853e053f0428912ee6de6093c9b570254a52950960095f6aff05514c6222a38137e08f632390fff1db38ee2c7fb418a0182c285e105e4042120e829258b213ba76f40a6a02660ee196f2eb58a668c8dd643762e88d1b7c06e206f381bc416ee093e449d28911a3d42ae80abc0abe76eb0b3715eab9f7849f2cd191bac86ec46df01b881bce06f105bb88910356624ea1ffe342605b78fda87ff810c8748007b15cd38ea28762c0fff026609d5d0dbc8dbf4370a1b911b7c06e00371037280e280e37039a037dc1cfc0dea039c8396876303b4a45350ff6849f22efd0ca28fff02b223fd9763e8b7712ac81920191c0c9f45f52198917f411a8033602a28163e895b4236017581234261e114e0a87263f093e45dfa19453fa08c9e4327217a80cd4066249e422eb812b688a60543825b808e2941a02cb0b1e8328a2ddc3fa08c9e4327219a8441a198a1ffe2d621fed054602ac81568156e055c1b0a059cc7568ec3668e6d1d6127c8fff13aba1b791b7e86e146e321b911b7c06e003710371c1b940dd606f7038dc0e680e77070f8389c0e72131f470b8396808e284aa0257022b81fec8bbf4328aeaf017d486021d71019890aa08b9e04b7a1264120c0494051520f38200212790aa28bbe432823ffc19b60a9b065b21f11137e04ee434d234d91a6e8cf7067d019f80d200d3b03510362c33848d0a035001b280d5c04a9562e817a518760a7e080c26d5c113688360c3aa18e05fb42efd0ca285ea1d5a8198919cc0b773fa10b9e692d0400449f219411ffe08a7045303d3d4eae86e14371037a812b684b8054d081890f888cc604df832d909dc8c4b034d234dd19ee067e034301b3036f286d4022e218b908040428061d0b0e8c30c2efd18ac05ea063b830f80c54253c2f150a5a1d3821564156e093e42a8a19451ffe2757436f21b8514be052e06df01b881eee87c446f7037a80e720a9a054d8256d0cc488a6048320a582a8a3ffc74be88db02360297c1fec8f7753aba1b790dc28dbe037101c500e72131f56b115af849f215450ca28fff052f814b81fec8f7743e2213304eae86de46dfa1b851b7c06e00371037580e280df706f501ce408e2ad6204530159112b68a86024601989175c261e08c204cc747b0bab0ce9093e53aba21e80dbc8dbf4370a36f80dc006e206eb037dc1bfc0e0f06f501c0408e288a70453013c412b6a4c142a7018a00a1084e942463a0d86eb237691b7c0dc7073781c585ac41592127c865156b101591150e054404ada1989175c062904c3a19d1142e9ac202941da782eb0987849f219450dbc86e146df01b881bac0e06038a037a80e7208df445f8256d150e0564454f028380cc4862013f5099b73bd37171c2fa2c2d164cccfe37421946127c8e6f473b236f81b940e4e037b02eed6644177a127c8b7e112207c592bde90435157a1b8812fe06e11177095b8200a24f9708c8a5a1cdda1050105408ee0477811e012ac0957078503c3c0aa28651429701e250eec867a05bf012711bbe86f146f3236f80dc40dca070f039bc26588e6e107982e5c2d887f5e733c874e03c903e5873648faf433d09d5d66861b7a1f5e867a02a8a297c0a5c0f6e47bfa2df8205886e20394333e859b8af55cc6467210872086b04eb8275821888b377207093e42a8a2efd0ca2b98642f8817c8197e075a1cc503fed0cf40a5f029703de91f168b7e195d902c9b55a2ba8585c3fed0cf40b7e1b05275785dfa194572f68be605f3819781d740ffe433d02df86bf4780a72d2867a0677819e41f960401449f219451fdc0662439ca1b880dc2396b44470223da48ce0f50f449d5e127c86515caba2e1c0b880eab03cc83eec17748e4e46df01b780aa2a757052f814b81fdc8b7e2b590551452f814b80802893e5c9ca2098104e088e0447811241d2e874a43af22df87028865142890150408e28dd646eba37691b7c06e006e3839bc0e3807161bf815b99c8282efd725a393045ed02f7c1e3687a24b208f1e82dd090751576d7ce10f4087e05dfa194518ac391645ed02f7c1e3687a2478f22df8637086e20397039ac0c280c9f464f231e8191e06625c350e6f8200a10590dbc86e156ac236f80dc4092e024c837b81c9c07391a79a2ad808dc08de1a7115d987e5a2df9c2c4194133909533467b219f119f6868042c1033dc19f4067e034081a300d7c0d860364836980dac0d0e06a301a780db406c81c73a312c21a28c5715e68cb6824f23ffc0c5c85064503a117113be893f1a65030ec0b9008ff45db06ca46cb233e80cfc0d360350b868820022ef9715e38bf0585235991ace8d6b4f8fa33dc19f406810ab3833d80db006ca069d0206d699404d602f4a13844edc1001177c8ad702b6017a5103684e1067b219f119ee0cfa034d036981a8c09db5210862e82002362d0d908cf70340835980d0017b2161504005c4b22b5c1874062e4aa0a36991b4e8cf7067d033d80d94081b517d2226808320c6f70e3040045df217a51b168d8f436425f2919ee0cff034082bf80d0406be06c3036980dac0d7b0340018b910368c3b031d0e1f511fc089a10750fff02e41bac83120546121a2b4bc06c5a33dc0d340d3f04eda27fccc2410010c5c8da6467b833d81036856c70cd0dbe0727343c84eda27fcc8ac18b91b4c8da7467b833e80d78059e29b7371719a0abf38200a10b010b414b20c9424fc4687040145dfa15a00ad2d5da110c074203a203a681d3e075403ac03adc53643848455d8ae29af9cd4d85ab0d4fa7076888603a101d101d340e9f03aa01d601d6edeca158c377b201b0401449f2e0946fdc88ee04778255812ae0f0a07878e0b83c4c3b99114ee0a616fc31bb437101bc414d4127208c2380e08e3049c58de06f18200a24f9104c082704470223c089204ac04ad01d681d7434911bfba2afc0a24075e42dc8c6ed0dc4071807358e02008e08dd646ed236f81b8e0e6f03949b0b9bfea1b801c9e1b0b4828839bd6b220dbe071b8397c6b02163a0e3807301ac082c790b1c85c96b23047146eb237691b7c0dc7073781ca4f9242e5c0c402c7a0aa28a1e6fc90dbe0370038f81cac071c02cd22c790c506f8e127c86515bdc22e1c0b880b8b03cc83eec1fcc0cba065d8def817748e4e4727a36f80dc006de071f01cc40e3807301be609d5dbc0c2efd18ac051102890df1016368b1e45ff06218200a315808a208da1a3584168f1b841685630deec6f02deea6f7205ba176f355b1c9d379d453581e440f9207d207d50dea5bd2c193909cc9902177e85d20647016c1193c860a3f0d275742dd2d58827726128a87cde81158c0abb055f816e9af9cd5b46ef6100d3e49374e42ae02b180cf40cef033cb782849f239bd1cec955e46df037281bac06f668610e6f473b255791b7c0dca06eb0377c0decb0a21b7c06e206eb01b844eaecd1a6eeadd5e1c9c872946df0371c0dbc0dda363d0e6f473b236f81b940dd6037b353f8200a24f9177e86514567815a00ad20f9603f101f900bd806624737a1ce11cec8dbe0370037281c6e0e5f071f81bd86eb485cc02ec0256d08c0166218ac0b1b5a218b1a849f219451f5e0ffe03d103fec68c68662422893a99ba2a1e601f3c0fba03f881fd00b742d581b5a353e9b58a10c80b743716477701e481f2c0fa703eb0dc6410d619c8467b219f119f68680467b833e80cfc0681034d01b241b4c0d0e06a301b680d90167307d7a29a86abc8511028903d6d0f48920042c10dc6917d622fa5a65031b826723e6e69a02efa166e2bd51b898bbe8200a2efd6d3edc463390abd96e150bbf4328adbad0be40618030d03c1db8341a013e4c8681062397cc85df221ac33908cf6433e233ed0d00b556067b833e80cfc068107eda1a680d920da60687035180db406c80b398d2746a7a8511028903d9969a61ea608028bbe45dfa31586d6436b944d30269c0f400bda05ef8c6e15d3a06e20397039ac33908614067b219f10d008cf7067d01a040d920d9a036401e896878b314053501ca5193e8c9e46e3831b8190c0dda1a9fad8300a24078c478b248010b000582117d017a521a204e1181f36b55a9ea2afc6bf480066a7a8abb055fb5f3876fb5689b5623b7c1ddc077a1a6b35689af636a585df2189824001f5355e6069a0b39c16400b74040145dfad8286d36856802b481f880fc8d5da08028bbf462b0d82d09a409a604d383cec0f40081e05ed02f7c0f44ae9d18dc2d0f114d406e207272393d0e52872a438c01cb81cd60dbe03700371c1b94061407378381c1bb40e2e064fa3279190c360c03c62d8502ce63650428903c596b30869a469ba34e919ee067e0340833d80d0c06a20354836281b160dbb036a035ac6b24840042a8a19456b5e081b4270032380c940662478f23318151c1b79442705268200212790ca0865147ff8d8710d348d36469ba34e919ee0cfa033f01a0419ec0686069d81a881b140d8b06dd81a800da80d6b1b0f015910a8c0ce60331233180cd20668031e031e8196ca9c203cb22b9c1e368c4b078b2d6bc5ab689ab03382206d089405d044bd81380811419450cd4b1b209dc89de487181384697820de078b2cd2078dc1b610db48cf7033f01a681acc0d8e1a2594438288b4419b04b53e9871893e855d82afc6bf420011af9a3fed667cad89472721b881b7c06e103788379c4eae7f260e688e6b46df01b880dbc072813abaedc849f2b5606628140e53ab822984940256e0f240f9607d7a2df814d4355e4288814481eb687a44b38059cc57888b371ad003e6d6b3084004200a1a691a6c8d37469d233dc19f4067e0340833d80d0c06a206c50362c1b760d4e036a035ac6b5e081b442501380667c8e4e439421ca51b7c06e206e381b780de20dda13ab81059127684510242011e808e08f6e5990222b80c726de60800855145df210080ad834da0585217a521a233734302818b9187615464f9f120b8828a39390e508dbe037101b780de22757450f04ee44ef2438c09c2d2f21616abcc577f25480f2d040145dfa20fc43fc2b9e177e86504328a2e5c483e0662466d85250196c8bea461d82facce4c46a028344ca6177c8650461d013e929dc05f92a7b0a8713ed08e64ab034399a3b824f96628304604ada11800ba81662121c057216af0e4e4394a36f81b8e0dda69470400424f211d011d408eb023b03c1c0f0c0807025023ee960c2d5690e2890314eaf2c18438a238ad585e1c5a0b9205de47272393d0e50872946df01b800dc40dc7036f0379c0e3806f106ed09d5c16348b1e560ea15c8114c0abf1a4f84728a7c893e93ab824f93e70b3464f93a17301bac85d427410401449f22efd0ca2b4f319a326e7836f00dd646eba37691b7c06e006e381b781b9c0de70380038981c7c0e56039f0372c1bde0e07038901c700e7807161a588d4181774b4c505d38175017d4866244ada2a28114c34e244958126809041b8602b22105935a61542127c8bbf4328a2ebc172e05cc1a5a0198912b684f2054f852f129281a5c4497824ac17d484511a6a8564849f29d5d0932092e036f21b851b7c06e206eb037b81c9c0dea039c8d38108c0046c04ada1730692825be127c86514238a229812b69c3f2bb309ae1a652277935881b2a16fc1e22288c15b3151710c442c10d3280bd290d10270818b9296689e736930650461d08be90c5c8c6f2931093e4328a2ee9174e05d403312256d114c3494692d040045df21358135c412a0a221b0a1e2f0c8f0a590a8641df093e4328a2ebd9a9c1005127c8460045f0cd1012b6841642e60d25012de88460a558bba84dba17804e5411c911cc845104530100537b224fa166ebe360a9814aa0ca28b97066b8b1a85d3818a459b45244187c2c7e127c85cc025a15b7856304035583811c60ba2333e4577ac0882e887a3999f4d2142a8c1a401a3c0d3766130aaf0b39a1b610db48cf7033f0346c0d340cfb58c10aef0b3122b95a89097f12b72c6f115cb1b78453137086138b0e8c0b85fbca85c362d1b1c8cf7033f0346c0d24542e0e34b51a18fc14820b348598457d862a85dfa194518ac06081a211f868200a24f90ca287a207ff0d0b50cc48e6f439c21ce51cec8dbe037001b881b940dd606fb81b840dec0416445f010b008e288a62bad040045df255b013bc84ee42f4a1070181c2c2a114e18860ce218aa08c205084238a1564114c6cba127c85de4d88b0dd849f217792a128e4e4394a36f81b8e0de706ed011c911cc88bb29550651433d033bc0cf207a207ff06de03314d07c681a8551455501318293ea5352fdf33ac42a8a1318293e86904349233dc0cfc06be06c3035e9a094100566702efe0ca08fff047d815b00b3c5f720800b3da19fc2346d0d1c8d1f467b833e819fe0cf606c5834bc0d380d6a040da277909dca254042b026dd15ae2c2a0800849e42a8a249d124c847e023e061fc678022e6440da45b119ee0cfe425e01a301a5c069a06ab8356c0d7c0cff02ac227791af6054044dba167818de0ad72a710400424f21545677209274493211f030fe33c011732206d22d88cf70340212f00d340d5b06d301a040ab089de4364027ac14fc09ae1312062e820021279085204890277212a52f3e1a6a08008bbe468da347d19ee0cff067b0362c0d38081b44ef213b9135c8b0a0800849e42a8a2ef90ca08402047d815b0124e951f068da1a391a3c8d1f467b833e80cfc0cff034301a401a7606a2035881af01b1606d80683034280d4006ac06bf0361c1b5c06ae036a035a81614b37104ef8cdcc0bd2b3790254a11380a92083a42ac217e4136c054046670b4b824f224fc08b81ba845c7031bc5a5c2ef9180e557e093c8bbe432823ffc15dc859e19b1a301c0b488b46422e218b9198e093f0b91049e45df2194115dc859e02f00301c181c05a445a3218b9198e1b54431d212c809b4408a0b980b9704ada19890a9c144929790b3705758b0b8200213e5083413e2114e054113ed08e64239222f8dbe436f81c9cccfa1616859205751f5382dc909a849f219450b726d42082c90310dd104d204d30269c0f188f1644538ccc16648379e127caba546eb2375d1b7c06e007070381c13ec8559054386b40284436f95cbc377c49dc2e5884f42a3963bccc402a8ccc2163c42ef919ec8680467b81a040d3406c804ef213b909b07b460dec9b1146e5039d8806c14f0135628da0aa28a8e04df86a54d00c5f88fd24527d63041584201a95ef449d2713c737c24f90ca28dea039404255170e05c4176d040142c4a162115be7dda0ca2893a4abd2377d0de285d206df01b880cc48de7484f040151a80bbf86df0393884d42cf83f00840145dfa68110c140609056f86b3c5b34cb35953413b909c483e62faccb4a161e8ade05f521825954c24e912769b113f8d186d4acf8839523dc567d70445f29964c10051274940e424715568a17047f0634e2dc034cd16700b39a58b8200a24f91bbe86f146df01b881bce06ec0473211c9114c0451202506e206f501ca084cc11c910bc105a0b980967163d06e20378824e912768401424707f19082c8de7456f810813f4417450fac362c0db07b5e127cb2464cde22198086c0ffa067b219f119f68680467b833e80cfc0681034201a200d340d5b0367036981a1c0692036d01b202b3e16730bec0317d0c6086220f6b8c4401fdc07a207fd83ebc1ffc0f6a47abac87c6370b1b756ac014400dc406f106ff81c680e58325642b0815680a640a67174e86c44608c0f8f43df2c98008d4889e42570256d0ba80464059b2285d0af0057909d3049e45df222b811748a1744bd026f8205e1b4945f7861e8200a7dd51274855c055f040351cde873846df01b801c0c0e0f0d610105915be08ab63a307a207d783ff9920c1068109e206e1ff6c8d60d2086924693a33dc0cfc0681034d0369819f60d8e06dbb222990ca1a410d248d27467b819f80d02069a06d3033ec1b1c0db7190f8c8991ff45f62177c8650591121858c93c59cc18beb21c0c610fee190321b898dc42ef93316999a3f49159f07fd03fb81ed4b1b856ac0c6dd0dc40c1b06e781bc41bfe071a03960c8185c2a2e171711859cd902429683ff089a6080288d7446b21128115c31ed07aba144063dc8a5a02b0815680a642e9d07c7ac75c082c882e0a0b881a909d20622142f31e612752da4571f0b8085b968cf70f99a3699888414403eea855c055f040351cde8738439d236f80dc00dc707030383c0e04147a63a3084a02bc8bae5161e86220d61148385dfa6810345c0bea45fd84fe87fd03f2c1fdc075e03c481e881ff60faf07ff0b560464631b758d38306c23f8159f605b06e2039401ce4201a6c2e0e72c6a25afead580806a39bd0e728dbe037101c640e58b512161e8719438d236f80dc40e6f0806ac828cde21a01337048021b4c8dab467b81a040d200d170acfada4849f219450cf42f5a18ac229ac0a72053a074d01d380ef0079203e503e581f3c0fa607d383eac0fac099a05350b7180ac8b1754cde233d919f68680467b819f80d020da6036d01b202ce617d808c8818c11eb6b11062cd055157bba1558155c316543442345d19ee068106c5836ac2fb0142e180f03d6d0a201e9211ae88d657ef03d6d0a2007a456d22b8085c7c0cf70bec03698622018c2177eb15145f302f9c1d740f0f04cd2ee585dfa1945610885f102f9030a80c300619030d030d80eb0075a078501f480fc007f103fe02f580cb8099a05350c39d086431364344233dc19ec66f2127c99bc4433010d819ec867c467da1a0119ee0cfa033f01a041a7e0d5706ad836981a1c0692034f01b680d90159f0b3985f602a661f334f9323d9909e01ed7102f867b8621e311003d4a14403a8213a03afd2fa20ca10401428b0c3fc08d4844a172101059118e057902cca38f91c7e8dbe03700377c0de8b51e093c85514328211981174893f04bd0c3cc0ab08666065b2b9742a0415450aa8052e04eb83e2d13de102c42a601ea50dc4051002a09384849f2c2ac61b8a323436f21b851b7c06e20727037a884cc425c5ddc154561ae0f7a58690297d76d4c2e061a408d658680c0b47b3415450aacbdde115c093e42a8abddd0a5c055607c5a235d2058854c022501b885c840dea0384038e85c8c0a16458f214400b9807a944ada12e16d74154518362d8417bba155811ae88d6572c811285fbc07a947b321441717c1a211a2e8cf7034081a401b1606d806d58567c2ce62eda4bec01545285c0f66580f01ea50a20052e052f8c2411f168f7a421f015045c5e9d3848ef040142a8a14b814be0f8b47bd215300a822e2f42b2222ac21c01c520802849e449f21545177eb008456502b3c0ad0056902fa03a7c0ea20ef703e483ee80fc20fc704cd029a85904ae9d037101bc40e340b0f4587210c818362f7742ab02ab80aa4052e052f81f050f70b02d03d72c1010d108d17467b81a040d200d2b06d58317d0c441b11182301665165e88ae023202e7c12b684ae0483012a509388488097d0e3e471fa36f80dc00e4e039c1b0b846ba2359089408ae09b80c0ad606c04f142a081440d9741c010e048dbe06e3838dc1c9c0deb039d0a6e058dc50b85fbc235a0a98301d43442345d19ee068106c5836ac18be8622050b214401e94ae5d5f0b0650446ba2359089413701807a14401e94ada4571f0b80819ee0da617d106308d97228590a82062207a52317d2a20b6921334040142a8a2efd5e802f9744d30269c09a80744074581e441e4e0798079d03cfc08202c82574e829a80dc40e1b03880bf085eee85560557014b814be0f1e478dabf5411ac88ae17ef01e310a98050857ec014a51576048c3043049e4849011605b7017d808fe2dba82a6014215f8814a60d108d17467b81a041b1606d806d585f6018be9191031101e310a981b110284a14a55f3e8abb024a16b1849f2194133788436067b233ed0d008cf7033f01a040d08068806d301a480db406c80acf859cc2fb012000f99a7c990f1886220d888be85115c046402352256d095c089e572e9542828522ad8286424f90aa2852e052f83c791e36848c0ffc895b97bca22181d360750075501d640eb80a6a17c6210c979447b5cf93415455eee852e052f83a5d0e94a55c5f010650434425e9919ee0c3b36450bbf4396039ac3f58a2b903248600064fc8c1c4572b64a0aa28bbe57a622abc2b3e86904348a1a491a4e998b467b833e80cfc0681034d036980da20cfb06c7036dc2fb017ef0fd2218c118be8bef0f6b8181048c4313a127c865145c3817101d56078003cc83eec1fcc0feb053502ed91c9cadc40e51099a17a00bcd5110c0744074d03a7c0eb00eb715df2b3a01836b5fe0802893e420a020a811dc08ef04ab03c281e1e0a6a0cdb849c8200a24f95e068826041382238111e04480224812b00eb40eba05352f2792ae2d85970a8b85c5b8e0e8e43a4214405e3a862005cb815109c442efd58dc86e20396039ac3f58a2b9064fabc3017d48bff0300030fc09f8858e43832372838f42efd0ca28646060b815e00cc48599439c21b8071fc1005127c8bbf5775215a00ad20f9603f101f9014d42e15170b8b71c1e9488d7446b21eb9089408ae028804dc0365ca09104ada1750f47c2efd0ca2aeda45f3832f814d41e02439a239ad1b7c06e2036f01ca0464605de42e61e009767a1e481f4e0a6a16e30b0615da42e150f49051007adab85d6e3c29a975941001177cae15170b8b71c11ae88d65711822d808b22db80bec0bae5188e1ed742f4a651c0da8881b433f034dcab64100118be9f26036a2206d0cfc041a2a51040145dfaba5909a409a604d383cec5c2a2e1716e383c5911ae88d643c621128115c0510174e814210ab20a9e5c4b0e0e4707a36f80dc00e4e037a01ce14dcc2efd0ca2ac69430c018640c340c3605ed8ba054646843e06dfa1b805c2a2e1716e3837f81c1e07a9446b2b9c47b3410055cdc840e056f8b9ec5c2a1ea61156058e471bab85c5b8e0dbe046b23d990dfc0e0e04570144043c0285a5c2e08d7446b21128115c2e1503d4ab71c1ecc85100ea08b8bc3afc8dbe0707075650ab2285a177c8c5f431823118becc235d11ac844a04570b94115be2e4202c4a59756d0410055c8c2dae425c067b8082c857902c4216652b441c660802884a020b2817ccf745ff915be06f049b4858e836d236dd0cfc0681067d8349d6e5c12790aa28650462fa18c113d409ee027b06ca02ac4150413f48e064703a36f80dc006de06f381bc04646b51e5bca6cba14d4b1a60db086d9436d233dc19f4067e069701a680d320cfb06c705f61630c1a215710aaf65c109673436c21b691b6e8cf7033f01a040d100cfb06938235d5b96235a557a08d7446b2b8082fb0258a4c7f0d8e4364219f80d02069203402dcb849f219415ba61673065b2aaf419b608d7446b2b7003622044a16ef022b80f188f1642880b79412b685d402a702eed378414220b98252a02ef24e184fb489cd09dc89c6328f0551429e0b691089809ab067b8662c1ab6b632080084ee4427a0f9836c21b6919ee067e034d033ec1b1c17d844990400424f21130112e66a65b80235a0e288e2b46df01b880dbc23235b0b049e4849011605b7017d80bf7854cd211e12a60800849e46c721b210cfc0681034901a000952908f1037089733070d8b46c721b2119ee067e03408346c0d240680582908d7446b21130112e66b6127c8dea039401779177685cc04ada780009800c9f449d219090de086e01ccd2ce85aff040056b98bbe83d083f28bec416f87ebc913c2ac4399c1cd6b58e127c8dea039408c402ef41c69184c17240adc05de42c4a597439448c1c5904ad58037101c696a2424f90ca285d205d30198912b6863c375b0acb02b302b38080a040805e52d36836f21b850dc89fd046df01b881b940734039c839692b34190864fc19450cf00cee0cc50b1f56ada38dd2a8e40360bbc92c8163f053c0ab106e14a9821b881bd40739120f932c96a482cf85a9c2efe0a64807215de05d10587216c115bc92ce0adc0aef161d0a674945056e36a309ab09f1040145dfa16250b108ade056f88f905f5424f9464686e14a9821b88174e05d458db2d2f4acfa1a4119ee0d661674066343ec4154559d007d8568322ab8590486e2039081c98123e06110cc6a297c1acc8d67435a235a91ad69f1f47e523dbd19ee0cfa033f033fc0d0226f8034301a401a140d1a06bf01a280da806c2069d01f6911ae88d643182b29965d4b3b40c22198d46b32359d0d688d6b4f8fa33dc19f4067e034081a180d2006980685034bc1a9c068a035701b501a7408d7446b2b3a4318459cd0db08cf706b3198d9659ac979191a1b850dc4b20a0aa287d842c2235991ace86b446b5235ad3e3e8cf7067d019f819fe0681034301a400d3006d80685034681a5e0d4e06bf01a280d5c06d40361034e82ce608d7446b218c1590486e2039081c98594c2cb3164ba297c1edea6f803ed2b2d8113c88ff061d94db824f212c812be2d1a093c85514328252a0116c2c764254a29fc198e0c3b04af8b124590e13ba0ca0aca2563b2331d64841545592e852e052f81f011edea6f8059f017440c94091e0b65049e4277227790a0404f6045d224fc44f412790ca08fff045b0b1d909528ccb04af82d285b5c156113bc89ca4523014644dbc37a80e50073914dc132c8737a39d91b7c0dca072701bd8aa9c732113fc26fc293419410c22198d46b327c7d19ee0c4a364522e7080316c70ca30dea4ae10c8e0cc524f9272b099a0c91a3ad872721ca11b7c06e206f381bc560ec37a960d4b1604ef48ae009dcac5013bd0506450324345135c277e135e8baa08008bbe446ba89cc4498247b420d017804dbc1001124c89274214820dc40dc100148da2efa0aa2852e052f8272961ec25dc45d49d5d0dbc86e146df01b881c9c0dea4ae909b713b70ddf037b2c1d8643a26a820022ef919ec0d8b58150dd64376236f80dc40de70378ab8c86df01b881b8e06de03788376839c824ee0802893e4473211c91176042e04ada259c49b436f80dc406de583705bc571915471bad06f1450f07284ae905d10b63093e4328a14e40a741592124c892742002127911ee08fa295d05ca031e0b578647017482d8417a50aec206e57fe2cbe127c8651429c814e81f5e856442e8816e4d94c493c71f410a040dcafd12b3e86904349233dc0cfc0d6606d3036390534ae8446b410010aa28bbe42970af6457908cf7034d0369818be94a80623817a50d8c86c8467d01a040d3206800ce40161916168aeb040da27280838276e57ae19c8579920c2430e1f3386b321ad13e3e8cf7033f0362c0db006d43daf0c6f17ed040042c322c2d15b45992177c8d6f06c58ae442f4ca8fc177caa3212c285e9912222a4857505e98200212790aa28fff020481028102c088604450222c088c094f03a101d101d340e9f03aa01d590eb00eb704030101809420947050f2b958453ab9682e902a78191c19d20d10868a468ba5e9919ee067e03408362c0d680dab3e690dd60230847195c2a10c813342b8a571f0c470575059495c68ae18fbac158500bc921449dc29a91aec2df875dc6de0806c33dc0db059ce14d43aee0aa28bbe559e22968155c055202aa014b814be0e9643a4a3aed0cf4099a05bf0ad850bc02b6d097d01d0156de1f420e8d0c3a04d71b2085df21a210d1497a6467b819f817de061c034c034dc13b69ba813950bbe43282ad1c0e8092fa434421a250d148d174bd3233dc19f4067e03408362c0db00d2f069b836ac0bd28c5f462301810196c89db461d89b784658acfd338885110747a5f282a2890d136431b44048f09d5cf8b41545177cab014675019d82ce68ebb436c21b6919ee067e034401a681acc06ce06d30363825f404ee44ef21d011354099b1587817a50c0404e1030203038138c0e8f462f23a590a220a66158801d49161685b4158881d19135628900e9309e60c3d0b7b55810bbe44d7017e809b007464ce201d250a82053404538aa6d0b680b7b02c30752953881d49557a12fa03a02266c55d6a58a03a3267100b7029b21544818c10da8867e069b8277909b00749475da14d15604aab453642ae1434d2aaa419ee0746475da362c16f6aad208028bbe427722779137c0ebb45bd8ab010ab40534053301d251d2c89ab04df827180e8c8e8f42f4a362d19ee0da6062fa188808c20a1747072383d1b7c06e006eb036fc45ce6d0a45d219971185103c834421a291a2e8cf7033f01a041b160d3706d599a092bc83a3d55420461045386c2d2cc611c6338885110747a5f292bcc2ef90d348d37467b819f81b1606d4132485e98200a1ce5378286e2043f821eca79c4d590b9805de47272393d0e52872a46df01b801b8e0dca03800381c1bb40e2e04fb211c5414e1592177c861c05f7827790d348d37467b819f83750068a0747a4be80a20074044cd8229c08c20ebb4238a19e81bb4941346e381730a07c2ef90afc2a3542f0096280e8caa3f42da0a95d17dc0bef04ef21a691a6e8d3a467b819f80d0206b106c581b600da80d6b062fa16113dae2bba0c6097a6036a27f700cfc07404ce2034dc133609de426c0229c0e928541053385039201a8e6f439ca36f80dc40dd6037089d5c47342ef9547206304a90a1b510bf454a6177c8bee05f7852ec2c34a6c40e8ca96e54390bbe55172301c0c084dde177c8c5f4f8f81b511616867e0607141485df218c12ad48da6436a233dc0cfc0d8b069b817a5181c13ba0aa28bbe43282a6c853a6a9e1062fa7c7c1b4c8da7436a236a91b568cf7067d019f819fe06810352035681b1606d8068d034bc1a9c06b0069b835781a2e25790277227793fb80e8f460702718136e87404ce20161116169b5a074b2266c0a98053214f2a336c196c94d1054b84bf10ab085a1024884808d9d2919d0dc406e14eaf0bbe4302013b91a6e867e034507f700e80899b075da6d100ba20a6a13ab9f6485df217a51b168cf7034401a681b4c1fdc04ef218c10e8099c404d5030dc133629b7455d0229c09fc8e064703a36f80dc00de707378393c0bbca41f177708a70a0722a1c45069b444eaf067a1d7709e614b70a6190ab80ac60806a1ce10e7486e006e38383c0e0404f114c9a36990da88dab467b819f80d020d8b069b8345c4af204ee4fee03a3d137c07404230850885df218c118bea649061d818882a3005e94747a362d0a128cf704df150a85df2194152daa97d03182317d4c920c3b066f1a6985df23ffc1b4c86d4467b819f81ade0d8a06c5834dc0bd284ee4607018100b2817420b723aee4c26290614b3a3a680eb00eb751c3279b14aa8a56852ba29571369018c118be8c3b0311294f831883eac0ff8a1da1ddc0f0703c3285485df29b49436c3ffc14d60e9b03c881f2452903e7e505aa9465324a29ac1d36079103e481f481f549dba0800855145df219410bd28d8b4363236390d908cf7067d019f80d02069a06ad81ae00da20d6e0340013b913bca6d702c5026f809ac09eb040da13804b228cdf02ac213105222291c143b23e2d1ecc8ffb4325024780ba2054c52130bbf4328a18d81f1c87b447ff27809123c054c039a25608294c24f90ca2853a07bfa3ebd0c94091e02e8814b11776924f1c3d0400449f22ef90ca28fff05c38171017160754077f01f380fe08fea1369018c118bea649061b830ec2a3005e94ca38362d0d8c8cf7067d01a681acc0699027729b5c1394885602c222b58176c92c816350400424f21545177c865047ff8a1d90812088604a781d080e880e9f03ab23ad8080c04a104a38a234514a0630462fa99241876151802f4a362d0d8c8d8e46c7a33dc19f4067e067f81a200d2c069a06ad835980d3206aa035901b681a961fdc027722779196c89ca44d5827ac1894066e066f8289c0ab08a4a42642124015dc2c2e177c8da6436a236ad19ee067e03408362c1a6e0d1702f4a13b913bc9fdc03010271813560740474b21d2513361b11075da90e4fb142ef951008da6436a233dc0cfc0d8b069b817a509dc89de44e3026acda9c2ef94c9205e946c5a33dc0d3409de44d581d250a683aee177c8fff13cd8a15050d607f907cf89b48509ca649142e85e99433a1d701e7e0fc74edd0bbe53690a1390ac0285d02f4a99251d36079103e4a6d386c5a1b2119ee0681034d01a0013bca6d704d5a67d87ff83a181dbe077a03c0a266933c410010aa28bbe432829b480c608c5f461b830ec0c44282d5404a131013362624531c8362d0d8c8d8e4364233dc19f4067e034081a681ab606b80368835b80d0004ee44ef21629314c1001177c8fff07cf899242a30194702f4a1ec51b1686c6467b833e80d10069a034c813b913bca6d704df013d80f8889ca42a60213c08d20ed64230814441fec8a174325024780e10852c43710710820021005127c8bbe53f322238111e0448022483a6c4c9215180ca3817a50e908d8b4363233dc19f4069a06b301a6409dca6d704df03a5d1394854c042b014310b088e0e456b036f81c6e163a0800893e45df219414f86276e43c8899242a30194702f4a1e311b1686c646c7233dc19f4067e034401a680d3206da0277227794dae0cb6427b03c7913948cdb02a60213c08d21b1113d107618200224f9177c865043e4899242a30194702f4a1eb91b1686c646c7233dc19f4067e034401a680d3206da0277227794dae0cb6427b01f0513948cdb02a60213c08d21b110767211840a22252c02e88247812b6a459130f0401449f21545177c86504473823b811de0478077783c384da40630462fa9924187615180ca3817a51dce8d8b46c7233dc0cfc069a06ad81b6809dc89de536b832d9137c09ab04f581dd919be0eea4298815300ab085294262038791b7c0ddf09390bbe4328226684cf026d343190319c195e05e4065509b701ef6a73202772277909ac275c429a07fe93aa89d1c1db49b440fbaa100510f49b760800840146d3233dc19ec26d7040da1f19109405d10da204224082c8484213b040043182317d09ec273b040da33d919f68cf7033f01a200d24836a0800884f0234a1a2119ee06b606b781b400b1496460800869a469ba34e919ee067e0340833d80d2006b1035b035bc1b1606d0034501b501ad60c5f43ff216280a682709040da21280802a6e80da2010590908270f0627217443ec890ce043f0eda8a5402c9d3f320eda4c37821f8af7c100108028402041709bd5119626f803f7215b0368805844577210592950087a0247061bcf8b431f80b92090b4de70eda4acfa6398990215c4a93c2c2d0b0c8ad61374215b00fdc8c7e02e48242ca7b410010802881b442502bac189c85d10fb22420436880eda443f041682a8a26ac0a7809de512e05188200213b913bc84e22f8326cf45df236994b625096093c8bbe4328218c118be86221355a18904c9286040603029b814de0f5a4c43014901efc854c0299010053eea85d10da20247821120bbb424e23939083c0dbe020b21c001c1c08c704e5813c428641001177c85e946c5a1b191b1c86c8467b833e80cfc0681034401a680d7006d106b701a0009dc89de42c5026ac09ac04f6040da62d01094084f12c8a11a419b6267d0200a9a041d8e87644ff5092090ba21b44084481059083c127208029b44020b221f9211499e81f1e85310f7d0a66029a0f6b8200212790ca088ea0475812981e16080e132da362d0d8c8d8e4be5033dc19f4067e034d036980d3206aa036d013b90c608c5f5324830ec139490614337244685df217a50c04264946d321b5119ee067e0354834dc09dc89de44e3026ac1dd68774429888e5c3c442ef90ca08630462fa30ec0c080c462f2120e1460b031f8d9b42ef90bd2a5b103182317d1876989208008402026b0649813bc8eca076d01a691a6ea10a467b819f818760d8b036a0989062fc206d0c0809eb12c8a337c2ac412790aa28bbe4328217a5188c0604027721a691a6e8cf7033f01b600d5c0cb6429b029b82ac41279177c865047ff81700170c065a075383aa80efc0eff03cc03e781f740fdf43f883f9c0fe8094a0653832ac4b4e257902f4a3d7d0c0425b103182317d186e062203020311c180e04ee434d234d91a6e8d3a467b833e80cfc0681067b01a181a7606a006cf01a281ad604f002c222b5813341b111183842691c9c8e4f4394236f80dc006e2036f01c001c1c0e6f038e01cf009e225c903fb229a84b787e1a080084014201020b83f1c0836045d010590f748469046381da50a226b3a080084014328a206d109404164fb1232381076066245cb8b1f8200236990da88cf7033f033d81a6e04ee44ef2271cbe0c1001177c8d8b436321b2119ee0cfa034081a680d9c0da6035c01b440d0004ee44ef218c118be860412c88206d09ac187a0800884f042b01380da6c34dc2ad8510e4af28c3a04d713ad83182317d1874434608008d8b4364233dc0d02069a06b301a0009dc8b0b4ff018109183a56f85df243440bd28c5f4270a288849f22eed174e05d4127c895b82e882eed1c9c872846df01b881cde0e6b064f2956464fc4145476c8e4e4371036f81cd60e6f064f2955464fc1b880e50073936170bbf4328a32380c908ac6177e8651463d818f017d486460cc5063c28310bbf4396039ac193c8c9f432410828328a8ed9373286e20727239ac1b7c0c9e464fa39bc191c063c0cc50b170b350da6436a233dc0cfc0d8b069ba254824f215451b168d8e467b819f81ab606920a4f953a929301591127c86514545025b8aaac19450e288e2e46df037281cde072a033122e682ef415454a2e0a1e03c7292b00a983c5e0800855145df22678133e04d1050f24af8328a2e580bbc8e4e4727a36f80dc00e6f039e019891514063c107a932986c5a1b2119ee0681034401a680d0092860ba2057c0b61198c0ecd1af90ca3093e4328a934040de207603b0a159144b00b3a049da3ca912d4090702ef24cb11c9c8e4f4371036f80dc0071a039081c981c4c0e3e073781cf0167c055043312174415de05b04587a16210c981bad458b02cbd141e16620ca2965a0de78198917340a8a02ef215911c9c872946df0371c1c4c0dda0b2d8550849f237a80e10095b42a7022fc50b43fb900bc38581c360a2b147f0bbe515c013b949647b460c902faa080084ee4ab622ea82a8a14b849546d2620b4951048d70650434d234dd19ee067e035481b50364c1492490c24ee2b3e89ce0ba804600abd24224122e093b4200a2eed2a600729420b2371c08400dda08e104d633430bbe46d321b5119ee067e067b0362c1a6e19c802f4a27182774805849f424f93bc2090712b70651481625631120c06e20cf021ce4ad8c10013f4899bc0d3389ca82a60899c0ac8893a49e88e2b91db21b880de20e6b4779245b0801099e04cf89da820022ef9133e04d0364b06514dcf06de037ae93890bbd0bbe434821a4919ee067e06d303638f6d4303d29de6de60ca28df646fba36f80dc00714072701ce00ac893890bb90400424f21545154c0a960254a1110111411aa131e124a0aa2854814951f580ca3093a43251fd7849f219451bd40728039c8256d2b6217721b7c1cd20802893e448f019283fae1fd00fc3212710dc409060242037a80df8095b420b22a68174c0857130f093e4abd24cb1174c0b9a12b720173ec709e7140f0beb4839093e517e06519122228382a8a903d47dc8a5f029701dd11dd68788520881df147e88d7646d615a12059240903c429028fb1c36f81c3c14b20864901e0aa28aae47dd055151f72297c0a5c07744775a8fd00ef8a3f802c3254851ace861c067d0536d1fbc2b5c1df685c9063f131b85dfa8c8d0dc89fb446e501924c8ec8e981df6a3cd04cd08ed90dc406e10378839ac3f108f8e15ee105a0f108bbe51d681df14778843211b588f540bd28d8b467b8357c1acc0adb0b0d0beb0994a31b818fc0774426c0146944b8277a0c04099a11d608ed90dc406e10378839ac3f10078851d681df1470e8cf7034d036984774093b44839ead85df210c846d68e224572327e127c865146f501ca00e72132c45dda1728172c8bee46468d762ce68788436ca29a819f406aa472f0bbe51a102668472a967343c421b650db48a6a067d019f80d540d8e02f4a1808127ca3840ca30bbe51afa10c83f10237f430108dc546d6078851c3a33dc0d340da60ca404ee849f219450d52238211a51f8686430192844b63bae177c85e946c5a33dc0d340d5f06b301af81b0c06ce06d301b5813bca36f03be26d11191c8dac0c6085864fba235e8200a24f916740ebe443f021e8362204164370a4f400dc413a212b71f883eeb23443eb7093e4cdb8665c4612893b449d21b881bd40728099622eed12d404c012b7058942c4215e815ec0bea42b804168371037a80e500739099626d385ddc6ec431d41928fc342fac13341b44119108be00f10a3394219029a8fbac2ef914d422f246bf233e81a6c0da704ef2136017de09ae03ba218c10ee48541118601df1336e2323049da24e9120c8152461c1006177e8ad6056b81df1460e0bea42bd08c60161c86120f11093e438ca1c691b7c06e206f381ca026588bbb42e61552821f0110020b42ce83e823afa0dc4072c0735a2c1849f219451cac872c46df01b881c9c0dea039c84cb1177685cc2ce9133a12b709ae061d0bf68b39a1e210db08a6a067b81af8168c85a442e3031b89b94713c6f3c18e85a5c2fa90ae07dda09c4206e08029923043da2d08200233d80d3006d8040da59cc11f609274a9e21a391a3c8d1f4c0b833e80cfc0cff06bf036780da8069c0277223ed167c21fc20b41001177c84020ab60107009ac09ca4302018b93e6e187a135e04d8040da271c2f4c2efd45721fac464fa16210b12860c05ff8bea8c010bbf8200210d010de206e177e865143248323c17d48c770cc5093e49caa1b880de2093a515322468127ca09112b705644d219b318200a24f9401e1a8d04ada379d1bd48dbe03710377c0e220714072701b841276893a4247010590908228f42ac93c582b228a280ca28a8b433617818328a1510ff4c505436a44154200c379d1b7c81220830206e272a9f164af7a504cff4424f9208695ef4f8b21b880dc206f10d5c270441bac9a4327411f9911ad04004fd2266f009c464a219ee067e034d033ec1b1c893209c8303e0aa2852e1f1f093e424601530a6f41001177c899e04cf813441e349b494517a6b0c69b42718fc3c19410cb0870a40de20850ac910f02f3d04de09fd040045df26eac339005e9427722779138e6ea6177ca0f94fd2266f0138e09de426c05e99037a0c6849f2194543f68559025a025b8150e0a8a04b58827012768ddf437821bc50de48dbe037001b881b8e06de037f038381cac0e6f039f01c700dd80728071b019894438840145dfa870d15be0ade020b22fa90af2220d0b11055147ff86ba41fde07f903ab01e040f340f9f03ef03f7c1e9e8fcf42870828d10642eac9e443ffc1756220203d8a18a4368e8a164284a3258192e87fe1ffe143104730ed6846384e985ff82fe864fc76a85dfc8658401e1aef10f9856486bfa82b4360c2bbc2d847f1849dc194543d48cb710e021208127686f14371083b90e9c19451ffe066250ef21208127686f1437101ca041be3fda0a9804e90a15065150e8024e91bbe86f146df01b881cde072803312837c1ffe3fda29220c7f16af0401449f23ffc091c0416436f236f81bbe0e4e049da25a82f023fda0af42faa345c2c7e1daea0e51f1506514673010050ca2a1b0049d2377d0de28dbe037101b781c940e2b020b2159119ce54720802893e47ff81238082c86de4fcd036f843428ddf0727016b81276896a02ee0ff68200a194542c48dbe06ef81c501274856442470339c4302105a08028bbf4328a84c8429c20d9105e885e9196e0c8e064f219390bf80bea5023818280ac88ce710c081059091c7da21b7e8dc64fcd01b801b8e0e4b0391178285dfa82d942b62158064f219390bf80bea449f22efd0ca2a0e1464f283b40cd0060a10b1236f81bbe0e2f071b824ed15ce0967163f0401436f01c801c940416459f012385b342efd0c90214f17d504014fe107ed0822c1a991a9c8cf7067d033d81a6c83e618ee83420802893e44b5024ed1bbe86f146f3236f80dc40dca036f039281cde0e2b0737010590ac886514247084e4173c198a177e865146730339c3fae8c9e43050b6785dfa19450904093b46efa1bc10de28de646df01b800dc40dca0390039281cac0e6f06e5837bc1c560e6e02b2222a812dea11143348198919cc0ce70feba32790c1405b042d30b3e85dfa327d41c20bea45fd969b82932641c36cc10010c609f33036a267201036867e026b152883711041820022ef93378081b507c855b01ef607bc0bd304004cde0206d135e277a18ee11a819b50bbf432483279182c295e18f414860b987f9a0c7882da0aa28688034d02779135e116c44c5979e8acf87fd5337804e232711325177f124f0dbd0b9a2f03040045df21360135e412a2b3e235e1cac872c472d236f80dc40dca06ef837a80dc87f26417a11a8066d25e281cee873c46df01b801bce06f03f9320760cf701591410a81f60ca08cfb4f93219f818947d52080287344737236f81b9406de06f310458200a19450cc48e6f439ca36f80dc40ddf03709045867b819f81b1606d8036a10de830505b0850704f28f9a063085cf096f82e7096f87ff82ce82cb83b5a17ec8a3646cba33fc354424f909680a87049da13c51bbe8dbe0e010c27079522bbc2c44690d036419451bce86f646df037281c9c0e7605dda1779174e4e260c28327a153c232a0ca28ddf4378a42251b7c06e20673839bcd7c424f91276896a02ef239391b7c0de73f93093e4715a38b90dc40dca037881ca8e9cc24f90968096e33c1093e49e2895b82002317d3e4c06d4440da66f00cfc04e228290651471581ce4d99c24f90ba80bbb472721ca11b7c06e2071f01bc40b34897e12750401449f22468091c095b46f3a37a91b7c06e206ef81b842ffc105a1c9c41460802893e438a238a91c568dbe037001b880dbc0de7073301bc41cd6093b449d219393fb40416448b8256d120c09070c85093a46efa36f80e140e1e2a63093e4816215080dc40dea04ada123012748ddf46f3236f81b940e1e0737029590a38193a1276a0141275093a4fb305b2833d07a29007900d8d48824184adc801849f419450cf00cee0331239bd0e728e7646df01b881b940ddf037081bd8fe4c7f1c820c19e87ff424781274958314ad1e021ffd07344737236f81b9406de06f383798fe4c1508b69440b0d1a4123012367f0e080085514fd2266f014be08d744eda2359083419ad422609b7848f07648ba10662837101b84d5c419451c560728039c81591268e17720800843902c3210704ef41d4910ec4bea121404840c8510f03e210bbf46efa37991b7c0dca072b039b8fc1c2efd0dbc86e446df037280e680e5a3f07093b4fe3093a82461fa58200a24f9091c7e9e3f4a105a1bcc9fbd46e5018481cdc327a177e8ddf46f3236f81b940e56073702fa9184c327a177e86de4372236f81b940734072d0600864f439ac3f0c8612193d055145470506820b224680904256e337813ba127c86514af7a6f3c3e2c9c930331224680ba46d323f2e24fa08b20458189d06de4370a36f80dc40ddf06f5024ed127489073567040042a8a20d80838061e429e09ef853507888fb5055185dfa1cb01cd60bea464f217f032742efd15de05d10587a162117768bfa072722fa91b7c395a0af2105a0ba27d920ca08ccb06638b478643031f81216064e449da39b91b94379a149c855214970b67449d239291b7c377e36967d8a3622093e42e8855e9091c091a0d70095b82e89f2787ff81720168e2b6e0e5007390f8b866284238ae7836d0cb6820022ef93e3e1f26062fa161916168da64575833dc10368d8b056d05e982002567c34e8883611af05410453940e833f033ecce441279177c8fff060706de512f61742373c177a0ca08cc706658b4b8f898c5f867b233ed19ee067e06d31f298878221b819f69a74033f0657831845ee444f46e785ddc33d93e4633ee0b746c2e19ee067e06d301b68f8cc35990d688cf7033f01b600da8167318bf084b103705ca2f03103c49e8893a8984901885df216192f682c2e080085864f81a20d82f1a362e112e08d7434421a2919ee067e06c581ad008008bbe42c322c2d20a0083602f4a235d180e0d174a918c5f8f6b8c5f823205088200a67f0201a8e6f439ca36f80dc40ddf037081059208885da02ec816e8929c24f93db0867a02b083ff8201a8e6f473b236f81b940ddf037b0256d0b7468be0bd28c4618bf05ba3da10bbe432823128188e0cb6482e85e984e305e9849f27a881eac0f57453507800272a86e20378824e93d820bbb4727236f81bce6ace127c865142600256d1bce86f646df037280e2207140727039d80bbc9eb1467387818331419450ac8866c0b288a8b849f2778412b68de7437b236f81b940e4e073b017793d1a2eee0802893e45dfa7a310ad0056903f2017b017bc0fcb453504e550dc406f1049d258bc12b684c004bf02eed2cd2393a39ea1946127c85514f1aa29680ab40aba02990299c14d4061107c7a1e880f100fae07e501fd81d7607a107ff01db9143c0876059d052393cd0095b46f3a1bd91b7c0dca0727039d80bbc8bbb4328a1748abdc79340ba810890f318246849bc24a80802855145dda39391c9e8dbe0370037d80ddc0e0704c3a243d115c082e02100108834e819a8027f22359186e415e0802891a0f21224280ba80bbb4a9803939082c8dbe023112fe8328a6871126e8dbe0378a42251cde06e205d504cb10b94198a0b92057216ad093e45dfa78003c5087a005ed02f7c0f449395437101bc41274962f35671e1d07ff04e550dc40dde0378824e91276891a049f2782c4adc10053c041395437101b841bbc06f1049d224ed20a60401449f2782c12b69a910d21a243d084077f61bce8dbe0727017793c084f160cd20b5e0c9d05410eb79dfd85dfa7758328c24f90e689dd42741093e45dfa19450ab2054402a0877ac12b68de7437b236f81b940e4e039a039d83bd89dd636170ffe36170bbf4328a77503bb69de1437104e550c680c6a03270ffe8200a1b840de2093a449da245c829477641ffc68ca177e86514ee5a18d018d4193a127c8e6b473721b881b94072806f302eed098024ea0802893e45dfa1945272a86e206ef01bc41bfe0e670735869401274893b448b813000918097e0487a2eed08440e4e4727a36f80dc007000707039bc1c0e0662427e213c93b4e064e464f217f0321419450c8c067102748a178200a24f9177e865142f8817c80c300c3605eb02f6c1ff687a94535019e816fc1d410eb6215043afc8dbe036f0379c12b685d405dda393d0e5086e003710381c0de2093a449da245c082c8420021104fc8200a24f91bb60ddf0703039381274893b42ef22eed098019ee0eb7813f108446b3e0802842002e4890f8200a31583a9609fa44fba10843ab28dbe06ed8377c1c9c0e5b039a024ed0bbc85c90487a14780c28327e0802893e436f0379c082c895b448b824e90de286e2071581ca00ac889861777093e47032381d1b7c06e006f381bc01c54095b4d1a893a849f22a1c3a7009fa4703a1b800de00e4f0823093b849f2259c096c093b42ef24cf4378c211858dc2efd0ca29d250e87a18d018d40ffe433d02df82078864e43710e6b849f22efd0be205f207fda19e816fc103c437101b840de2093a449da6ae139260dd646ed236f81b8e0de70394868604adc24f90ca29cb40e63073c51f968fb6433d02df820869bcf0af7a1b88120e06f1073586d001274847244bf0256d1bce8dbe072701779177685ca02d4019890ce4193a39c6867a0806a3f791cde873942de036f80dc415ef46eb0377c0dc21ab812751cd807aba3f790b7810434af7a1b88392606e1037887044e2cc2df8208686e2037081bc4399a07a64af7a24e9120e1b4035711cc942ac81510150e701e398e9c932bdf0b7e38b3093e45dfa2f6817be07a243cb219e80b7810434af7a1b88120e06f10da0058bc1274847244bf095b8200a2cfc38781ca5440f01e890cf40b7e0821a57bd0dc41c9306ef0243d34866412127c8bbf4e48a17b017bc0fcb433d02df82086965a0af7a1b880ac886f1049d225fc3926162f12b7093e44b39b8f849f271f01eae867a05bf0410d2cb415ef4371015910dc206f1049d26ae112fe0dd646ed236f81b8e0de7039499e58200a24f938d6900d4737a1ce51cec8dbe0371037281bac06e1037b011c911cc99e1022910128e2da114811cc8dd646ed236f81b8e0e6f038b01ca40ac89c5d45cd016e82ef4194533c8198a38b28b7e389b093e4821a57bd348606e204ada67700de20de7449d236f81bac6ae2127c865149cb02399267c1b7806eb237691b7c0dc706f381c5812b6856442ea02a7c2af62eea157c05590e1301e881eae8fcb02a202a1c127c86514453823991bac8dbe06f3839bc12b6866245d506ee008c01a5434b905b90821a6d100dc40dde03788705c0802893e4af7a70450968081f07a521504487c1005103c0f16454381504121e57be127c95ef449d212d03570865146ed24e0d1b8e066c281f0401449f22efd0ca288a70dbc056042994931f4473219890dc40dd646eba3769174e072c0735836f80dc00dc706f381c001c1c0e3e039f0381c0e38073c038b0256d08c014940a3682fa909e46f8a187e2faa288c0c3f020b213f108600bfb030002cd90ce2326e0dbc0de720251b1602b225f010e2c845e06e39b9a85dfa3058274c39bd1cec8dbe06e5037581c9c06f620730651454f019c40ce4050945dda493c707439bd0e728e7646df01b881b940dd6037081bd8d5f4118408e48dd646df039bcdd84229c114c2a2e1356187a0ca2866243149b6c85451b3b82cf05a28ce4013604ef426bc40dc15450ca086a2036c032d91896054a0a0b05de45dda17289cbc1ca5372e8dc7045f037682394174416dc2eee1c9c872946df0371c1bb40472447321180af5c25a8355e239a127c890704ada379d1b7c166747271b2f8473257551bac891b045f036f81b9c57760dc439fe1cac8dbe1cb70401422882298af645b0c328424f91cde8739473b236f80dc40dca06eb01b840dec04724d56901382308194508e485d106eb237691b7c0dc7071f039bc0e7c0729059b240340cc48bbb42d602a7833a412790ca08a6f0a29049e42a8a12e4a57c3ffc2e443a590a621d2615de2c3e177685de45d3187285938c4e84ada2eed249e379e0aa28a1e13b50651473781cf8d894674d174c54c2207894bd36350dda49c1a371c0b94503e152c12a61734336a0ca28e2b039c86bf02b2438580e200a2a0a550662454f856489d0071482a3055882e505de849f24f1412b6854e09dc9a3c8d1d0bbb84bd0337cd45c19b862fc19410d4406d8356506d8196d151018bf06304a9f84f8823922399080288be2aad040142392678408bc105a0a9c08bf02b2268dc239419d03314379d0dec8dbe06e5039381cec160a0ca3055143282671913b4869a469b233dc19f406a2036c01a8035620cb6453f198482a2066282a701190aecc1ce42b624cb2127c86de4370a36f80dc407140996225b82b241c511c568dbe037101b780de26b92127c865144b702a28bca41b886f5410051274893b42411acf8200a19450b7419d3020b21208127699e046efa422517340dbe02e916e3857d82738118e10c6117e256e091c105a177e8651450b214290ab20a9e04e70198917d48b972bb70cfa1a6d0cfa1a9d0401442f810b850bc1ab82ac41005127c8472447321178117e579e080284724473210b80840105a1234256e196c8551462591a486ed255a02ef4100508e488e6445f0227c20b419412b3e045a050321a891a8c8cf7067d01a201b4c06d90235218c120b4044a061b832d913f40c3b0f1505514328215613380281e0802893a449da245c81342e98123455ea093c85514328230ec196c86d846dba33dc0d020d3f0693812a50898053e13df049e46d32369d19ee0cfa034801a800952844c201f040046d321b511b568cf7033f01a0419ec0690035a0345cd30c32d924fe17a6109e235a2b3e235a082c89170231098782320987840da43c02b3e0b0b421408d68200a11c91bac8dbe036f037d8082c8917130f05ba0d1c06939157468ca2350064226531a1f0d0b813c833fa0ba6048d0422449bc1aa9310c8cfa033e19bc849f24e550dc406f1049d2130012fe0bbb42b221ca91b9438ba157c68aa0e2c8dc71bb5097f0ac90551452f87be89caa1b880de2091a12750bbf42c4a681017ee2faa0ac2100d4737a1ce91b7c0dc706ef838180e04093b427919fd8703a1b801c9e5612127c8ddf0727024dd09802eee0802893e4328a1c010e048dbe06e38377c1c9c073a05dda177909800baa049ba198908440420066b04fe85dfa2c3d0c141626093c86900ce121168254c6778200c4035127c8e6f473b236f81b940ddf06f701bd812b684540241025bd0bb424ee127c86de4370a36f80dc40ddf0727037a8127698d70bbd06514673817305dd41140473424ed27a24cb20840042213ed093e436f21b851b7c06e206eb037a811cc845212b7093e4328a1b852a6086e202e9037a80e72132c4ad8895b8868862e8200210e4c82c1d810a241e2a0e8085120e8d0d3b0351152a8625829fc65b43b290a243d1e08008866021b081b8c1099068be597d886efa1bc51bcc8dbe0371037281cac0e6f0394039b8c03c1001093c8cf6034805e9c40dc10010d10868a467b819f819ec0d37306518b409dd0bbe4bec027792f4c8c5f427722fbc0c0817a60a9032da0e32871a471b236f80dc40dc7072b039bc0e500736300f06110b090b3a0fb106904349233dc0cfc069a06c705f604ef430ec27c410011036916c4c098cf6845d0257c23441001093c908f04af8206d122c124a310c196a467b81a6809dc862c0bec21b191b1c8cfa033f035180d3c41321a7606a20352036bc13be0a270503a14910c480c4b0c8908d7422617af836d167383442345919ee0cff036c035782ce61562093c994c0aa3049e42a8a1a100d100d5b0234215610962227a0962095f02ac252582494181062fc2ef919ec8cfb4340233dc0cfc0681034d036980db406c804ef259cc0bd28bef0c61040045df219410bcc06160617031791b4c86d446d5a33dc0cfc0681067b034dc1a2e109c10370c2e18bd04d6044b85e484ef42efd0dc898cd46e5030980c240e5a17d5049e4277261dd0d34848a067b98ea8280026b827c410010aa28bbe45e783ad81e1607c64c37a206d151c09bf033e263a519f41aaa320863c610d6206e0802893e45dfa194509a404d405bf05b4812b68de7437b236f81b94070c0727039d8147e8bbb463d16468200a62d4c714100119ec18754213081b8c5c98e9834804a985df2194118cc0c670a490401478f18e28c3018d6820b22df8127c86de4370a36f80dc40ddf06f504cb11276896a12b7055145df21941151c09bf0c62a13b918cc0c67309306de4370a54c11b7c06e2039a01ce42bfa4cb2314010020aa28bbe432822a38137e18b846330319c0fd48524430885444354c611d314686110fd105b9311d040045df21388138c081b467b21a0119ee0681034d01b202fb06122314a076242880ec68288814487a34100130d617d8308714434277261dd0cfc069a46a3833dc19ec06a40354836bc10368a2704270149120460506431206448c1821730bffc10011036867c467d034381a8c546e0d5286aa467b833e80d3406c60bec04ee820021545122c048a040da45b119ec84c6302b04ee4a7901a900d520a27148f095b42e915b1867b8d7f876d214447b3c3b5d0a221eca080086c646c7a1b2119f40cff034081aa81a960680307b17f108010400424f21545177c899e04cf8134009a2080f03b0213b10a22069a478ba33dc151c0686035101aa4140c951b44bb8a478a54869a8a0e85248bf909de820021545137e0a8e027721a6919ee0cf6035201aa410368a27048b0a47849f219451bbe908946df0379c1cde167712b7081b427104ee849f24cb10bbc86e207272393d1c2c0dbe0370028ac1bce0def0af28256d090c25be127c97f304ada379d0dec8dbe06e5039380e680e76301f0d1b4a1217e9867b811f0ab4c33dc08985e3212be227a10ac206e0b7260360c9250fe0ca28bbb42e90198918f4064a0c9d0bbf45bd81779177695fd4309030985f5418f85f542e5cb33c2df8090824ee08028bbf4328a1348134c04d4051fa14a918f45b120b725e02135c17a619ec1579103706904349233dc0cfc069a067d97e3868da347d19ee0cff067b01a7009dc840045df2138421c605e94ab6081b85a3216910cc81722187417a6177c8c1e2e41040045df210d010de081b4a99a1a01183c0610034081b202f4c1a04364419411b168d8e467b819f81b4c06da082d0550896c4135840dc15910e28871646df0371c2bd60dda11cd040047ff820d8083205c816970bee060385e982b6081b8a18a5e74bd54235911ae9092022c0225c8b642ef9183e060e0bd308af09530688468ba33dc0d0206d806d5971a863d0cda867b8690845b08d686c5a36390d908cf7033f01a040d100692034010ce8331217482ee434dd2838235e09dc8cb64a56069a867b81a2046bc1b88396419450dbc86e146df01b881cee07392a77096713f70b3e0b6105d10bb916910200a1545177e96e20b8ea2b28159e056802b483a7c0ef40f2603e483ee80fc20fc702f602f781d9c8a1f0bb2a2ce80fb285cc0587a597499645d700b98132c42ef21b881c9e8e6b037005ce4b3145d411cd6873643710371c1c560e3602b222c3c0a2007d94a1c07ae8328a5cac2e608dbe073785ce40cc48c8f064f25d05161e871a437101ca00ba42eee18ac07d9430a250c40e5c87ae4371014409c24315818f40b9a064fa4cb10dc4071a039702c3c30a41c500e320564458781440b8fc194518360611064f2327d0fb28c8f063d02c390cc495470e3306100bd307d94a1887ae8b85a323c0b985c662ce618c2177e932c42ef21b881c9c872c0735836f80c9c8c9e439f018f817d485d2279106514b7705bec265885de4b75a1b881c9c8e4f431f039ac1b7c06e008d4039bc0e7854ee177e865145cd019891cde873946df01b880e180734039602fa90c7c5b02177e85ea02e601945265885de43710393926528dbe063d039bc331410050ca296820b5681730265885de4371039390dc2132946df0105918f40e6f0b6706628483024ed2d6290e10de10486044f825bd1bde86e0072782e9c5dd41ce40cc487282aa10c8f0cc506a2036c0408c65b41005127c8bbf4328a2e6812d4052144dd02fec082c8c9b4370a323c0dc407390cc5040145dfa134809a828fa08028bbf431f05a691b7c06de0af581059090c09ba0290a38690e1c86e006e3839a80dcc0c9f45fd0424849f22efd0e180e4e039a01779193e896a05fd85218200a24f9177e84d204d3013500c94052a470f21c411b7c06e2038604cb112d428fa08028bbf47ff82b3c0be80f9607df21f880fc8081f02f6164585cd1397849f219452676256e0aa28650467590d2836c21b6919ee067e034d0510d09ac277a1b7c0e3e0b31093e49cf865182e88b2f8575881b8ab40dda862b01c700e6057b620868b0f4371071a845308e682308472838a21c591c5c8dbe06e3837281bce0dda039510398328a379d0dec8dbe06e501c501c9c0e7602b222eed150c05d20cc51609455b02aec0a245882127c8b7e0b178588d18ac0ddf4378a1bc91bcc908946df01b881b8e0dca073784cb11cbc0e6e2c490c5606f3a1bd91b7c0dca07270396c0e680e7605dda17790c2857f61276893a448315b0848f05848126c8ddf4378236f80dc00dfa070d01cc0137605214a0d0535ca5e424180b74093e449d255e91bbe8dbe06f3955289ec8bbb8af882478afc458080ac8954f4527831e832741945150c0a3b03312323c32741945193e8c9e4334819c8331457c91b7c0ddf02dd093a82b2228dc294c577c49f424180b74093b49e8904383108b1a8ac084168200a24f90dbc0de7020b2227c4adc10051b7e0e1a020b21084084028fa1bce1032297909cf057d84318320030f866d424f91bd406fc09d7095b8200a24f911cc8dd646eba37691b7c06e006e381b781bce0df60737837bc0e2c0729020b240342b7e095b454d01230a5ac24f90ca284820adba25b817340564454d86628328a25bd17748a8a272f09ba0573042485cd06628246095b82a10564833f06a182640558849f21945170e05c407dd83e1d1eec8bb7429904cf4816436f871f456310dc44e8a093c958e0aa30401449f239bd0e728e7646df01b881b940ddf037081bd8082c895b42420123024e42638131612a6127c902c4371037a80e50073904ada40340ba82eee1bbe8dbe1c3d093e436f21b851b7c06e206eb101585cb86628844893a820022ef90ca086a206c5817a521a20c2f0a78050585df219410c2c0c2e0c5d04d913bd067e1a6f13b10c610d1b124f0dc70e530fff036a236ad0cfc0681035a035dcaa8c1730a09c3038a59c10051cde873946df01b881bac06e104732114420b4177924a0198a17768ba612b70b0a16770ba71777093e4328a2a681536095b433121bd91b9439da1b7c39be0ca08d3b036c0277d187632da09f4862e482686a08427081b86678cb68a7e0927866d06628254a15242ac415450ca08cce053d81688240c10012400206e1454295a0dbc86e146df01b881c9c0739210709df204b067e069b89de85aba53d91c8c904b212b06811b570cf729e3058649d80630859b852a12760161a15f42d9e140c8a074313045c83282312c21a2927f196d06a206c584344282c33dca85433dc6d3412790ca08a6e029c0a078a4f8927834d04ee8200a4cb10dc406e1020b2114411cc8dd646ed236f81b8e0e6f0394932a868fa33fc0d38277a08e488e6423014aa899622d5d0dc41c920dc2105a19ee1a6a0d34277a109e281e085011720aa2854a0625818b91b4c8daa467b833fc0d200d5e0a4f8558827a0277d0c3c8d3b467b86ce84ada1591267e379e1ffe0d7e06c3817205a3422980b98096f458fa1be51b8e38ee0aa28650469781b64196c8a7e053d89b78200a24f929788dbe06eb0239908e484510230022f812b6841646f521b88370c52e049f435ad0d020d3a13bd0de706fb0256d0ba80460130f049e42822281d12f41172097815621036848909530cf70db10596163708a612b70cf70d450626059b8c5f827a09df8200223d808f8081b456d810a8585412790aa284c604c504a98200221a80870206e189632da0cfc363a1a3c867e0d5d0bbf49052313ca0f42efd17fc51820c223f5e1f9407f6075d81ff80f420fae07fd01e201fae876e4a1e8f6a8200a2efd15be0ade020b22fa915ee0431460b05888200a2efd15be0ade020b22fa910be043002c421820142e850c428804f185dfa194528b68abb0288013c428be0bea4a2481989172e0c3e058fa2ffc66d42efd0c500b36460d050c85dfa159128aa8628059b2306850bc1005177e865145f5251240cc4943c42a202b9809e20416442f8508831482cd916be19d2187e04dc09f9057c0b630400467d834dc21c6206e09cc14b2143c1546167450c60ca28b97066b8b1f859d01844a18c2efd15be05894587a508c0c142faa216810c4086721a211a2e8cf703408362c0db00dab2323068a49d78b0b82f4a33dc6c5c2efd0b128b0f45fb82cac2c74183033a4506c34d419f8345433dc354c194518ac48720c40336a15be0578161f067e069b84ee86ed24e0d1b8e0b97039485de8200a4fe90b98132c42ef21b881c9e8729437081bc40dc00dc706f78376812de8482020b221e808e0842e12750401449f24fc110f4087e020b21b8527a006e206f5095b849f24f8c21120bbb449d239390e528dbe06e38379c1bb4095b44bf0470849f2194527ae095b46f3a1bd91b7c0dca0727039d80bbc8b97272f093e42610130008e0893a437621b88378c19450dbc86e146df01b881c9c0739099e132c85dfa18240c1019d20ca28de7437b236f81b9407140727039d80ac885de45dda2e5c9a3c24f9130c134642b222e5c1c5c85de46e5072a8585a1b510cfc1ad20ba8261e13bc8630469ba19f836a44da01cde8e7646df037281bac06f6263905cc26590e4e4825895b84ada379d0dec8dbe06e5039381cec0bbb45d3866284538f57849f219451bd40e2b039401ce42658895b45dda2618175405644336066284fd2177921c4381e0dc40e2b0ac9093e4328a37591bb48dbe06e38379c1cde072904ada198917542eee161684ee46b5a1a0469d4277c282c4ca50dc44cb208028bbf4567815a40b9805de49640b1b8370071c8200a19e8157c100d47e5839bd0e7285cc06df01b881bac0dee03708239908e2896f442b8107820b424f90ca2933e02ef22eed172e134604ada379d0dec8dbe06e501c501cec056446738662849f21945175409860331215911cde8dbe0e291338127d06e20e510bbb45cb82ea833141724990439390e52872a46df0371c1b940de706ed038b812b6847142608564839401ce4201a177a177e872c073582fa90c9c8609193f05094703236f8707419e898dc24f90dd80dea080984718200a2efd0bbc8e4e4727a1ca11b7c06e00371039581c8e0e6b064fa19390c120bea4567815a82d541545177c8fff02fc04c04171e089e453f0ccf824f212c40964333e1bec261e15ae43b60a32863915b70400424f21110111411a608008bbe47ff8235d11ac88870225022b808b008b708f084b19133c099f03c803cbc0f348f3703ce01e7817960f2b496a04b1d19ee06d8096c21b510cfc0d3713b7055143282416821a418c2186e05c90963a33dc0d620aee02c22174415ac1253058fa2ed921c41c720d34276e0800849e47ff847d4233011fc09000433911ce0474047503a181dbe0eee03bd03bf80f028f0607838201c09400efb494404a25255812a00b090bbe45f702b6d113c8d5f4358230ec19ee0cfa036c0369c20b44186177c8aee46070189025268da6467b81a880db0089e42a8a30ec13d446960aa2905a062fa436123468aa7036ca27a819f40d46140f05d124e506844685233dc19f40d8b036c034d81b4e105a21cd0d8e433f06da849f219451bce0df60737917085438241c172c096f42ee243886f7c2efd0ca28c5602e48494c176c8e4e4727a1ca11b7c06e00371038f81cac0731038e039ac249c058442ba02bb9166c860205f5218a90ae20671058fa2fdc0bfc0c9a0f110ac70806a2edd1cde8dbe1c9d0bb64727236f81bce0e3e072b04254246e055145dfa41680c608c5e433b0188820c28b36436c215f019ee0bea46af82fac56dc1545177c8bbf47ff836991b4e86d4467b833e80cfc0d8a06d781b601b7606b0068f01b040ba00adb45b5a178017d6049245f5229780af80c8b243706680c43055145dfa194520a28e4e46df038f81cac0e6f05f5248202414066246630418519d6054a0ce10ba706278b368328219450c440c4b059b232d9174e0cc60cc50bbe4328233d923f04312177c86504348242d119ee06160617103085df23c2c0bc405e402002479c10368cf6433e233dc19f40d5f035902b6c876c1001106c10b842c221a4520ac2bba08008bbe459f84725100e0404041b042e10b0886904348a1a491a4e8cf7067d019f80d020da60359036381b6e105a05772179086f42efd1ffe115608b4845b111ce0e86076f83bb80ef40efe03c0a3c1c0f10867a0535017441334118c45dda39390e508dbe037101c801c940e56073582cf823500bea42be019202d842efd17ee05fe193f106142a50a0782a8a416818be90d8455381b651b6c8cfa067f835181a7c41320d6286b2467b833e81b4c06c6036c8416886f42ef90bd28aee482b06c6862b02eed1c9c8e4f46df01b801bce0df6071f01c801c940731073781c70167c1174058fa2b580b088574059b216c10c900c8e0c55093e4328a1730172e095b433122468153e261e08009005093d067e19f7049e42a8a19411dbc0f3703cf012a50d208d27467b81a040d080da606db84168196c86760318230ec44f41279127c8bbf4328a3ffc094004ae022604494225e84ce074501dc00f200f26079781e690f3807a143c5244711334067a02e881880187e0bbb4727236f81bce0e56073781cf812b68bea433121918189e0a9f0ce9040042a8a206d19ec8cf7034d036980c608c5e455710ee820022ef90ca08616061b84470103690ff42f110c4849f23ffc099c0e8a03b801e401e5e079a43ce01e850f14899a033d0174417768e4e4727a36f80dc00de706fb01c001c0e095b427902468130e8559055b09fa820022ef90ca0881b467b219f121888cf7067d01790194c0694036701ac821d843b608008867209d050209dd0aee0b09055142d0816800c3c844c029f0966820022ef92118437a09c013ba0dc0393e0dc0386a1b7c06de082d0bbe432824361185c10d1482e8cb682a8a2ef90ca08c5e462fa18580cec32da177c8650461710a38200212790aa290b8040da116010ce08d6484902638254c1545177c8650467b233ed0d008cf7033f01a041b4c06da036410a8824f221b8211e10920953055145df219410d2086924693a33dc0cfc068106d3036381b6e105a065b219d820ba0c5f431205e9824f23ffc1f3e0fdf095305d412b7091e093908d7420d09de82e88bbb85dda17790ba805cc12b7093e42650265c4adc15451316045a11ad055144c70225846bc2678133e087613b70ddf4378a36f80dc40e6f0394040345ddc31ec5f541001093c855145df2194120da081b422c0219c11ac898b04c702abc0c608c5f4615818900bd28cae065784a98200212790aa28bbe4222022281d5e0eb60235217a5155e062418bf049e432821298129c32da0aa28676030e063082a8a33ac1896317e155e18c219f41aca1274893b42470242820b417242ef421b815b4161a10dc206e19f4369e13be281e1b7c379e0bd2881b436421a04340425a82ef41059091c24ea0e72100d20790401437081bc4082c891b127506ec06f501ca011cc8472449f22eed0bbc84c2025b095b854d095b86df06de86d30c5e82a8a29ec14b61562080286e10378824e91276891b0242041682a8a286c503440682a8c15450ca0850e080c014f0196c89ef4278215281896141a0aa28c3b053f04fa86f5011c908c0256e12b688bb082d0c3a09f50551428709ef880086518200a1b841c2c0e1b020b228ac090828fa103684a9467da19f8349433bc0cf2198a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20540 24635 == neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20540 24635 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107)) (b20 : f 20 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 86, 113, 120, 153, 168, 193, 205, 207, 208, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 104 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b43 b56 b60 b76 b84 b96 b102 b103 b104 b107
