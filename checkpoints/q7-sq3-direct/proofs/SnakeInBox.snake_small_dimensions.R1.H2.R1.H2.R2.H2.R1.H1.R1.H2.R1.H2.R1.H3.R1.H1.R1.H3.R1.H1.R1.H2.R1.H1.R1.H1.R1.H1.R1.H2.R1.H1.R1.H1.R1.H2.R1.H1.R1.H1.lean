import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 10939850883) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 43432789794823) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 48930482233365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 119309428007061) (leaf 119309428007049)) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 96218610196615)))) (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 1384489) (.fork (leaf 57727112241161) (leaf 57727112224777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 64324987412501))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956063) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 117111478853765) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217785703672605851654)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259986953)) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 51132727140421)) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 51132727140365) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (leaf 44535523106831))) (.fork (.fork (leaf 43435743043599) (leaf 61028197523471)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 131406606491847)) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 144476007398866557538582734))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104664330421)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 66528440393833)))) (.fork (.fork (leaf 70926621122649) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8523833459) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4227333))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4342025))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (leaf 4276565))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (leaf 4260201))) (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (leaf 4260223))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4407723))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4571565) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4407743)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4407755))) (.fork (.fork (leaf 4407759) (leaf 4407763)) (.fork (leaf 4440533) (.fork (leaf 4473305) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4588013) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (leaf 4473337))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 9663832080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 13087604776)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 98967589650476) (leaf 11543207980)))) (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (leaf 98967723868206))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13825065019) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116562057658446) (leaf 13825171534))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 942171))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1e45a15540aac11c753f1af20109bc35d01e4b016f43a2c3ff87916855502ab0471d4fc6bc80426f0d74074ee05bd0f0d3a665d3583ff81ffe3c851e3887519e4181665cf94e1151ffe3c570ff30fff1e3d03fb80ff227e31c22b9f29d3a8eba078ae3c701e36a154874cc859907ff016603aa43ff80fbcba770e9b0ffe1e2e81d0c0e8c0e8e074b03a5c0e980e9f03a801d480ea6075443aa81ca07868eac21ffc3a77079b03e7c1fec3c5178a90ffe03ff2e9dc3ab43ff876ba3ab00ea90ffe047b0f12974ee07fe079b01f79daec3ff80e860746074703a581d2e074c03a683a7c0ea0075203a981d510eaa07560394033587868855202968e9996c7269be75ca0e9e42cc0e93d238e850902858293c0e92bbcf1df80f019080285d94321a2bf82cf486d4436b236bd1b6c86d506d701b601b6e0dce03820383c0e260e3e1a9ba1c781bae0726038c812316548064e19668106820820c4e4312a17880c0405650af305d94321a12351b9c86e84374ad92c752c86d5036c01b680c9c0e2e038e81c540e40070a19520410427888c4e43010625846f8ee2076be05b40200aef700940895f047782eb908208a7e031d01c5508222b1b436c018cc0dd03b1b0e95040143752375d0daa06d806e70383c0e30048e482084f110af8842d27eb092e1dd32ee2075dc86d5036a01c181c5c040148208eefc091c9214423401c555bfe1042080285d94321a2bf81b9e86e84374ad92c1b5c06d8036d038dc0e2a0720038502ebd175c93c4485921728085a0adf433181788186c313a771486d5036a038b80bb28643457f059e8091a8dcf437421ba56c960dae036c01b681c6e0715039001c28175e8bae5d39217280cc6104102be2a3bc627437380e266afe0802890e0215016600bb28643457f0e93d0aa0050b0b3d21b510dac8daf46db2ed7d0daa0dae036c036dc125c3a91470781c4c1c6c0e3e07070375c0e4c0719085921728175cb2cd033184104189c8c3642f1017d415be15e60da8946a1b5f0ffe1d3b81ff40e7c077203cd03e780fba07f103f901fe875ca0fd75d762eb790a0a055008e3a14280a100a4f03d821ed90b3204411d7d8ec6911be3b38436a236bd0daa06d806e701c4c1bae360f175d0afe1d95812810dd486d5036f036fc1b9c048e5d968114422ac1005106e115608028ffe04778257c08208bae42da0104414fc063a038aaac6d0db00633037403dfd08d4123a0802864347ff02bf8091a8dcf437421ba5752c8dae036c01b680caa0dbe06fb81b840e2a070a05d7a196808aa85b40228a1070106e041d028d03dfd09a835ec4302057c9d7a21ba10db006e1038a82ebd129e1156091c9214425201c590db406e208ab0dce0389921487ff01e196d08850c701d0ffe03b9ae9dc3a243ff8757eba771d6e81e196d08850c708b059974cd3ad646e721ba10daa06d8038a8166546bc2bf8758e10b51d39a12390dd48469046b01b540dbc0dbf02cc8e93d08aa850a08a306d446d7a1b540db0071306eb81c980b32af860c868ffe03aa2eac1755a85981d46a1938750085c91d4b0ea942cf410415bca3a7383a2addfd0a1ae1160c8685981d46a1938750085c91d4b0ea750da88daf436a81b600e260dd705d721748250459e8091cba7342d501ba90af886d51c1f0dce437421b540db0108733e906de06e701bb46c9a123a0c86ba8042e4019510e488726472721b540db00db706e7036bc0dd8e9e2175e8713438aa1b540db006d4037501ba02cf4e9ce0a1c0b3674cd27df1081ba668c810401849701751356a871142e501b540e262ebe1ffc0fff07fb23fb9166c1d4e0bb28ffe07ff8e93d0bcc0bce05e781cf40ee20ff647f721d4d19ac04ba0864a38f90daa06d41b6a83d3d6ba00785485a908287ff8e8dd155c35a61d1f01fe40edc0f2f07cb01f681fbc07515cf92c97932d084b504b7379587ff012e86c76874d03aa21d586daaddfe722239b41cf92e6f473b8b9e7066b0e88874568f1e03e28dbbc3d04e89c744a8ece1d0f874d83ad0e87c7474dbbc6da88eb7743f079603ec0dbbc3d2c100573f8ba04440f810300b7a04411d0b2e219c27ce7990a9c0a9f02950295c21bc96ed4389a1c550e2c86d5036c01b680dcc06e80371022bd0948459e080285d95cffa2adc0ab8d9f66dde388002deb84d9cf50da756ba007a11969241050e328db706db06165cf8cddf9ce14e6f473b8b9e71b4ea33586ba007a173d107885ae80778887635419cef84018200a23d87384b9bd1cee2335873b6840d02070dbbc72f43ff9ce0410050bb2b9bf0200a17656ef085bd1b3e0e1290940897e04bf81300081605e503752e6bd70fe86d51b258d9380dc806f406fb0e6e8c78c3ffc1e5ed7a61e6ce2e2156e055c22cd05d942f4017a5b78410050bb2897e0260013040b7ae14e09bc39a8473703b380fc2e03a15fc04a0437521b540dbc0dbf022888af8200a3ff81ffe3999420681278127c0729473b239f90e840498049b0a03919ace0861ffc39211c922e65071bc1d520bb2864347ff0e4950bd2062a03290194c0e800775077703cdc0fa20fbf03fa03fdc0bc605e4064f019400ffcb97242b801108183e05bd02dc83c3d0fda85281cb9a295859ce1f0615fcdbaa71ac0f0f42b802bf808840c1f0845841ad0a5006d5036a037b81bfe070b038601c7421d4057e05d7a2eb92104062943142e4c90a9c0a9f052b01f05729204a05a4381fa10c4a88ae5bf6857890f6489b7080f0273909ea140615fc094f02e4822bd0fda86e04370ade401b5c06d803d921bd40e0a06f2038482bdd0af8859102b2a1895099a09ce428004f99c2781281129e08af437021b850dc48dae036c01b681c6e06f20381920d9b6ab77887ff81fe40edce03a1ffe10135bbe81c910e4c86d5036c036fc1b5e391403b703cbc42ac1d461ffc0cd603b9b80e8200a3ff80b6638c35c682e419103e072e079b21e7419acdb561ffc38fb03ff039f80ee60f9f03ef01fc80ea8a37605b707868200a176519ac38f0455b815701cdc0ece03e281f600fc2de5a71be849e049f01ca50e84280e46dfa1b890dc686d5036d036dc1c5c0724038b01c8822b8d49671ba07566dab06435b6aa19480ca60eee1c6b02db8787c14b4088036820b110422c6c0412821ffe07f9073b01db81e5e0f9603ed03f780ea2a37603c1ad40c0b6cde12715638c01bbf35e99c5c2335871768e6e1c5a874d9b7783a3d1cbce2b61ffc07fe03ef36888200a1765715a8ab702ae01e856ba0367d1dfd36ef03d538858200a3ff81ffe081f039701d681e3c07960797a3cd90f3a040c074721e2119ac35d003bc21104712e384f709d054e054f814a814ae3886087aa16d00f26b3c708c8ad92c6c9c106b425021b5408d206e622cf092e6e3338801b7783adc709a0b6e0ef336ef1e7f06435c278e188094086ea46eb21bb10daa0dae06db836fc0de807000389838f81bde071e072702eb96a4ab52f022b2e198189e86630c4b0643430d013e021521952089c0a77027ca1bd10dea86f6436a836b80db80711038081c501c7e071c1c248bae829d013e9145c88d76a67092e6dfb367c21bd17ee1b7f2149879f4d9f0b8d4190d25f285d4453b90a982eca3ff81ffe383c45e701cf41fec8fee5c1987538200a3ff81ffe38321c07220780edc877343a223359bc2c10051ffc0fff020681038111e049e049f01ca51cec8e7e424c024d86b4c2103066b011591b7e86e0437121b8d0daa0dae036d036dc0e220e2e0392038dc0e2c072208ae0d495623206294978b2dd82b803ff81ffe37fc07f7a3cbc0fb407515bc2216680884055405570404d24a40726436c036bd0ab43ff86fe48aae0809a33580e488754436a811080b3241ae1ffc37ef03ef37939bcf81661b6ac11d40c7404005bc8014d86fa627ea12f982cdc6fb284620230010215698856c0336016c519ec06b54b0b236c960b212110c600632067b219b15e8c17611ffc37b65be589ce8582ca6c8431926be820023ff808c4046013852ad310844066c067b01b0859f68632028981825147c8d37434ea19b80ce40d5f06b726b38d18047006f5286c84336033f81abc2365059b8120d0b62846202b6270a848f2708d18fe8d9f56d9a15300ce405ce0241a1a0916dc10050bb28ab702ae01d35166c04ba060f811097394307daaec128131e41c620ea884ba02ccb7788232018cc08008536172dab995551484b41359210084eb29d2a0b32db561ffc0fff07f7a1d450b34bb5e6ba03a3e1ffedde61ffc0fff03ff233583fccd7403d343ff80ffa073e073f01dc80ee6079a079b03e781f3e07dd03f881fc80ff407545b442137846ec07865b99216cc6eba852302b803ff80b72371c1faf052802210dd594fb698774338a9c49a69c3ff80b720fd75ba1a18101ffc106b436a822b90dc286d80379018e808ea26dd02742273d09a62a3b6e6b3741460f19ab845723ff81b7e86e1436a81b600de4063a023a813a1139eaa9d07bfa2678099c64be1ffc057002210422c20d6b4fc036a83f5d0e4810ea05d7a2eb9659a05b502940dc706e3a894f19f2a22bd2b401c0e6d6612821ffc0a5616738f7f8200adc050f3a040b03c42d7400ef08a57022084f28115c8dbf437021b850dc486d506d701b600db406e5037401c580916a8d811bd36ef03d50d24d969423d8c26c17650c868ffe1b6da17a00bd205e302f2032780ca007fe43ab2dbb40f54b5d01b373640857f01108183e106b436a81b501bfe070b038601c740afc1082045721b811b5c1021080f038dc906c3ff86da40e8e03a681d516da885705daf0e8f5ae836859b5982eb90e268715438b21b540db006da036a038b80de4070903710daf46d1836bf5b422d7400f10d59e6d3816226d3b040142ecadadd156e055c0221057a87ff085591e6c8c1f42010ffe1b5303cd80fbc36885403236fd0dc486d5036d01c0c0e2c3680175f36901b4c8da706d3e106d08468410494b4616531168f9e6c801de60f10b5d01b4487788200a17656d26897e04bf81108ccc49e24175e97bd4693368c422104234183e4a5a0f42b5d0077f21105b40c3ff80f50b6841b34364087ff0d7403d441100279448420c869087425817af8220916688b1ad9d10dd0b64b036c01c080e2a33e5175f1214424721c59094806da037108af8321ad9a10ca4065303a103bb9b1cc3ff86cc4849e049f01ca56b2839fa1ffc365b4809a33580ee607544d4a908d9b298d9410ec80499074ba293c611817202f0f076c03a825888cca4d9100e88d8e668f8190e15fc27ed3bdf0dce437421b540db006ea039201c55966cd8e51ffc0763197c077383c101df41dfc0e570757b639825c812e83a2c3ff86c640786478781d1519ac059869290ffe1b0681d0c0e8c0e9603a603a7c0ea4075443aa81d580e500cd602cc016f468e8b3531a4c218101c5c8718436a81b60149e0dce03898375c175e8bae42e60d83d14ae308c43a521284b5fc485028ca12361ffc05991afe81ff8088205bd090e0d8042c44108b0bc1a5ffc5d7c148c0a54308c59631641866b016f46be6852302a702a7c0a540a571846224b8b3445888175e844109082422c279417ff09410633026185c78270c3ff81ffe0fef43fc839d80edc0f9603ed03f780ea28783425c0d74d20268724439321b540db00dbf06d7842d40b3422ba0b34325e422090ec87ff03ffc149c35a34557015546b4c35b707f703fbd0ff2076e079783e580fb40fde03a8a12d412dc04a046eba1b600e30059a0820b25e87ff012e8096c096f03a203a381d2e074d03a801d4c0ea8875602502375d0db0071802cc349887ff81ca5097439da08028ffe07ff8d63d081a040e024f024f80e528e76439e839f90e84210313ef8a03919ac0dbf436a838b9a4c410011ffc0fff1abca1014080c0728439501cb00e660735039c01ce91cee073e43a00143819ac0b361a3624105693ed23e1ffe357003fb01fe00eda0f2e03e501f640fdccc6e1ffc356543cb01f600fe48750466b02cd80a1c75da30b210416665354942ac01d941e3e07c307d781f700fc0cc6e0c8685794707a1c250daa06d8037501c900e2a072005d7a2eb957c233015966818a10c528cb60331824b8d5acd4fd14bc076203c681f100f9207cd03e9331b8200ac97d8154d48d12ec075803c701e400f2a079903ce331b857f0387c0e260b97175f06f40389813e5089cca920c86b52943130188c09f4853c0ca906434627a14090c3463b60c52b2e00c510ffe1a87211600eb2076303b303b5c0ee0077103b9a1dd81ddc0744466b02cd80a1c3474430202db84f52320c660f350603a181d181d2c074c074f81d480eaacc6e0b3234fe42ab0404d0e4c86d806d786164846cd3e416dcd3d220d686d5087528d887ff01e600f348f37028734949a652217c69d6862a03ba81f441f7e07f407fbb40387ff0d39d1dbe34d40ee50ffe1a71a3fd90a1cbb6e1ffc34d81a6fad3503eec3ff864188671433901af469acb4d41f3d0ffe1a6a07f19a680d34d0a1cd2821ffc07fd03fd27a987ff018104ec434cb03fd2817828734b687ff0d2bd0c0834c3428701ff40ee4d2fe1ffc34b313b10d2ec1f3c07dd03f881fe9952cd2d90fa20fbf03fa03fdd952cd1d15db6b49f30b30ffe076f81dc90eead1d2691c850e1a5523b7c0eead252694e8fb707dfb4949a52218a80ff8d252692e349f0c2c8bb6c20dad2620da88db6436a836dc1c7c0719086484105a3a41f440fe80ff7660f34744820a1c651b6e0db60c2c906d87ff01ff40ee40f9e03ee81fc40ff4cc6a0ba20bae4389a1c5921d486d5036d06a210dc404014c3090ea837521bb10daa0db7038983938175ea80c175d346f1a3621cb40eb234640e8d073603b30d1903a64d1a108880728439534649a31a1d040eec0755425d32d2999201d0c0e880e96074f81d480e520a4f1a1b81d21624432d71a2a212d812de128268a485b36819343c03a2a2db80bb2b404074f2cf1c57c2b3334314a18a10e4c885f030c81b6051900718140b8ca710bd48a0e03108749847b0d0bc685c0e9e59a9b3e082760283c681484b21a10a16cc685a07455a112cd4d999c8d950902047e047f833f96558066c140b81a2009c884c43bd705b41d3d340c1a0983a796834074559a98ccc99f048d950d008cdf066f01af064182817663133361999acd4c0e8aa365598c2cb203404d0180b723a7a67980e9e59ff216cc0b7a0745597cac8310ce2a7a9433901af540bccec867e005b4197c81d1566a633f6199929c4852b81d29357084c3029b0cf0940bc217c0b68333219f02c83119ae8cde4338a19b019be067265a10643449701728095010a9356b074554e221538153e308c42950295c125c04a103a5218e82df88633140ba35d90d78866c066f81b200d9cb00a66d285b319d90cccd16dccd521c7c8721436a81b680e2ca36208008d76435e21af50cd80cdf033901a201a3e068e03388138109a809ae0275099f420441005153c055102a9812d812de04a04375237591bae86ec436a836b80db00db706ef837d81c1e0e36071f01bf40e3c0daf037c81c601c9c0629431424bc430e806160d52061c50e9299b1042f8cda86708074a5847228bd083405104208210a810acc2260986053619bb0a05c09c8b272434421a290a82066c066f81b301a7c276d0a9b0d76435e219b019be0688068f81a780d9c04e044efa9db409fa1536666e100666a0a81746bb21af50b72066c0339033d80ce2335e442fb33499ab2154c0972334f03a2a1d29090ab308090d3333546401d152c12967a44971677999b1ab88200a1544097204b604b781d150940848643752375d117c06d5036c0377c1bec0e0f071b038f80e300629431426a9030e2851a441b27f5842f816e466522c5b4389a1c550e2c86d5036c01b681c5c07090390abb5825b025bc094086ea55dd0dd7825d0cbd465a4845803b183b5c0ee032f845270c9e5983ccc60346c8e460bb0854c054b08d9555048cfe4340219b019be0688036401af009c884e3463fa2f7cd70411f5931c2db808ea28c8140b8ca71346c67ae0c868afe0314a18a1196c32e045cbaca743924a321968c3abd0b7a32d82f5d0498049b0a0391b7e86e0437121b8d50b226af036a836b80db40db7038881c901c6e07160391018a50c50b2dd0321a2ebd21582eba0c8685b9097c81759196c4a3e0a4a61360e268716436a81b680e42c75e4c0acb16502ea3660d9006ce035eb2738321a2ebd175c85d102e8104f866f81af140bc24b988b4c98530b2843e021d01b510dac8daf46db2a2a00daa0dae036c036dc1b7e0e3603890375c0e4c0719188c8cab4094092f913b404568497311786bb21af10cd80cdf067b01a0046ca120a5190a05e0c868afe05d7a2eb9196c0b974843a1b5470fc9ea40bb0b28711b28ca2119ec867d433f219b00ce00672036601a2c1b2e276d0271a708d2274064042feabdf9468040082ec233f90d04866c033901a200d900d9f0271a708d2280a76d02fe845183204c8310ce28672035e82db8502e9ea6502e6eee123c84c3029b063152c2a86884344a68943554066c0337012590d1a06900225990f820029de5535c10055e5a840960ff0ffe07ff81fd81fdc0fef43fc01ce81cec076d03b703cb80f9407d903f701d45640a84b2054f015440aa604b8025a825b80f0684a04375237591bae86ec589101b541b5c06d806db83d790de20df60707838d81c7c06fd038f036bc0df207180727014a00c5286284978861d0354807b54cd881418640c07a64c2c861c50b66320b540ba35d90d7a866c0339033d80d100671190601215090c9905046f822f80f7a851a428c213080a2084e04269852191c18400820026ae10860043313d484088c2829c987ff8c4e1125c04a118fdac7f80a501e0e1ffe2376052787a68200a190d1ffe0afe18ed01e0d46ec04411804a1024089804680c68822bd1b7e86e04370a1b8d0daa0dae036c036dc0e0c0724038801c240e440629488022ddc255411aa465b0b9698bf8c7550b6c9f6e1c5c072462330fff176b81e99635a843e0c2ca1b511b5e86d946db21b540db006da06db836fc1bbe0df6071b038f80e4c06fa038c818a5623206160d5209fd41ebc8a0f022b21120129c04a4184701ef5312c9888468fa19b01aeca05e0800840147ff8c02508120411172e811305ce28f5e4457a283c1b7e86e04370a1b8d0daa0dae036c036dc0df00e2e0392037dc1c6e07090391061d00c5287b54c38a6a900b66189718c10102109aa04e042610130c0f7a8a760236308e8338a19c80d7ac2be08008401448f217610bb2864347ff82bf810be313e176b81e99601284300219810245cba044c02042b9c51ebc88af4336a33790ce28c370507836fd0dc086e14371aa1640cdc0cdf033901b541b5c06d806db81f910d280680035e838b80e480e37038481c88092c98740314a1ed50a82045304ffa13580bc28bd60cd1817a9186c8602065b02bd9083c46aa30ee8671433901af40b7021fd4f530fff189381e9946ec078342940bb5d0b7027db4c3ba335d0ce2866c033901b200d7a21fd33d10401426f0c4550812043a5fe906ea46eba1bb10daa06d806db838f80e300e4e0314aa7d031442bf9402cc230968c293c1ffe310e03c1ac230088212d1611504004200a24791ffe30a51845212a861ae843002198102160548cd7466f2b9740cd80cdf07af21a0c1a3e0680050789aa046ca04965844029bc615086d50386838b80b3830e81836018a50c2c04f344dfa7a98200a3ffc0b6605b5024004f110fd484a3438421c250ac805c506d701b600e1c06e109c08b568200a3ffc6054ae5d18440c2a10daa070d071701670617685b302da84f110fd487084384a15901b5c06d80387038dc0dc207200457a18a5106e1aa416af28c80200a3ffc60548411172e83d79141e3088185421b5460d8062847ff838b80e48187403daaa05d84a410051b7e0e0f60cd0afe0c2ca10f80da88daf46db21b540db00db7036f036fc1c7c0726038c818a50c50a9f431c304004d12877ac3b00040851b291f4828cac0ac28d41538153e6a3635e412820a5214860bb288ae46dfa1b8d50b206d506db81c180e444d620bb286435837a98140c508602173621264193e307442dc95e38457236fd251e86d502c8ae668200ac1900c528720439121b601b6e0709037182bd9083a22be080285d94321a2bf8115c8dbf437021b850dc486e3436a836b80db006da06db81be00df80711071701c900dea0df7071b81bf80e120703038b01c8815ee8af64314216f40b78041d02fa820f8083c05ea4310077b80c0230364299814d4193e04f9186d0643572e877c9354819a31658a32d80a9c05d648d52257d770414a4288410050c868fff1804a3e5909320937064f81944335ab01142dc8b7f80820b01a087b0af7856f022b91b7e86e2436a81b680e22071602ea0bae8841018a1115c8dbf57ff24a3d0daa059125c30fff179681fd80ff0073a03b683cb80f9407d903f70bfd03d34176515fc06e04370a36b80db00705038482bd90bea1596210406294314218585e5c883f17b20b8e1094227f207ff81f9120d80fff037301be00df80dff038301c341c5c071d03920167053e8187407af266c40f6a8a0f0457210050bb28643437021b850dc48dae036c01b680dca06ee0378037dc0e0a070e0388038dc0dd006fe0384838780e46070313fa86a9030e285b317c402bd90c04042d0217017a90c4a8bd6030c019905f520aaf48ac812a0094a05ac024505be87ff82bf80a460a9f17c701ef509860536026a029f85f200b9617cba449d08901311430306a80270c3ffc0f06846e023a812a55614844833330b7705bb2edd8294814b014ae051002df211b428cc17651ffe0afe02fa817a90aca99a302fc877b8187e0b7702d402dd80b52078348d5214a008902f7117b9a153977042abd0a3465a61ffe08df023cabdac0f7a85290a3504c3029b013cd5c788d1f425981505575c176515fc1396045729fc81b7e86e04370a1b894d5e06d506d701b600db406dd06ef01be01c5c071d039201bc01bee0705071b81bf80e1207030c38a61d04fea1aa4179a82bd90bea05ea42b2a668c3bdc0b7705bb016a410bc895e023c02abd0a2005190a5d040142eca190d0c04042d0312a1990258c4094200c10050bb2a63b1790010410da886d6545401b541b5c0e3e147ca38389ac417650c8688ae46dfa1b810dc286e24371a9abc50b206d506d701b600db40db7036e81be00df80711071701c740e4806f006fb838dc0dfc0709038181c580e440629431429fd4354818740c38a66c40b7a05bc1779224b8341a895f0331818953bdc4f16080285d94321a2bf85c7092f902eb212a0196c04a6032a230d90cc805f50557a2bd9085a042e176ea14a40a2014660a5c8a1f0a450fff07f7243250974420a0bb28fff026f0307c5d9a8bcf03b883fb90ea684ba4ee3064347ff8ba845d388a5e0299814d00e66076203b203c780f920f9643e681f481d2e84ba022104d100efa933d4291841b01c5c08ae4370a1b8d24a486d806db829580e12072203dca18a50c508b6e023a818e830e285b907c7a11900c66b05a1ffe079607ef21d41097475da1ffe2df703fb01fe00e74076d03b703cb81e5e07ca03ec81fb80ea284421743a154c096a096e025021ba95b58375e08028fff11bb01e0d0a50121b452b01ef516dc2e2b172e2102408222e5d07af214d85cca07ea42b20b9c55cd810f615ed0628471f21b540dd418d9094105d94301022b91b7ea859036a81c1856fc100108c80633172daaa294d64a74a4210a70a935798c7887b2e51829b0aa294e94847102398af115816866c051b834bd384442080c5286284836010050bb286d4071701c900820a9f4045721b810dc28dae036c01bc00de4187b4c97a10b89504405d57aa0cfe43362b05857f012810dd48dd7437621b540db00db7036f036fc1c7c071807272e1287ff03ffc09541a5103daa29f808ea063a170721188582ca73a03190ac290cd80cf603640120d0a982365463fa33fd0c12866e026d2b238457a18a50c50a9f408a30400423a818e8348c2b0f4204219b009b20cf6051fa34dd0cdc0cff080ba8d94d1ec10b4a1441b511b6c86d506db8383c1c7c0719576b040142ecab7b912fc097f0747212e80884101e139d04015672211600e54075903b181d981dae077003bb01028125e049a03a2212e808842dd94294014981d5e85bd2f5d29f216eaa2db85ba6b69e1d5e85bd309b06424296829581d5e87605674811d40c74076a42dc82ebd175c85c802e60b6cc5b74865e02e8019350ed0863016088b05908c0046259f706434d5aa195150b2288d439229f993c1c1b350d9c866e066f81ad40d600b370b6106d5036c01bc41c7c0718593d064356c581da90b720baf45d7217205b2085d00331818a11c7e8720439126ac51b5c06d806db836f80de406e3027426580457c190d356a9a12432a2436c71f41001123c864256a6a18c418be2bc616aca19b019ec06c20364011d45ad404834242a118408c605a113852108c084005b1435aa1ad90cdc0cdf067f81b341a1c04964326a2e7962fc17610c848ffe02a608d9518fe8cff43412182517ec066e033901ad41b3e05b24326a1735693c17610c8486b406bb01b300bc2864d53f901da10b9a0ad7023a85b2848f219095a568472023a0af905a662365024b22e385a70866c03660aff94eda06b255faa19b80a7206c91278864d867b01ac4090c8b4f42b0a70a867f21a090cd80672035881b201b3e2bf658052c3642308118c0c74b49a4fe41da208008ffe07ff8b04459f60768542c8a2a0517688af53852112008462d0c13b6818f90d9086c94365219b00cdc0cdf06a701ad00d5406ae5a010ffe07ff81b310d9a8d9e4336019b80ce006a9035681ad40d500b2e02d8a15f4167c05a00b0d091e55a6219b00d90063e42a609db5090a86cd46cfa9c290cdc067202b601ad40d0405b242e70496852b01d8108ea063302322c36966aa12d812de0553025021ba91bae86d5036c01bc41c7c0daf038c018a551dca72653842ca9442f8110c51dc8442036a236bd1b6c874303a303a580e980e9f03a901d540e500745436a81b601b6e0713071f0375c0e4c07190314a18a157c229f4074f21d210a500b6f14018a3e946cc190d15fc0c364cd1832d8155e85d6425812f982920a7c853702c5b161c03a581d3e075503a2a3a790b6ab276539218a60c848ffe161cab0e00e86074603a601d480e50074e474f2b00458bc8631062f8af1858ea273a16400120d46ca8cff434124cc90cdc06720304a1ad41b3eb1e20c848ffe067b2a3390cd80609435a01b3015ae064d42e685b282002190908c2046302d0843980b6286b5435b247010cdc0cdf1278233fc0d9a0d0e047f09c290840107d4326a17380a8412ba5874863a1608ac4e82dc8a361175e8bae436a817241c1e0e3e0314a18a1280898714d07abd982002118408c62b4c433601b200c7c854c13b6a12150d9a8d9f53852108c0cdc0672035a81a080b6485ce20fb063a582d07455354a29595d9c17610c84a73a160b218e018dc2c244336033f81aec06cc11b2817850c9a848342b00171833c033de0bb0864247ff033d80d62048351b2aaa090d0486094339017b41b3e11ad169f2c110241a153046ca9a3a0c7d0cf6433f219b00ce406cc06cbac02848f2afd4092cabfe4341219b00ce406c806cf89db431f4aef914ac26a9577b0400448f2335c19fc0408424b21584171c2d3e0b5aafa20800891e4358a1acd0cd80cdf066b833f80d0a0408424b28d9408929b7a169c85a642b0017195e3423dc08f8046148ad05b915ec9af682ec219091aec06cc02f0a3178326c190d0b720baf4bb58bae82002247908c00462203705d84321235780d680d760366019350bc28b3702e682b5c5af4176123c6190a08008cd7067f0102146ca04c84eab2bbc023a874591bb0aecd354c1b540db00e0f071f01c600c5298710c510400448f298ec56160eef075701e101cac078103bf03c380ef80eff477ba1e010c6605b4031d0ac880ef4853615c1211d811dc2b8715c7219b019ae0cfe036601021092ca76d02b0818f9269ca4120d930400469781459099204c8087309a702044100108cc0465020424064823cadb90890044a0225822bd56988dbf4371a19b00daa0db70364038b80e480722031f218a130e80a8f158d8ef6848f2ad81151c0a8f053f818f90d9086c94336019b819fc0684024b2119536f4ad0d08cc0465158d8ad310cd80d1f0364018f9152e276d4366a36790cdc0670069b834780a3c84ea028909de82002247919ae0cfe035a01021092c856c02e705b28200217615660866c066b834d81aec06cc051fa9db40c7c86c9433701a600a2c84c9026401785136c10220bb08ffe069781b080d900516463f218f90992276d4304a1b3517ee9ae61a6e28fe210406294314241ad0daa0e2e039229f482002ac3d0cd806c8031f29db50d9a86ce43370337c1a6e0cde56190400466b834d8267410222104abf20bb08d3606bb0178518ecaba60bb08cf6068f8120d09e6a365426481a0123bc17860c868629431421858186e106b436a8abc10b660baf45d7232d9325438b80e48187414fa0ab455744173808a6782209b428fe55302ae41571aab1c3b4caaec3f4cab7c1f1c07ec07eb2a7f848f21909555c8530029881f081f2e07d0132489a2c08ea063a063f2432c28f41001123c84450223022381cbe87314398214d814fc9a020800891e422c81168116c075c43af23afd14fc063a029b018cd336424790c848b7f02e0017044ec684640319811d40c7405a642d8244e0358c17611ffc04751551a9d8854fe8bb602ee81ef90c1284644e750475031d0aa740f7c07c015292a568232018cc55040c7e53c38483820021761097804be03c921e290f12878b423a811900a6c0a7e028e299a938441001346c2a8202432120d08e6270a420a275582a608d95347419020800aa52153381f890faa07ad47bb2a3200a6c0475031d097cc4fd40b37153504700346c05b14242215b008c410224bdc84b4023026c8823a818e84dba0485467b219f90cd80672034b034d80d980d9713b6818f94da28633053f07b382002176151b2855a5457040042ec2a9290ab4040403eaa9d7408eaa8ae0800aa1f441f810840846042202100a8c9546a863a136e8a8ec4e1c87b34283294182320120d4e948cf642a3019b0ad341eb50f68850652852a2b03da218e814fc11c002d8a68b051fc2479266428ce11b28120d08c20464024b21ee90b9c063a08e005b2820029c2908260412020a0a82854289332146708d9408ea120e0f5a8f7643da214180a6c04f3423a868c01a3ea36609072a0103d6a3dd90f688506029b09db008ea23654d910475136e89bd90906854a02a3033d90cfc866c033901a581a6c0d974da305d949ce06438389a1c550e2c86d5036c01b681c5c06f2038481b880e4206294314261c50b6605bd02dc8a72514ac08ae03a181d181d2c0e9f03a901d540e500745474f21d2908ea063a03198119052cea6dd13a52120d0a94067e53c3063e82eca273d09d09dee02fb05ea82de860754c5c689c50b228a814770a4d0536c852313ee014a00e8a85bd0c0ea98d857f0a5891c7c8e3f4390242080daa0dae036c01d0c0e8c0e9603a603a7c0ea40755039403a790dd406f3038581c301c5c072406df01b940ddc06f5038281c401c9e06e8037901c240afc298d03a2a16d4531228eb149a87488296816f424281464091b040142eca2bf811ec2976020822b7815ec8af742b2a2fbc51d604e842280295808dc0592491181744250410010822270a42108a5a409d08a5614b3aa3ac0e948748429b011913a541005520c176614ac074a49990a33808c89cd20800a78313c2a18a50c50a15603a421b54186e0622031201d0c0e8c0e9603a603a7c0ea40755039403a790e9285b402830a4e80e8aa935549ea10444e1484210211010800c740a7e051fa27fd22861a7208028410456f28f98321a14b40b7a1a12465b0baf949628d982dc8a361175e8bae436a817240ba20e3e28090400548121044520e27854314a18a10daa0622031201bc41c1e07495487a29580e948475031d029f84fd40408426c828fd1a6c8d374336019b819ec0cff46d904014321a13a13424883e065b02bd90b22175a51fc38fa133e083e02f5215b857b4100508208ade147ca1b5451b00e9e5401811d52d3c176515fc07040707838f815ec8af74314a17d40b7215960bea30da0802887f043b84108321aa360500404a0453b89fc1080285d9457f017280c34065d546d8104115bc087750b704cd044f09f793d4a8d482dc82ebd175c85c927010400499908d94519c048553dd19f3867b219f90cd8067203660365c996410011aec86bc435ea96b90cd80cdf0339011d019ec0680033889ee82044a2a54f06a854071f217590daa05d1037509dc908b0075903b181d981dae077003bb0a01850fe3ade5142630a0da88daf46db21b540db00db7071f236d8200a11600eb2076303b303b5c0ee007760205024bc0ebaa806075ba283c5114a8901441076a82dc81720175c8643457f01741405ca20d0e42a882036d01da90e2c05b9175f0afe50130570140a0a05d3f9c190d15fc2783542a038f91c7e8721436a836b80db4070b038601c901c9e071602bf02ebd0bac85b902e801da90ca8a814032a818680a782817032ea9ea40c5c171e0cfd03af90c4808ae42bc1962857b22fb82b2c36fd0dc686d506db81c893c2c2bf84d5e2783471f238fd0daa0dae0375037b80e16070c071701c901bee071a1407015f8500c064353f8210050c8685ca030d017200cb42812422c0117008bc075903b181d981dae077003bb03add0ed4a8260bc681d8108c82814023a8a05c346012120a9c05d9422b222b950282817140c218900a069962427a015b815de05f80bd51aa11d7d05d843030303c2f0c96b908e89e520940908242e88630cd4441005111e115a0b909fae0ca8a8080e492785436a81b78c70c110845741b781b7e638614de9aca0c868afe049701744347605d644eb82e5d0a780cb6027d227d9099a227e0bb285f609a11d803bc1108213f288ae832a218880ba0165208028419356f05d00ca90cd74d23219b019ec62fa0daa38fa1b7e86d54f0b0ffe07ff83fbd0a1c1d461ffc072942870e7e90a9a7cd93d309f310bb0856a023a047cd4b5c25f3055f015780bc28b37031c047382d8c86111b9c10010bb0a7a9020422afc23e6856913dca19b019fc0d760366017854eda27ba433f219c81b2e9eaa357c247a123c85d8467b01b20357818be024b21a010d048cdf033901af01b3e05e153b6866588a04335d35149a5325cf0400448f29e5843fa8d76435e21af54b5c866c066f819c808e40cf60340019c43f8e125a43fa84744b5d040046bb21af10d7a866c066f819c819ec0680033888d94efac1c4d42a21c560cfc86721b2f0e2e039212f182eca190d0c528628430d018640c440620032a2683c2f5435d90d78866c066f833d80d00236545bd1ab6094105d94321a185042ba3d3e268e190a19fc866c068f89b24279c10050898094f0208256842eb49d783d2417610c848bbf0324249592fc0f778200217611ffc04034e2104005385210500c6605164697a1a650cd80cdf067f01a1408e4091e424b29aa136f417611ffc273a031989ccd0cd80cfe11b28120d19ee866e034c014590bdc272745fb8609836121b110cd80670067f019f446ca120e0bb08ffe067b034bc0d8406c80241a14590a9805ee031f217e8304c17611ffc0cf6467ba19f50cfc866c0337019c00ce40d36034c01b101b2e0633028b217b80c1285fa051fa2a3c31f419c80d7a87f60bb80bbe4d9b040147ab29abc4e0e22be080093cd10df06330a2b10820226811380c5286284208213d80da88daf46db21b540db00db7037a037f80e4c071931bf0400448f219094dba0483467b233dd0cfc866c0337019c819ae0cfe034b034d80d98068406cb81021082426de024b229fc268e9b46171c128e0a980a8e11b2a33f919fe86804336019b819be06c8069b834b80c74063e428f218cc50f421bd0c128cef433906c5830b19ad82ec2120d19ec8cf74336019b84d70869802f7017b028b41825151c236545fb833fd271228fe0bb08d5e035a035d80bc28b374b89044b025a01185352417650c868dbf4371a1b541b6e9a7e0884486e0800891e42250112c80dc2e38090c84a3467ba19b8342438b80e480722273d091e43212335d0cda8cde4336019b819be06c8035a81b380c7c86660667019350b8005c116bd091e43212125414be0530029881cc80f180f8e4294011d533dc1418219a910909e304c4022509de82002993910be2661133909919086604300607a659933483cfd14ac07b84232018e80a2a851e48650d2f8200210cc086009be0204219b50cdc0d370a39040042ec217b04ca8a649079fa10cc086004084338a19c80d7a060620ab040042ec299190c0c0433021810e282ec298a10bf4263d4c91066321bb0a56211f264503030486c79fc18181e7e8a5603dc211900a3c84844c850d3682210181879fc190d0b7225af42e4817204be2a62c4c2ca1b511b5e86d5036c01c4c0e4c1083175d0643487502eb90ba4423a0bb0a6210242a33d90cd80d7612ff105582ec215304bfe05e146bb235dd0d78866c03370337c19ec06a9035681b200d6a0d4f02422118c4c0e25b042d0816880b460c7712aea43982d8c18580c528e3e439121b541b6e06d4037198c282ec217b80bd825f603dc2303c1e7e8442052b121b82320145130a412121abca5ac0d611677025026164845c24790bb0864247ff8970c090a8cf6467ba19f10cfc866c03370337c0ce40cfe0343035381abc06b4036601aa80d7006d103570365c092c8b3712e2017850bda0bd702f60972d171e86564b61064252aea173816bea56142c5816302c2c96d02ec417610a982365467f233fd0d00866c03370337c0d9006b5035802cdc4b6405e142fd02fd82d8c17610bd8063a0c7d1d73175f0d76435e219b019be0cf6034008d94242c17610c84a4f0529ea17680bda0bd702f609600090a848442a60152446ca8b3e067f233fd0d0086814341219b00cdc0cdf0338019c80d5206ad035881b400d6a0cde03540367c4a9e255d432c019350b9a0c6e0b650400448f2190919ec8cf7433e219b00cdc0cdf066b833f80d0c06a106a701ad00d9806d2035501ac80da206ae11b2812594a8c255a52ad82d3d08c6040852aea1148095c8546054781508cd2c3ff81ffe9522497e190a0800864242d92953d0b8c064d42a1012b9084c056d42c69991820023ff81ffe0b4f4231810210ad80b2e02be8585832123ff81ffe05ce05cf02cb80afa064d42e30585848f217610c848ffe07ff8946d0b3c05a1059f8121119ec8cf7433e219b00cdc0cdf067f035380d680d76036601aa80d5c049642f0a17e817ec05b242e702e78165c057d0326a32b82c2c17614a1c048542a608d9519fc868043360337c0d9006bc02f0a17e831f41001123c85d84321233d919ee866c03370335c0cec0cfe035a035d80d9806b2024b217850bf40bf705fb016c909580b9e021481935081085c60231815845a7c31b831f41001123c85d84321292f50bf424d0467b233dd0cd8066e066b833f80d0c06b406bb01b300d642365024b217850bda05ec02d228d900b8c04084326a1980197e04ae42130b5f82ec21909090aa365467f21a010d04866c066f819c80d6206bc06cf817850bda05ec02d22171818dc19360bb0a4ab0242a153046ca8cfe467fa1a010cd8066e066f81b200d6a06bc02d8a2fd80bc285ec0c7d091e42ec2190919ec8cf74336019b819fc06b406bb01b300d64049642d8a16c117ec0b9e02f0a19350bda05ec02e305a4848f217610c848ffe07ff817800c540c56062b818b00c5a06490325039fc0e82077603ce01f480fc007f503fe02edc0bbc0c8e03fea1fe10eaa8cd6025d01438166c237a11c0a14a0460823b211f3a16e40fd8a448122588fd148ac0485467b219f90cd80672067f01a4c0d4206b4035d01b181b2e049642d8a7f890b9c04ad054b815b5107e8f620800891e423a011c8092c8cfe4340219b019be0cf6066f1df5823082e384828121a08008ffe121c2108408f8240245c7016990d6286b24336019b819ae06c30204210cc304c1001123c8ffe120b890454840866c067b01b08090686094209810c00810866d466f219b819be06a2035a81a000b62849642e7056d82002247919fc06a1035a012590b6285ce0211856d823082e38090685a6467ba19b8359410011ffc23f45201016c10d6886b54336019b819ec06c203368120d0c12841347050400448f2108408e4047c024b233f90d00866c066f81ac419bc0b4e42b08408848f28fac092c8cfe4336033d8090c84854231a3b68c5f211c819ec91380b61064351e10616420da10ea05d722ebd210406294314232d80cc61871432a2436c707c10011ffc0fff023a016c50b60856602b601098085005cc07e7a1878173e89ff025503db90c481af20d6e8627922ae12820da88daf4b3ba1b540db007000389838f80e4c0bae4314a4984314410010d008cdf066f19f391d4233d90cfc866c0339034d81b2e1fe24547811d428f43ff8472407a94304a29580d8486c3436221f010cd8066e0338033f81a6c069806cb08db13fc48a8f02a50147908f8145647200475090b04004219810c0137c0408466ba19b50cd8066e0364034dc3fc48a8f0a3b0433021804088787216f446ec17ee0c1ca1ea50a4a1f0246ea0f0e51bb018203d4c110098a423d80a508d622436985046d7a36d90db00db703931a89848f28d94090c84854230011c424b44bcc3748247a08c60b4e4359219b819ee1abc048f2118c090c8b4e4259864e0358c10010c1007a9518208c600f808a5610a9885750c50861611a021008086823480c28121b86d7a36d90db00db7039301c64463a12f1458d2319119ca33d90cd80cd7090da8cdcc2841001465e69f21b5e8db6436c036dc0e4c0719097888b547e7c247919bc8cdf03400486d30a08daf46db21b601b6e0726038c84bc4463a07b1516328b6930a84d9a0c869929430d0199032a4217c90dc8bd44602230942b8861dd19ae866d4336019b81a5e22e3435a814d80a2a847c0b630400448f2121908c011f538d5091e4259812d11734100119ec867e4336019c819ae0d3606cb810210c7c84730547851e821a0118845d48cf7433f219b80ce4069806cb814550a9418fa123c84864d5e012cc0a9804964d1d1fe28687834bc0d90099610be063e848f26150090c8460092d0cd75167219b00a9406c83fc504004204215a023ea8474067b244e02d8c335d19bc866c066f8343c1a3e068e04cb990f82ec219091ffc0fff110708a690c220612064b0325c0e7807fa47fb81fd90ea487e547afa3358166c050e02cb08ab444660f4e43041e168200224790896044a02042335d0cda8cde4336019b819be0cf6035601a00092c84b30242a255c12ac2c7a0800891e432123ff844f88649032501ff50eaa8fcf43d8a14380b2c216143040883d43d6844b02250102119ae8cde43360337c19ec06c8034007f89092c854c3a3d0ffe07ff889790b2a0596073781fa00fc887c603f181eb10e9c8fce42870335844ca2269111987859107c10010b08044a0de4040882002182043faa20f50f5a1af5089442260800891e5123a182043fa91c71107a35d90d7886bd50fe219b019be0672110e833d80d0006710204211240894041607ab9e1e820023ff81ffe1957111921cd00f948f9e43e883a591eae87c6459b033580a1c1e1c02042112844661e161e7f04de43f90400448f2886109bc11c710fe28874444086a34352a19b00ce00cd7067f019f408109abc020b1e1e82ec22bb93d84582a080087e343d72787008941022123c86425107a6b7d0b8005c202490323c34d21f8e238e7a460800891e42ec2116408b40ede03ba03b3d09088596067b219f50cd8067006bb01a9431ca91370bb1040050f581ec41eae0f5f03d701eb10b2c1e1c020422afc348e85d84607018140bc2a0971aed05d843212830d0c2006160617830b8432a8ffe07ff8874d0e82077603ce01f800ffa87f843aaa3f3d19ac0b3602cb085850c08857608008ffe07ff8865c4376873403b181e380f8607ca43e603e790fa20e9643e322cd819ac1e1c0204213200f708a5610aea6a0090dc866d157e21b40cf3a181443500e9f3c57091e432121a910d4a866e033801aa80cfa1abc0f55a2dfc0b84161a1ffc0fff0302018143c568739076b81e541f5e07ee43f8a69b019ac8576080085d84204285e0870c3ff81ffe86461ffc0fff107e0860d0b2a0596073781fa00fc8876803f301d390f2207d407e72335842ba9a803335040050aa810210ce28672035e885ed0b74152828a4176142ee05e14302a16487ff03ffc0e82077603ce01f800ffa87f8466b216c83aa878703a7417611ffc21644302018140bc287fd459b215d90b0878700fc666ee0bb08642462b0315cf89c18a51c7c8722436a836dc0da806e30c2808ae855f878fd0a5c38f90e4086d5036c01b501c5c06f20c2811fc848f217610c84a13b108aa2dfc0b8405864354a1aa90cd8066e06bb01a900bc2860533cf05d8432123ff81ffe062a062b0315c0c5a074103bb01e700fc007fc03fea1fe10eaa9f13466b02cd80c080629471f21c810daa06d8036a038b80de4185008fe229580f8085360231014510830869a4338067582ec219094216866c06bb01b300bc2864d4302818d8c9f424790bb08cf603518679d0c0a05e14f8a86bc87ff01ca5166c39fa080285d944bf025fc27341001123c85d8432123ff81ffe0a5f029901cd00ec6078e03e181f290f980f9e43e801f441d2c87c6459b033580b2c1e1c020422afc419e86040302818a50bc28e3e4390235d90daa06d8033601b501c5c06f2033986140083091fc4231029583dc42bb9329e06a44337019d00d200d8f020c2277908c60462054b99ac848f217610c849fc610592297c0a640f9703e801f1909e48596068fa65f90cd80c0e03029a7e8200217610c849fde104aa18480c260c9603f2a165841328d1f434821a450d24866c0337019c00ce40cd7067f033dc0d720d560ed78408827921520278419b00d467e8a123c85d8432127ff1157e2029104422dfc0b8407f30f0221621181c7cf20c84a0671034a19101f9e8596103a881c119ec8cf7433f219b00cdc0672034681a401b2e190f42a51fe2825981530152c1fe248cb1e15848f2121908c6206a4336033f8dd2c3ffccb841761226c8152123c8fff06bb21af10cd80cdf03398347c0d520d6f034001a381a9e0418424b2643d08c62034029c196e9021219b019ec0d1f035181b200aea8aee42cb081250a92647e090a98be082221a090ce40d9f02d71c23848f2335c19fc068d06a706630092ca0340c9e279000d48857d033701aa858743ffc0b2c18be42be833dd0cdc0690035501ae0321ea00e0b11091e42ec23ffc0bbc06050f020800d0cd80cfe0346835380d9804965006a16580afa18be467ba19b80ce80690035501ae00830990f42c42118c0a702e3e0c849ec24ca781a913846866e031b01a400c9a8538321f05d8435181b200aea85fc0cc822a5c63fc10010bb08408466ba33790ce2866c066f819c80cf20cf6068f81af80d90068e036701af4321e854a0e2b215783fc41e0602f0a18143c086eee0bb08642462b0315c31f410010bb08642453787f3809e684f242830184c09d4868d4347219b019be0cf6066f1fc782002347d0d20866c03370335c19ee1abc08110400448f217610c849f78448f8124009681f910fd8a1848176c07e54fbea16580cd80cd7020422afc35789f49161d040042ec27e85176e0fcf4fbea16580cd80cd7020422afc3578867d433801a94159c15d20800891e4f158102119ae8cde43360337c19ec06c8036807df50d9c0486460701288de0c10010bb085dd02ef017680c0a1f7d43360335c0d980408455f86af10cfa867e4338019c80d4a0d970e170575867b0343c35780486423009978f7d01001123c86424fb22297c0a640f9703e801f190b2c1e1c0204220b80994105546bb219b019ec0d1f3d5905d8432123ffc3e908612064b019140fca85960faa219b00d520d6f058722c3d0abc2e3e0800891e466b833f808108496455f820b809660b0e424326a2c355424790bb086424f9d22dfc0b8407f303f1a78110b2c0c0e0587a178526261aa60800891e42ec219091ffe1f12462b0315c0c58064407e7a16583e3a866c066b833f808108496455f820b809660486467ba19b80d5406b2035c01625169c2e3e0800891e467b01b200c7c854c0243220b8e354337c0d006e96329e31fa0800891e42ec278ac08108cd7466f219c50cd80cdf0339019e419ec06c8034001b380d7a049642f0a12cc181c04c9024326eec467c10010bb085dd02ef017683d7c07c603f187aac0c0a1ec24f6e01021157e082e02baa17f03dbe866c067f01b3020889c2342598365d090c86720cfd0cf6036404ce4243417610c848cd7466f219c52784866c066f819c80c6c05fc033c833d81a1e06c8036801b380d7a05754ddd81935157e05810e2b0333833ca19620bb0993c42bb217f09e141001123c864242cb07a7d14be053203028787032788408435221a95105c066e033801a400cfa19f209e30400448f21a8d0d4a866c03380335c19fc067d020421259105c61c20800891e4302878703c08193c420421a8d0d4a882e0336019c019fc067d3c3d0400432123ff81ffe07a6472f01ea81d6e0f4f03d421e800f4a1a6f03d121e900f3c8f3f075b03d380f520cd602cb078700810844a055f879a50c0a0acf0d3d864f134ea11954351a19b00d981c23431b019350cac6b02123c85d843212190d3c561e3f0f2021858185e0c2e0d3aa17850c080d76435e218a50cd80cdf071f238fd0ce60680036701b541b5c0418424b219350dd4072407278118808c604aa032f019511e7c87a34250217280a7a65723c0478f6117e1a29357905d847ff878c00bc28c0e0d3d864f132b686a4462f019b80d5406b832dd0fff06bb264790cd8053832e10400448f21761105c04ca02f0a35d90d78866c066f833d80d001abc0243212cc24b417610ce298ec433901814181c4972141e75b60800891e4321219b419fe069003550102109e08abf02990162516fe125a095c866c0d0d0c0e031885f083f1a1658cc3c10010bb09df34607017851aec86bd4c8f219b00ce40549067b019c4090c84630811195732db0643432a230fcd5dc1140254c17650c0006030c51040042ec233f90d00866c066f81a2019bc06bc0271a6430ebbc1001123c8ffe07ff816283b841da4434421a250d14866c03370337c19ae0cfe06a701a400d4006aa0357010210afa0b2e0c2a0125908960a6f0ec3a30b8098a13ce1ffc0fff02250131009c886884344a1a290cd8066e066f833f81a9c06aa035c01ab80afa0b2e0d5e01001123c8fff024b212cc090c882f023182c390b0c8c2f171f0400448f2176109c6990c0ecb0102109b0084e0c2a01785090a86bc425a1312848f23ff81ffe0cd7466f219b019be0d3f035481ab40d000d4f0597015f4374a891e4225812d0090c84a202308158c2c3410010bb08cf6433ea19b00ce00cd706bb01a2cd63c43302f0c1db00ea099944389a1c590daa06da036a01b88c6141001123c85d84ea922038101e0459022d0124c09280ede03ba0121119ec867d433f219b00ce0067206bb01a2c0d4a0d970271a64300bc285fd388f0400448f217613a2e855902ad02ad80f8407d607db03ef80bb805754351a1a910d4a86a64336019b80ce00672067f01b300d2006aa06c7819f41b2c068c0272263143a5884ed027701621317c0496425a1c53848f274a03a3a844b320f091e4321230bc0c9a9906024b212d0090c8461031a16fd82388485848f213c50a920a6f0242a11c824b41001123c85d84e388740512ee04bd03c601e5009c886884344a1a2d0cd8066e0338033f80d20067d0dd2a112c14de277a123c85d843212723039e21cee42250131009c88689433701a4009e089de43080297ce21419090c980fdf38850400448f2190939968a5f07cb8247c09221bb00d8e273540aea8abe02af016080b061c954e29019b009c68cd7067f035d8081084d820b71cd20271a6430e43c1a210d12866c0337068710d200c2e2151040042ec219093884861005db0191439789c870271a1a210cd80cd7067f0719020441001392a866c066b833f808109ca2467ba19f50cfc866e0338019c80d200d8f034581a941b2e18c502bb215d50b06055e0278a18d00a9419020800891e4c2a0125908960a6f025a013c5090a86904427019b80d12138e0cf20cf6068f81a8c0aec857542c18157838ac13c6123c85d84321214c80c26710a0800891e42ec219090bfc04280dc6010210bc29055066ba33790c20061303360337c19ec0d1f0340062f8092c844b374505d843212178018ac0c570e2d8483ce34c62f880dc100119ae04084e2c826b8271c1001123c884f02140138d0d168670033e86150e2c4131009c891ac0d170496425a048582a4814d814de71220944121a0d12868b4337019c00cf40690033e813c50a920536046784868e11a31fd0d988cce03361be38d8806ec0382a1bfb455f810d4089404c402baa13910d1086894336019b81a9c0674035501ae01afc1c2d083105fc3847091e42ec2190938488b7f02e101621185c05690bc3057d3843064249a38c7f848f217610c848fff02b486e840bc28c2e02f82162109440caf171f040046bb21af13718866c066f810c80d100d1f06c701b200d1c18c50c860138d319004280275015d50aec855e02c10160c09e2854a029c19ac848f219091ffc1ba645bf817000b82079507d781fc509200646074fa6f580f028436020026f8d0cd80cd7035a0102108e8056a16bf05d84344036380d9018c50c860138d0bc285fe02fe815d518fc855e0c6908f60c26a16e80fd2855e0dda2642519ae866c033c81ac40b4885a5431988ce866ba33790cd80cdf036401b400d9c1a8a48a0230b80a700c5e0667065882ec21909278493250326a32f80c6c6bd20bb08575498e015a4d0ec10010bb086a34353219b00ce40cd706bb01a3032126b1e37046cb2317c125a096604b4092d0a6f09e305d8421a81128098805754272215a40d10868942f0a19b00cdc0c2e06a7019d00d540d7e02f8215f4083085a20b11040046bb21af50cd806720344019c432120408426204e4820026da51aec86bc435ea19b019be067203440347c0d90068e0367019c422809909029c030bc09c884c4020424ba531900583027504f182ec26d4d157e04350225013100aea84e442b481a210d12868b42f0a19b00cdc0670061701b300d200d960279a14e08a0410010bb09b444364236592646866c033802af80ae40cd7034581785081084d809c7040042ec26cd0321204084974a2af80bc284d8031c0138d18fe86884667019b00d9845020bb09aea4d4524b9d0ae405da026283178cadc1761277e1b20466ba6a2925ce866c02ed02af8098a0c5e0364195b8200264240810856a0aed040042ec210d815dc8576455f068710cd806880271a17f80850669a0b2c1ad2421b0642519ae86714336019c80d4606c8035e86bfd36040781340905ba0d0224ac83f4c6bf035f6879533d10faf34090ffe0d0221fc51d3e97fb0f030baf42e484a082f0a18c4320410050dd48dd7436a81b601b7e0daf0d3e88ae82ec2335d0ce293c24336019c80d1006bd0c860138d0bfa178635701a480f5904014389a1c590daa06da036a01ba80dc4041042502113022b410010bb085960c7606b090d4686a64336019c81aec068c0c860138d09c885e1426210cc8200261f89e0432bc3204484c246462f8092c84b423ed10c902eca2bf8874c6a80c7e41068254c113822b4190d0ba886544ca487128321a38f90e4286d5036d01c440e06474e19fc868043360337c0d1006bc33f505d94321a2bf889ac63bd0c8486884345a19b00ce00d7603660365831ee064d463793ac87ff0404d19ac072643aa21e190db00daf216b0a570296961b83370cf78cff05d8838c92f18200a2bf80da8070b0386010410afc08570b2518504813915c86bb05e18c30841088fa8408820023659329e8670020101a94cf2417610c848c2e06178673d33804ed21ffc0e8f459b07a887ff01fc5166c3a7e1ffc04360c76067850d4686a54353219b00ce00672033c0355c1aec06c6033e81a3033f419f1022a01639163c8acf187d066c062f19a48457236fd0dc686d506db838b80e48072208ae1a3c82cb1a0482cb19a0848f2335d19bc866c066f833d80d000496425a01180241c61d031442bf8d1cc4b8067f41c2c0e18057e341d067e4c9ba19c80ccc0c6f06cb8c7f833f264dd0ce40d9722750b37469ba19b86afc1061278633de0e269a170e2d05d8466ba19c50cd80672034401af43156190c0bc3040042ec2335c1aec13d2081106d5036d038b80e48072126710643432a24b7d27481c9a0c4816520c8688ae437124a3d0db4064e038b06779196c175a0bb08ace08dc0455927548abe0338a4f090ce4063824b9040042ec2632031560a0e0cf50408838a8bae823a0408854b04868200215a00b1c842502120138d152c121609c8898f0bc318f733a50abf021a0aee831809978200261dc276a1022276c64f20cdc06b2169f05d9459b022b91b7e86e3436a836dc0e3a07220314a313d17fe18960c848cde4ca093c28ce6215a0086215da0bb086424ca7864f119bc98ec466f810d00d9c19bb4326a2f78b7ec1a8d0cd80d760366063182f0c10010bb0864242042655c327c8cde42f0a337c0c6c64fe0bb28643433101804312c4208314c18d032043ff81ffe0ff607f7a1664ccbc655c2f0c1960326c33389934190d15fc0cb7186d0ace08dc065850aec863809e118778836915c887704f3880f04e588369995862f06408ca105d98321a170c0b88175a0ccc19861a3e06c80279a152863fc100119ae0d76020421584cb6c24790c848b7f02e103b580f028b0f4354a65d0355424790c848a5f029901d841eae877c42792347d0d20866c03370335c0d4864f20d520d6f05c7858982ec2178532c88631315319430a8b0ffe07ff83fb822b83fbe0bb099590bc30b2f0b27193932910401457f0107013dc11460c6a19760c808cce32a313250318995186bb21af50cd806720351819c4c9e4190923ba5bfa0d908d964336019c019ae06a532790dae0e4b05d848dc04ac532788abe21c30a1f0a41060c0bd50c6f066f81b38326c4f08276804004204261dcc7042b388fcc19b09bd4190919ec867e4336019c81aec06cc06cb98fd8200a17650da80e2e0208213742f5414e809980aaf438021c090daa06d8036a01bc830a013a2152c13ce08008d76435e21af50cd80cdf03390347c0d46068e0338815d10ad004084225013cd09e4850609d50a0f026284e483360cf68200210d4875c125908e2614e318284b40230048682472123508d208d60c7804a08c7b864d85078139109c684c5026213d182ec2333818fe8640431c9146836c0dd7846f048e84778410850701350271c150c32a4176119ae86714336019c80d4606bd0577215d9157c0acf0bc3045108ad0abf15dd05d94321a4abc0c5295a5030d139a8200a1b500e4804104809811300c5093df115f0401471721c650daa0db706df836d8082090b522850a0e24b7044d115f06360c9b0a0f026184e4822684568c2c88ae848f21af1315c62f209660472090b040046bb21af10d7a866c066f819c819ec068003388405d081084b3023104868c532337c09664bea141c04d609c705f04364a19b86bf435d90d78866c066f833d80d00048542381017857f011591b7e86d5038581c300afc164e30c0100208028fff022701130310e8f5e430b061f50c52883f0208236d91b6e07192083053630ff0fff0224011381ebc853605078130c25d61392098613ce0b2c4eda141e04c330df05d94314a27390bec134a08008431021a04088321a4f240c46195221f417660966121a080084e4434421a2d0cd80670066b833f80cfa0408480ba1188096604710905041908ad06884345a19b00ce00cd7067f019f4c2b410050874043e08210408480ba11c00966121619ee866e0d310401421c810f42084611c2ff6877003e681fc02fdc60720c8686040c1ca24fc0a66053403b201f38093217ee022084d1109bc15ee2f09183743b618078321a608c2fdc18054220042d50da88daf436a81b600e260e3e06eb82eb9175e90c903142602d0cc6092e21650401422e011740ee2181d0220848b8ba006438c02a1100216a86d446d7a1b540db00dbf070f81c4c1c7c0dd705d722ebd2192180b44971789825025f0909600a9f2c37064342e1971d898a05ff92c44177545d7a14a8129e5f0e2f84854e054f959f851b05fd10ecc07c407d703edc2fdc5dea2f1417ae0bf701ef01efc07b92ef50643457f0295c2c440bae45d7a17102fae8499064f85e1d0e008701438121b541b5c06d8036a01c400dd010b505cba235c2474190d2f849622053b02eb9175e894f02e505f0d216a86d446d7a1b540db00700071f01c98155e90c90332865488e892148b1102eb9175e97bd085a971a8321a1b511b5e86d5036c01c001c7c0dd7039304324094085d20258019510cb82abe08028643422e0117408bc049c024e81dc409340760452b812311b9c8dcf437421b541b5c06d8038881c901bee0e37038101c540e400bae45d7a5e340ca8866502e802abd0a744be60c86865c032d05188288978282e4843488594190d0a660534155f1021155f12d1094106434bbf2170c0ed85c762ed4875903c681e60088213140bba858882e322eba0c86892e0b1102eb9175e85c904a7812a00b9417072c9b05c82107174c0ba905d910f9c07a0422013448321a5d5d125c162205d722ebd0b9204a802e50110426281708433296ee8b1102eb90882131407a797198200a11701d6e852d022004750247410050c8684de0b8b05ce108b8045d024e01dc4088210ec0245a37390dd086d5036c01c900e2a072008578bae8b9a05888175c96092e3904014321a14cc0a6807ce0b0d858242b7a0aaf438021c090e0686d5036c01b680da806e80371010412702123a0e0096200e0717040c851622175f108208649719896890de886f2257c09604eae125c092f024c812842c440bae45d7a12a00b9405c90321a5ba10cca044108411705884101994219243760d10868b4336019c00d980d960326a199832045bc80b7a16f44b7a85888088216f3175d0fbf2dd1074c2dd116222dd907d1074b211040b7a162205d722ebd129e05ca02e4964d82eca59a00e860e9f03a981d540eac07280b3b859e82da00bae4389a1c550e2c86d5036c01b681c5c07090390841040c5090fa0c53064342e605afc175e8713438b21b540db40e2e038e81c900e421041031424bc40cc614320ca905c50253017280b920e9e4319818e80b68132b0999047002d509693483ea1c550daa0476036c038b80b64870908208159857bc10010c8693dd0b49a1b541c5c0724083fa19510aba05d009ab21d390c74134d08e0011d8169e85b24233015b02044100115fc0dce03820383c091688df031d04cc8238005b2463f241f50acc06c8453f82bdd0af4866c0306834d80aca8a3f4208826b82044100510ec087e08210643436a236bd1b6c86d5036c036dc0e260e3e038c82eb9175e904108592198c314458880bb2864345d722ebd094c094f02e5017242c9c85e3032801104217c88af436a81b810dc286e60388836b80db010f6038281ba02c94122e088210820457a4324b21c100515fc05d4423d22b78081205650af510dd42e811908200a17651ffc0afe03aa211040b7a10ea05d7a1298129e05ca02e4842f9115e86d5037021b850dcc0dae036c043d80e0a06e80245a11e9085a0409057ba15e90be415960e268716436a81b680da806e2085a88ae87ff057b9091216090220875483370cff829b0283c098604e4434421a250cd8066e034681a4009d4277e157c17860802864347ff8110410ec087e074b81d450ea60756020821b511b5e8db6436a81b601b6e0713071f0375c0e4c071905d722ebd0940904102e913f68321a3ff81ffe159f47cb21f381f3e87d3064f83a5d0b7a574e115c8401457f036fd0dc086e1437121b541b5c06d8036d01b500e200709038b057002084100515fc15bd0457236fd0dc086e1437121b541b5c06d8036d01b501c5c0710038481c580820904105d7a15f10ac82e5e115c840146dfa1b810dc286e24371a1b541b5c06d8036d036dc1c5c0710037401c240e2c0722082082ebd15ee940a0216848b869b0a3f82eca18640c5285f309f5138a0da906da0dc50ffe0acda3fd924761d4e1ffc0fff0aa781ff40ffc073e03b901e681f3c07dd03f881fe81fde875443d423dfd0b7a13d302ec219090c868ffe031d043a8175c8baf42e6055a90c0c0c0f02f0a35d90d78866c066f81b200d9c108b025021748211a0654432a817200c9a8fd74333018cc0b6818fa21bc864347ff012a826fe05d207e7222b9211a06e04370a19511b5c06d802e401b940dd00fd74245a18cc0b6808de48e004d59082210f309c5938882eca190d1ffe1473431501d000eea0f3703e883efc0fe80ff702f181790193c065003fca1d590f5487c142b8016f427a6063a086f21001080285d8457f012a826fe07e84457236fd0dc086e1437121b8d0daa0dae036c01b681b6e06d406ef01bcc1bdc071d037801bd40e200e37037401c240e2c07220258a122d175e85cc045f0171428148b9743020167411ac05aa0208213440af4883f02b3010b828fc94eb02042335d0cda86714336019b80ce40cee0344034bc0d9006c1035e821b829dc898e02f0a524d186e061c02820f6f8a54213890c644f460c848afe02630533c189e8504061b23dbd09d80a0e026a029f809c286884344a1a2d0cd8066e033801a340d2606cc034c0365809d214a8427f218c08a0c1761186e06254313013f00a0289d644fba1120292414a6433601a0c0d100d2f0364052a10c600632031e052c00bc289af0a49a13850d828a9602a4019b809460cff209b064246bba1af10cdc0cdf036981b38271819360a2c854a0c7b05d8433c033f81aae0d7603600115021b48590458fa29b80b00149302f0a18c80be0851646bfa19c034d426bc5ff41001082a05620a45219b00cf00d57022a105d82ec21a0c0d1004e4427122a580a9009af025181785209a90180d7911c005af22cdd1abc86b043360337c0d9006ce063f218c08a043ffc27e8075142de8513928c89041471721c610daa06d803898375c175c895f0941145d025021ba90daa0713071f050105d74176511de095f05d721c4d0e2a8716436a81b600db40706071701c900e12072127c71427436a81ba81bbc0e2e038e81281208204b14200a421d0ba205d20a19238fd0e408721483d236b80db006da037281ba00e2c048b45d7a10780b90237a0bb286434314218a527920cb60312a2ebd0c04071548778af78200a190d0dc80dce07078387c0e260e3e0245a2eb9175e940442e881748281490414305038bd0e308dae036c038380e4c065442e4023790812041e056f857a8321a2bf80c52857c465b016a85cbc190d09408dd646eba1bb11b5c06d806db81c480e300e4e0820818a125e240a2211418a6083c10422756890f08368410427c005d94835a22b90daa06e14371a1c180e4806d806db81c240e440af7431424bc49cbc23bc86f41b8d1b6e1c8a0c848cd7466f24f090cd80cdf063781b200d9c13250c9b13ca21bd0ad60bc3040042ec226b8135e438a08108cee43360cd784af90f482eca18a10c5286212289060210bd104115ef066e0ce90cd7499a93bd820422afc086a2bba0c848cd7466f219b019be06c8036713ad8219015a02bb419090d4686a54336019c00d980d960326a199863fc4e349d2c10010b2c0ace0958a4bc82bb44e8c86f41b6038c441ad0daa0e2e09cc241049cb418a10c52861a030c81951187e17aa1bbc12c60c042b7e0c86908203142198c20d80711071701c9025e2174e21d84de60a80198611dc16ca0daa1c4e0cdc34de0800891e48e004cdc0810845a045b85b0841b88af82e4108782e8822b909628dbf436a8dde867f04968835a1b540dd40dde025024dc10b7404b149b686438321a16f426ca90820843a22b90c528cb60371245905d7c112c24b416f4175c8714438aa1c591b5c06d8036d01c140e1206e20390844202be42b7d0c0418a20800891e499904d34269c0496422c822dc5a742e389a341ac50d64866c033701b300d924cb20ccc48460c660465169f06434299814d00fa60e9743d0214b4155e8700490c0702826c8a3f82a60c7f88ae12f1866ba4b9d0cd80cce03640c7f867f21a090cd8067203640367c264a450219ae92e743360333818be06c80c810cce062f8640820021b211b2c866c03380335c0d4a4c56080086884346219b00ce40cd7035304ba4204414b492d419b06bb4337c97d424790bb08fff03fb01fe00e74076d03e501f640fdc0f5e43daa17850a6c0a0f0261829f809a8063a035e2468919be04760340049682eca190d15fc05d443270198c874c19b067f42afc875c17650c8686294314218800c44451609e692d20d13043202b50575866ba33790cd80cdf036401b388a041c442ea419b0364417650c86915c0314a18a10c4005ea430c017d80ca884e8439221b54378c19b834843ff81ffe092e094da23bc12bc095f0457236fd0dc086e1437121b8d0daa0dae036c01b681b6e0706071701c900e200709038181c580e4410130557a4a7c1fdc12ab1fdf055e02cb02b382b9c17650c868629493986288820817650c8686294314232dc0ca88622061f817a915be05f515ed0643457f02eb92478175a1ffc0fff094b848d47f7c48d494644208115c8629431421b8924c286da0e070afe0370248e837143ffc1fdc106c036a01b741bbc0e2e03920404c115c86e1437121b8d0db006da06db81ba00e12070303910122920820629431424984937432dc0ca8853e461f818642f5410050bb286434258a15100ca8861802f52180c0c04085e02082107857b4190d096006630557a32dc32a41af42f0c1354271c3ff81ffe12344497049401fdc0fef4457236fd2424486a0c868afe091aa257812be08ae46dfa1b810dc486d506d701b680e480710038181c58202605d645d722abd0cb843b6210443261b5c06da038801c58172e175a0b7a48421ffc0fff08468404c245a0fee090d8fef884581281115c86e1437121b600db406e8038b016f490a4190d0b2685924331817540ca8853d0953108d202708ae46dfa1b850daa06d8071701bc88fe41239094c2ebe21b6404e199c193623a812360cd806c818fd0401457f0273d09d086294314230d9099a09ef020822abd09b8042e04db815150c4a84b00b25115c04e7a40f8274414a0086211b80aed08bf090d0431023a0485820021761237005754218810d008108cd7466f219c50cd80cdf033901b200d9c06bd22970c6e031c019350bc286ce466f86bc82ec21b310d9c866c066f81af80d7805e1461705f0880e86e88557a19942ea422bd0dd086d80dc305d8435aa47010cdc0c0e0302835dc2f0c3ff82386850c028707a887ff01d510a1a3a3e0d6886b54336019b80d9006cd08a02333863fc17610c8486a34352a19b00ce00d7603660365822808644229505c60c9b0c7e43380d968457a36fd0dc086d506d701ba80ddc04a9094105d8451fa34d91a6e866c033701a201a3e0d770270a13cd17ae17860cdc1b260b1285734355219b8352422b9080285d94321a2bf81b7e86e04370a1b890daa0dae036c01b680dcc06ea0379837b80e2206f0037a838dc0dd00716025021751175e864e03318253c094c0c4f43142122d0be2047a461b210300812042c02688141013ae13e608f4122e0b7a10f60af506da0e2d0bae438aa1c590db006da037401b88878c17650c16060e0bd505d94899864384a785d682ec21820149e05734351a1a950cd8067006bb01b301b2c11404667031fd0c808638062f05e1832a218602f54337c34ac1130457c1874326c17610c84913a0326a315818ae31fa0ccc0c6e18ff066c0d690605060705e1832c817d061b444b40bd48601061f819050cb219520bb2864342fa018600c8286620ca9040142eca190d15fc08af437021b850dc48dae036c01b680ddc0710037401c240e060af6430102b7d085a05ea430c01951172c06640885812a5153e122a091004a5155f10a71a3f08af4200a176515fc041d02b2a17d40be418a60bb28e2e0820818a50c5090f602be22bdd0bea06020bd5101d0e1305bd08750bae82b08158087341239094822be0db01c260cd8347e0b742e5e20da41060864102220401c5a189e862842f88c368200217610ad80ad70204217850ce286720d7b108b09410643482f90be836a872488250413420a4107d4850842902172850e218f0643457f01938172e894f08ad050613fd04d8081106c843360d3682eca4300321c17650c8685bd022082eb9210410aa430a01854627c2bf81b7e0e1f0457a253c5cbc24791ffc0f9e03f884968200a10e0087810420c868dd70393104f85d7a18a50c508cb60331865482de90a683328aaf826289df8336069385d7a41b484f424790f1c0795092d091e43e183ebc24b417650c86906a4820818a50c508cb602fa8198c0ca885ea4392218080daa0e0f15ef06330f710654445724088392441b0375432d832a410210ce419c60c8686ea0392012810ba419520e448db7037188ae88352410483d424791d2c0e9f092d0401471f21c810daa06d8036a01c240af88441043b021f80e88072908210e2e436a836fc4574190d0b7a104102be22eb9175e862943142383d0cc60cb6036a81c9032a42c7d15fe1642123c85d8482a812591fbe07f30bc305d847cb81f402f0c247916fc07c8092d065442e504a0848f21f440fe8125a123c8a5e03e48496848f21df00f02125a123c87c603f1849682eca18340c1417aa080285d9436a038b820600410420e0267c115e85ea4371a180c1b6e07220c5105d9426e822b90bd486e342fb036dc0e4418a60cc617521b6c8db70e330410445721b510daa36fe0e0686da037108ae837921b600dc222ba08108496466f2337c340424791ffe07ca03f704968321a3ff81ffe100807f703fbd0ff20f9607ef0333c0cd219520c868ffe0334019a819ac07fe07cf81fc81fec1952

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 11425 15520 == pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 11425 15520 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 4] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.upC 41 0 [33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 3 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 2 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 31 0 0 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 42 0 2 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 49 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 1 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 51 0 4 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩, ⟨(m.bitC 59 0 2 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), (m.bitC 2 1 0 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 21 1 5 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩, ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107)) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 55, 65, 77, 87, 121, 142, 155, 193, 201, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107
