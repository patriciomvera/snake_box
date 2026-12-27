import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361547) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 57728185999397)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508503) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 135801968418983)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526433) (leaf 12953460897))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 119310502125705)) (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121510062301381) (leaf 130306155323589)) (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239)))))) (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 1744981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470319301)) (.fork (leaf 134704738771093) (.fork (leaf 1761367) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65426781003799))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602720521998090390)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142661511833270045606740120) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4325689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4522457)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4456935) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 1925235)) (.fork (leaf 37716295688) (.fork (leaf 39193231434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5456529) (leaf 5538459)) (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 5784249)))) (.fork (.fork (leaf 5866179) (.fork (leaf 48189956681) (leaf 5948109))) (.fork (leaf 5964495) (.fork (leaf 6030039) (leaf 6046425))))) (.fork (.fork (.fork (leaf 50203468367) (leaf 50337702479)) (.fork (leaf 51008873041) (.fork (leaf 51143107153) (leaf 51814277715)))) (.fork (.fork (leaf 51948511827) (.fork (leaf 52619682389) (leaf 6349397))) (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d198f64828e412620d790ed88e0a43da2166704b3829ec1af60c070b838332464331e890ad4488664462157c9e0cc5bbc3eca1759053749066148a26909c0cc30043df615fb1440829ec1af60c7b0b338581c2f0e3829066482b241af21fc10ad08250273d33151155485914166a0aed056e8a9a4123d26e992e4855f275d31efb0afd829ec1af60c7b0b7d85d1c2cce17870400830043afa164b0bd587dac13d61d8106a08250444a20931051c829e41ab2090304a18770c178617d9042285e8415aa16091a084a9a6100235a91bd48792c2c961d81067a85934153630698ba58236c7f530cbd0f3e4bea63b0e0a789bd4c226c3fb60a3b0b268d6c416ea08f516d4c7b8c2d2535a9840085b6c2bb61e4b06658226c11962ea98b26833d43b0126a9853d8599c70512aa9840089ca41a821d810b258232c3c960ccb044d828ec2bb60aed0ac98ce246ca1272986008c6243df615fb053d835ec18f616670bc38789c12820aed1f14484a61a7209029f14c30043afa2029048f8a2045262382906bc82e841a720ccd0b218240a70531d7d063185e8c120520298400855f443922f490ac9828ec3c761e4b0ba58592c15361d8112e4c5934149a0af518e4c24343bf921c9840085b6c2bb61e4b066582dac11361fdb051d8232c2c9a1d930ec0827043eea0af505608fd262df21ee297a4c20042afa1d7d19c48226c19360a9b0f258352c2e96164b0fb585b2c3b961e3b0ec0889443b260cf51c24877f412860c130481832bc2f060a39053c4e1262afa1d7d068185a0c11c61f630481823442f863091053c4ce261002157d0b26829347d120cc30ec082bd43bf9318985768a222431315cd0f364fa262afa164b04658792c1996089b051d8576c149a15930ec98330c15061dfc9444c20046ee231f1108485ec45262091f1d04833d43b02164b04658792c1996089b051d8576c621335b10ac948426126237f106578d82641e21f6a9304c28ec2b253a098400826342c9a089b064d8792c1a96164b0fb585b2c3b0237f10ed889fc42f6137f18be88e9424fe30a5114f8829e42f0e0d7b0ad382c4c2f7a25f18ed6857442fd929f18ecc8c24263e30c01056c87a84147217b106578a4c4123e24f10b268226c3c961f6b1348493c610020cf50ec08592c41e31e4b051d8784c2b25377186008250418f6167b04bd85dec14f61e7b06bd87dec180e1d8705138201c184e170706b38200459621d810b258252c11961e4b06a58332c11360a3b04758576c2b261d9310d882b646b62091f0bae8a4c43f6238d10bd84d6c62afa164d0526823d419861dfc90d8c55f43afa0d79053c85e0c120609430bd1877f46cc2091e9658c75f45e6230b1053c8a2c62f063d409858c75f418f217c31dc04bcc616f20d790ecc82b644ba21fb10ed885f4448622931048f8e4c619ea164c9498c55f417da0b1f13c885d6c19b61e4b0fa585b6c127622318ac98764c10261f630efe490c62afa1d7d044d82a6c3c96174b0fb585b6c3c7617050ac9832bc2c72090304098340c3bf925d185288bb44123e0cf50b268d34419352ed18bae8cd4441a21e4b0fb58e3442f6227910fad8d3461a9616cb18484e3462fa23f510b82832ba41a30acb18484fd463d920b31061c87e242b521e690ba44cd463afa0d750f7a82c7c17da2e8106668788c3d19315184008bc443b023a911b28c2b74123d2651867689e4274a3093106578c9463c260c849128c30043df615fb11c8829ec1af60a45063d85e1c195e09411bc8c28e41af1279185f682c7c57230cbd19c8c58f418f92391860087bec2bf60a7b06bd831ec2f0e094106bc828e415b20caf1348c784c3e093a918abe87bb42e460ca30efe85b6c3c96089b067a85834109930918ae0857c47e231e5905374bc462afa164b05a58232c3c96174b06658226c155615db056e8be0445420ca30efe484462afa0b230451877f26c231ec90568828843b620bf10598856a278230ad9061c8d0463d4a16ee9208c30043d921d870bc387e1c14f60d7b05bd831ec1a0e15fb0f038b5047bc30cc905648250417e20ad114f0c56a463c315e90ed8487863b321e590ee2829ba6dc316c90bd9827742bba167c9970c20042afa0c9105488b8043c8a34a11630876042c960b4b04658792c2e960ccb0ed587eac11360a3b05558576c454226a10f768268c2b261d9313308d9861506164c9330c55f43bfa0ac305dc85ee415ca16589630c20042afa0c9105488b80469421d810b2582d2c11961e4b0ba58332c11360a3b05558576c45421eed04d18564c3b2608e31350877f419860a4c9350c5b242f66097306b982ca2454316c9066f8247c165134a18400855f410ea0c75060f8767c68023b411b90c792c1135272186008c484159216070f03835ec16f615fb049387ec42f821ecc9890c30043b8208210fd88f7043d9926218f6487ec42f6209d10f18856a278430c0113e0833242c0e1e0706bd82dec2bf609270bd8826842d9927c1860085a843b4217b10b668f7062bf60d7b0f134d7063afa1fa30ed18240a53830c010f7d8301c2f6216a106644db0618f6097b053d835ec3df60c070b838b30619920ac91260c7b243f6217b10f34857a42b513f418b7685b8c3b25374185f685fd43d993b418f768268c1899334185bc88d0610c63d4185d18240a5a830c010f6485e1c3f0e0d7b05bd857ec3c0e0cc9056485a843d121db11920c79a42b51224186008301c3b0e0cc905bc829e4174615a11020cee0412813f8185bd87e1a5f030add14c085c8c123d3b818ebe831ec2ef60a7b0fbd8761c1ace258185bc8e60610c6090294c0c2b74123e1eed0486829325d030c010f6485ec43f620d310b9888a062da209d11640c25042b52097b1c40c35ec2e0d28818ebe87bec2bf60a7b06bd8599c2f0e0b79053c85f0c18c609029e80c20042d920c9f0f2f820fc640129018ebe87ecc2cc60d6304024b806100216c90be7820bc3c5e32018ec082ca478030b4b1600c5d2c15553401840085b242c9608ab0ec08217c1651) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8c9a66c75f43df615fb053d835ec2cce1787197c82de26e9b0c010ebe89134195e3c4d0f7d827ec2bf60a7b0f3d835ec18f60c470b338251c2f0e0941047c82de41a720c050ec18240a789b1db10be88d8242e09244d8600828e42c7220409826c3004148a0caf051c858e457ea3c0d059887a1440823d8d856888434651a0b790ec382e1c2f0e0a7b0f3d835ec1a0e0cfb05438aa362b4e32349946c75f44e1a0a7b047d8321c3c8e1ea706028c8d43b06170704818dc361af609669386c7b243afa0d070b33856a412060a5505c187fe46c220d4706bd82bea421b1ec90f7d827ec14f61e7b06838251c641b15a9052a87fe2781b0c010ebe8ee0412820ad10ed88c0363df615fb053d835ec2cce178712c04efd62c7a097c95fac30043afa095906ac8b7d6128235f58481897d62ef61f7b06b34a7d610020c0111128c1d4148a0b35049a832bc7aea095906ac8796414de3ce51cf4882942e822ae510f0825042dd609310f258eba43b6215d1139c82c7a7aeb0c010f6482c4c2f7a0a790ec382e1c2f0e0a7b0f3d835ec18f616fb068385d1c19f60a870afd8569c646a094104988a4d260eb325515ea8792c2c963bb49bdac7bec4f6b0a7b0b334eed610020c010ebe88ad43b32095906ac8796414de3ce51cf4876042e822ae504a088424602a090304a188452456b0c010f6482c4c2f7a0a790ec382e1c2f0e0a7b0f3d835ec18f616fb068385d1c19f60a870afd8569c646a094110848a4d63b6217b11daa87b442ba215a90bf687a24546b1f6d0bd04c8d618021ec9058985ef415a236110ed887ec410421f31059885fb42b5208ad1deac29542ed12bd5860087b242dd6175b0fed828ec2b261d930bf182d8c19f22d55053c8761c170e1787053d879ec1af60c7b068385d1c128e15fb1daa88424166209410ad482b4414aa1e049daac7b243b6208450f688f55613aa15a896aac20042afa1d9904ac835643cb20a6f1e728e7a4414a174110f0894543f89325586578a65415a20959053c8761c170e1787053d879ec1af60c4704a3857ec11f20c050ed882d8c2fa21d93051d8792c3ed6325094cac20041802157d0ebe8be943b323b6506ac8796414de3ce51cf4882942e8208c1157282504421229e5180a8240c422a1e4b0b7585d6c3fb60a3b10f087f143b262515869a8320c12fa31158b1e87b8a422b157d0fb585b6c3bfa0ba311288234c3b621fc50efc857443dd60b1f06a5858ec71b130158f648599c12ce0a7b06bd87bec17f60c070b83876c43da215a90f4485d2419ba0a0894f2c55f458b20c1304e18564c3f1a1e3b1d72c5d2c15352ae59c72875f265cb1dfd1172c792c2db53ce58600875f42c4209411c72c31ec2ef60a7b0fbd8761c1ace3d4106bc49d961a961eea9db2c20041802157d0ebe8c81411c616e3183285be448ca1621050082504620a17510bbd8572c3ef61e4b06b385b6c120609430efe49196100239e905a08829260cb157d05b58f2942ed52fa58600829e43b0e0b870bc3829ec3cf60d7b063d85bec1a0e168706238599c102e09470afd8569c128208f91084876c4764a17b09e52c792c1a9616db0b1d877f42b260ac3162c4829610021d810f708592c3c961eca9d92c7b243afa1fb3058985ef43da215d10ad485fb43d1217a1054685db4120617e90eea87cd43fe609e30402488961802157d069185c8c19460d790efe8761c170e17870b6d87b6c13b615db053d879ec1af61e4b06a585d2c19960c7b06238251c2bf615a70bad828ec11d60a5b0ecd8232c5e8a0941065e879f418fa0b350b1e8dfc4163e15d10ed84bd1610020d410ec0834345a8a0caf0522825644c892d45856882c4c2f7a1fb10ed885f443e6217ed065e85f34431126458657823e415a20c0505b18f1163c2609929622c5be43df216e30ba84e1162afa3e85069185c8c19461dfd0f6d8352c11d63d8519c2c35e4470b269914424f61615b232990ebe8a2145d0a0b79120c8cc64195d3e859fdc8d0125d0b0c010f648599c12ce0d67053d835ec3ef61efb060385c1c2ef62d049442c30043d921d870bc387e1c14f60d7b05bd831ec1a0e15fb0f038b41612820cc905648770462f129058ec3835e2620b0c010ebe87d642f06094106bc8e81618f62a05853d8761a640b1ef90ec985dac580b0d4b0b1d4d01618021d7d12088dde455f2095906ac87964128209030537831ec14f60c07066482b242c121771103c82b64127216ef0fb287a9443c209eb0f2585baa55f333410ebe4cbe62f863980917cc7b2415a20bf10ed8830142bd21e850ad4823e43e0e0b7b0b234dde618021ec90b338259c1ace0a7b06bd87dec3df60c070b8385dec7bc1317985f88a78242f30c010ebe8301c140e1607053d879ec1af60c7b06838599c19f615fb04a08240c17063610903cc2e8c1af13fb98f64875f42c422699109c8c4e4148a0caf051c824c414f20d790ed8835643da21df9185c829ec180e0cc90f44856a4160e17070f3d835ec3e8e09670bc28770c120530b98f648341c2e8e2f398ad4827543b0927398400858f412fa175b0fad8792c1a96164b0f75876042be221e0989cc8424707121398600875f43df615fb053d835ec2cce160706648568414f228b106bc490e63c9609ea9c1cc75f42f621db1182c8d56414f20d790bc1820042ba21df90f2c82c7c14de38d9051d858ec12761e4b06a587d2c2c961eeb066d876042c7a15f104be834d443c12cd985648d3662cce24d9853d8301a71b3157d0ebe8764c2b261f630bf1877f412860c130481832bc3cce17850f3d87d1a6ab30c010abe875f415b215a1051c834e419920caf0603829ec2cce090306818f1663bfa2c5986098d1662b261f05051d8792c3ed530598b6d87b6c3c960d4b051d823ac2b2617e3058985ef43b5a32990f09829e4195e15d10efc85fb42f0a1ea7053d85d1a4d331d8716a0829ec1a0d3299856c828e47933241906574b26618021d7d0522832bc48223d1904a085dec3ef60d671c1482de41af2331986ac858e41205) (ReplayFast.packedGroup 6 0x22738ebe8340c67660b790ec38dd0c14f61ff70b3382864120617350b1c8786c7bc60cae99d9c30043afa3eb30f7d829ec18f6166714d9c240c1a72095904a04face18021d7d05768e4cc2c720939069c8588c195e16ef1e2682f0412820c7b04bd829ec1af615e7060b8bbf43b660add0ffb828643e1217350f52890e43c3539338ebe8240c1ace1f7b0bbd8bb4c17da0b1f0fb18764c14761e4b15fa87dac653134338abe828e4195e2c591ae64c0ce2afa09430b1c877f461c60cae93e9c5d6416b20903069c8250247a7288105bc82bb43b0e0a7b063d8a4c45da531d3858d8764c3e96093a9769c30042f621fb10f5089d0a55a70c01126987b2245a70c010f648348c62a624d38522832bc1472163915fa8a20416f21d8705c3829ec3cf60c7b06838251c12820ad10ed882cc43d0a320c98a9ca58c195e0c010abe875f42e6638131d4982ff41a0633430f2582f6c147615a306a18ba4c3fee0ce50b7285bbc14de1e390bac8274c16f23b81057682e1c128209930f3d8203416c60b670f214ba4e6e8626e31e0c82de275270c010ebe8944c3fee3743056e89b8c73c60b790b77834e42c461f65053782d644e2709411d89c31ec12f63313853d835ec2bce0c171a89cbbf43b6525138600875f419ca16e50b77829bc3c72093904818599c1ace0a7b0fbd8761c2ef60b7905ac825027027157d157185c0c11062be30ffb828642e6a3de30f0d4af8e6e860b791af18f78e3c961f6b120c4d78e2dd60bc51f884e78e18021d7d16318240c2b422ee38b338db8e49b20cc89371c78e412722c629571ccd0c3c961e1b05ed85cd414321ff717b18844461c71edb06a5823ac48312f638abe8568c12860d4305a18b18c3e0a1e39067585bbc2e961deb04d24a58e18720a390b1c85bbc58c61ff7050c833942e6a1e1b0f25827ac6c392c638600875f46e860add05bc8ba1412061f5905218250418f6097b053d835ec2bce0c1716d1cbbf4176535a386bc8761c170e1787053d879ec1af60c7b068385d1c102e09470afd82f1c5d86212317a18286419f223fd0abe8786c12360b1b0b8d8792c1a961f4b066585b6c1076093b056d877f412fa0d43188a8264a4247157d058185c0c11062efd1ba187fdc14322823067285b942dde0a6f056a8c7f250470c010b9a8246c16360d4b0fa587bac12760bc504c9829bc2fc61e590fca8ed542f6a093104c2825047d870ad10ffc4bb0e2afa0caf146182c0c6e861ff7050c8940c2e6a0b1b0fa5824ec788928c399a18792c3c363b4317a1c7fdc6e870add11c249d0e15a209409da1c28644a06173499a1c55f43ed616db0efe8350c4a871f430f824e50e2afa091f0f768a8743fee0a191ebe8eff4195e37830b918328c3bfa16db0f6d8792c1a961e1b047585cd44a060ad9120c4de0e18021d7d114185cd419ca16e50b77829bc4a061e59056c878e412722c591dc08cbb412820d0305688240c6f6a3c4c9141c20042afa1e1b068d82c6c3c96174b0fa58592c2db60a9b049d8564c3b260c130efe82a0c2c9a2d038b3085d843b0125038f64833942dca16ef0537879643f2a0a790ec382e1c2f0e0a7b0f3d835ec1a0e0c47040b8251c178e08f9177e87fe42f6a1ed10b6a856a277fb26fd1b9e4aff62e6a1f4b058d48ff62e6a0ce50b7285bbc14de0ad5177e8c7f63f2a17b490fec56a4166230b8977ec7ecc14963b5c937ec200415b20c390b77833942e6a1e1b068d8792c2e96164b04f582cac15361ea50584876042ec20d490f608c9742c993d7d8ebe82914195e373d051c858e457ea2f3d05688c0346cfb1ec90ebe82c4c2f7a1db10fd887cc416621e85155e829ec1a0e0b270b33856a4179a0903052a87fe4128e0d4705a3879ec1af61f7b05c38269c15f60ca705bc85fb43b060b830510835a42b592abd8f64875f43b0e1e4705bc830143ff21d83052a8240c2b523f3d9c408259a5e7b204106004dcf657ba3d3d053c835e41ab20ba315ae4f4f618021ec90fd982c4c2f7a1d870bc3829ec1af60c7b068385d1c102e15fb05e38569c128209310ed885ec476aa15d10f6885fb42b5230b904898275417f222ac95eec7b243f660b130bde8256415a20a790ec382e1c2f0e0a7b0f3d835ec1a0e081704a3857ec178e15a70ed887ec43e620b310bf6856a414aa1ff90f02826143bc617b51daec312c3fe52b5d8ebe8240c6f6a1ec90ebe8240c57ea1e6704b3824c43cf60d7b0ed887d1c2e0e1ed10efc8bce264bb08010600855f4162617bd069185c8c19461dfd0b6d87b6c2bb61e4b06a58332c1256175b0af58232c12fa0a3d1b0e835e43b0e0b870bc3829ec3cf60d7b063d85bec1a0e17470543857ec2b4e231d04a08588412621d810ed885ec476aa17610ae8825242fda1609151a48c7610021ec906a082b443b021db10b3082cc41a9215a90bb88ef526c3b3c11061c87c242ddd2a1d8abe82124708a29f5056c8a3b41a4617230651877f43db60d4b047589064195e0a390b1c8afd418020b791dc08761c170e178704a0829ec3cf60d7b0683833ec150e15fb15464abb614761d929976c55f448321dfd04758352c3db524ed85ac85d645be928ed860087b243afa304d19968766412b20d590f2c829bc595a1639069c8308c3c4609390657825042dde0c7b0b3d825ec3eca0a7b0f3d835ec3df60c070ae387a9c2d4e17070b938305c789a15d10f6885fe43b9a15a918d685f442bd217050ba487dac2ee21e4b0b7587712635b1ec90fd982c4c2f7a17b10bf6823b43b7a0be91156c7fcc149617b49656c30043afa0b130bde8afd412061ea10b33829ec3df61ea70bd8897c43b61332d86008db342ba20ad11916898b43df60a7b063d8250414720caf162c8df324c5b244d06578b1647059322d8600875f42f860d3905bc890b6740a09409c16c30046f9a0a7b18e685ec4421220409be6c30042afa1d7d063d8599c1282090306818d7363bfa1edb06a5823ac653131cd858985ef43d4e2ecd8ed685fb26d9b374d1a66876c4789a0caf0b1c87a141662))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb0f3e4c85e46ce0c0105648805c12821ff106378edac7e7a35c0900bc5dec7fcf1f7b06b38d7026fcf0c010b6485ecc122a0d15058a85c543f2e0c570f5b856dc3b1e178f060f8287c193e169f0f4f8f96c7c8e0d23146385f3c3c8a222719b3823942dde35c10b338259c1ace0a7b06bd87dec180e30da99b3cb59c584d23678603829ec744d2d67860087b243afa160905768a29c15923a27053d87bec3c8e36a704a0859ec12f6177b0f3d835ec3ef61f470b838359c12060d030ec185e0c5d4e16ef1253832bc2e8a36c105f682c7c5f961ea514fd857a41362300b0ad44ba9e118a3c0a9b53cd70412ce2e8506bd85d142e0e0caf1db585bbc494f16d91cad87a92514f0c010f64875f4180e0a070b03829ec3cf60d7b063d8341c2cce0cfb0afd8250412060ad10bc182e0c14420bf10ad48231463c13a278b338d702544f0c01114087b22444f0aed10848d09a584f2ee31ae04d09e118a38269213c592c3b0138278f648871c129a25c70f448d7042cce0967053d835ec3df60c070b83876c464820ac892e3c33242f420c07053d85bea438f0c010ebe8a7042f620a7b0afd8599c1af609030b038789c17060cc90ed082332518f0c010f648331470320aed1c148599c12ce2e85053d835ec17020c070b838b264199221090f448882c3b613e47913d85884548e17cf06628ce12548f1d7d0f228b61c2dde1d8906648301c120e0a7b0fbd8599c102e1fe7048189e1e3f662efd05d9876cc15a63d878f1987fca5b0f157d04728d01c19921609124387c8c15461dfd0f6d8352c2bd61ea50b6c832bc2e8a3c2106768a41a490f1d7d1b0385b643bb20caf0ba28f08419da0bed058f8bf2c2b4a17d314838340c1206166719898259a520f157d0efe85b6c3c96175b13c84d81e10021ea504f5857ac3c960d4b0fd58252c715534078ebe8301c3c0e0907053d82dec3ef617470b338205c124e1fe704818dd041a060b1f0b768cdec42123cfa94fdc55f42db21dd90657877f42e8a16db0f258ed54147617e30ac94f3ee3f662efd05d9876cc15a617d30ff987e2c2f1634bb04d285b64195e174504224cdee1002157d0f91877f42db615db177e8792c19960bb30b758232c3ca609d30ec0829bc3f320bc4913dc30043afa08c511c28ba141af209030be78340c3c8a23db1b1d825041a8227210406833b417da1ded058f8fcec2dde353b1a5d87a94134a16090be983324180e0907053d87dec102e1fe71a894d2ee2afa15eb17e58352c3e461edb0efe4fcee65d63b6b1ee58341c160e0a7b0f3d8289c184e1e8d05664d4ee1002157d0eec857643bfa1d811f1dc576c5c770ccb04654d8ee18f6167b04bd8db0414f61e7b06bd877b4180e0a270af38309c182e0cc90ebe8ec4c5dfa0bb3062182b343cba1e8c91edc300411ca0ae50b77829bc6db6094104bd8bd6c7db70d7b060b8bbf26db71ff113908203415921ded197548b6e3afa177b17ad87dec1ace09029c6dc5fc43fe22c80986dc5c1c2ef63b6b04a04bd6e3f660c7b04bd8ec4c14f60d7b0f198579c182e1ff3056982eca72b71deb0ba5833ac4831215b8551877f27cb70ad914cd8966c118a1d7d13798ba142f9e09030f2289c6c11ca0ae50b77829bc67360c070483829ec3ef608170ff38d26a67370c01066482b2414ca1ff113894966e118a2e851ae04a66e18021d7d0ad083324180e0907053d87dec2cce08170ff38240c118a349b937985f3c3c8a271b0572829bc6b822efd04e982eca4e370c010abe875f460d60d230f9182a8c3bfa16db0f6d8576c3c960d4b06658786c2eb608eb0af58232c2e6a0a190ffb82b7442d629eb0ad082e8419920c070f038241c14f60b7b0fbd8599c102e09270ff38240c5dfa0acd062182eca53d70c0116b58abac12820c7b1d89829ec14ca316a9575c99444e4132eb86038781c120e0a7b05bd87dec104e0817049387f9c5dfa0acd0ed9834cc3d193b6b8f64833241592098905f8856a25ad716ef045c87a94130e16091b714c5ae180e0cc890b5c200418021d7d0b118ec4c50d6094106a08760448320caf059c85bbc15121ea49435c5ce47931306b92a587fdc61561efb0afd829ec1af60c7b06838209c2cce16070f138d70415ba0c010f64875f419920ac90ad0825044e42082105f8877b4159a15a90f11856243d1938ab8bdc8d22c3b7130ab8600875f415da278b19a58ab2c2f721db911e582ff43c462a2b0fd88bb4c18f636c1053d823743f8e0a27066685f042ba20c0c9515c200417da0b1f1745824845f961ea50b7782ce4195e3609120c4ff2e3c960a3a97e5c27ac2bd61e4b06a5828ec3db6221891e5ca4c46b953dcb85c485d74199135cb8f6485ec43f622ed30b3d825ec3cf60d7b0ac385c1c64161f389565c55f43f560c6b0f2585d2c2db61e3b1c65c564c3b2608130efe87d8c163e374b85f6857443f613b4b8ef687cc42f61334b8ebe85f0c4896224b0bc18240a4a970801050c85cd43c360d1b0f2585d2c2c960c6b0bdc8a92e14c20b610ec04892e3afa244b04818760c7f15244b86b38ba143ef6174d0bbd8bb4a7f171d7d048182e0c7615278b8600858843d4217b105f682c7c5d161db90fd5831ac3c96174b0b6d878ec44312e8b84008922c443216db0aed8792c19961fab04658dc2a69171f410ec04922e10020a3b0f1d8792c2e96164b06358dc2e3b021f410bdc4ec2e3d92200b063d859ec12f60a7b0f3d835ec180e1e470ac385c1c11721f391e0585d342f621fb11905c2cc444171ed10ad44f02e3d920cc90564826242b521e691805c25a43c09200b86008bb4c1282174d10f9829ec1a0e09870f9c885e46c220cc9056482bec45f20d7b06a3487ce180e1e47066488be4159126f3855c88b4c14c632f395698fdcc49e60a6f0f2c88f4a49e716e50fb287fdc4dc616ee9079c7d942ddd3f7391398c0cc76e6337293b9c792c2eb53b7385768d0cc57e93373944082de477020aed1ba18bb4c3fee0bed050c82c7c2e6a1e1b058d899ce3c961f4b0b6d824ec4431) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb04ed8352c2e9608eb04b589afe2ef21f049d5fc5ecc3cd61f6b055d85de416e634bf8b0987c12497f175b0f3e4e2fe3f120cc90407828643e121e130f3e85d6c74be1e4b0619827ac3b493d3f8abe85d6c3eb61e4b06a585b6c3f361dfd0fb185cb25c7f17bd0ef682b34177a0c9d04ae4c8fe3d921fb305688256416f20b8715ef879ec3e2a0c9504a387fe25fbf1df90ec24df7e16f20d790b1c8afd257bf0c010ec385e1c14f60d7b063d8341c2bf63ade94efc5d6c12f931df8b968877e6e2e1f5a9f6fc5a44173d2edf908885b6c4dbf277304be4eb7e128231b70568876c245bf0c010ebe87ecc14a616530ad98579c2fce0a7b05bd831ec3f0e275f951b8250276bf0a7b06bd8761c12f6096705bc8d57e12821f5904814e57e3c0a09b50ed84c57e2d220a7690afc599c12053e5f853d8579a5cbf31b70ed84d97e2d220c910b074e97e2f66175b066d8792c3e960abb049d882ba48bf16c90bd9834f4167a224e902fc5b242afa167d059e82ca411560cab05558792c1a96174b05ed828ec14b609db04c9884441606082d0ad185d0c2cd93a9f8abe8316c2db6222f0b364f27e14720940964fc55f42e460ca30efe85b6c13b61e4b0ba585d6c14761ebb198f8284c443d331f8bd98264c19c62d1f9c7782dca6a3f1e0b04be4947e2b9a166c9c8fc782c7ddd291f8f1e82dca623f1e0b05b94847e2dbe0bed19674b87e2cfa09bd0bd685cb42f361e4b15174887e2afa17b30651877f413b6174b0f5d893ba603f167d0bd6824b27fdf16c90bd9822ac15760b73069e859f4137a17ad0594824b410d2085b058587d2c177521ef85a182e2a7ddf0cbd0b3e4bbbe2fc20a0105f049bbe2faa16689d77c30e415aa0d7913e782e1279df17b3055d8e3bc49df29d705b94e3be3d7a1e7c9477c55f42f660b030671877f416e617430f5e82db256df099b062d85b6c2b9a322e96b7c31843b01356f8abe85ecc10260a130b89877f416e61f03069e87cb24cdf08010bd987b2c2f96179b0b5887784164227af0b3e834f4185a0b730f3685aec1a960a5a93d7c5b242afa17b304de85eb416520aab0f5585d2c199609db04dd877f416e61f03069e824b24d5f16c90bd98bcbc3d7a09bd0594822ac3d561e4b0665828ec137620af84c98338c16e52f2f8b3e878b4185a099306b68f33c1475232f855d87aec3c96174b0be582d2c5d1e16b09897c76543df1212f846a82e2a7c5f17b3050982dcc197a1e3d0b3e4a8be5d9e097c9917cef3c2af9222f8ba1877f2785f08010b64820c4186227769c17c5ecc14260a6d05b985cf42cf92fcf8f09832f41ad927cf950285d1a779f096d04c985d0c16061dfc9ee7c55f42f6615930ec98204c1426378e98e7c5b2412fa3ecf8fd4835225d9f16c90bd9822ac15762acf92db82ca2659f28770ae88e13a799f1e4b062d4b33e2d9217b304be879f4127a1e3d1067c5af4157a224e97a7c792c3e960cdb1da7ca9dc12fa1e3d15c7879f27a9f175b066d8792c3e9616db055d824ec621d214f8b6485ecc54ee097d0f3e878f4137a1ebd1127c2ca416e62c4f8f558d13e199609ba9227ca92c1001384f9787823144b1d304f96008276a409f0b410ec04fe3e182616131bc7c77f42ec60b729dc7c5af43cf92b8f8b6485ecc11560abb1c3b82ca26b1f321904a04963e5c1e3df718db826b41a0e0a7b0f934ba3e10020961043087602751f16c90bd98592c16961e4b0ba585d6c15561ebb153b825f43cfa247705944bc3e17ea1ead04538329c3cf61f7b04fd82d1c59ee09b50eda82812721f1e19068c856a2621f2111116b4843e3c7a3e0f84c582dca5c1f1fb104fd879ec128e08a706338c9da441f0b291e07c33c41a912c0f8f3d8281a681f080106a48252415e21e090ec04803e128e1e7b05c34bfde2e860b43052e49fde2eb61e4b0b6d8a25c7aed23f78ba582caa7bef17bd058c8c6dc3e7a0d07053d8219a63ef178706bc487de15ba1719177bcf0845d6d36f78bad8336c3c961f4b0b6d82aec127622d6967bc23143f6134f785558a9dc165138f784a482ba43cf930f7860082de41af20b590f1c825024eef0b290b288760256ef0c010f888584412813d778abe8236c19b6174b0fa5831ac127617b90fdc8764c2b260ac30b41877f254ef093d04be4c9de2f7a1ead04d68a45c17ea1f3c923bc78f470ef15bd05b94a1de18021691060882c4412820c7b053d87a1c3c8e15d1046283014140a1f95066c496de2e7a0b729cdbc7604536f170904a44c6de3d920919058c856a25d6f0c011b6089c8412813ab7860083324180e0a070f03829ec3cf60b7b063d8341c2e8e082704a387e1c124e094106a08d8dc526e0ced0b7687bb417be16df0ffa87b32526f3697191b85b7a426f0c010ee087f04652d36378622879141a5e2a3784ac82de2646f08c51a1b488de3cc23c37868682932586f3ae505264d0de63ae203704ac823644fae0d2e901bc2de452020d2f0fca89f5e15ca08ee9debc2c3414992bd78abe85ecc1826161316ebc77f416e609db0ba587aea53af0d3d04be4c75e18023e970ecc82f0441ae095906974eb5e2d920819060c82ca245af157d0bd98764c2b2608e305718a35e3bfa30d78ff182dca41af1ec904d188e5c140a2917054a87cd42b521f69132b8792c3f561e1b051d876e42e6a1593056c82c14170a17ae932bc20042d9217b30b25822ac15761d810594879843f720c6b0ba58346c11b61e3b0b9a8564c2b160b730b9e825f2472f16c9040c8306416523d010455879843c961fab0fdc4fa5e15a20c04974bc2a847681369786008d25c184217c1194bc30143d6a16049e4bc2acc592f23170f1d4d25e2d3a3116924bc26f4165138978ae6825b2512f157d0f918856a412f0b7904bc82d141971371786a587e6a4e2f1e210ec04ec5e4ee616da958bc5d6c4ce60cda918bc5d2c3e753d17849d87d2c19b535178ba58236a4a2f16bd05944e45e14aa17b4948bc295414093117856687b343bda1e8c970bc331416f13617849d87d2c197a) (ReplayFast.packedGroup 6 0x1f4b0455856ac13360c5b0b6d82aec12b61dbb049d82ca42b9a1dfd04de85d8c3cda1e3d0abe82d4c161616350bea8f73c13d21f030ace82472bfa33fa90f6485d6c19b61e4b0fa5822ac13360c5b049d857341ada09bd1150876a42b520b3104d78291456de1592aae8c5eccfda23fa90bad8792c13360c5b055d857341ada41d18f5e82dcafda316c90f6485ecc3c260a1304d782dcc16620abb04dd856a43c960ccb0ed485d6c3d560b292e68c26f43cf96cd18400855f42f6667511ba587fa4a1a231b705c78587c9ea2080ea868c20042afa17b305a78317c1a1e4f5190a78ea3c197a7d50b3a8c20042afa17b30f0785e7c3c9e0cbd050c8853c751e7d518bad87d6c3c960d4b04cd8316c2db60abb04ad857341ada1e6d05098204c3e1a0b730efe876043c7a0b530afa82bc4113966518684827a28ca316130faa83212b4a31ec90ae887b443bbe171f0ad458946636e374aa128c5b24419e17b2ae28c30041a0e1707053d835ec3b0e097b13af5e1462afa176310ff8764a90a3097d0f3e82af4cf216051840c83064143234010f2587b2c11361ee1042659e4648be08191dc75ee462f660a3b36c892e463c960d3d29c8c2aec16e563919d6b879f287231e4b0bad8ee3abb231f6325485b6461476093b0f2587d2c11560cdb3cc8ceb5c12f959918fb185bd412594991859e8ae3ae3230a9b28c8c2dd43f196191869e8338c12fa3d170b495ba46148a175b1d2f8792c3eaa1e6b0fb585de419096a919f2f8341a95230ca30ec95ca4618021d7d0bd987ecc162617bd310882e4c14a6165304f9857cc17ae0af70b6787a7c2c7e0803057988b7c647e2bdf04a082de41af20c7b0b3d825ec15b20a7b0f3d835ec3d4e15e70fa38339c2e0e1eb32af08c6dc156a1db10bd8857443bf21fdf0ed68344c2fda1f85056e821bc3e1e0a450f09858f41432722104be821cc3eaa175b0f258eafa94230b351d6b9ac842b2562118600875f49b82323f1f7f8250418f6167b04bd829ec3cf60d7b05fd8301c3b0e1e470ae387a9c15ce15e704e385a9c2e0e1727060b82de41af237df15fa879641ab20ad90611824e4128616230f1194d8493c255e1867685bb4176217b10ae885c7c636d49e18abe85ecc162617bd0ed6963842f261f9304298314c133e1faf0ff7833bc636e0d550fb2876c42f6209a50ae885fb413d617df056e8792c2e1e1e5b0b1e85bc4163958e1858985ef4d4c21657060f8587c10be16af04f78c6dc3c260d550ed885ec42ba217ed221082b7410167aa1060754d8610021ec90abe82c4c2f7a0a99054787a3c2b1e0b8f0fb2835545dfa31b70ed885ec42ba21ed10bfc877342b5217b505f4823b42fda0add120c827dce1421f6ab530c7b243f6677a10ae8876c43fd209b518db87854192a085704db8227c155e166f0f7782814148a1f6506aa8784c16c609932390824ec132a2bfcbbd0c7b243f660b130bde87734f78271210bb9833cc1016165505258c6dc3d661db10bd885ed42da60a510f688255417aa0a0905f4877a42e9208ed0bf682634b5425f213b5053a863c96092abb50d72842e6e08370f099ea8614324b20ad50c20042d9217910fab82c5c2c7a0a191e9f825f2b94317b32f9091c8414261e1305b987cbc115e0bf7055d87d94e1430a190b7887c243c96092b0f2457c862d9217b3048a82c542e2a22d3197951c8696423ad720109ac867f9608aaa590c5eccba420b73055d90c863c96175b1fd4574863d7a1e7d0bad8792c3cd61f6b0bdd85de4171624190619822bae24317b30ed6910843c2a085704db82abc3dde171f05228784c1aaa7c213910821cc3d7a2dbeb910ce97ca4431e7d04be826f448bd7c21858985ef43fd20a190bd88203c15ba17eca210c2c4c2f7a2efd18db87acc2f620bd30fae85fb28043157d059a8eb5c13261593055582c0c2e9609db0efe5ef062d9217b304ee8577417ba089f0aef831f4636e3d3f36e0c29443b614dc1860087b243afa1fb30f6e87f74107a0c3d0bf982b5c1aee0b4f0f8f8317c3c7e0ca9047985bccc3021d8705c385e1c3f0e6801053d879ec1af60b7b05b1831ec3ff60c470ba387b1c104e0aa70ed38239c3dce0cfb04a385b9c2b4e1fa70bf3825041a820ad104ac82ec43b620ced0ff482ed4196a09b50b8c87fe41a1e08f930209c404bb020bfd06819ac043f0608430ef687acc14420adf0bb897104bc8217e30476859742d195e418400855f413261693049a85c8c3bfa16db0aed8792c1996092b0465879241a9209210ec0571061002157d051d878ec3c96174b0b2585b6c15361d810efe859842e463bd6b020c75f42f7a15e3065682fb4bc020a210b1c821143f8608230ed987acc153a0bd30b6e828941aba1e650bc4576063afa0b130bde9c4042fda0bfd358087e0c1a260b5d0f598211418720b32b0c0c300416f20d791bef8afd412b20ad9049c82ebc12820bef05228355418f6097b053d835ec3c8e0a47047c82bb43c2650810ae88777cd4020993051d8792c3cd61f6b135f542063b621fe904da8281416c66f019b0b8264a9e030c010f7d857ec14f60d7b063d85e1c4ebd6b018600875f417fa0d591dc082de4128217870fc39a00415a20d7b05bd87e0c2bf617e70ed882ed417657101858982e1cd0021e7b0fb382f8abc031d7d15fa8240c16f22a050b33598062eb60a3b0b3e85eb413256a018abe82d8c3ec60ce3340082de41af237df15fa82b6412720baf04a182fbc148a0d5512df5a00618021d8705c385e1c14f61e7b06bd831ec128e15fb04a082b4412b2395e91ffc55f42f66099305098204c16e6245f0efe887fe2e060b0a9f7fc30043d921d7d0fd982c4c2f7a323f04a0831ec2cf60a7b0f3d87bec180e1d87051387a9c15ce15e7040382e9c14ce0b7906bc8df7c57ea1e5906ac82b64127216230f118ec4c3b6615b30f0a8227c133e08a9067987bcc155e166f0f7782ed417a60a4506aa87d943b6217b10ae8833b42e3e0cbd1c5f8b8fc5d992dbf9d5f8d6fe3c9624be92dfc77f457ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x289739d48284ca4415c998abe95064142608130b899dc642f66211104ed85d2c3d760b73069e8bb7ac1330c010f64825c41ae208c9061b53c662c7a167cbb8cdf0643e06170323d48792c2f36163d180f52c663afa0c070f03829ec16f616670fc38240c2c720d78ba8cc30e41af15519860094464128209310f5082fdc1af217191ba1544663afa0c7b0bbd8ec4c14f61f7b0ec38359c1af266198b118240a8c3308010bb285f94179e0b5504848769413d21f210bec5f0662afa1dfd0ad185b6c3c960bdaaa0cc58f42cfa09bd36d45e0662d22164eac0cc300457ea50191dc089d0aa0330b79100787fe2803315a706bd85e1abfd35de90ad45bfa63b0e7c710fc35dfa62bf675f106bd858e463ed7be98ebe87ecc14a622df0437856cc147217e71fc0835e2bbd331b70f68876c29bd30c010f6487b442b520d07058385c1c14f61e7b06bd8761c3e8e097b04a0828e45fbe1e78a774c20042d92157d0bad87d6c19b63a5f0f258352c3e961ebd0b25822ac18b616db055d85eec1356082b049d8264c160628ef0efe8ea7c10620c311e1782d0c105a1d81059487ac417161741137759da6100216c90abe85ecc142608130b89929a42eb61f5b066d8792c1a961f4b0b25822ac2b5616db055d87e6c3b76082b049d877f416e6356f069e87944785e09513c28876042d620b2913d785f54124209e8a534c55f42f6640690efe87c0c2e0647a90f2585f2c2f360a3b28b8834f4167a245f05b9830c41562232f0f28899ba80d316db04ed8792c2e960aab0f5d91b24cce24e70a3d4c5ecc15763fef05b9834f45c3d73a98b6d8276c3c96174b051d87aec663d6da9865e8817a9b53157d0bd982064186a1e351d6b822ac19560aab0f558792c1a96174b0665828ec2b761fbb04ed826ec512e162f11ff8338c3ec6171305b9877f43d7a21eea154c5f349a9278c93b9487fa414323ad7055585d2c13b628972f949fca43bee092f0fe7902a617da21f6bf94dc0246e955f29851785744e0121db0bb94c57449a520d1f056f9cfc4e0120a2f144b85b6c3c96175b2114879f4142609bd3d58534a62afa0bed05d887bec2bf61dfb3804829ec1af60b7b063d8599c102e1e270be39d724b85242290f258266c2b9a214f065e8336c753e1f4b0581824ec132542298bad97b2412f95c2985098204c2e260add31e48fea42afa17b30fd985d6c3eb61e4b06a585b6c15761dbb144b877f416e65b490b818202c3c7a1ff3177e8c6dc161615d5054a85ed2c793092f068787b94429e3a8f122789fdaeb930c010ebe8dd043d9a16cd048187fd4191a0940b8e4c79643c0951c98af18356416f2200f040257b262afa17b30fed828ec13260b0336c451b26859216c8bd64c7fcc5dfa16330ed952b2618021d7d06468288c4e2542c986188e0bc16515cc98ebe8240cbc0243f10b335532612761f4b066d956c2f193157d0bd98328c2e461dfd0b6d8276c3c96174b0bad87f6c14760aab0f5d8eb5c7c5e680904c956d263d921fb3044a832543f9e70093948828e41af227cf0ec2535262afa6a493ac482abc3c266b0927248a25c3f9e70090ae882ec417da0d1f2f24c328c2e461dfca724c55f42f6616db0f2585d6c3fb60a3b2ef85a9263d921fb30bee830f4175e1e13358497e24125e09a3144b82b7c2db61e4b051d8264c16c615d137c482fb413f609ad0f3d8229abf13700937c4c55f42f6615d105d882fb415be0ca30b91877f42db61e4b0bad87f6c1476097d04c99b6263c161ee2a6c4c5c643b617589af049282490125e890ae78a25c2db609db0f2585d2c2eb60aab1d6b8853abd1316c90f099ac24b1121e4b04558266c18b616db055d857345f9e0a310594824f4429e6d910fad8264c1a960b63041d9c22410166eb0ac44c55f42f66175b34845c2262ba273f105f687bec13f60a7b0f3d8311c164e094704538319c11f20bcd193b5ac262afa0c351d6b822ac195616ab0f258352c3e960a3b0475835ac8042177912a15e42616ca54b10ec35a4263fb60a3b04c982c0cd01161098f3e825f4137a2eceaf04c55f4194617230efe85b6c13b61e4b0ba585d6c155679b0a504c5ecc135e1e132404828bc512e1f23055185b6c3c96175b0fed828ec132640213404ce47c3dc54809b9f89c0262bf675f12780835ec1a7231f6aff8c75f41a0e17072e28829ec1af61d8704b382de41af20d5910945cfc62ba22e5ea9f8c341cb8a243f1853d828e452095df184c982c0c6a3e1ee2baf8c75f43df615fb053d835ec2cce178723588240ae3e317d12fd88348c512e0a2f050a989c4636e66f13a388237acde317cd065e98dc4b9e209af0f099ba442cfa0d3d1e778ff2cc1e15cf18f6482c4c2f7a0b310498856a49e0237df0f6887ec42f0e17ed06bd8569ac1e3157d0bd98264c40be0b030416877f4645e0b43052d8596c1a961f4b0b5d821ec425e0b72b1b8c20643c6a3ad70455832ac3d561e4b06a58332c147615bb052d826ec47fe17131477545c62afa660104c9824b410261f030efe539c62f66167d069e8b47acce317cb0bcd85d6c1562095113578204c2e2627aeb138c341c540a59b0be38c29ec16f608170bf38d44ae8e30c010ae8901c43d420d790ec385e1c14f60d7b0683857ecfd614071ae2893c04fd615fb1a9d882aec13761e4b066585d6c3d563ad70f3e825f4137a093d115054ec67b9e0a3b049d8792c3e9608ab066d8eb5cab631e7d0f5e826f4d96179b19d6b8fea2b3630c0106918a25c145e0a1506bc87a84b8a17eb198db992c43b616eb18abe8f73c13260b030f7159ac616a60b0aa358c356416f17ab18bd985b6c13b61e4b0ba585d6c15561ebb04be896dc45416cb1851d9b6443c962eceaa58c29ec3d8d64b18bd9994c43c6a0b351d6b822ac19560aab0b5587aac3c960d4b0ba587d2c19960bdb051d856ec14b609db05cd826ec2b9a3dcf191788444512e0a1304098568c16e61e3d3c28594c62d921ec90abe95744bfa21e130409826bc166215a90ed48fea42eb61f5b066d8792c1a96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x390f0f645e6962f6616db04ed8792c2e960a3b0f5d972e2834b41d10bd95fa96894a1d92af52c7ecc3fce0a173d645da969b3256a5ae5285ecacd4b0c5b055d99a642cd95aa5865e9aa962c1a3fa90bce94a962eb662a58f258356a854b17990fcc85e52b94b175b066d8792c3e960abb049d972e2894b0a3b2ccc8792c14261ebd062d835b2a14b17950b9a58296d58a098d2792974142c2a7d24a792c55f4b64a1efd04fe8775cf24a170ead92df494864a41590fcd8352c3eb6097ca192daf14da497d2584fb8303c8f896d25840085b24f24a1591392c93f148eb17925bfe2829449c4a49590abe8764cbb2229df0b918cb92bc4b17191ca15b89646821d7ca712c5ecc1726097306b985f5c19ee16f70f678267c2ebe1e3f069f93094165e09a336c88764a984b0cbd0b3e8336c3e96093b0ec98264c1a461e130fd782d14ad8960258aec87b6419a97fc585ba825f443be1f2ca7e2d76442eea163b1b8b87cb28f8b7d05065196f16562e4d98b5e2c7c64192e1e3705c78213c169e08cf0b67936643eb60cdb06a587d2c3f36093b0ec98264c1a4609a30f098223c151e0b453b6282dd43e594ec59bc88df7aed8b0a512b62c5c6419225ff1380496b16b9e21db0b562c20042d921ec90abe85ecca60a1f19044c8326415321f17064b828dc3c6e1d8f05c78213c1a9e0b4f046782b3c2d9e09010f80823f42dfa0a4f04fb936642eb61f5b046d8336c15b61e4b06a585d2c3e960ccb0455856ac18b60d5b059d82aec3b960a2b0bb587e6c12b61dbb04e5831ac2fb61f3b0415824ec2e361d9304c98348c3c260a13054782dcc2c2a4b850447877842b460b450f489c11414a2312f394297fc4e0120b290ed4856a43c327598b822c5b242e5a1fad0bd68354c16160a350bea82e54132a08b30594877c413d21d9d058e52e163d460add2142828d415ca08e504dc82c2c3df21e8f05198563c3ca61f9528829fa142e5a1f2d05d685eb4103a179cbf42c30042d921ec9394282ca43b521719054897014199209890ec48b202e50b16c904e49916416a142858b6485ecc2b7209e125828254419620b2904de9bc142c16173505aa833a414665f05049682eb414b95f05840e82172de0b0b0b0bea8265413d21df1044e87f34163a159d0f3652c162e5a1fad055854c16d2b20d23367c9b412fa0b43b926cc574162c2a170eb682c55f42f667c050f7e85e4c3f2608530eeb833dc9c094905a88282b22e20b0b550b9a54416180e0907053d87dec102e1fe716d1538169c7208011f7785d6c3eb61e4b06a58592c1ab6095b2902d2ee48cb20800a102c27c42f897c05ac028fbbab80b1ff1046c8229415922c0f0563590161af615faa202c20dc3d220d36ac02c55f42f66175b0fad8236c19b60adb0f258352c2e961f4b066582aec3b961f9b04ad876ec1396082b049d85c6ce4b2415904c99396487720a13055187c0c2e06092d0f96827343f5a0b733c2882e543b2a56f9040082d44ced216b10b8087782adf308010660822728df30c010ebe879d412ea0c2f0f57857bc159a6059069387dec108d6cf98400855f42eca0a35353c858043c020d0106a0985e4a2f20d0304fa82a8c2e0661b90be78785418ae15b70bc78287c3e3e0c9f0f4f8247c3fee1e91056e8fbbc3eb60cdb06a587d2c3f36093b0f968264c14a21e130fa29c024aa324d88a8bcd0ee47ddd61798400855f42f661793042987bd4197a167d0fad8352c3f36095b3d2c5a9e696725279271c90562a4f316c90abe85ecc80f209290eeb9c9642f361f9b042d91d643c960d4b0fa585c0c1576163b05dd9f2e280f363b90400855f42f661f930429833dc7dde175b0f258592c1ab64bb98ec09cee6197a1f0d0bce58ee65dbe6cb8a1dcc55f42eb60cdb0f2587d2c2db6093b31ac596e62f660a3b0b1d8792c1a960abb0edd82c2c16e561b9bb5c824b43f360d4b0fad8db84b93176b98bd982734cc0272990f2587d6c19b60abb06a587d2c3b76093b3e5cc2c2cb973669904c95b2e62d92157d0bd9825f42eb61f5b066d8792c1a961f4b0b6d82aec12b61dbb049d8a25c13260a1304099f0643e0617033c28824743bba0b72a59cc20042d9217b30f0a85c543f2e0c570f5b856dc2f1e0c1f050f87c7c193e169f0f4f82f24123e1ff73e6c876042c420add331c938e63f360d4b0fad8fbbacc73157d25ec824b4cc021e4b06ad85b6c512e21110be787a44197a1f0d0b3e87d6c19b60d4b0fa58256c127609930f098204c195e7c1905a28340c2e064b19288c82274fab2177137f4823242fa61609052e52f662afa1f032b6c87f345dbe75d90f5c9dd643d2217cebaecc55f489b27c190efe826e42db61e4b0ae585f2c16d6175b051d87be42cfa099305a8829b42d6156d98abe85cb4cc021e4b0b6d8a25c3bfa17cf04a187a4457ea7c58be6cc592c11961e4b066585e6c147615db28b8513661026088d04c9828ec2c761e4b06a58316c3b96176b04b687be410620b50bbacc76643d727c590be751d662afa179b0fcd8792c1a9616db0b1d98d663bfa081304c95f56610020c010496998043c96164b0ec08588412821f45151b5a5663b264959849d87d2c19b63eeeb0acc33dc4d4141598400855f410ea0a750496539662d9217b3048a834542e6946598f7a9e9663e5a0cc10f8e5a9663ea609950be25c966100216c90ac885e442e597c59866285c646e862e16a62cc2a8c1a96163b0ec959166186216b0a22cc27842b717859849988b6ab0b31f950f2c82de4114a5059bbcc82e1ac0b30b453a8c5016618021711050882502df330c390f2c859e2ef331e7b056355e661af217d337f451e6616e67b99850982e2ab73308ab2acc9ce6297332e851c145ce662f6608ab0f558792c19960a3b04dd95a629b330cbd278c5d66616621db0aaccc792c19c62aeca2ccc79f43d7a5220acccc5eccc3320b73110c8ff2c157561998bd985b6c13b61e4b0ba5828ec3d7656998ac999a6614260b72a34cc20043f721db9069092a663ec21d80b94ccb27cb932) (ReplayFast.packedGroup 6 0x8170ff38bbf43b66278704998240aff1b5d8d04de96a947f521edf0bad8792c1ab6085d0bce85824141a0cc90f0382dec17da09270b665763610024e8d1fd485d6c3eb61e4b06a58592c11560d5b04ad89a84a31b73b9058e906363de21d80bf46c5ed42caa1ff2b746db2342d914e8d849e89a84ad1b4321045559a362b26086d05265ea362c7a08011f7785d6c3eb61e4b06a58592c1ab6095b22865b236c91a26a10bd492c32a91b5ea50481592364dbe08aaa246c792c2c95788d8f3092a62b11b08c50ef6887dc6b821da31742834c4438d7f0d8ba597c3611b6097cb786c5c1c1af6097b04b3901648e1b6e252ff85ec361242204ead86c2b74d61b5aa50f6f52c36fcca097cb986c352c3e96083b049d87b8c3b255d0d844d85d6c3f1a0a2d04be554362b8a1794b286c22843b01450da5dc87bd41239590da6da87fa410320c19050c85864186a1e352c068764c14761e4b04559e8343bae6158bd06c2004a41a0a810b408275ca6e9520dae06828dc3b1e0d4f1d6b570361002440d05db8307c1a0208811a0051036b6ea0c9f29ba560362d9217b335fa87854162a1715062b856dc3b1e178f060f8287c3e3e0c9f0b4f87a7cfcea1ff6b5fac20042afa4ef5044c82a643e2e0a3706a782b3c12023ad704558792c2b960b6b0bcd85d6c14761ef904c982d441426245f0b9685eb418f94ef584009b3d42cae0bb7042f8357c1a0208811a008792c2f360a3b20ac8264c1426245eb67ad53d413ae1dd729ba553d62afa17b32dba85e4c3f260853067b89a8411560cab05558792c1a96174b0bcd8796c16b60b4b0400858f4a4095b75a9ba87ddc107e7874b9bac792c11555375b6ba82f5c15ee1e9f0b1f9e1d2daeb16c90bd99f1d43c2a0b150b8a8315c2b6e178f050f87c7c3fee7e75158b8ae42fceb0d230b0a858f48cea76758b6d959d63c96175b2eda519d6512e53b50be78247c19220cc51ba1835e415b23152be3ad5ed42d92157d0bd9827742bba0bdd2cea831f2f0eb16c90594822ac15561eab2dcc8792c2e960ccb051d856ec13b609bb11ff55ed62afa163d31da832f418fa1f5b21dc91ad4ad4953b5af24855f2c76b2b172eda50ed612221fe104a0576d6197a0c7cb6dac2dd41a394db5840085b24eb4a74e53e5a87a0413020c710538828a42c526ab5051a98ad42afa097d0fad90ee4ad4a2b17235ac352c2e061dbb05855aad6c56a4ab58f249cad612fa52b59a8b82caac56b0d3d2b528fea2f96b08010b64855f42f6673d504e487724179217c9059e980d43e3208990b4c8325c3c6e0b8f042782d3c119e16cf047e85bf49b32175b0fad8236c19b60adb2b528792c1a96174b0fa58332c10e60b95050d826ac3dd60b2b054d85f6c1276171b1d2f8764c3c260d230547835142e6668352a1a8223c2b46098d0678859a414a27c350fd0988d62c1a0b7504265f0d6e0125ff118db96b12986b0d11040882502a86b1ee50b9a8335419e258358f8487922d06b1765040a87a3ca06b08f10ee2580d6fbaa157d26cc91f14877256a5158b87c0c2e060aa305ca986e2b7ab0c01058883044128173d5bb8a97754183e085f3eead67947f515dd58b64855f42f6641d504ee82f741a9e36e12ceacac5c3eb643b906a587c0c3f36092ca0eac20042d92157d0bd99b95411320c99054c87c5c3b1e0901047e85bf49b32175b0fad8236c19b60adb2b528792c1a96174b0fa58332c10e60d3d0455856ac3b96176b0fcd876ec16560c6b0bed820ac1276171b1d2f82ca4625e1d9304de9d5542e6615a32eaa9ca14ff897d5586729a052baab0ce10bc69355616a21f2cbaaac7b942b7208e105a887cb42e5a1fad28aa85f54cca151558b6482c2c2e6a1e1d067487922dcab16c90bd9956543c2a0915068a8315c2b6e1f1f064f87a7cd8aa17cf0f729f39445ca4ce4b62ade15419ca74558b9a85c6c19960adb1fd45e1562dde705506918ac5c7f517055a02a832bc3c266f00a02ac2b54168a0c391fd482b6c1996171b272c85b9414de1e590fca859e43b0e1787053d835ec1a0e081705e38bbf4636e17b4aacac5b242afa17b33a4a91f149b32175b0fad90ee4562e56a50f258352c16fa1f030b8182a8c10e60d3d0455856ac3f3661b91d2f82ca4125a17d513d787eb4cca16c9585cf8fb7c8df17495840085b242b221791204a8fea2b12b17b3062d82aec16e60a130f5e835b2812b157d21dc95a9416fa0d3d1e9f5dc56100216c90bb291454150216810ec885e443c5209293e8a828542d2d7d15aa8a834f4e4b21f9b262c91d62aa2b79a5144b9fa928a2b77e532f2933943c9608ab0ad585eac13d616db059d91854f42a1d8f0b779f39417ca17cea30ac5f943bdd7a158b6482ca4137a4d99066d87d2c12761d9304c98784c14260813320a85f942b1d641590888a25c14660a15230c5a056100216c90abe832642d321d8f06a782ca416aa09090f525df962d920a15040a957943b1e0d4f0f47933949b321e4b056d95a9411560ccb04ca82ca42e367104aaf2d8794cbcb0c1f042f91664b3cb1f5b2b528352c1a7a1f9b20ac587962afa4ce50f258592c85ca1e2f0be78773c9b3247c52b5290ee4562e0d3d04ca85d4c3e0661b8a172c913cd9c97ce5a72c8a25c63a56ce593fb9366299cb175b26cc5d3962afa17b30f7e827f42f261f930429825cc1ae61dd7067b85df419fa167323d296a942d92586504e482cf486c97b658600875f4168a0b7906bc858e41472355ea1b2c32f47f526d910bad8236c3b261e4b0ba58356c2fb6085d0ad187c243dca56650ff75859619e22a773f32c2c743eb60d4b04ad539962eb662a5042e55996194a16c91fd49b6442eb608db056d8264c3c96174b06658784c2c960a1b059585c6c19aa244f0b9a85ea41a9158659fd485d6c3c9608ab06ad89a84137a7fa5868482172bf4b08c70f6385b143cc977a58600822443c220940a3d2c5b242bca08b30b9d87cec3c96174b04558236c3cfa097d04de82cf4165175a58b1e98292ab4b0c9f069f9da928b4b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd059482dcc5d9e0b9533dec2b8cf0a2099306a1877f2d77b2ff70abe52ef62db609db0f2585d2c2eb642290f5d9ffb2db7b157d0ed68fea4197a175b0fad8792c1a96099b062d85b6c3b7615cd2e9e8a25c3bfa0a2f058183054d97a09932b528784c3c7a785104d787654168a6f0d22d28d97ce3e25f28b65ec3114148a0c9304d78d97c1ada77e929f89a2f62fa273f0a45ec55f4d27a1e3d36c8934f412fa175b0fad8792c1a96099b062d85b6c15761dbb0ae68f73c2c6a0cbd2e9e877f4fa7b17633358574f61026170d0b36534f610320c19059a928443b2617630409993b2d27b513d059a9ce6475ad513db81e9a0f42eb61e4b04cd85b6c157615cd1ee7831143c8a0a2f1b2f830542e3215d12c4a85f44be521db11bda9b892d87b1fb30ec385e1c14f60d7b040b82f1c5dfa7e8cb41ec25f4835a1e7cb81edf774db21503d8abe85ecc3b2615930f0585d8c1816097d0efe8236c1186174b29ee56f762f66087306719ee443b2553dd8f9d87ccac7bb0a3b17a7824eafbbb0a3b049d8792c3e960cdb0f3e82af42d7a2ecebceed337412fa6d910bad8236c2b261e4b0ba585b6c153640dcb76edbd7412fa6d910bad8792c8dbb16db055d8f73ab5bb0801044e859a415821df4a96ec20042d92165105d4876042e421648a66ed35743cfa175b046d8336c3c96174b0fa585b6c1536093b0ac990376786e3388bfaec9ba4989a0a4cb7aec78f4127a42510f3e99d762eb60cdb0f2587d2c2db60abb049d8f73aa6bb157d05418320c12397d5d8efe97576198608c30bce535762afa17b3055e85af4d35a6cb10526859343b261593066182a0c3c1669ecbf2ec7ecc3d8e08171ec382592ecbb0c010f64829042c82097105b882aa42d521ea9047b87bdcc8ba2ccebe2ec593415061d92b62ec75f4a20a745d8f698274ca919645d8abe85d6c11b60cdb0f2585d2c3e9616db055d82a6c12761d930ac994e7419c617630f3b877f4182677ed0f9b829dc1a8a699ca9cec55f42f660b730b0987f8c3e6e69ed06a287d8c15061e770b26829dcd33b4e9d364e830dc2dca1ee5065b82cdc3f2a0a63214e53a768d3a0c370ae885c64f399469d8b7287b94196e0b370fca8298cc639529db4d682e741499429d846295274186e6c9d856e829dcc83a2cceaa4ed8c748939649d859593072893b0801238e8ea3c2e121d81057883524c13b092b05959fc763c96174b046d8ed3a9e3b17b3055d8eafc3eaa0b72a38ec2524bb9a092b059585af4157a71aca98ec58742c99631d8ebe833942dca1ee50b5b832dc166e1e5906928331c158e16c7053d879ec1af60c470b338205c170e1dc70ef38351c5dfa2e170b3c824e418720903047c8274c3ff21eb30ad8821942f697c1d8bd9821ccd0d96c1d866087602983b16c91a078883aa83b0cf10594590762eb608db066d8792c2e961f4b0b6d82a6c12763108a00ec290ccc317fed8bd9825f4421e1e7ca7f6cdc84149977ed8abe85ecc3b2615930ff18330c16e60a4d0f059fc34153563ed86b08b5ba87db157d0bd98764c2b265d9106719a7b43fc60cc305b995334ba1969ed8abe85ecc3bfa73cd0b6d8262c6b7d7eed8f118240abddb1f6306718a35a9ddb08010abe828ec3c761e4b0ba58592c2db60c6b054d92eb42f724b6d0efe82f6413861d810fba8ed02a9db083305c5593b62afa1d9f11508c13c3bf968ed85118240a91db17b305b987b8c15761e4b0fed5fdb63cda167d37b6c9dcc18b54f6d8ebe87ecc2cc6096306b185ff43ee6211eb5b6d9ab411554b6d851d878ec3c96174b0b25831ac15367a6cb6b6c55f43f560a3b2ab6c5ee415861592a2b6d533416e5796d8400855f414761e3b0f2585d2c2c9608ab063582a6c454246990bdc8270c17b26bad1da05e9b68d324a6d0bdc5a9b614aa15a8a536c20042afa0c590ac18ba5c3b017c6d8f6482cc42baa39170ad45d1b6bb5a1e7caa36c7d6ce61a0cdaa236c5e743f3a16a505195a1b62d9217b30f058342c3b26093b365887d2c16360cdb206685cd2af5b0b7304c5831f28f5b164d052682a84d75b09c10ec052eb6f11a0800b9d6c5ecc1316168b0ac98b25c19655dad8bd982af42d7a2ecf36588792c3b261fdb36c4566b612223234b4d6c226c153671ad8f2585d2c5d9e5f0ca0d6c24f484a17ead853d8791abd5b157d0b4185d8c3f726acd3356c792c3f5546ad8400855f42f661e0b2e5682264159e1fb905b9953343f555cadaa5685ee460d20c6aba56d97343dbd54ad840085b242afa17b3056182c14ca5a1fb90fd5821ac3c960d4b045585eac3cd6099b062d82aec2ed6083b05b985df4da5a26a105aa87ba42dd208390550998b2da5b16c9059e831a4c99a1ee2b296c55f42f66168339e682e4c2f261f93042987b3c2ebe0d3f3d1685c3cba0a5b0d32e69ac32cc5b1e6d041685732f45b08010b6498f34805a0b29059e87ea4e05a1ee30bcc910b411426025052493a841435442d8400876042c961e4b049583522e05b083b06a5834ac9b99402d8400822ac19560aab0f258352c2e96092b0b0d82d2cc04a1d810b6083522e79b157d16eb85ecac79b16c90f74833a4bb9b0949295a879f29b9b16c91f6782ca2ab9b0b510596597362e320a913fa65e73617da0a91056487ec4c80a1606a8e6c332476d61d8904a05fb361002157d051d878ec3c96174b0b6d831ac3bfa08990fdc5ab362afa17b30b6d82aec16e64e593e728346c2d06174b063587ee2a99b1e4b055d593363f7216f9063587de42e960d050f1d8564aa19b0b990b4a82f12819b1ee90f3e5fd36f51a17df25a69fe329e9b1fab0f0d87f6c14761fb90b9a8764c15f21ee2a5a6c32f4b54a1edf1ae08599c14f60c0736a6c33249a9b16093aa6d39943cf9554d84008226c3cb60a4d0b2682c741a1a0cf5049e87604780226a0bf26c5af43cfa175b0f258356c10ba1609064483324e89a1feeb526c5bac3dd61e4b06a5822ac3eb62a77135057136180238db0f64531361a1a1d80ba26c75f4180e0907053d87dec2cce) (ReplayFast.packedGroup 6 0xa4f063b993b2c6a7455304ef8268c2e5e15b30af3829ec18f66553a61a830028aa75bd5063d829ec2bce15b2a4a9c2524639e0ae905945854e2ba21e04a0a9c7c248e397e538f8482522bca743b506005b94e8b4a4aa2a729ddd8c3af97653ba29821c41a2e163704db85edc1aee1f77057b834dc106e0c77045b91014142a0add2d495d14ed32615f70f8782c3c141e0d0f0b07877dc186e080f0b8b85fdc142a71033bc99058cef497793b3c9876d4e3f967938fd987d143cb21f9505bc8761c2f0e1f8737f4829ec1af60b7b040b82f1c2fce2efd05d985ed43da61f8b0ff95a64e2c2a6a9304c88245c112e08570f2b82b5c13ae0bd705ab85a5c3b2e4cfd0f4896a4ef9c64362b549c30043d921d7d2e8987a6413320a97049b87e3c3e9e0ccf04e78323c2c9e098f27be87a4412f21d870bc387e1c14f60d7b05bd8341c102e0bc70f0385f9c8b4a2efd066482b24176617f10f12856a43bd21f450bda5744e3afa1fb328e19798cd1064ae327099b84c14a616530b9782bbc2b661f450f2c85f9c7f020b78b709d268ce4254e13860087b243f220c510f4b82e5c3e8a1e590fca94062e4275be3061f8777c15be092f0fb787d14bfe21e5905bc8761c3f0e0847053d82dec3ef60c7b0f038349c2e320c01066482b243fe209410ed085a842d9a15ed215456f8e18021ec90ebe87ecc81c66ae30f8a83254153e171f068f859bc3e8a1e5928e482de4a0321d8705c38211c17a20a7b0f3d87dec18f6166704a38349c12820903040283234155a16ccb571de10ce5c54ae3ab319f08ae5c77ce321b1835bc84460b6ebe71c75f4176a1db522d28341c2e0e0a7b06bd8761c2bce096705bc835e43b66401d05d95038e3afa1fcf0f4b834bc3b9e7763a1b182ed48b4a0d070b838221c14f60d7b0fbd8579c12ce78a2a1b1d868c5dfa5ca32351875f4180e15e7255182ecc2e0e088704e987b4c1af61f7b04b39523282c7097b1f6d9728abcc70b9f0faf830bc3d227c62ab31daf0ce07a66fd166785d6c3eb61e4b06a5822ac15761dbb283e5f18e18021ec90ebe879d412ea0d57043b8787c173e165f04af87e0418060c2f04b79700c159a0a2704938349c14f60b7b0fbd8341c130e08170f0385f9c108e45a5177e8332415920bb30bf8824942b520989104b5968e15be1e9104975e68e2e5e1e9104ef5a68e2ef60940a4d1c7b242d521ea92ae15868e102e0c17050b829ec1af61f7b0603825ec110e4aa2a351c29ec1a0e16673a9192a8e18021ec9066482b243fe217f11ac75728e3afa0c7b0bbd829ec3ef615e706b39e28ee8ba0bb2ac51c30043afa0a570edb8787c153e159f0b8f8347c3f9e0add066285c6417da3c2113908250418f6177b053d87dec3b0e0a2706b3835e46e827eed0b665d48e120e1f7b362e5948e2afa17b305718238c16e67c190ba19d30c3f76087b06a587d2c2b36165b128f5d88e2db609db0f2585d2c2eb60aab31c85a88e3fae1ef70fef85cbc13be42238662902a2f847157d35e19c0f4b30666fd0f3e85d6c3eb673c30f258352c2c5608ab06ad82aec2f7609ab05d587c6c12b60d3b30e19f06416060883248195a92d7873ad716279130ae787175b0fad8792c1a961e6b055d85eec3b7676fd0fbc5570e11ee0cb7304c8301c120e0a7b0fbd8599cd8b951c3b28195df2c38708010b64855f42f660b7d06a19aef413260ae305b98334ce98617d5046a85d5416521689049e82804b5ba0a5905d485be2e987157d06a1887bac9871de50b9a5130e2afa0819060c828642c320c350f1a8eb5c11560cab055585aac3c960d4b0ba587d2c2b960c2b05b585e6c3cb6175b05ed828ec2b761e2b05ad87eec13b60d6b3ac19610c45ae4943043e99ef484a149438abe85ecc18fa1e3d05b99dbf43ef256430efe8350ca9d956438abe82c0c11061ef8bd21c57dc3e1e0b0f05078343c2c1e1df7061b8203c2e2e1e0f05fb85a44142a0cc505f69bff2f0874f6d05ef5610e1002157d0bd9821d418ea16750680822043efa0afd2dc187e7418fa6d030b44830cc523d5b83843e9094415c61d9320ac85d442bf24d8305cc981442b454d838ef883472eb0708010abe822641532090116225660e16d6176b0f258352c3eb67a82b0c1c30043b0e0b87053d879ec18f65fa5067d878e414420940bd41c79f42d7a1e7d04be82af45d9d5283840085b242afa1e8104c0831c414e21dfd0f249920e9d4216daa241c792c2eb62cceac41c2124d107365f0548828bae10709890ad45420e14f60b7b063d87e1c61ed5f03a97e85ecade07157d055d85aec3d761e4b06a585d2c14760b5b04ed8764c2b2608e32181c77f411865d03866183172da0708010abe831d42cea179cb281c348cb2060add06075640ee2060add04fb5240e15c6312eb881df3f4cdfa289727be933f4d8065c03220183114148a365f056e87c3c161e0c3704078343c2e2e1e0f05fb82854d3f95c03856e8283ad8070add0efb5300e2afa1dfd0f718350c13254403865e879f42eb60cdb0f2587d2c13360c5b049d8573415ba47fcb7fed47f42f621fb10598824c4544d47fd8abe87c3c161e0a0f061b8203c1a1e17170efb8783c142a365f0662974f43bfa0b0304c98784c17ee69fda8fe8dd2ce3fb5ff118db547f63df615fb053d835ec18f616670bc39ed92edfb157d393e85ecacdfb17b30b6d8276c3c96174b0bad87aeca5fb1e7d04be90bf6157a291ebe7ed33f4e9fa6cfd856e820da99fb0add058b5d3f675ae08ab065585aac3d561e4b06a587d2c1996175b051d8296c173609bb37bec5734eef94f7d856e857daeefb667d0bd955df62f660b5705cf8767c2dbe164f056f85d5c2c1e0d1f046f8293c18ee09df053b922f41a464a7d1d6b822ac195616ab0f558792c1a961f4b066585d6c14760a5b05cd826ec2b9a667d865e974f418fa40210f1e99a6294fb703d36de5c9f698fa0993057182c0c16e61dfd0faa887ba98fb157d0bd985c4c1a8616130efe82dcc2e061e3d0eca82c2aa0fb16c90abe85ecc2d7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4b0b259c5ac2e96496b846d97342e2d708010595831ac1a9209490fdc85ee42d82650cbb35c5b241256175b1c7b519aed756446b1350822ac97561e4b049587eac10361e1b051d93d341a921fb90b9a8fd04aa19446b840097eac2e960b4b0595831ac1a9209490bdc87dc4ca195fab8b648346c11b61e3b04be8564c3b260a69235685cd2d75776ab122752eae11561e4b0fd587ee4805a17b8bed5c7b9415ca170f2729833baeb574e53067794334622945ab85979972c2e1e0c152869958acdc565b0d2729833bc3e8a58aab755c301c4f6a6aaabb55c5b242c960b4b0f2585d2c2eb634f6b555c75f4180e1e0704839441414f60b7b0fbd8205c3f0e1fe7177e82de41af2401d0ed9562ae470a0b7906bc87664fc9a6a4d2d5287b7c4dc640a90ff785f7c3eca163d374682f12f657164b05a58792c2e96175b0555825f43cfa093d0b5e89a82da570c0113e9875f2ea57086d0fc6554ae3bda2ef6b295c2b743dbe16bd0f3e9d5342eb608db04448792c2e96164b054d8baa2dc571db52ff891692ec5743910b25558aedc4a166704b3829ec1af61efb060385c1c8b4a1f453c15508ae2d92093d0594822ac3c96089b298e95532c85751cd0600510aec7da0800bc15c30043d925b0d06648ba143d1216a12ff4500ae8642164abfe5c7b243f660c7b04bd85dec14f60d7b0fbd8571c2bce1707060b8359c2b5231b7177e9b8942daa1eb326e5c5ed43c660c550ff95972e9f6641caa2e5c7ac4f6e66472ace5c5d6c11b61e4b0ba58592c1156649ca0e5dbb2c2d925ecbab4682ca2dd9716bd06849d532ed972d03040055b2e2e0e0d7b04bd8259ccaa6470cb565c2fb4e5954acb8f72876e2e5970c01066285a447052166704b38359c14f60d7b0fbd87bec2e0e177b18db87ec44c424b4ab865c298c3d2d50cb8600823143f6217b10568878c412814f4b85f682334ae970a270f13829ec1af60d070afd98942969716d104a05cd2e142a088ea9a5c2854125d634b8600875f45c2e0d7936a5c356453654d4b855e82dcaea97157d0bd9821cc2eaa1ebd2b529d30c16067c18b8a5c777c17da544b05fa8289c2c4e0a7b0f3d8341c114e5a510b565192e18167a8abd25c5ecc2eb608db066d8792c2e961f4b0b6d87cec12762111065982a2c2b25544b85f682fd43d99444ba81e82dcaf0970bed3ae45612e1af209390f1c8d57ae09715e7284185f9ac09727650fad5012e2f660b73055d87aec3c96174b051d8276c512e6d6d0ec997ab4e7994b8b8bd98a9dc2eb61f5b0f258352c15d60abb0f7582b14d4b20b72b2c5c76641049458b8f4a85f12f3170adf0531824bad317652304c95262e3afa0a030b018575ccd15418b8ec387e1c14f60b7b040b85f9c5dfa1eb2b345c23dcf085468bac458599af517157d04c98350c3b254a8b8f028791c128e0a7b0f3d831ec170e77a5187b5322e3c96164b17475522e2f66097d0f3e85cf47c1d588bbf5687812d11708010f58991cc2ca217210ec05022ec6e6169d2d0596f5418f6167b04bd8ec4c82c60a7b0f3d835ec144e15e704f38305c5dfa0bb33c2c8794ccee6650b35059fbcaca17157d049e833c41a92092b069582cac3c960d4b0ba582aec13561f1b04ad876ec1a3608db300587c0c11395a0ba5059a82e2d221696a505dfbcc751e0cf1153b8236cb7aa174b04bd8ec4c82c60b2b06bd85924f3e60c170f8485b945dfa785906375802e127a08010bd9833b42dda0a933ef9822741aea1df50fa68350415824ac90b3482ccc172a0c8b05b95f7ce2d9217b30fd485ea41616173505b98762c14f979f386a4947ccb7aa16f120b18765aa3e708013f7987dc4736d7ef38b649b3cc2eb608db0f2585d2c115616db059582ca4512e0a912eb996f541a12416304a485b94e6e56cf38b649b5ccc6e643730594822ac3c96092b2dea825ec7626416306bd8305c5dfa78590b488773c179e16e53f2959dce19ca16e506375edce1002094906a485c84d83973738b488773aa6e70b0304c958dce15225d72a1b9c5af415da1e7caeb9cd97c3bed6d738b648a25c2db61edb04ed8792c1a96174b0f0d87eec15561ebb05949d1cccdfa08930fde969cc15ca1ee52dea9058c152217f6ad39c5eccd8e617b30bea8342c16e60b8b0be98ec4cb7a96c738b9a82354523d74738b5e829f2a8e741632f29591ce13da16b0a239d1ecca3a578738f058ae3ab0e716c90b5887ac4a5ba0c69395a581ce11d21fd1360e85922bf67648329da5bece3b5a590ca7d9c24f4c2c977b38481824e42cf167b38b84876028f67157d0bd996acc2f261f93042987b3c133e0d3f059787b7ccaa6097b050a8ec4c82c60d7b06778305c2dca16f1177e83524f0b2092b069587fbc3c960d4b0f848356c12b60c5d0ac685c72b56708010b64932cc150216810f14824a416ae53b50f7699bf299677b330f8c828dc3b1e0b8f06a78233c111e0a4f0f769954c12f60a151d899058c1af61e8f060b85b945dfa41533c695eccecc66091f0ecf85b7c2c9e0cdf068f831dc145e655305769a4ca9a670d4904a482004536e0d090ec087dc4454169339d478b33c2eb608db0f2585d2c11560b2b260e85d942dca416306b7598ce3dda0ca30b919634ce866163704db87ddc1a6e52830bb285b94caa64163045b5d0cec7a64fd30f0a85e3c183e0c9f29da9954c142a16db20b18792c14de1e1b0b72939629fa708010abe92f4c10ea0c7504268226cfe3a0a9aa5e9c5b242f666dd329da58f4e2d9217b30be795d4cdba716db04ed9d88c3c96174b0bad82aac3d7669d384be85af4157a2acea8e9deb4c145e0b2f0be7878bc2d2e0d37044795d4c3dda44830b6d5eb4ea1a64f531b2f9fd4c3dda58d3326994ed42db61e4b0bad9534c81a62cceaa69c32443fed64d386488303a89a766fd29da5e34ef0b2158eac69c217c19be36e13869cec5ca76950d38b8783244165d40d38648820dafea70c91058b57d4e3fee090f1d6b53d4e111e0c9104fb55d4e145e082f29da51d4e15461f2304d187b7c16ae) (ReplayFast.packedGroup 6 0x744d32155f51e3afa0b7906bc8c3dc2eb209391afa5951e14c6091f20159251ab28f0801049085a22928f76cb2215978943fed6147b33d85f3ce7f6163d058f9591c6c2e1d92ab23c2d8cb48e36170ac95e91efeba0800ad23d6c1c123e1f453b838d6c419360a9b0b4d8352c2e961f4b0ee587bac10761fcb068d87fac9cb217653ac39ce1c3fee157d067c857443dc60c830b4192e1c3eca0a6f371287e543cb2468aa5c3c5ccc910d7387a483829bcdc4a1667053d8791c2ba21f9538e45d61e2e66157d067c857443dc60d03064185a0ce50e16ef067287d943fee0a6f0fca879643c0a1e4704a3829ec3cf60c7b05c39016416f172878ebe83294910e1ff72483829bc3f2a1e590f028791c128e0a7b0f3d8599c170e77b2a443c2124de1a1de522d287f142be20cd10f589534c543977078b6d887243c960d0d044d82932b60f7e071fd45ac1e19ca1f650ffb829bc3d220add27295f41e10024e590f0d8346c3c96174b0b2582cac1a9229b7057887602920f16e50b78939641a9223f7068d5f81e15b60ccb0b8d939642eca49fb068187d142ba20a632c039701c3fee0ce50b7285bbcdff60a6eae03c7a449ca66f0d3e7194464dd560a6f3215883cab00f0a63056e87fdc19ca16e50b77829bc3f2a1e5925455bfee9c7677a5187b9c12c3b0e6fe9053d878cc1266437b31ed5cfee12fa0adb320e8332c123e171b272c85d9414c62b17058f85a443e8a5ff118db9fca293f70cf92a365c7ee2b261d9330fddfbec2af941fbaeae855f2fdf7535d3eae57bee92a616c8b77dc55f47f1e17b2bb7dcdd2c17da577ab37dc30043afa1e7504ba9cbead5f708130f06859b2e5f742fb0fcf54bee2c0e642ab17dc7f8c2b2542fb846282a449e955cfb8b8c85854b1194cfb86008b2043d9154fb8ad487b443f6144fb85f99262af1f763db049282822d1f70bed247dd5dec6e9631b7068385c1c14f60d7b0513825ec12ce737aabbdc7bec2bf60a7b06bd831ec2cce1e2739bdcd704eb91537b846287b443ff1437b8ebe87ecc2cce081704818774c3fe5557b8fd5831ac3c96174b0b6d82aec3c7622d6b8bdc305c142e0d7b0fbd825ec110e6e3ab73dc55f43dc61dfd117287f6accf708010abe909ec11320c990ec78353c1772627baaed9a2ea84f74bdb2a3d85d942c2a77db3c3d940eaa8f769bb3bdd941ec9875787b8bd9829cc3ce61ff70f72958eaa0f70add37dd994ecddb97fbb8f9a85e942e496fbb9b709907419bd77bbb3dd8597cc77567bb860096eec3c8263baaddddceeca3761e1f31dd5ceee3afa1e0331ddd76ec3dba1f1f376e576eeeb761e9f0b1f9bb72eb7745bb0bc785d3cddb945bbbf5d87854113e6edcb4ddc56dc16ee765d281d546eefd760a1f052f9bb72fd774c3b2c5d85b5c107e36e10bad8236c19b627f70f2585d2c3e960ae5047285b6c18d60a9b049d85dbc3bde15933c9d8337c2c9a773b0526562ee96766edcb45dc5ecc3f560c6b0f2585d2c11b61e3b04be879f4f0e61d92bb9dc20042afa3389066182a843bfa158305dc52cee2f660c57064f829cc3ce6563b05728239414de16ef3c9d994ee123e641d1fd45e4ee9c762b7727298d7042cce0967053d835ec180e1707371dd1694c8554e3b8bbd8ff9c82c5563b8abe939643c360d1b058d8792c2e961f4b0b6d9ab3418d6093b2ab6877f2d877095b0b8e530eeefb66edd0ffb87b949cb21e1b068d8792c2e96164b38b5540ee4fee097d0f3e85eccf83a404b2d6d8ae3aefb7090f1b7087b944fed47db8bd9825f43cfa1e0b212852f6e2d920bc90be49bb72c7b71667040b8d7045b455ddb85da91694d52209b2baedd15b42eb555db8fd5831ac3c96174b055d8236c3c76548b0ac95476e2afa08db066d85d2c3e960a9b049d9f172edb7157d34f6877f42b263fcb0b6d56b6e3c96098b130452b6e2afa17b30f7e827f4172617930fc98214c18a6097306b985f5c19ee16f70f678267c2ebe1e3f069f85df418e6167322d59906ce936595b25ad96d6cb61a446b0b8756d6e3dca5b0d0b8752d6e2d92755b0f7285c3cebd60add059487b7c8456648cbaadd156cb61a7a5b0b875156ecad675eb0b875656eff3616c930ad97b2ae2b735c105488b362c2b70801049e9daac12fa175b0fad8792c1a960d5b04ad94632f4b708010b6482ca411560aab25d58792c2e964f4d049587eac10361e1b051d82d2c7e821fb90bdc85cd4854a17950ec08571411420a48bfcdc7da410026c9b374d87b9415ca170f067785af4ea9a1e7d0b04822242eb608db0f2585d2c2c960a9b0b8c87604e3360cc90603829ec2cce35c11c9887b7ae3375e530ff0831ecb89a0a7b060387d22dd37656b0b87925ac2e960b4b3f7587b7c6b82096706b3835ec3ef617070bbd9169456ee7f4cb64dc5d94cad65d04ba4dc7e84ae36589b2eb59bb2c2e1d589bb76585c3cba0a762b25d687b7c2e3235c10b33829ec180e16bd36a655c6ecc367b1b35d585c3af63708492e82943ac2d923fa90bad87d6c3c960d4b0b25822ac3dd64bad059487b7c2e3235c10b338259c1ace0a7b06bd87dec180e17070bbd82b249546177122c5833bacc3717650f7282b9411ca170f0ff7943aced564bad0f6f85c646b821667190b829ec3b12316ab20dd57ac2eca1ee5057285c3c19de401b0fd0975acfb55401b840085b24dbd64deb056e87b7ced56422b04be992343eb608db05948352c2e96095b054d82c74446e418cb6f5dd7ac9bd754733ed55d7aeca560800aaf5d55ac2e1e58eb3b7597414b61a65cd0f6f925ac2e960b4b3f75c31ac15366eeb8fdc9e3ac2f7176ebae8296c34a5d61e4b044d85d6c14761e7d33469d2b2a5d716c90b25822ac16525fab0ba5831ac15361fb90bdc9d2b4f1d747ad0400563ae3f42436b2e829fdaca1d70add0f6f9daac97597f6bbdb58792c2dd6175b0fed828ec12fa75ab0ec95edae2d9208ab05949394c19de6a4d0f4a9081286d75d6b2e829d5aabad70add0f6f9ecac9759756b8b8c9f932aad76ecb2335595aeecd6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70f78b999cddaa1ef163d0696824b42dc60b50afbbc5d6c11b61e4b0ba5822ac16560d49291b82522b6ef51fd1da55adde1a12541ca5bbc5f442f617377a1bb82e3c2c3e449ca1bbc20042afa57b7055c833142d225e770afe8340411021f7d057e8b33c11b6174b0bed8568c8d6e1692af3bc55f4893a0c970f1b8213c169e08cf0b67823f42dfa734b166787b242eb608db0f2585d2c11560b2b0bed825242b4615930b4982914151e5ff127628c6dcfe521e4f279b988dc19161da91eaa9b0f2af6f74b732db820bc89397bb7840085c84986d6bb78400855f42b26099305819f0642dc60ce3147787d0c2e424f1d261b596de10021e452f9b8264c1a020881235b5c6de197a3fa937b6859b2836f175b0fad8792c1a96340104ad95ade127a0cf1068e51ade8e3a0d093e5b85d6c11b61e4b0ba58d00416563c0ebe5bdea0c8fb61e4b04958c73ae96f08010abe822641932088f0f22856e2d16f1fab0635829ac3c96174b0fa5822ac81ad5f37ba9b9acdcec454f378bd99166419c675dab39bc5f34e7e217d1329856cdeb396214eb59bc7914ea6e27f70b6d8276c3c96174b049582aacbdf54d379088832caea6f1e45144b999eaca6f5e3704558792c1256089b0bad8352412fa1e7d2b1b8587410995e37a31b998dcd32d4e37aa6685d6aec6f1e45362b558de173a471cb31bd8274781d46378f3e9773411b6174b059583524a46f0cf1311bc5b24846f0d0905945f0de15aa0c393c8498162986f16c90474858c2a86f08010abe821d418ea084cac1bc55f42f666037381bc7e4c10a65aa4b01bc20042afa4ad7044c85a64119e16cf356b8348c13460c930b898223ce69656cb32a9831ec12f60a7b06bd8761c3c8e15c7060b8bbf48cae1e8f05099875cc2121e7d275097beac3af16c90fad82b6cad4a0d4b0665826543dd6171b0b9a87714c79a541cb56bc583414994ad78abe92f4c2c9a0a4d0661821b41002157d0f3e9d88cbb9a175b0efe832843c960af512135235e1536169b0ba587d2c81af08db0b959c15abeaf2c37046d5bd5e2afa0b130ae68204c2f9a1dfd068182f8ab6af0c0128fe97fc49d8a1d8705c385e1c14f61e7b06bd831ec19f60a870ad39055c12820931051c876c4bbd23d750efc8c2e282af09592cd65f95e2d920b3d05d485cb29caf17072ff8835ec12ce3828a32bc7b243f2a1e590bda859e413aa168529bd856a284af4bad2e2b5f15e14c66ffaae2bc7bb4d8af09a3333d5315e14761e3b049d8792c2e961f4b045582cac19b67057af7d879f2a0af09a325d69fbaa80af175b2ce58792c2c96244ea7cbc200411560aab29cb8792c2e960af1049582d2c489e39b6a9cbc22ac15561e4b0ba5824ac1696244f06a45d65e489e4c1caacbc7cc4bbd165978f7d9c024f32f0a7b0b339b892d32f25170b645265e2afa085f1b709865e762e1dfca0cbc792c2e9608db3d415ba5e3dbe169105975da5e3f56089b377559a5e489e716aa34bc232c97597a97a72c999ec3c364a97a24692eb2e52f382912fa9de92c52f442b3d2350a5e19da16ed0f7682c7ce596091eba4bc318c705217a30b338ad7414f62fa8b44bc298cdc4a091f0b338259c3dda0a7b06bd8761c198e15c70b838305c5dfa531705379cc5c636e3942b98bc2514ba4d5317a18b8796414f14317863c8c6dcda2d5d178b4e85b72da2f1f950fd985ed43daa0ba50ff987b4c164959178600875f4f98e5127048f87bb4af4e0ad90f1c824e418720caf052295f9cbfce1ff7050c92b1c3b0e0b870fc3829ec3cf60b7b063d8599c158e1fa70bf38250412060d030fac92d1c3c960beb0f0d939642dca5867053757f9e8b4a39430b0c9059cb7cd57e78600875f4102e3b5f060b56f9e3afa1fb3177e9659c19ba51e715fa82de43b0e1787053d835ec2cce0bc7048185ed43daa08650ff982b4c831551e7860087cd4ddce094115fa8ee02ddcf1ec90ebe9e39c14ca09890ad487954b9ce1f5904818599c14f60ae70af382f4c3d655ce78ebe82de43b0e696720c5829ec1886215ebc73c7ecceece0b790ec3829ec118e1ec70b6282594fcba16b30f859ad9aeecf0c010ebe87d643f8209031a6c85d22d6cf0c010ebe82de43b0e0b870fc3829ec3cf60b7b0b3382d9c3c0e09030f21820842e915967916d90d1ad2cf1ec9053282d241312786730c15059e18021d7d04e29c12cfa8e1d8705c387e1c14f61e7b05bd831ec2cce0817056387e9cda56094104818340c968e1e4b05f58786cb0ce4e58bc33c2da42b5158678bde85ccc5dfa278704e9877943d6608490fd2834cc2dba0c090f9255e9e3afa1fb306bc8761c170e17870fc3829ec3cf60d7b05bd831ec118e1ec70b338205c150e0ac70b0b82f1c3c0e31b71ca185864128a66a7177e9bf1c3c6609330ff98240c86f66026b353c29bc2d8a5d270ffb990ac18021ec90fd98bbf4a14e5fa506b29062c3e6a1ed50b6a82d243b121ff30ad4825042e161dd10bb45429e3d921d7d0fd9878cc126616b30ff98240ca64e1f35063285b542e9215a906b48278c111553278f6485ed42cca1e5538415749e19c216e5272c8786c1a360b1b0f2585d2c3e96164b0595820ac8b95512784c690b1c3fee0a1918db9589adc4f4e593e839322c3c355627857692b1c3b0e0b870bc3829ec3cf60d7b063d8599c102e0b670afd82f1ca04e0a45065782b5418722efd361e85ed43c661f952fd25409edb8e5bc6b013c31542eb20b250bd285ed2df8f1fb320c587b4c3fe61ed50bda830943cc95bc78abe8d68c7f52175b066d8792c3e9616db049d8e32adb8f0c010ebe82b643c720939061c8250412060caf068187d64101a4b470f258786c14764e590af285b9414de09d30f2182d8c3b267a8b3e0c52b1e16f20d790f1c824e457e942c7a2d29231af98f0c010ebe8341c2e0e0a7b06bd8761c12f609672c2582de2d18f0ad92f905231e3afa6347063d825ec2ef60a7b06bd87dec3b0e15e7060b8359c1af20939048182b744f0d4b478abe85b6c66863c58b1a3c2b74868f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4edfa5f782b242ee2703d0ec99d37c3d1e62df2a36923b4157a1e7cb16fc5ecc3c16090b0605825f4c0961fc4ba6fc79649ca64aa305d18ee02f1bf088f333d876e43f421fd505728239413ca1e8f0ac787e548ebe0ae1052799d7e15ba793aa3afc5c6496be0a8f0f098d16296bf0905056a9157cc3462efd0bda8571c178e0a7b06bd831ec1a0e52faa2afc5ecc15ba0a4f166785d6ca8da1e4b043982f2c13360c5b06ad82cec146615cd065e858343cda7bb7052e5a97e2eca0c150edc8223aa4bf0c01063d85d1c12820a3904225b17e3c8e0947053d879ec2cce0b87157c5e17e2e3208c53b7d5a17e17da7ceea42fdbc348b49705f8fb282b12a0bf0ce50fb2877c280bf08010b64831c414e21e710fbb82bdc3c02429f041b82864a03e411f334f8792c3c7a0abb28cf878ec2e960b2b0f2485d943dca0ce50b72834dc156e08b70fa29f15aa33f157d0ec98564cffda1f5b2a368352c15060c83361d59a7e2afa097d0fad8352c3e36095b068e82c743d061df4a14fc55f4118a0a91338f828ec2c76093b0f258352c3e960abb0f8d8256c19b6771f20d2878f41a3a0b1d0f4198ed43be9771f863e858f4aa3d671f8bd98764c2b264d1f0b6d8276c3c96174b0bad9047c3d76163d067195eb29a3f651f06719547ed1f61676b28fc55f47b9e0abb0b5d8792c1a965a1f05ad87d8c8605411f8bd98796c14765a1f0ec9878f418160b1cb30fc5ecc13160a8b042e5687e2afa1e5b0fed828ec3b26481f0f715087e2afa097d0f3e97c0c3c7a0abd055d8792c3cb60a3b0ec9923b4903f0c83054185c72a03f63ef1dfa5807eb3de3ad73ff7c22ac15561eab0f2585d2c19960a3b23f7c276c13763dceadf7c55f4bdda17b2a5f7c301cf32e6eaaa9f7da7bc3b2563ef8abe85ecc2eb60cdb0f2587d2c2db60abb049d8764cbdda1592acf7d9d74599d69efb77d8564a93df66fd144b5c7be75ae08ab055587aac3c96174b0665828ec13b609bb3d778348c7b9d7aef9ee7936a4512e53b52ba985854d10608c520545f3be118a48faae77c2d2c13b668eea677c765415c6785121dc593be182a17192a955e3be2c9616db3477ca25cfadd48ef85918228c3cfa60ef855e9cf3281df157d0bd985d6c19b61e4b0fa585b6c15764f1d049d82dcc3e86161329b9877f2a6df1fb30ef9913ea86df76cb3d235f5be489e667aaeb7d432ca9f56d6fa27d87eca9adf1e4b15765d5be2eb608db066d8792c2e961f4b0b2582cac10562e8f37fb585be89060abaa0b7d4ed47c7676caaf37c20042afa1581044c8326415321699064b85b3c12021f013c67998bcf8de0cc522375f1be2eca0be50ff28563c3d1e7d550f4a940d288df17b30fd997cbc10e6080b32d78291419260a8f3dc787e84bfe2700927628c6dc3b0e1787053d835ec102e0bc70ff98bbf4f8da15d515ef977a43b6217b5051c82fe4617165afb0d787f542dca0ce50f478563cc45e24190547586be116274af2b6595abcf71e3a5f05c68947aad5f17130f09876b4995e1e4f0ae69f2bc3f420b8d38049a2f43cd97caf84a49eedcd95f160d0f36532be2f9a7cb4ba57c293c2bc216913dc797fc4e012171318db8dd2c3c9e1e1305478ed2c9b695f2f8bd982dcc1916612f04589ecbc2bc25f76bd97df4bc148a0c9305479ee3cad961fa118db9c4bafa5f56cb18db9e4bc2c260a8f3c1793b143f425836bc97dee3c3f42512f05479c4bef05e4ec4a897c7d543e09612f849a87f542dca0ce50f478563cc45e34bf0547598be2f661f453f679ff3c16e60c8b3e179cd2cd85d622f856a830e4ae1d7c2f85228584c2b256c2f854795b2c636e782f276287e84d5ad782f8ec385e1cd87a0a7b06bd82ad4102e0bc729275ff3ee69663cf2be79c33c2b9a634eabe7c5ecc3b265bdd05b18302c12161e4f05e29573c3d1d63cf849a85b943b265bdd0f4782d8c3c9e55cf8fca87964c2a679cf8f238251c14f61e7b063d8599c170e655331a55fb3e2f660a4f2a678284c16e6734b3567824d4b7ba6ccf0f275ab3e2d926ccf0f2796f74128a15e106a49addc12916ccf8b489fca4e99f56cb18db5533ef71e159304a285782f19f0d230fa29433c9b1e70cf8b0694642a19f1e4f3fa79ab2c149d7f4f84c69cd2cdc4a0ba30b338259c1ace0a7b06bd87dec3df61d870b8385decf29d634f852282514126a160d0fc6879b4f76e1e3d255a830743f39794f98db9954ca09e73f1054785f44148a1e1304425f93e56ba0a78af27c5ecc2c960b4b0f2585d2c2eb60a3b0f5d825f43cfa16930f059352aa49f1ec90bd987ecc115609eb055d82dcc19161ff30b2a85ed413aa0ad50ad48563c3b527d54a827c30042ba273f104988250457ea367d053c5de3e1002157d043a831d43f197b8fadfb85d94126a1fd5051a87b942bca16e506729d63c599d6d8f869e926429b1f0a6305275d63e2afa175b0fad8236c19b61e4b06a585d2c3e9608ab0fb58356c2db60abb0bdd826ac3e36095b054d85f6c1276159304c98348c16067c8f057e950dc2b457c8f8400855f4dc1e1f19064c82a64192e1e3705c78213c169e08cf0b678223c2b1e1e8f0f8282a3c15aa0c3905a295c3eaa1e6553063d825ec14f60d7b0ec38571c2e0e0c170b3c8c6dc5dfa17b5042a85894ff95550f8fd99f51cf98e1d870bc38c6dc14f60d7b0f638205c178e2efd26e59bf1adc1f157d25e9877f41686174332075183e3afa1fb30f318358c3be60bf30697823142fde498b0b4885b8c19c63aef278e85ebac81f16c90bd99efdc16e63a5f0f058302cffee0b292007c33c4b5b97ff7868485af414b96ff7840085b24b0e664730f58981cc16517bf7855e9d30ab7ef4c57329b9a2dc8bee1d9f05278fea42eb608db0f2585d2c2c9608ab0595934ca8bef69f70f8c8313c893969f7b87b8348c2b260a450f2282514ddee0a633a5b5bbdec5ee449d0fda8255c3f6e161f062f8797c16be082f3565916642f3d62f78400855f42eb608db0f2585d2c17960c5b059582524f76e449d063a829d412d9) (ReplayFast.packedGroup 6 0x93b0fa58336cbb698dc1840085b242f660c710538879c418521e010ae4a5d05058208730f1ea870513821e4b58e0627063cb66db5208f6c7062afa0d5b0b6d8c72418b9a1c18abe82b8c6dee557b0eca8764c12fa0a3b0b1d996e42c321e4b06a587d4c3cd60d5b0b6d8776c3b960bab0bb58256c3bfa0d1d36daae5042ea209f90afc87de414b209d90ae1876342f7182c18abe85ecdf1820a3b049d8792c3e9616db055d85eec19b6d4c18efe82dcc3fc60abd0f3e830d41715f8c18bd98564de18273cd05b985aec1a960b5b5ca07c3062afa17b304c587f8c3bfa1edb06a582d6c10b9ff418abe85ecc11360a9b0f2585d2c2db60abb0f1d877f4c5f60b72cba0c23d5ea8217b379a08764c2b265d9104719047c3c960d5b055d9987c16e5f3418bd9828ec2c76093b0f258352c3e960d5b055d85eec12b60cdb05b983474cc3ed9412f817d5063c7a0b530bb182c743b262c0504ad715062f661e350685825f372835d030abe76506186a087d05c57a506157a0b8ad4a0c2a2c118673ccc4a0c792c2e96164b282b74506198a9141855c9534c182a3942e0a0c5a2c16e58141a46b92b5cf71dbe418bd9821cc13162da8f720c20042d920c71053887924106db641853cb59063b0e0b87053d879ed89020947052a94deb7483177b393f7690618021ec90fc88214418a215d70acb85a443b621efb04fd829ec3cf617470b338251c705277e9045a85ad43b0a08790ffc7d1069cae31b6da20c5b6c2bb61e4b06658232ced2dc44197778200308836acb3f947e106194a8580dc20d951cb48dd84186629251b30830a3b208f8564cde067fecc420c2aec13761e4b066585d6c3d56417ed020c2cf42cd1c041853182b33008308130f06825b37f031ee3373d923b410761fe3323f73e062afa17b351c0825f43cfa73ad45c08792c1476173b0ec98564c19660ab306058230c190676dac5c0c5ecc2db60abb05b98282c792e503cd1c0c5ecc2eb60cdb3d258792c3e9616db055d824ec8895cd818f9d82acb1b0308010f82832143e421fd8cac0c792c3e960abb066d97c0b0b0316c90bd982c542e2a1eb705e4820a414e659170be77c6063b5a75a4d8c0d407da303a1811d6b6460616e608d505946860611560aab0f558792c2e960ccb051d8276c13769480e740c300449da1d7cfb40c24e41245b681866b825dc6dc2175b046d82b6c3c96174b06658592c2fd6171b212b9930b950308010b64829f42eb61f5b0f258352c2c9608ab04d58760416520d510b346720615220add2e7d6b20616821f50e640c58dc2f1e0c4f0ba787b3df10194818b76a42049421a4818576956fb89031ec90683887f3f1030aed300f6e2063ee20b28ec40c3314a0fd98818b6d8276c3c96174b0bad82aac3d76d700e840f14042f659081adf78764bc10316c90bd9824541a2a0b150b8a82f2410520a731ca16bc06512e1ee52f9b8576d6e032e3b122775c062d9217b334e99d88b4e03778f044d9cdd491adfb018b649db2c2c960b4b2f278792c2e96175b055587aec771e548b059478c06126a1ee5041785f3c165e088f0f17828bc3dda55bf0f768268c2f9e0b2f0447878bc97a5e5018f7685b84ec6dc501b1f790fb43cfa097d051d82af49721e9018bad8236c3c96174b0b2585b6c1536436ec880d9a942f65e101e3008286582032ccf0bad87d6c3c960d4b06ad8256dac020d1d0678bd8066802b6018b5e9e5fbac031e3d049e8d004571e797ee300c303c2c2a08c56a0087fa410320c190b0c82cd475ae340106558792c1a9615cb0bcd8296d780250f728e16f006aa566e7f0bcf964342dc6171305a8859b410fa0d2cea00c5ecc15ba7fff05da916941a0e0a7b0af382ecc3b661e530be98b33c2eb61f5b0f258352c1ab60abb04ad9b40c85fa091cbfffcb33c3eb60d4b04ad91ffc2c7a40a90bcf51ffe1a3a091d0bb88794c92094bff8ba58236c599d53ff8bd98268c105e0a1530bf93dfcdefe1f45317f8b33c2eb61f5b046d8792c1a96174b0b1585eac3ed60d5b055d8256c1536543723bf82dcc3c7a0d1d048e85dc43ca61f532c2c879bac5ff5ff138048fea42eb61f5b0f258352c18b60d5b0fcd943fc2f3e73f1065e85f443cd950ffbfbf824b42e2671b6bfbfdb63c167a457eb7bfc324ce36d4f7f8fd0950dc11364197054d51dfe2d9217b3055e85e743f3a17d30545830cc3d1616092ca3827bc3fb208e905429f0dc2d5d457f9a009e5fe1a121f9cacbfc786c2e361e4b066582b6cf505617f8b0c9814282ff4e7f0b645f9fe15c61e3d365c5b9fe17da2ef6a73fc25f43cfa093d124b599fe12fa1e7d0f1e90692b4ff752b0f3e5a9fe2cfa0d3d05b95c9fe118a7bbea93fc75f4e2b62efd0b668dd04d1da1db2a63fc2fec180e0a090564591fe580a1592a23fc55f42f661dfd39e696b6c2db5707f8f10827a2a0ff2e170ec385e1c3f0e0a7b06bd82dec1a0e15fb0f038b3028f7f0cc532775eefebade1ec8addfc599c108e0c010ebe835e4da960b78a1dfdc32c2ead7dbfb6df8325cc03d6dbf8462902fca37e59eeaadfd9d74429d65bfb3ae8fea28b7f175b39ba9d5bab37f17b30ec98564c3c16423ea8dfc20042afa0899064c82e3c169e08cf047e827dc9596088f209f85d6c3eb608db066d8792c1a96174b0fa582f2c11561f6b04f58266c18b60d5b055d87bac13960b2b054d824ecc17f0cbd2f37502fe1002157d04249807c11320c99054c85a64171e0b4f046785b3c12021f01047e85bf4d4be78df055c9f8fc9ea61719209f8236c2e9609cb054d87b84de1a4edf056e9ab5c149d413fba36825f2fc7f743f0fd087a44149e2ccf046d8336c2e961f4b054d820ac12760a4d3239831b42b25423fa47685ecc10e6098b2a36879f2e87f16c90bd985cccde1a45a5276f82b74149e63dd16678764c2eb61f5b046d82b6ca8da1e4b06a585d2c199608730f058242c1156099b062d8356c167609ab054d85c6c2b9a0cbd0b06879b43f1a0a4d0658830c416521669060e9aa943f3a446d051982a942e69))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1f0fa29251c2c961e4b06158226c2eb61f8d0f3eae1043d3af841208f85bbc2e82505ecbc8c5b242f6609dd0aee877746dc2175b0fad8792c1a960d5b0b6d8256cc3f5f3918b6485ecd332209dd0aee8777417ba0cd7063e85d6c3eb60cdb0f258352c3e960bcb06ad85b6c12b6093b38fd82914128a0b350b069fdb4f76e1f9cccc8c5b242f66bb110f0a824541a2a0b150b8a87e5c18ae1eb70adb85e3c143e1f1f064f87a7c179208290539833e52d221ff7050ca88432d2308496f8887fa42c320b3568a085f3d2922d2914c48855f5e9221dfd2776a8a442b25d2918aedad10419964696d148c55f4121a0ac328c88226c3d361e4b06658592c2cd64bad0bdc7d2463dc6849152488764b29231fdb44a0830eb49230a3b254b9e5b30923157d0efe9b9ec9ade16dacc48c55f411ea160d0fc68226c15361e9b0f2585d2c1996164b0f1d859ac3b261683234c77c47ee2208c50b8ca45042f9e1e453d4b7dc46128a17350f0d8346c3c96174b0b2585b6c15366296dd88e6a84188a0a450b2287914128a0b35041aa5f854622085704dbbf4434623bd110b4b834ddfa23841142886f447ec2208490b0aa8444192217194a88a944410e209174288654463cae17b74288694471c22d1e14288f284410023fa90b06832f52ec28a110bad82bd43c9620a504cd8316c3c422188d088c30043afa1e9904cc85664152e09370fa785a3c1922b640c708c345dc4c1f611ed08be8458c2284110507830dd5421c611848b8795d5421fa11843885edd5421da11844b858dd082215f6d508e4845942317754508cfea42c1a08db1d7287e3324230a154c08a8846100216c91fd485834197a175b046d8792c2e96164b062d85b6c16560a9b772090dbc3b2217910f3661047d202fb010f3e82af54ec198118f6482c3c1a1e1f0f05fb85c5c3c1e74cf2b65ba784cb2e73f14008eff8416626a6cdff0c30043d9209310598856a56fc209591216ad5836fc36c5f7df094deb2fc317b375b0821cda7c2d1e179f07ef86130a1e85053c85e1cd87a0d7b062582f1cf8d9f3e1e6f0826dd4dc1d3e18abe834f4c322097d0bad8236c3c96174b0b6d82a6c3bfa0cc328c8737862afad1e14cf0834f412fa175b046d8792c2e9616db054d877f4121a5190ccf0ea785d3c31fa14bb06a7874dc20871068b834dd09c29ee0e8f0c20042d921d910bc88fea42c1a0cbd0bad8f33c3cd99ee1c570858554dc216370bdb835dc3eee0af7242fb8983cdc31f3151b069b862afa3fa9065e85d6cec461e4b0efe8266c18b615cd357d62b862afa083705878343c141e1f0f0afb8783c142a15d132cb9d33c3b623fa90b06832f42fa2175b3b118792c3bfa099b062d8204c712d84e1840085b2410929f617d808598418e20a710fe4bb904a5064ab50495834f43c960bcb04cd8316c2c6215cd402067d861092a761772094a0c2e56090d0fa585a6c149997619fd485834beada761f48091c743cfa3b8f294e6ed861a7a0ce318ef825f3d6c308010b64a5685bf42ae616cb0ba1842b2217915f3068d863d9265972acb876c42b520ad104eaad5843b0e6c3d053d8244ca4bdb561860093b14dc4a0ba304318359cfc9e1f7b051c9a68bb2c308010b6485ecc14e21e717720820dca506092b04868792c1ab60abb58e0b05043f39be618b1e82dd477ea21df06966b9862c2ab661044b858ddd0c1b661ec30b6985f4c20c9175308795c2f6ee860fd30c5a5c1a6ee860ed30c26441a2ee860f530c30042e32e261743082b5c13ae0bd75e308265bc4c30c0106bb87ddc15ee17375e30d6d5cde1a6597371282e8c10c6166706b3829ec3ef608fb06438761c3d4e177b20ab8f27cfc9dd861842b826ddd0c3157d7030879f4ec4608db0efe85d2c121a7190f030c5ecc84a20abd059e82dcc9c6e097cefd0c30043d920a410b20821c412e20d71048b823dc3dee1f37059b82855c7420c910b8c85d24180e1e07053d82dec2cce1f8737128b85c1ab24b18f1d0c5ecc186eada13b6582d2cbc9e174b34f687aec61adada18abe9ee3d028269ed066193fb4115595a1ff50b66841476093b0f2587d2c19b6b7c0ecd0f2684e79a48ed040985a4b934391a10f2585d6c3fb6be410f3e646862afa16db0bdd877f43fc6e940ff50c5ecddc42d6a10b4987b8c91da083b0b458352c3eb61e7ceb50c5ecc1476093b0f2587d2c15760cdb05b985a2c3cf99aa1840085b242afa17b34110ab48419021d9105c885e442c020b010ee4b9285bc42157d0bd9b52843b2615930f058230cecea1dfcea50c55f517820a3af250c55f416faf0a10bb18764c2c76093b06a587d2c3b760cdb62a0b1083e143157d0bd9afc843b261593054182a2c16e6d821055d6fc862afa17b3051d858ec3c76093b0f258352c2e961f4b0bd587dac15760a2b04ad8272c18d60a9b066d82dcc2d1646510f3e828642c3208f50fc685934133a0c330f70820e43b720983042c877c42e39ad21840085b242f66601f0638829c43ce2e6217f10b2484c7de5d91051d8792c15760b730b458ce439243b1210f1d8eb950241b1218bd98764c2b2608e30545915b4b43d8121847aa9083fc43157d0bd9b7887dc42ce210ac97b8862afaa9410bd97388614761e4b0b6d82aec3bfa083305b97988794420a3b0f258356c2db6f5410abe877f42d860cbd0fce728862afa1d930ac98338c2ec608c30efe85b6c3c9693c0c110e3705504208f556109807b38430a3b4de098f73584308010b64876442f2284210f1d85d2c1536a4218b0687e3388431e3d3e9e610863b2617632c4ab60862c1a1e4b044d87e33504308010b64855f5d782ff4147e0858f4c7de519105baac60418fa15910bc8911fc1a5a0cc3323f87e6b1f83dbc163e0adf062afa17b30b6d82aec2f76d4c0e3e0c792c14761d93067cafe03b78336f72a3666f06e6ea3ad6f5e0c78f5bb81abc18409877f39783c3c11d6b62f063c960c5b0b6da01043bf993c1851d9047c15c61d92e1e0c2aac3d56174b066591fbbbb83edc12b3a91b73db83) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe509b3b493ba34a1317b3280fb9fc5d4129a0931ee858f412fa175b066d8792c3e96164b05e5858ac11560c5b06ad85b6c157617bb04158844416e616c90abeb8185e3021f630b89877f4f7ee837135de85d541652594734459aedb34130ce378c07a8262c7a2edf6504c20042d92157d31ee858f477ea3a8f0bad87d6c8b7e1e4b06a5822ac1ab616db055d85eec3b9609ab0fcd8256c3b76b0090578b09c4f8320d4305a185d0cf71e3a5f3ffb82d04f7ee26ef05946c026100217b30ec0bbfc416e60abd0abe85c24d77a1dfd058195a93dfe3157d06719ea2c3bfac4210f8182e543b2a4d54f3f8c20042d92157d0638829c43ce2a2f156f8a5bc42c7a3bf5457892ad43eb60cdb058e85b941a961f4b0b81834ec12767c1906698338cf515adf18bd9820dc15bad1f127299f38c2c7a08b704bea2bc42eb647ff058e8792c2dea1f5306ad82aecf8320b73055e9aef3a3e32111045182c8c2db61e4b0bad825f43cfa0d3d307767bc799e2f5710b3b6bbc62bcacf80e778c5ecc2eb6ab710f2587af4a72196f18af28228c16465282e378cfea4197aab70fd78d687c843e1e4b066d82aec3e96093b28cf62bc63cb6095b0f258352c15761f5b2f8168bc63f4244050b24824ac16561e4b0ba582aec11b65f02e678ea3c4c03d8cf1860082de41af2095906ac85684a2320940e278c289c1a4e0a7b0fbd831ec2cce08473db26a3c7bae208496078623c6180e1e07053d82dec18f616670fc39ed9381e30cbd75b8878f42cfa175b0fad8336c3c960d4b0fa58266c2db61dbb049d857344222765304ca87d4cf0a20b0b0b898ea7bd6e32ccf55b8c55f42eb656a50f2585c4c1606099b0ae68ea7b46e31fc5382f8209306e308d53a617f5c62d92648d0594775c76ae2f5710f077b5c62f660b73050982354d315f5718fa29b33b6ae308010abe98f74751ecc71166799bf42eb61f5b0f258352c115615ab06ad82aec13561f1b04ad820ec3b76e6710b5e83424d77a7c19058195a943c7a78516138828d42faa0af12ce589c5c13d1e671840085b242afa17b30594824f419e2bc7105b982af584e27c1926018350cd77a15953dc7824859501c2718abe87c0c2e06089cde38c5ecc172ac42120079192cf831cc7190888bb7c977a1e3d1ea7923bb28e31e1b0b8d8792c19960adb1da77e1c68b7e2ccedc38c289c1a4e0a7b0fbd831ecb77dc8718b6487fa410320c19050c830d43c6a169164d8b2ec4165208ab065585aac3d561e4b06a587d2c1996175b051d8296c173609bb55d871ec62f6678750b898338c80420b730f5e9d30b57632b9137be72ec6100216c90638879c4106e0cc541d8859dcf9fa6e7ec1d8e56c4422208a3059185b6c3c961e5b0bad858f4163a0c7d06a9983bb2b630c01367e92fbc6e860cc92206835e43ec615a13e0c8250c58c5c9b1e0d8820dc198a40a90b3b9b3f4881a16e3202f706c62d927fef05947fac62d9217b30f0a824541a2a0b150b8a8315c3d6e1d8f0bc78307c193e169f0f4f82f2410520a730b4eb2cc4198ae2b10b7687bb4852e0b1f048f82854d99de2b1850aaf2c41a460a635fe88247b796394b10ff4828643fee54d368a082b74470a0d7904c69a31b296317bd5d98826357fa253b50b6d8792c3c361735461887e84a9a60c9132a9911cc19ca16e5063d825ec2dde0a6f053d835ec198e15c70bd38579c2e0e0c170b6e8c6dc5dfa15d33fe587acc101208553fdd85ed37663091f0b48be1042dde6b073a2a72cc62c3209ed050abd8c43f42ce310f489ca5cef4a1ff7063d859ec12f6177b053d879ec1af61f7b0ec385d9c182e0d6730a39b89c920e2efd3583829bc2dde5ca306a687d147f52175b0f25a44c4df320caec898c55f43afa17ab0fb58cd0c16fa0d0346c08240c2fc609337b40738c7d862091ec718c5a8d7fa1f631ce188247c14c6ba310ffb9b89cd60e16ef0fa2be10374630add27299f38c14de1f457c2092fbc2dde0cc90fb2858242e6a1e1b0f25827ac3d4a15a5056c95e633863098d7618eff44a76a43210b6d630c7f082e0810b7787fa42e321735067287fdb886308010b6499bf410320c19581882ca414e21e71065e858343f39b031840085b243b2217915018c32f4d95dc0318b6485a5c1a6e0b28dfe8c5b25e7221765049a834d43faa0a3575e8878a41252fbd152e8855f42b2666fd55e07ef462afaa5d10ec982a0d1421ebd1840085b250ba20c710538879c4145216296840a37454ba215930abe99bf43bfa08c358e08792c2eb69840c6e8e97443b2608e30bb19047ca99a519ed2e8c28ed2b02093ac2e8c5b242f66f75160e8857743bba36e124cb85d6c19b61e4b0fa58356c127641fb0ac9707462d92157d0bd9abd443f42601f0f0a82c542e2a0c570adb85e3c143e1f1f064f87a7c179208290539b13443feefcd1212b82b842c9608cb64688792c19960a3b0aed8764c3bfa090d2e867f3462afa17cf77a8910ac2c9608cb0f258332c147615db0ec9877f4121a5d0d4c68713463dca0ce5718085bbc3e8a9f50cc68c7fdd91a2402b221572347dea217cf212b87d842d72164b0f258572c16d61fdb051d85d447e921d92cfa8da25df081ef518b8cb45035ea316c90bd9bed44f3b9f751d1a89476c6dc2097d0f3e85b242f664d5d7da8c7854162a1715062b856dc2f1e0a1f0f8f8327c3d3e0bc90414829ccc28da3518fd0af5443c2a089f300f6f5462d9217b344a88238c3b260a3b049d8792c3e96164b066d9095c6dc2c95131ee82c542e2a0c570adb85e3c3e3ee650e4a8c287ce0798951e8a88287c14be601ee8a8f69441476093b0f2587d2c2c960cdb212b8db84c03e0c570adb85e3c3e3e16c90bd982c542e2ae651864f87a7c179208290539b61042f9dda518abe8764c2b265d9105b185d8c1506a45176289807c3dba0b770ba7a114413cae501047282b956d01ec518adb85e3c3e3e8451212b8592c3c96089b0bad969fb48a30c570b6b9807b08a308010b6485ecd2f22601f058a85c54193e1e9f05e4820a42f9e) (ReplayFast.packedGroup 6 0x15910ec885e443eae16ed0b1e9407c197a5aa10ba19fdb3aed3157d0bd985e4c3f26085306298775c19ee0aed22d566da6a3fa4ec51d02a7ea396d30add4cc49baac19920cbd26a664da63fd20a19059abe9a57ad221f70b876f5a643eeb068eeb4c5b242f6609dd0aee82f741a9e0a3f0aef82bb502d28569050c887dc121d85698b3e85d6c3eb61e4b06a58316c3f36b8710f6685b341aea0a0d0496859b43ec6081324cb605a615ba0c7d048785d6c3eb60a190f258352c18b61f9b2e9e96644932d96698400855f594d2da69063ab3c23f4d34cfd177b82c5bb4d308016534b3c241a02e868e534c55f4146e08fd0b7e8793c2dda4851381e85d6c3eb608db0f258352c2e960bcb045587dac13d6099b062d8356c15761eeb04e582cac153617db2f378568cb7bae060f434f3c242f3e16ed1dfabc1a6a54a9068d834c303c13eecf08c834c20042afacf09043a859d4176e08815b00906db3f5331b7393f7bea63d921fb30f6e85f743fba0c3d056b835dc169e1f1f062f878fc3e520ca9047985bcdb3520add068782865eb520c450522820d42c6a093505d7947f53b521ddf0b76a13233b5317cd0ae882fb417620aed41547d6a615da55bf75048777c198a0bed272b9965cb4a282a905d8766a741520d0f050c82bb51351c9a984a2be1c313531dad5a54b6aa5755281a9041a858d4126a84c8c0d4d32bc9b321f630b8985d6c19b63a5f3e0c8792c3e961ebd05e58316c1ab616db055d824edf5536bb735de6eaa6128af228ed54c777df9520cc510a798f743eb6cef106a5878f43b764cef272b90aa5055317d128687f2a6188a0a4505d79395ca3fa5a5105f682ec42fa26cd0da54d56fc188a0a45041a858d4126a0baf627893b143b0e0a7b063d8599d0992784b0eef7c2a62afa5bef0fb193cdca9da1dfcd054c55f4162608496014a28a4188a0a4504a282ebd11e2785f276285c6419920ac90eef8761c170e5b770b0485dc42dda0a7b0f3d8239c3ece163d045fa18a4157e1dff065e99bf4599e0cbf0f9f9c0f51082175b046d827fc3c96174b0b7f8266c13960cff622087dfc167e0b7f04df856fc3b7e0bbf0bdf87efc10fe0c7f053f859fc3cfe097f0abf875fc2e7e177f047f82bfc3dfe15ff05ff85ffc3ffea6292df787d8c3d7e1dfd04a18344b4c53169337ab85afb0c530cbd45788b33c2eb61e4b06adb09c4d77a7c18c514c7fb54451f229f28499da4a831d2298b1e825f5ca12501ed114c5b2411620cc50b8cbcf2419da1ded05f69807c3bbe5c993ad285d6c19c616e30fb185c4c3c9640ef3e0c82f2c18b616db055d82ebc12869b89147797324139217d10b1885884d601c0298ff48206418320c350f1a82cd475ae08ab065582aac3d560cc50f258352c2e960ccb051d87eec13b609bb66e4bcf2419da0bed0eefb1ec47b9df3c98600875f47842272104a0831ec14f61d870513931fc44820d790b668788d9d01cdc9b8a585bb5eb93c7b168c06d7261432aac91a8b829f3cb9308010b34ab2041a9185c9d780956fbf393244f6564a74241a9199c98bd982aec83a29100e4e4c2bb4142654c90ac96c7262afa1e3b0ba5831ac3e761fb90bdc82acc196609830f619fb33dd930a190f246bb2612560b2b0f958792c2e960ccb0b6d82aec3c76eac8e364c592c11961e4b066585cec2bb6f708f564c32edee11aac985a599a5b95930a6114db62b263f560a6b0f2587d2c2db60abb41c468b262f6609eb0af58792c1a96175b0b5d9a9fbd9930ad5302c830e43b0e54b10b326d3263cb21f9506929416416f1a4c98b7898274b06984c9a2cc85d6c3eb608db0f258352c2e96164b0455856ac13560b2b2d9b820042d920cbd57a48760415e20b415020908dc3c91af49840085b2412421e210f24827a4a8399749860a85c653c924e5745a48e0a4e92e174d06b3831e43ef628815d2062d26a3fa4ec50ec382e1c14f61e7b063d85bec2e8e0cfb3ddf82d343c9acd4904ac8d8439a930c0104a0828e4126217a11daa876c4bbd230b90f44856149bd1b949fa20a11042f3e45992a6487d6c11b60d4b0ba58772c3f3609cb059585784a99e0d490f899f95cab999e4991c28e0649d8a3d1925cc63926115609eb3eaa6d92697a6bfd0eb24c2f2410520a7377a8699262de20d48e324c2c5c143215e55778abe24422209db0ba587aecccfd8a49aa64bfe24429e88410bad8236c3c96174b05e5822ac3ed609eb04cd8316c1ab609cb059582a6cc17db4498be693cdcdf6594498bd99f07412fa6d91046d8764c2e960c0b66c066126f086f508f424c20042afa1fb5043a831d414ea16750f2f82d7c1a0208810691b8403ff1316eb0f758792c1a961f5b1da76be262eb608db066d8792c2e961f4b0b6d82aec3e76093b7b8461e2610020af106249c1fc2bc19b898b6485ecc11560abb0bdd8ae3c1652837105b964e26b7ba7dbf05718c81387130a1f7f5860e261176f708fec4c7bb51c61bd89c4c487e8521120c7746c482bb5eb118d89850c8d97beb1358830bde956fc1a4644730ff69954c18f60a7b0bd39745bb3130ce520a9666268b4a7ce30b838dc34dc498989f5448286415dae089063b83314ab7eca096d448237bfd132ccf337ea2bc4acc6175b0fad8792c1a9608ab06ad82aec13561f1b041d876edcce2ed710eca9f9fbb51365972b6599cdbd5130cc5664482bb56512e0892bbe6ca262f9ae0890b07831dc2e32b181069196d5c135eec890f099ac23d9132ccf4d04903bb9913a4890be685bb42dc6e089063b9af0de301a489857695df4100216c9065e858357fa253b50f6d9d88c1a960a710f3882d6c3f3990898f76b822781121eed5fe870226a76a1edb04ed8352c2e960a5b05ad82aad8861cf0984c682bb5ea11f7098abe85ecc9a6e21110559a6c2416e61fd30545877f419061e92cd84c55f42f6609530605877f411861e92d984c5bc4b069d3098b6d8276c2bb61e4b0ba58332c12560aab0465930733a1308010b648592c1156b8810ec07d42614c6c8714f7885f354a11)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdcb9166799bf53412175b7030bc6043c961f630b8982f2c18b60d5b055dbeaa4f8318ab9e504956fbe57309350fea8b33ccdfa175b0f2582aec2f76f4b94e5c877dbb973d2290b17672e6d0be9c810b179d694197af0a8fa5cd56fd9412685f0b17652e619da16ed3e77858bb8973175b046d9672c3c96174b0ad58272c165687897764622e62afa17b30f22a78e43dfa09fd0bc987e4c10a60d730eeb833ddfa720ced0b7685f7cf9de0add0b87828643dcae739a7cbb2ce42d7a7fa506ad82d6c3c960d4b04958252ceb2dcb399350833c4127a0b1d0f2d8256c3c960d4b0b25834adf391fd39e69c82b742e1e0a19769cc7b949f66f538e69cf54e4d0be17defa9cd3e5cdd9626a0ea9ce04e495b60d233ed5ae4e42e1e40571dfa6e4e61002c2590677858f412fa7b2b0bad87d6c3c960d4b06ad8256c163a15f125dc604e675ae08ab0f2585d6c57219e398abe82bb419f281d9781c87fa414328a39060f87fdc15ba785f1bf382c7c1286163d065e9becc18fa1f6330cb628e610029439611c85a04162e785f661c87d5b8473ac3905db8303dd0923ad73c2f96e642f3dac39c61cb30e7afb22b90c61cf50e4e3de785f0b3b750e6d0be1e0eca1cc2b74d9fa4cfd060797d4d38420aab0f5585d2c199609db04dda20e6512e3dcef81cc20042d92a9d956ecb9f6413020c710538879c41852f7d9367e92ad42c7a1e3d6378bebc3efb366fd144b9017bafb3175b682c98fbbcfb308015dec85a04cdfa289732df6ef661002157d4a2c821d418ea0a750b3a834041102a3d9056eb8f6782020c0ed1ece0f64d0be179ec1ecc5f34df660ce34ce48792c2eb64598d6ecc7e5c3d6e0c1f272c8786c16361e4b0fa585b6cf1de093b144b87fdc15ba785f110c82c7b53b31ee5047282b95f0b28c59722ca51643feedad905377076731022896c0ecc20042afa1581044c832642d321f17051b8763c12021f01047e85bf5d4b29ad90f7282b9413ee1e8f6d6cc2b7584b19ad9eaaca89641162ff894a3898f74c13a16c90bd98b33d15e2175b0fad8792c1a9608ab0ad58266c18b60d5b059d82aec2f761dcb04d58306c10760d3b0edda9d6416528e490b5e83425dd9216f16bac82dcc14661e3d3ffb9bb2c143ab4490ae6abd642faa16e9058585c4c1ad9af598bd985cd413d2090b06368264baeb317b3043982354a149a7598bd9824f419e24ab555ac821cd66b21ee32b526ad662f660b7305caad125cb91b3598bd9821cc157add590b9a87a5419a64fb30ece9ee63bab317b30bea8562c3b8aa04104c98334c2c5a089ceaacc27dc15bac2590f47b89642f662ccf2cbf85d6c3eb61e4b06a5822ac157617bb0f75a99642faa09950f4a8ae3c16e67b990be9830cc7626158f3a269c5ec5dfa1db30af3829ec1a0e45a531a3699662d9217b30b9a82f143b8a1f5304f8a4603d4b30a190b0c834d475ae08ab0f2587b2c3f564458f12cc348d44b3627b0edc709669ca64e3b1ae08599c12ce0a7b06bd8301c2e0e6e52c62cd33f4162e17973c9d8765b28b349ef300f79166106e08b7055b9b3f4f275f8598607879bccebe09eecc2cc786c1a361e4b0ba585b6c512eaac8d82cc78cc1095d05991728a25b20b315db5b80b4c2340b31e4b06a58256cad6e0d5b7b0077e662d9217b304ee8577419ae097706a78217c147e1e2f0f2282bb57731c799dae4829f4762e2896ddccf8e641432090f056e831f5e732785f0aef7ce662eb61e4b0b6d8a25c562de3999b7085d6c3c9616db3c778a25c121e0add3c2f8ac5c2bbdcd99855c8285414c6efa97ab8aa6632b33c3890522832bb4b331e4b4ce4716661002157d7a84831d4176e0d0178348b33b53331f450b6485ecdc3d20ced438cb6264dd56d299794c82865cd3215dd05ee8353c2bbe36e10bad8792c18b66fb32e9e87d8c932de699840085b258e3215910ec885e443c521f575db08fea42eb61e4b2c4a7ca67fe329989550c74a662afa17b30bc987e4c10a6097306b98775c19ee17df5c4c85c3d33120ac90bb8858f4163a1e5b04ad8792c1a9608ab0fad9e64371330a1932e5762662afa17b3056eb02642f261f9304298775c19ee17df0b8782865fc31c099ff8c828653e31ff19858b8243c3feeb068cf8cc20059e320a81427473c662d9217b3638c827742bba0bdd06a7a05a42bbdc719ff58a59a30e330a450b2282514166a08350b1a824d49cae16c90bd98c6dd9232ae1904ee857743bba0bdd06a78577c6dc21daf40b485d6c3eb64ec50f258352c3b0e1f87062d8256c14f60b7b0bf398f6c3ca6091d2e9e85bd4932dc9198abe85ecc2f261f9304298775c19ee17df65b485c3dfc333bf527d99bb2c2eb6737513506b867ebd29619040082a04132e9749427465867f4320a370547a5d25149209f6fd0ceafa5b0326eab550ca2864f485aa1986648dd0d19e18a198bd9820dc181e0bf727628761c3f0e6fe9053d82dec2fa617e70b1e98f6c3ca60cbd166799bf42eb61f5b44208792c1a9617bb0eddbc2a416164798ec0cc20043d920add367e9e90c181e0bf71fd4a2104cdfa0cbd0b1e9965c9d8a175b0fad8761c3c960d4b053d8592c2f761f9b063dbc2a50fd21d810b10a0044c42187e98600835043dea09410f96824c4db81abe98424b73a42f3e16770ad7947f410021ec91fd49672ccea2175b0be8878843c965de905e5856a43ed21630faf4c7e5c3b1e0c1f058fbe104195e16ef2762a5d243b0e1ff7053d8231c3d8a163d0f8492ad42ee216f15a64829bbc3d316c97774834a43f2ec38905229395d36d20caef774f75a526d2d7690576822c443ee86e97574b43a4148a4e57717461ba6162ebd6905229395d36d20bf6f574f2ba5a1d1aae98b719becb95d31645041a858d4126a4e5718dba8ba3c5d39b69054768ba709d2dce90b3b9965c96ee6750ee74cefd411b6174b0595bb905099208010abe821d414ea0d010440ba125729184e9840085b242d0215910ec885e443eae5aa10b1e832f42e1a7f6ce874c20042d92157d4b3482a042d02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8258b6f8277ded89c82584c6aff43104b1f0f061b82c3c1a1ed684c812c7f3c101e16913dc78347c1926bfd0dfe2c2125370a8fc4cfe2c5cbc1a5e0b370497b6e131f8b0c013441a1f1418821fd70bab87a5c2e32da40c3e2c5ccc2c2afdc549e2bcf159d8a172f04ef8298d4c89f3c58b2f830bd078a0b9ec9e2c7b243d520b37053ba0f1614c6d4c4fee2c76dc3c3e159f060087b243afa1fb3058985ccc2c2acec50f8a83254153e0cf3068f87f3c155e0add053185c64f0be4ec52da49e73d11e20ac90ec382e1c12620a7b0f3d9606418f61f6705fe8250417c62136e762edb142dbef6c5856fb41136d8ba6c56a62b411414c60d2ed362c30fcf316efa904977eb1618021ec90fd987c54192a1db70f0f82a7c2b3e0d1f0fe782abc182a1719447893b143b0e0a7b063d96d2415ba09310564825043b821fc1280c7531618021d7d0b0aa9915368a1e7504ba821dc12be0c03061782e7cb8066c95056685c64cdf6169d06528289c124e0d27053d82dec3ef61ee7040b8781c2fce0847177e833241af21db30b0482b642fa60b33065e876941916a2c8cda2c30043d92c34504b8835c411ee0b37053b85c6415ba4bef0ba470d1618021d7d0fd9b41142cc61e6306b187ff42dbe0d2f0bd78ebbc15ba40a93e2c85c642fde238505ef876643cb2095906bc9166411de0ad9051c85d6c3eb609411d5b8792c1a960c7b0b0482bac13d61eeb053d87694180e15e70be982b242b6617710f29a8dc34c8b1d7d0fd98780c2ca61ef70b978277c15ba7be8d522c5ccc2c2ad8454a2c85cbdcd0a09df056e8298c2b665ddb0af387f9c14f61f7b063d8341c120e642b040f9807c599e175b0f2585eecd446754b5a247e116131a09a35fe8761163f42b0453b1b999ec13be0d23056e98d4b608be6853cd1741161002157d6b42b6e1410ea0c75053a859d41a020881057e820bc3c8abb850ecfa1e1413ca1ea34a248b33d4b32175ac3c2e36141522e3d8ddc2ef2142f65db85f5c2a6e16131ab648f5c2e76143c8a0935051785ccd1b0a1fa131b99ee3cc13a3a8f260e9672c3d56344f3ff6676162e66ed85f2c2a361528b20a2ec6c2f79e42eca08150b0a85f9579f1e5858fd0ada14145e601f0691b3a15b30b63dd304e8ea3c599e66fd457885d6c3eb61e4b06a5822ac2b56099b062d8356c157609ab0f8d820ec3b76d878e742c77dcd806161520456da1783b2667aeb42c2ae5f10aa684f342c2635c111a6858b9982855550a098d7a84bfc143d22c59906076aa161002157d0bd9af62410ea0c75053a859d41a020881057e8767d790b84853bc78226c15361e4b0ba582aec11b61e3b0f3e825f43b26159304c58c47b090b0d2329ff7e216188a0a45049a85ccc142adf057f82b42152e0ab085c842826bba10b16af4842d5b2ce99ea085b2cbb0217cdc2bf054bfc7fc16131acd98df82e00443d91df058fd0adc14c9a67b8f0b488324d4e021d9edb82f9c14131a9705a5e9bce43ce0b449d1b2f69c161002157d0ac087c6411320c99054c8325c146e1e3705c78213c169e08cf4982c5b3c12021f01047eb57e4111e8a050fd09c0f5aa0ab50504fb9ee3d37f2f5f8da82c21249ea5d5058ed493d4c10220d1132a9b6624f71e4cfb0b3d825ec2b1e17e30f3d835ec2daa1e17060b8bbf47f5217b30fd985d6c3eb608db0f258352c2e960bcb045587dac13d6099b062d8356c15761eeb04e582cac15365e6f045e8262c16e6080b582c87fcb140b1733050aad7e4131a8a4904fb85b2411620cc50b8cba014599e175b046d8792c2e9608ab04cd8316c13960a9b059487b85300a62350ae6a80c41462dff8cc02c348d2ec1e8058b6482724599e175b046d8792c2e960bcb04cd8316c13960a9b0f70824f53ff1dff9adab82a3b3ff30cbd0b068213416ea15cd3fb6859b43c261630cbfcc2c4c2f7a17b10ed89cfc415a217ed200cad58337f316c90bad87d6c11b61e4b06a585d2c179608ab0fb5827ac13360c5b06ad82aec3dd609cb059582a6c165216bd2f377d7e6c2de7fecdafcf3664149dd5f9855c8791415daeaf904fba5be42eca0a35047282b942b1e1e8f33af8293c1346627b49c485eccb306703d0ec9bbbe42eb61e4b055db272416e5eef98b64879f412fa47db7030966fc18d216f8cb7ce89643d46161504d18293dbcf21fa13a5b92ffc18d5eaf9f28087b94149ea2590f51b8be43f4268b73a5b78be7117208150bf287a3d4992158ede7cf93e4121e1df72e8287fdc106e0c0f058b8791415da49ef5240793e62d9217b3787ca03e413ba15dd066b825dc10be0a3f0f17879158f31f0f98fcb87adc183e169f0be78791530b24e58c07cc20042afac779043a831d42cea165705db8340411021e6f04f7acc241256a059069571de722f21e450abe85ecde6f217930fc98214c3bae0cf7739c7cde7daf2b1790ecb85e5d6612092b05958792c2e960abb046d82bb4be05ed79840085b242f660c710538859c43ce208b7772082adc12560d2b0f258352c1ab60abb0f759a96416e60abd06198217362f39059144ba920322f31697069b82cbc3b9e0bcf7f3cecc2415da609cef3cc2005bf3288b904178223c2d2e0d370be782cbddf726c03050c82bb4c13a3a8f4e10b26a4cdfa8af1166785d6c3eb61e4b06a5822ac2b56099b062d8356c157609ab0f8d820ec3b76d879041a858d4126a4c1d7c3cb00c4127a0cf10b34bbb24168267b2fc3cc5af41a12c4b8ec3cc2004ab7eea090ae6b1bc5cce20cbd2e9e878f41a127c1943149e14415e20a350bea876055e925dccf7dcedee414320b350efb82bb4e3ddb7b9ca5cbcae53d720c450522820d42c6a15cf342f858bd09921df70b8ca70842c7a2ccf337ea2104197a175b0fad8792c1a96164b062d85eec3f361dbb7854a86e42d2685b906038581c14f60d7b063d857ed337185b98564833242ee216094314666e610020c0143f4876042c421f0d04a082db415a217d10ed8686e62afa17b304098284c3bfac42105b967ae6d0be162f455ca7084a03e) (ReplayFast.packedGroup 6 0xc75053a859d42bfa165704ab82edc3f6e0c1f062f82d7c1a020881057eaee13a2ab08010abea3c55f08a0899064c82a643e2e0c97051b878dc3b1e084f472ac2d3d2609f655855ca59536cab0d4f042fb0a532cab8f150662af1543f2e0c570f5b856dc3b1e0c1f050f87c7c3d3e1ff74accbfac5904a0905050a824d482de9f953a678f5f378ab0801462a82a042d02e684d62ae3c54a3fac084c62ae3c554e0ae6850fda8255c176e1fb7062f82d7dad09f855d24a826343ddae0554fca87c64112e16370bc78313c2e9e1ecf5452781563c2a085704db82e3c2c3e089f04cfaa2933f2bfc950408834441922b3954bca85d7c3c7efd94cbcaf6e543f6a1e570bdb8213c143e0a5f4a1276e57fb2a1edd056b835dc169e1f1f062fa9093672b0991068b8325c18ae09570b6b85f5d5149fd95f54aad65410e209170f1b856dc3f6e0b770b7ba90936b2b0c0104a0831ec12f6177b053d835ec3ef61d870f238571c2e0e0c1706b38c6dd252a157d0bd99c0dd1e2a0a1537128bbf5cd2a1d8f060f87fdc195ec825232b94ed414de16db0f25824ad4c91e695e8f0820051e2aa7056b4282605dc825fb364127aa5617260bd7057b85b3c3d3e0b5f0b1fb1093252b0d4f042f828fd852b58d3641260a5689a6c824fe4ae3c54185e082f044785cbc1a6e16970f1787a5c165e0b37049785f3db709a495b74bb8254185e082f04478323c3f9e0d370b4b878bc145e1e970be782a4415daa424f04ac5a447dbe781905ab8337c1a3e1757048f831dc149e0aed509263c563afa1fb305018580c3be60bf304eb8575c3eee08f704678327c3cbe083f069f82bb5662a0b3554526cc573c2ae6850b6f85ccd9a2a55bf0691a74542d22af01069767457db4a0a15055ca29939a2b0b0f0b0a82b74dade171905489807c2f9a0d2376d282ae4198a47bf1ba19d6941af25c990b8982b642eb6c4651d2f6445697de6098f08ac5d2cb9dda11585afb4113822bcf095ec46045615be65a353626f85615dad0454f0ac20042afa1fe9040c8306414320c350f1aa505410ea0c75053a859d412ae0bb70fdb8587c18be1e5f05af8340411020afd06078d0043c96089b560a85ccdd82a082f7f82ad0543b3dec15855cb3053582b1fa11970730562e6616156a0aad057090a1f8cea0ae3f943b3d9415dbf282ae5f02ab81504dba2053f02b0d77440a6e057902a1fd7057b87bdce3de1f0ee40ae0055102b3ad7045582aac3c96174b051d8276c512ecbc0c00ac21c41a2e1f77041b85ccc2c2af7e504c6a3f96152288b8fbf2fe11418edb7e5c5f2821c41a2e09b706bb87ddc15ee0d37041b830541922cf097544bf62418ed8be59d6b822ac19560aab0f558792c1a96174b0665828ec3f7609db04dda97943f9e080f060a832447b9e0d2329dab1ec4b145a5e5f8f287b5c2eee0c3f049f8343c125e0c910b99bfc15cd0a0adef8f2f9a1585ca6883060087b242e6616156b72b1b9412e20d71047b82cdc14ee174905318331415ba6eaaeb72c5cbc13be0a637ae49a88b8dcb0c010f64bcb943f2208510aeb85e042e52175775d287a5be5cbf5c949726cb962dbebd89051764b96a6de71ef7f82ab39385cb1717061b87c3c161e1df70b0782855fe31ace5dec49c7bb99cb0c010ebe87ed43cea097506ab85edc10ee1e1f0b2f8257c3ebea3650ff4828643c6a0d351d6b8283c11560aab0f558792c2e960ccb0b75828ec13b609bb441c830bc19220c15734282e7cb8060a6360209f18c144e09270693829ec16f61f7b040b8781c2fce0847177e82b2417662e170bb88794ccb15a3658b99bb595284a85c97c228283c15220b9ef6b2fb69415720a157342956fd6acb0c010ebe8348d14ca1e7504ba8597c12be1f5f060182e7c198af1656504a0c943f3df165ef529700c2d3a171905668289c3c4e09270693829ec1af60b7b0fbd8341c3dce08170afd8781c2fce0847177e8332415920d790ed98930414ca0b3305f68322d68921f9ec532c7b25424ad985441282b75f8ca0c3f049f87ca51451fc65d43285f353412b8656b42833142e322385394c835e4ab4a4f370bad82b6588cb1e4b0bdd9d52c8c1db8658ebe87ecc14a6165355226a196d4469848e432c30043d920c410fc882144135215d70feb85e042e52175721dfa6e94ab7e0cc565048235c17da0bb11440bfe243b322ccf2709b3bc42de216e504ca87d4c10499ba58b8bbae9615baaba5866285c643fda1db125f787bec13f615fb144082b2414f61e7b06bd85fec17ce78faf6d2d807d83b2e6850f4b85cbc185e0d2f059b824bddb09a5a5852bbe69528b21fcefcd2c2ae4142ae685068f8298c2d22d98504079807cb14617cd4d049366555d240ef0fa2beb13fd4b0a7705cfba093bd4b0a0f441267a9618021d7d0f4c82664152e09370fc787d3d494ae4a5055cb9a142c9e0cc54152956fc1a461e790ec385e1c14f60d7b0683857ec636e173365048dd2c129d82a58afb830542e32aca54e52c298c15bad880d652c2fb4129e5bc526cca682555d240ef50887929728b20c8ed252c7e85d14a0c8f42e49715c2bee0a910b277a297cd0a7818d452c30043afa0c450522859143c8a0945041a858d4126aa7250f4c826642b320a97049b87e3c3e9e168f0647b5905ce4a9b853c0c79c96142a0a78d392c30043afabfc55e12af4943cea097506ab821dc3c3e165f06178283d370a0b9f0531a0c9509921f9ec192c2fb4ae960cccde92c7b243f668625689287c54192a1db7054f8567c3f9e0aaf4dc28347c142a0c01053196d24f39e4ec504988761c14f60c7b04a0825647d85d125cfe2a6e15824a8824d092c29ddd049c125840085b24751e2ccf7c3c85d6c3eb659cb0f258352c115609ab0594824f419e216693d8692ad30c4b0c010f6487e4410a215d70feb87a5c2e2e15974dc285d5db48215b505319dfa417620bed42648235b784b1fa14812a5095484a1e970b8b85a44f71e17570649b2093284b0c2f4dc28fb7b484b9fc56212e2094f71e0c9364128c57c2d22))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdeee86c2bb5aeaa83755706b643419ae097705bb8217c2c7e0cdf1b708243d356a08db708a878bbb21b16c95486878a56fa9a90d8b99b6835a21a0bb7060fae833a21bb7d50f5b87a7c3fee091f4d5a85f3cf1de1ee50f258786c9cb1ae0d8400855f51e2a1581044c8326415321f17051b878dc3b1e0d4f472a6e837a06a0c0eed06c21c4122e15b705bbb40d4186d8a0d860087b241092b7f50438825c41ae21ea9048b878dc2b6e1fb705bb87bddf3ea8f150b8cb803419da16ed0f76879dc14ee0a910b0a82b742e920c070f038241c14f60b7b0fbd8599c102e09270ff3949fbc01b9e150b9985855dfeadff57342829dbbfeb0add509aa85d3dfeb1fa105488324414ee7637059b6dfd63f6617330b0aa2fd413e60bd7057b85b3c3d3e0b5f0b1fbe7d415da9e155c3262fd6116217195cfa87b7415ae0d7705a787c7c18bef9f54afa82ae56bea16ed0f7682b7c15220add40ba6d7d73c2aa1757d9a657d6125e81154d5a87bb53c2ab734fcfac2cd5a4e9b9f5eabab93d5c6ea1eed68fa82cd5a4ea0d4f042fa73d3a3eb08010abea3c5565ea0c99054c87c5c146e1d8f06a7824043e029535044793d4c186a3ad70662822ac19561e4b06a587b2c113608eb0f7095b2cd5ae0d23562a89a44151db2f5c67aa8bd42f9e1e2f484468bd62d929cf55e7a878a5cd09bcf5c78abfac582299cf58b6485ecc13ba15dd7aba633d71e2a165705db8307c10bebe14f27ac55f51e2a0ab90f22aedd410320c19061a878d41a6a4753607a857f42cae0c1f042fb50543dda9e14e07ac20042afac7755bba8226419321f17051b8763c3b726b6d1d6b6ddd72eeafb7505ab65dd615da941579c88247b8eeb0d4f066fbedd63ddaf390ddbaf75d5faea080165ba85a05e669cb75fe9a8247c3b3e0c770576a3c55db09e375b441b90d4145dc375cd5a878bb06eb1eed5baa7f5d6149e1eed4a9a775d61a9e085f0b1fb55d419be1eed614a7d5d7904a70d3063e755d61522df34cabac7ed43cae17b704278287c14be175f58ba82864166a0a0f6672accd42dda9174d8baf49d415daa364c8bac2b74cdf5e1758f51bb9d342eb0a910b0aaf4d302eb8f150b2f8777cf0be0d0ecf3ae3c551b09ee758400aab255d92b1c9456485d2c1a9209490bdc87ee43d7616c10450b1b243b01da758f8c8225c2c6e178f0627ac9d314eb164f04d1b320364eb0aed4f52749d618021d7d0622829143c8a0945041a858d4126ae0750f8c87a6413321599044b82a5c2c6e09370bc78313c3e9e0c8f0b47b590510ea164f0f76b6d54182aa110c43ac26342d220a79060a82bb55fa9e075860087b25e76a16410438825c41ae20b7105548245c3c6e15b70fdb87bdc166e1f3745da85a44142a0a637664a84d5699216b7056e832ddfcf20c36c5daffcd414edf3b58b6485ecd1e2ab9b5058a85c543f2e0c570f5b8763c183e0a1f0f8f87a7c17920829053985f3d356a091f0f7682854e99edb550424b4503736b99b50576bdf53336bc9b50b2b82bb5bfa9c9b5860087b251e2a96b50620826443f220851068b87f5c3d2e1597050ab5ad42d22a8a5067682ec43df626a93bf475ad7fe6a1756cb5ae4ad43cae0ad705eb85a5c132e9ab5050abaad3356b8f15436a7aad71e2a0b570f76bd954ad9674cf0648a8213256ba2b5715ac7e85f0a9a2b5c78a85ccd696a0a150b0a94d2c1a6e172f0617a40d43dda8d8505176d2d7c96a0af70576aa293c96b0c010ebeb42d43cea09750bdb8597c185eb0b50531a0c943f3e16ed54526c2d7fe6a0b9ee85ae3c557e6a0d770497bfc15c86aff358f76aa2937e6baf356f9ae3c54131aff056f3c6bcd71e6a9089051763cd71e2a908958426dcd7666ae335484485d5c13be0adf0b99acb93f66b1e454d9aa0cd41a3d9b358576b35542eae0b57063bbfa93e66b833505ab6ccd6173e1eed667264cd615dad034f19ac347c3ddafd8947ea60cd63ddaf844fe9ac7bb59aa9bd3584c6bd4d55a6a0aed469a6b4d71e2a0b776fcc634d72a6aa534fa9ae3c543f6e0c5f6f3c654d63e2e1d8f5382694d7f26a0b370f22a24d3f26b8f156f3c82b5c1aee1f1f049787915db49893584388245c3c6e15b70fdb82ddddb49a1358f6482ae5ac6a08710b548245c3c6e15b705bb85ccc15dad0350662b20d3ac6b9a350f0a8215c136e0b8f0b0f8227c2e660aed47ea668d71e2a17337f82822c5c86a1eed5baa821256caa16c90bd9a3c55686a0915068a82c542e2a1f970f5b8763c183e1f1f6b246d0d7efaa82950b2bbc753c86b8f15056fad7e416ae0cdf048f8767c198abd890522ac213906b1ec9478a87aa5222a0b36e81ac2125206b80356feaabf543f1e8fd4c01aedd5526aa161f47ea77f563f6a0c4f0b0fbc7535fabb7d55452a7a931faba8a552d27df563e2ea704dbeac20051e2a8dd50b4082644122e1e57056b82f5c162e0b5745ea879150daa1696c5eae3c55c7aa16970b48b1925fe09e3d5855c87b951e2a173346c287e844fee1e7d04be878f4157a404ac6eae875415721e456672bc75513aa08370f72bb90412560b2b0f2585d2c2db60abb0f1da20e313ab173376d27c7571e2a095705db87edc18bea114d0eae3c559daa1fb504ab82edc3f6e0c5f05afb5a14105dced5c78aaeb55514a0871068b85edc15ee0d37063ba1b562d2217337f826eb561802cce547aaa4b5410820d170f4b828542e661691643264b571e2acf556e6a821c41aee0af7050abd423b9abdea52adf85ccc142a0a63060087b242d220cc55ab2825c41ae20b716c6a85b9569920cb6ec6aea354e07aca097f446a35769920cb777aa87cdc2f6616f1304ebbb2549922ccf0684903bc10e61e3d25c5bf5c3deabecc9526485adb9eab0d374fe263d562eae0c7750926dd56131adb54ebaac2864166a0b170507827dc3fee090f0afba7853b6abb65561aaa4d55ecaa082f0447834dc2d2e17cf4dc264d563e32178f0627b9a1386ab1e4566aa87c64112e16370bc78313d0b9215f6e6aac20042afa8f1568aa87ed410ea) (ReplayFast.packedGroup 4 0x1e15042b826dc171e1f8f0b0f8227c133e601f0f51a3f53f49b8f1556268785410ae0a570edb82e3c3f1e1e1f044f8267c2b3e0a194f0a8203c2dda1eed0b8f8347c15ba0a913c2f6b13618021d7d4ec687c643d320897054b858dc126e178f062785d3c3e9e1ecf7cfab69d43fd20819060c82864186a1e351d6b857dc11560cab055587aac3c960d4b0ba58332c14761fbb04ed826ec2c2ac78d05488324514ea0c8ee3c6eae3419da1eed0b27a7294191e28977c406ae3710720c8f0662b8e341a4653b551c68593bc71b53ef508868e369efad88105f6a8444129ec7b129f76763618021ec94d4682104188209910fc88214413520d17064b8315c12ae16d70beb87f5c2f0217297cfab3a343f42fe8d054885a442e2e1e97050c87b95c2ea9334ff46c5d5c3dda9e152e2bb6d5419221e96e746c5ccc15da9e15681a85c5c2c2ada8d056ebea341572eda4fd46e3c55574a1e96ed46fecd56e699a8de546821dc2cbe9574e546c55f42f66b30d0f7e827f4172617930fc98214c12e60d730eeb833dc2dee1e3f6386bbc3414320d351d6b85c3c11560cab05558792c1a96174b05ad82d2da11a1fa17f869434c15221edf0f769da5ba11b17330b0ab7cd43dbe0cbd0b0685e73fe1b170f286982a4413461edef786c2bb495b65aa50f6fa6ad4165e1ea34f3a82a45da72170ee386e3c54188a0a450f2282cd4126a1faf0597a6ad5c56a0a1548426cc37141add0d0f2282cd5f3ea837505bb858fd86ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x99f64a683114148a16450f2282514166a08350b1a824d415daa724e4a6fe935589a1e15042b8295c136e0b8f0fc78587c113e099f0576ab9343f9e17337cd26b937589a) (ReplayFast.packedGroup 0 0xac4d0f0a8215c136e0b8f0fc78587c113e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 12 0 (by decide))⟩⟩, ⟨(sz.scPropC 12 1 (by decide)), ⟨(sz.scPropC 13 0 (by decide)), (sz.scPropC 13 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 14 1 (by decide)), (sz.scIncC 14 2 (by decide))⟩, ⟨(sz.scIncC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h85, h87, h88, h97, h106, h113, h128, h145, h173, h193, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124
