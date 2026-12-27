import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644171)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719513) (leaf 136902151184567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775456441) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 113261375242286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7dd83cfc1d760fcf03fd01581b6d05bd3428b02b3cb656da02077d03fecb4181fc2b7228b5702d602d6816b60f3e075d03fbc0ac0dbc84260878c832903bd81fbe8fba07fb03f380ff25ba04be6222180de286f446f721bc81bd40def06ff039181c9e072c073d039380e840e6e082216ea023b251ac43fc82e584eda8542ace9093a465da1744174c0ba707f522e580b0567b60f18877a2ccf01fe00ff25a072a42365d50b840536056f82b680a840a7f29da8f5eabba168081e7c5b8243af03bdc1df407e807fd81fc121de8f1a6ccf03699acfa3d7e1d7406522db696df10ee80faeb6dd05606db821dc40fc40f0f43ed366781eacc057429e033d81ad459360ef458a50f1958a50f1308de074703b981df458a50ecd0401449d21244b66288de02390239809520e8e03b403b981dd60efa03c096cac0ff204c52da1a2d5c0b580b5a03bca3bbd111c054402e7012610e028e07438221bc80dec0def039a01d001c940e7f8a335656032901510b66c5b380777b6ce509dc596342e15917ad970ed682e716406cf4c10c0111c04460777aed8c76b419480a880ff6b65b5a0da85704c503fc5b2982b022b3ecf3d67b8b64a0f5e43fcd9ef82b0217990ff204ee028b16b2112fe04c0056582b384b1e5b1345ed03ab81f5c07e82b2822d6ab2b410010bcc8fef2d842263c0990074a076703cbc09e09fd2256f0eba28b081271197487f92b27a2a3c0a900771033001f699cd6d92102e111971933a07c56d7734659099c12a148a4a10e40c4a09e64f705ace87dbb39849cc00f6b6d67219f00d405add28bb863250e028e064379037a80e0a0dfb072bda3383fc810c04aee84f25bb401bc5137e07ce4379019445f683a50439c839e80ad96b321b940c8631d9093a43fc91950123759ee0ac0dabe43af01e800fd007f06d00a2d680ac405649cdf056043fc83cf8b5528a6f029d16ac9aca08f8e47cfa2d6891795d72b55e0fba2d080fdf83fc81d691d4c875145ad122f2a50c100109388bce465da1fe4b4d4840a022502258112e044c04a3824f80944075a6cb33682c4b1e0b5a2a50a10c00882257742e101bc51bcc86f446f731971933a06f206f3837a81bde0751438081c201c4c0e3e073d03a1c1cbe0e0e038901d081cdc499a08ec81d39ad040eb764c30a4850ce40cd6464702aa80cb4860e05f735a3417fe06024f350fdf4200215810bcc87f905ad01868aeb885c205c31684915d60aee03ba03eb8080805e805eb126741f1ca1d228bb914cc319287014381238190de40de706f501c141c5c071c03a001d101bf60e57051d84764b43e0fcb4c91168c0b4660f6e4627840cd153422534370a15a108ac067c2b372346c47bc18c80bc00a36a2f10cba43fc835a91adc8d6f467b019f819fe06ea06e301b5019948c6e431b240cc188c49a91edd056068c3a13388baa8ad6028c8c1cc0f7c8f9f4557013808a52d1c109e15a1043b8ba4eacb3210c00ef4ea2a0b856406b33c3d7e146c051903a734ad874fc15c0098809862cbaa221a43c42d6abbac127119748b9f02e803bdc0f4007e807fd967b80fe08b5a02f2297a43a3a554c47afa1708088d6406088d5946111d65d60b5085b942dd21172b3e422380a8964160ac085140515028ac0a2c0f3f0200a24e9b3928411046f0253c1d1c0768077303bac0f020ed66ce8a223c150e0b96b2030eef45ad15dadab6084910543011180b8562c61f740f3e07e7010051274d9a7440f811241134089b04ab03a3c1d940e9b43a823a79150e59ae650f2223c098a074943fc81948b14a8c3f05abbbf183fc83ad916b4576b6ad8212440b853f3eb32c8eaf075f03b1c1d348e9f43a736678150f66760ff35e1e0ff2075a45ad15d655e8c3da502235404acca210c2b8b41fe40ca459894543815105af20f4f47ad1607d0b580b5a86730ff607e781fe4b2fc877c03d8363c9a37858e842e102d6aad841fe4b2ea597243b523bb91daebda5260e82d6abacc1fe4163e51bca767596b07ada2d68b1d4d8a502e116366c6ec1fe4b1e4d41342e102d6ac75415810a2c05c9b2bf575c075b01d681ddd56ce0800849c43fc964a90892044a044b83aa81d5e0ebe076381d6916b4576b6990345dc0c6405e003fc81314933a18c943a8a1c050e048e0669ed01bc81bce0dea03a721c140e80070903a2037ec0e400e57051b1147923b20b5e449d232ed0ff21529596a945ad3d3404ac466582ef812f45b020ef40fbb03fc16491167e59201fbf51ac07efb5702c9042d6ab3f4158116b43a8a6bae216409164d76b429d029bdcd8c158111bc0e8e03b403b981dd60ed64777a145816b43a8a6b4095d710b20466f2ae00d7550a7522ca163e0ef603fc81fe29d9c24e909dc58f2446f012a01d1c0768077303be80ca458f42c52828dec58c16b016b55fea1f7607f928de163a116b45775451b81fe2c74d56c28ae41fe6a00c15810ff207f129f981fc00fb407e4051b945c114540a2ba82707f9074d81ec08cb83c1e179c8cbb6c5b231d818ee063c033483b280f020bdf033303c7d1ecc8f7a47c3b5f4061144d04459f863250e028702470321bc81bce0dea038281be40e120721072d01cc81bf60e571d4a2582849d21fe4b16258ad44ab4fcf849d21fe4095256801dad0f5e43fc946f02d44d8a713ebd413abbaa1316299c15810922581f4277014580a780fbb024e35dd41f9c535c60513015d89bc925f42e10171019f60cf60613836bd1a5606b6036081b101b4c0dd7068d01a44790c0cff04a5233f812d4137a0233160ac81848cd7079f824e919768fcf2c30161a8b0ea85d103b03e9a87efa1fe4b0de875c42d7161ba049c3bdac36c2b7e94141fe4acf28adf81b90bce465da31d818ee0669076503f9d1fdcc07563322a6c87fb01005127487f92c27a11c808e804a90777a1de50b5c05821bed2150814fe0ede60558770ac2603ad80fe29d8212748cbb431901fe4087c08862c1a21744174c0ba703b003fa92f98858202d701bc50de40e4f0396039d80b508b4f4aec822e862d43aec0ff256794be62dff9816e86f1437a248cab3c412710ac0c52802b4300dc0bc88bbb04b70a4851254854e2854847c83fc95ff0b0288aea03ac03bac1e6e07d803f483f68aff61eb21f7657f842e103d79150e0f3f218c01581b0040eb607f383bbc0fe20fca2aeea28dc14540a2bafef0ef6075d81fe4ab6c8ff603fc57ee87ddd775ab33579f849d212a61ee43cfebde41005179cd7ee2bf3a2658132e04cc0793328983ca41005179c87f90577815e01f948c3f7257093a45e721fe4afb284a903c083bbd1db693ed03b62bb8c150e461d0bc7912e83fc95f481d6c0fe703f890ae0150f504eafa007f8af930bce465da31dc1d94088f0543830fcacbc1005127487f90543830fcaf7a51bc444d83a792ba0d1b42ada228d83fcd113875d012710ac0d7994277014581f9e579f2bd3212841d96853c2515a1a451a4c8cf6067d81b381b540da603710497e32dc1fe4a6b8065203a483c7c0ecc0f1ba91507f903ac01dd01dd607e907ed549f83fc95e4115d4075803ba03bac0fd20fda2a1687ac83fc95e19ab6088de074783ba81dfe076a47772223e8de43f3caeee8ebb03fc95de1aef888de03be03bfc150f4446ab62c45b444783bdaadf41daaa99c3ad81ddd55ba163f5dae0ac084c1056781d200f140782078783c681e0d595aaeb0575a2bae15d80aeb20f0743d601e400ed40e9a07ab5564826303a580f320f37ae6d0fce079f54a182e3078c8277575483d001fa04bd2567f1e350a372b9703ee80800856043fc95ce10812040a022483a381d5e0ebe076395531a8568a870613828a814560e9f43a72bd187b4a573a421856fb83fc8928aa01c3cf81f9c05606aa6350ad18540c2e02b3156c149663b2e0ac087f902e1017180e920f1f03c501e080f120f0f03b303c6c150e2f4128b8298ac14540a2b03c2a1e115e8c3a662a01054a662950c61163e0b5a2b8315bed098c0e96076781e641e6e07a203d301e45ab60844602e30f0682a283aa80ee4079803ec03ef81f8c0f576ad8211180b8c1e22ad76887b022101118adc456f347ed81ffab6cd5ba915d40eaf077503cd81f5e07ea03c52171aaacd5b65173c0ebe03be01e840fbc07e92b678f1b822483a3c1d2e0eab03ac03afc0ec8074942e355b0ab6295b3911bc0e8e03b403b981dd60efa03c001d990b8d5556080288264378a37b90de40def073d039b80b935af218de0ec7077f83d2c0fc40fda07fd83c7d0b8d55520ff30656197687f907ad01eb00f200f6603b503a681ebe07a847a7a3a6c0f640ed603d803d58a92a85c202e303c1d0a8804c5232e221e84aeeb4840378a37990de886f206f3837a81c7c0e7a074381c581c1c074208ec95a35193e065a464703359157c1e9aa2f3093a45e721fe417dc968f432402ffc1554067142ba22edc8aa41fe670b5196a8afd0630b074171aaa642e1aa50c33ee05141928483c12b108fce7364edb4ece0de40dea072783939b9e416080b5c549d42cd22ed8120eb7e60dc086e1467b019f00d5406ea06ad037293c7c1708acbc078942e301f91150e16da0b9751bc8543159680fc88448a379461c4b5133338a2d463060ac0897e026082b381f9d593e146f5002ac401f92ac3e84ee03fc03eecac708eca077f81e041e3e92b7434a234ad19ec0cfb069f81b8019f406d6092f923f818dcc0e74eb8d62183bd04add0d288d2b6961833d819f60d3f0370033e80dac125f247f031b981ce84300eb881fe41d760ef62b1083c5948614e6a484b045e111d4ec6ac2688de074781dc80ef8077e077f81da91d968a8602231446e8a1c4add0d288d2b434b233d819f60cff037001b581bb40fbb2afc21d801df607fc07ff03c6d0f608a37022302a18a37807f14bef923f8830e12b399cf55cf2aeb2939c0802893a4329015101fec55e64239023981dfc0ed64777a1261187e0a3702e72f8baaf1a1d88ab6a3adaabb6c8fe4613957750ff2506fa76707f228b80f5b83fc957610b9d457a822ed1bcab83074903b303c7c0f1c0f07478b22a1e8dbc2c7ca85697df02e1123f80f188544077b157141d37045e088c0ebb03fc83fda8b1d45c208bc186888f2ea3a184e55b847eb01fb00fdc3c071f95556e43fc83fda8de4173a7e7c1468a8543bbc1f95553a0f15552e0802856045e72145014540a2b028b15661132c0997026601d300ed2079a07a301e510f228f266512956652bb484462ab20f06854384f4aaa09558cab1c8fd603f601fb81eb4878a6ab20f0207e5424e919768ebb2ab9a1524152e0ee703f003f1c1eae878843db23dedaac80fb6454381005187e155d5ed6859dd08c80e1b437901bc4104c84d623d355336aa5b5590aadc8a87aadb0eefaa9d0bce465da30fcaacc8c7703c082e58acbc3bd80ff346f2802d5532086055472aac955551d36874944478f55d1d6c8c67aa990f5a43c52508575915532aa66d54b5eaba319caa9813ed044781fc81fcf52f6163f3e8a1e3e076603c703c6ea16c3d5d0f10888f1eaba3ed918cf3e8a092254fd458f93e8918540c270633815102984550607e7954c984b0044607b355138200a24e91976d51a2a8a21524152e0ee703f0012981eae87b647bda55750fb8957c0a940926129e20464070da57490de404d62d250bce465da31dc0f020f6645cb9597aa8801ec41dac07b0a92b0401449d2131499ce84720473012a41dfc0b9717c584988200a207c0ec40eca074da1d411d3c84460ad2c2858200a939ca9ea881f076503ad91d3684c5943d05442a72953a8a9da54bf47b323f9d187f52a61fac0f5a6a730fca849d212a41dac8eef461fd4b8877381f641f8e0401449d22f391976863202a2152fd0a920a9703f00333c1f6c8f5743db23ded0b9c0c3f0262909782cee955d5ed6941ac126e8e1b4387211900de40de70aec21bc41cee05ee0413218b0967552f00fe407f1a93f07f82a5c3527d187e1ec60a8854a907e7810051274d4aa4239023981dfc0ed64777a13140b9c418c093107f9a93f0bce465da2fac18ee078107b323f9d0b9c565e163e061a9f45542d07e75495849d216b80b04059a459f0b7e50b508966120f548d458f93e89184e4016030d03c1d172f19720ac0d17a24bb151f0a9080f5b69ae03c59484b1472a7668536056f815c015b4054202a2029fe9f9410c0a8980f5b6a3a913780b9239311e0f05e645e7232ed184e544e5eaba316c181c15ee45f785f310de28de6437a237b90de40de706f5037bc1cf4074603a1039b823b20bee5d45a14d80ad40a7f03d521720193e065846470335919de8bba05e52f050e37c3c1d494887467422925f69ae030ac185e0c2706d521b59499a8cf6067d8352c1ad406d1069581a901bae0bcb5212924008230a76d429b015080a880a7f1eda01e191e1ca27e245d157882771508ea1542c7e8ae42a1ca8488c3f28de25cb9172c505e1f9d45c20ac085140515028ac0acc0a8726c5946f0a81054136735a30a8184e0c67200b0530aa08c1ee1a80c3dfaa81e84c599cf078443c2a3c5d74cc15281ed295008a94c3db90f7caf461ed28e998a7f6cd521275516a2155a2e5c318251664b513a4383190178011b688d74a948116816bc95cd98db51bc0f39078c424e215811974d3e429ee22e7c0ba0075e077b81fa01ff40f5f428b51bf82b021d500ee20fae03f083d590a2c528f2c9b07fa075d53d682b022a68099c530509fd056068bd011980800d3ba440b81da90edcca2b476fa2e580d2286924693233d80cf80cfb06a3836a80dd406a6035b122e824be0ed760ee81de10b5926521ebc8fce29ae216b0172c48ad4613c04b87f783d790ac0851603fd01581a5745368079f14e61098253a669910f0f921814e8da6421d221f9c539e69ca84add818923faa734c117476bb09783bc41e1183ba3c5ea5820fba03bd5394a9908ecb875d03f3809388cba69b621244a6b8c0576051313790b8805c2067b033ec184e0c2b0617835a80d700d8606cb81b441a5606c106df0375c790c094a69b70ddad8a50059e201b817917b700cca4313142a4be6d4da8448111f6484a53210f19518c68ca925f879f01581a5825325424881304a6b6875403b883eb82c9a926680af466289bd077a075d012710ac08fce097114b0ca60a405760513137919ec0cfb06139198918560c2f092fa1a101a340691069f81ac41ad40d97037001a201a6c06a406eb81bc00b880dab46d7af2180cf80cff04a521a781b9c0cfe298504de8a6540568629401564818484f9a5130560454f89db038e48bbb0bc90fba298f21e250b9c1e698c59223f0b9598b1a96194b28a60a53174765a928ca5cd4baea6202425298921d21a5cc1d46256e52bfa0d90560454d01338a61224252981878c89b693008200212710894089709fd0d4b696406a6a96e941b1184e125f46d521b591b5c8cf6067d819f81a960d6a03520375c1aae48ba051d1180d31d288ea063d859c4126e8ae74a730400424e2158111be0471933f2575589b841110e688e6b4379037a80e020e0e4aed0400424e2158112fc0acb095ba237c08e2460303b729531626e1044439a239ad0de40dea03808383a95ec1ab11ab48cf6033e036a80dd406e125b70d2b606192b382b0214f245dc309ca5081e321d96876e5251d18285ab816b016b60ebaa5210560465d34aa91b548dab436b233d80cf80cfb06a581aa01baf46e60ac08cba492f94a6d0ac2055a294ea31380c4a0cca4e392375923f7461a0a009147a49105e668bf02f6da3088d4b4353233d80cf806ea06b581b8693554a02942c35a90d6c8cf6067d836a824bf45fe189c24a5428022678457d4a083fa41738098b188e0b98505d26490c27082221cd11cd48e6b473721bc81bce0dea06f781bf01cf40746070701d081bdc11d9079f147001f9c0fba03bd526482b0217991974856868bf02a7e46641e310ac084c1029e14819a48685c4096894965a4b051cca35951a90f75049c42b022a68099c51a4233691a250ab2055a292394921189c27ec423b012505f2a252a91c231aa0dc4c4f1467d821bcc9ec15811974d17f467d81a181a5606980352035380d520d66035b01b881bae52076915b1b58153404ce2344a156819948c4e288b0c6a8200212710ac08cba427c1485c0ad0855902ad025291994847602ec1462909648d27422c219f810de082f9041049c42b0232e90a9c0a9b06652252929e88bbb04b5918ed8d4a04792375346058de04dea25a3473625a251a928f7a1708a35887ca43dd347310c9451fb1407b0b5824e215818cb08aae027002a7c153c48d924642252919ec04868d33517f467d834ac0d6c0da603710375c0f74d1cf68e6a15818dac51e002b42155a8ec412710ac08cba454f82a781994894a45ddc651824e215811974855902ad02529199485d828bdc8c387d3347280fe8c5d3428c8f7f824e215811974c6d6232c22ab8153e0a9e09b7463c894b06b682e72fada8d422f1d24a0497e150e0c3f03fc506f8a7a115f066541d201e340f0fa3570cbb470da387d2b60d10b437901bd8193743fe0b581fd20f120782a23712d18a3d05604260945fd24902f1e1b5486d646d7236bd19ec0cfb033f033fc1a7e0d4b035601a901aae0cfe8d2b224a1ed70daa436b236bd19ec0cfb067f81a241a560cfe44a33a11623c936d8200212c9915c24be44e23dba18bc04e21435099f031289ff82a0a51282b02130424b433e9d28c138818bc124391910bba178f05161ebd21d0179d0b5e895106f1437a21bc81bd40701070705cacc64d458d1fbe8b5a28ae21709315d28f065dc5cad4acc8e0e48c816a28c6085a88282f1856a286d16045ad0fdf87efa171a8ae41708484acfa24613830a8185c17df46d5236ad0dac8daf467b019f019f60cff03448352c1ad40d7a06cb81b440dc00d7706cf034ac1bae0cfea07f5137289d23f7d16b44fa242e101e312d4484c531830fdf45ad144727d14309c1fbe8b5a0615030b82fbe8daa46d5a1b591b5e8cf6033e033ec19fe068906a5835a81af40d97036881b801aee0d9e06958375c19fc503f42e14fc9858f9444516ae05ac2478511282b0215a10a1227fa0b845082111f4182187e50462831344090b84088fa0bf0bce470da387d0de406f6039a039f817dc864861bb506e6838143e687dc1d001cfc0cd6464730dd83c62112230bc1244146e509a02e41439c17968bca45d782eb8833a0466065d2ad34807a8c4f1fc709e78299e31ae0800849c465d21b450da48da646d3b0c5c19ec067c067d819f80cf40d0e034a01a640d800daa0375037780d0a0d1b06c381bb81a4c0dc6285e01031a14c0cca5edc102500800849c42b022529156c0485025d2211c08c01c6f453b23f08200212710bcc8cba6854833297b703c8615a682529a0c80bdb42fc017e80b3c0b4a5d49020b87df224be175c062602cf164882b021799175c062613cf02f6d0bf405f90a6fa169992ee0550115d22b905d505d610da286d2618b833d80cf80694036001b141b5406ea06ef01a141b0e0d8f03771421508f00afe266b049c42f3232e9a0f20cca5edc0f2181294d06405eda17e00bf526aa0ac085e6431309e7817b6cafb42fd01540153e5edea0da0b96a0bf05cc93310b964ef14513931707014703a1bc80dec06f1039a0387cbcb41581156c92fea0c0ba8b2e5d05c8813f0a371d45d0568723239290de406f603a0039f823b3195608028bce630e85e3ca09e89ee42c2bc028200a2f398c3a178f04f7a27b97256858c042f93ef82b0225f80982088f03c629094146ebe26093885606810225fc098004c1280bb4084a056094a446f03a3c1d9e077203be01df81dfe0ecb45438111a30bc11241d1c0e96075503af80ec20ec70b3a81d214b45185ea032127217968bca6808a175817561c7245ddd014875783ba84a5412711d34076a12950eba024e21de84a54100109388cba67e41401508940897049f0176595c00cdb02804fac824e224e90ac08cba67f2a1278096205d813c2012c0802c1c724ac4a17240cec0568429b13f989fb4895703ab03b9c0f3407d907e383d5d0fb8878852f7828dc098b180a5ee011a2197485d9432f012710bbc84a1200b0f6d10a6c05c907dd83f3c1fec0f3f03fc81fe09f9e4fc9476b32e94498ea3572c1d0e9b43a4a1314146e044621421012a32e078c820021271175e0bae113f071c918d68bbb02d08313c9f58094a446f03a3c1d9e0772077501df00efc0eff020303b5d0ed48b17028d02a1c0b2484308c430449074703a581d540eaf075f01d841d8e0e9a6005074e82b0339ad0a6c05660567015880ac80eba03bd017999d844f7845cf03afc1df407a207df01fa81fee0ffb0877ae9750da28da646d3a33d819f6067e033d01af81b8c3a8e031b23d7d0c140c5e0593b0aec0f808430078d214626f653c9508600fba0200215810bcc8cba626f13cb18cde13b809970bdc017968bca67a3831b90c6ca289258604b1c19b60cea113f21828182c4aef0665216450dd48dd646eba105819ec067c067d810311abe06b806af0355808482f7364fb9067914dc4f4807e7cafaa5b58f06824e217990dc086e1437128ae419ec067c067d834381a8e0d4f06d50f4b80d4c06b9035f02f6d5ee64b2542c8a3068940c860a027ca14390971147e95e0a28960c301b8129928bca467b4e71a78793c7c95e0c18605e5b3a745e5412710bcc8cba449f825180cc00cc62783831b90c6ccefd677aaa94919ec0d7a0368982a824e232e99ddc893f04a301980198c4f0143702371919ec067e03670369c8f1417990c6c9033277a82f290da28da6467b033ec1b5406be118b8bdb8c12a33d81af40d97036882f2d62341766197493b8115784cb817968bca6771831b9620c8cdb18423a1c820021799197486e04370a1b8945720cf6033e033ec1a1c0d4706a7836a87a5c06a6035c81af817b6cb254593a16510c140c1a02c5020d808300501427f2336c09f2be660230850e824e2179919748bcf274d0bf6c21de0bcb45e533aa10c4a4e684637215200dc086e1437128a8419ec067c067d8f4b80d0a06a6035f139fc2ca412710bcc8cba674ea2518198c279b0637217f00b2898261af5418a2738a33d996a539ed0c4a0c6e437021b850dc48dc6467b019f019f6067e033d035d80d0a06a6035f0369c5ee010ef05e5a2f291f74049c42f32f4b85eea059142ff015f80a0284b0115f4e7043702371919ec067e06d3843bc17968bca47dd0f4ba57845356736c29bc0a7523be1fde0fba95e1065207f783eea72fc17990c4a0c6e48a4a1b890bfc0cfb4f6722672067226729ab056042f332c090a280a2a051581458145c0acf056302b289a708bcf05f7939091d54075603b903b9c0f3407d903f003f1c0f6c8f5747bda2a1c97fc4d680f114def074d01da81eb407b107b303a6c0f600ed603c8923f50f50ce3426b40f0785e721510098a0b972704a10c04aee887a022081bc51bcc86f446f72d2100de40de706f5037bc17dc87010384039e81d0e0e5f03a10327c23b2065a670a01eb98244b2d589c70cbb42be053090b288d7a4647033d819ac8dbb0375019c9ecd42f39197698c105f72327c9be094c2462d9197131928c1f0380a38192c4486f206f5032bc191c0705071581d001bf60720066b27a688ac515443d7537390a884deb9bc10b9b835d040145e722658132e04cc03a601da41e8c0f2643ca2111a51341005127484460262937501f9e093a42e492fad12ac0762076542868208811c811cc04a9077f01e06579d37109b8c4dc826b401e280ecd37061d1c0eaf9b8308de07754dc1874b03b3c9ad03c1a9b348b3f26dc81e381e360f1f03c221d2662c4100109388cba66cf9369511be04702515a5f710d228d2645d7033d819f606ea06d301b8819948bca467514a9a6502530919ec06d105e5a2eb8a6a411241d7c07610763931603a742a1c9af44d9303c703c7c0f0887499b1b4d8a26b4211240ec20ec703a72f6949aeecd0d4b110400474781df81dfe0406076bb28ad7b4a06914693b35dd19ec067e0218035d81afcbd3e1d7c077c26b40f1b849d335b80f1c0f1f03c2a1e111e2eaf461d334d53a6b5a3b1c1dff35a29a964d6843bf4d59a650233d80da206e005e5b357c29a83d575ecaaf4b865d219789464ccc8436f2609d7a5c3b5d5e8c3a66049d23b690ef0952966a822328f5641005127484640465134f42564100512748761074fa1d391d6e88ba17a30e99811ae84640465012b10aa84d3a426b04646636d0aa49a2adb1e0802893a465d331c90cbc4c9d2666a11241d1c0e96075503abc1d7c0761076383a7d0e9c8e9a475ba2a1c7b4a2f46045d134344b103a66046ba1190119408264256213580aa842a9050321440143e04f4470f2925d1bd4067803901e9a8378a1bd11bdc86f206f5037bc1cf4074207374cd08200a24e91f9e4cfb440f025580ec40eca122442868200a2f3999ea899604cb83d1a612c32ed99ce866907f723de91f0e85c9045d1082d08fc08ff22849140508c8235e0b924ce243fe03dd997f41f0699c00f77835d040145e7232ed856a862207f5a1f09117418c96105a1c0508fc08ff037901bc427c51a6e2d4405c928150b972d954cbb421803d79088c4c73420021271997c84700250928ad38de85de4348a33d8367528d19940ba8f312b0f5e475d83bd81f760fcf079f82a1c995e87f803fc81ee91fecf6960ff007f903dd21fd11fec0f7f5d330bd180b9246214b6d05a890c38073448a53d79833d01a505e9728d20800849c42f322eb8294c862605e5a1b450da48da6467b019f019f6067a035501ab81b540685034e035681b0e0dca037701af817b69641066fa18280c120c160593a1645940e1259457d01911115c849e0b0da1031147484240a6104460f194bbe459f92fa098624c6498c304014b3ba5a890c38061e07372f66d1bde09ce4a6b0eaa03b9130c83c45313508920e96075783af80ec20ec703a723a69150e2f461ed2817244c563a660319017800b9216da261bc621a62501da898643c1e0ef4063202f0130c80f1c0f1b03c501d241e3e078442e483c18150e2f46131585b687b4a46215d33114792d448b5e439a21bc839552f2c65d41005179c8544260322658132e074c03cd03d180f2284c50223013d10b920e1b470fa1bc80dec07050703c9a08200a1df00efc0eff076d23b5d755498221d3305a890c38061e039a239b90de40def037c01c201c36072a06f70ea5027c4f66e97f6875603ec81f801f8e07b647aba3ded172e04c502234bfa87e7cbf6a29985a888a70914b2cef4b26049d32fb512ac0762076503a6d850a8b97850905c907af21fe40ff00ff6835d0401449d21040082208de0239023981d1c0efe03c081db11db68ed6454392f35088c04c5024c21c051c0e86f2037b01cd01c3e16a20922226b8b04c32e90ecccbc457a5a33e97b2a8cfb113f2375c951c17997aaeca34513f2182845321a521974cb2125d221b810dc286e246e3233d80cf80cfb033f019e80d2806ea034e035681b940d26035f0369c1994ba6105e5a2f2917772d3a088c1d9a080085e6465d32da438e48cca50e581ba91bac8dd746ed218d119ec067c067d833fc0c1406820348834dc0d5806b806bd01b441abc0cfa06ab01a581d7405914593ae98417968bca42180bdcd082c0b6705b30291c1dec0fbb25bb928ac74fc1e320800849102a20131410ec8fcf0203010900a380a5e25b583aee5b55280c3c8c1fe2580d2d9119ec06d106db128b85e5417990cf4069406d50377817b6862e0677328b917760db7436e219f019f6069206bd81b481a740d5b06e582f2d74c20eba25a483bd81e7e0ebb9677049c43b903d5d1294ba7e05438175812bc0788464301724098a04460523c25c87e781fe00ef4049c44a52e9f80bac095e06430291c0ff205c9259523c7d1ecc8544259341f783c621510964c41af1ebd04461ebd04004206216040b1416461974cb0e258b818d10c50a1cb46dba339c0cf806d217950cba43702371919ec067e03750369c19948ce7179505e6651d0cba82f3231b90c6ca289030492bc1265c06250627113d85e5416c257243dfd0f948fa643dd21e3195e23d7a1756926a1fec07f903c623d791efe8fa642a216ee824c22e5e0c641510b30d137a521c179919748d7a435f233d819f60daa037501b8817b6b96d19950cba6559a19780ef52b720ac08cba4565833785e5c15811974cad744bf83ae8f0e52b55830c4ae295a044de116d9290d265c2f2e0800849c44030128895760bca4368a1b491b4c8da7467b019f019f6067e06d501ae40d7c0dc60637218d9188f28e2957298260da30560465d22f2d19b60cde24c20c6ea553a1b811b8c8cf6033f01a501b4e0eba03bd04adc2992a32317950400424e2158118dc8636475d1299d12fc097f02600130415964a78647f3061829aa08de046f811c41d1e0ecf03b903ba80ef8077e077f83b2d0a880b9b2541236a919ec06ac0372032180a44499d0edd05e660c722f6d0dd48dd64305033d80cf80d7a06cf4a3e82f3232e90ef412b7434a234a925663de2067b019f092f88d97036881b78179e05d90f0086309144929791b5486d6467b033ec1ad406d106eba0db82f3232e9949c0cca4955033ac19d4062e2157a84e5179485fc067d8c51d0d7806be7af5049c43752375919ec067c06cb81b441b3c0bca45e5b25f42ecd0aa887a2878a078301d9a1dc416450b4303e219ac8aaa88fd0ce603049c7282f322f6d0b02060a0b233ab01d64bd57865d2197819b606300c690cba432f033a8894c1001093888df023801258765c13d11c36870e43790379c8d368e2702aa36c78200a24e91134089b022701d881d3c875044478235d0df88dfa43790379c1c56073407138449c2b4a856a056d0144913ce281a15ee16460800882b020a04fe8200a2f39132c099704cd03cb90f28891b028c0157014cc954e09e9056042f3326f893ca8566031b231b97446417b5223b059d19ec062506bd01ba044fc8609030549d9a4eb82f29499a06d143692369919ec067c067d81ba81b6e06e9938d059145b30ca6a4e982f2d1b4cc90377c705e6465d22eac0bac1372467b035e80dd00cab4655231fc16cc0ce793810cba5de8232ad18fc0c7f1ed10cca8e392305c2c8c100117540af705e5a1b450da48da6467b019f019f6067a03628363c0d7c0b5f05b5216450b28882a0213040c82cf0b47865d232ed0ce40cea066b2179115540c8e02ea06718875893a83b722a6a301c12000c94302173c70560429d36d1a4cb212464c6d262d0ef5137a0d228d26467b033ec1b5406ea0371447083bd113de28e43c590e920ecb0783113de290c1898175c89520dc08dc6467b019f80d9c0d6e0f100568849da77b83142d24143968db74317450fa050056082d8125cd0c323d7a0800856042f3232e99234493a42b10159014f60539053d029dc1d34076a0783b23c48554938e05e5a2f2948ae8cf606a38353c1b5406e6037504aa90dc286e2433e033ec0d3806a606e501ba49286865e066d0336c48d20ca6427c832690a00914945e7820bc26a412710bcc8cba46652fabd19ce04b00653317a4322c17991974c92305e5a2f2939e24929467b01b800dd00c6e431b232a91956866c030482fdd7e3432e91b5406ea06652336824d0923e197486d146d3aa9e419ec067e06d501ba81b8ca94e0ac085e6465d232fc21de8f5f4368a1b491b4c8da7453d033d80cf80cfb033f036a81b9406e906e3032ad18dc863645fb911c867d831f80dd232ae1796ba59179548fa256f05604515814587a7c1a511a568696467b033ec19fe06e0036b0376a36d416b22884bbdc3fa415810ebc0ef70877a1b451b4c86d4467b033ec19fe067a0358035bc751c92f60bcc8c5e050b0142417b6899f04ff2484027841799197486944695a1a5919ec0cfb067f81b80919086d606ed0138819948bdb462f81894635415811a7e0d6a037011b60278432ed19ae0c4e066b231a9193c0c5b19df05c2300324258a410560465d213388cda4529427c815607b48332a16b446971d47274762464105022c513798cb40b5702d601fe4906e8fcf03fa23fd80f948fa647efb207c90fa4894027d21c450e2486f206f502e581c8c06f4073585f31bb7c12710ac089f7045d0483590ee88da421805f3112760aaf022f01bc50de88dee63bf01bc81bd40def04f3238980e840e6e90a706fc437901bc42f980b966eed043e6ffd049c42b02252908ec0a9b24319210d09a004d10911813c924168d3f43502156019ec067c09df81a141a5ed2460ac08cba49bd221bc0cf48cfa467b033ec0d080d2e06b50375c08b004b242b42176230241581179c8cbb44cd8134009a20a0e49118315818ae120b45f7233590a9c060603391c7282b0227990d4086a14351219f019f6067e06ad01ad81a4e27d90a4147c407efb202513ee0fcf03fa23fd80f948fa6445d120ac172cde02087c08860be62dff90de2896a03791205c0df80f7f446508da835109e6834a234ad19ec0cfb069f833e82c1e937a6ecf049c42b0213808cb08a9b02a702529462c8d2b467b033ec1a7e0cfa09bd04f2820031f5d0860043e044311fc91ede8f8f43e831bb58cda47ac469fa1a898cd88476067b019f808a8067a069381031121c24aa093885605bff225a80f74c6ed469fa1a810d4286a2467b019f019f6067e034a035680d6c0d2704a522a780ad087ca47d32133808ec0520452b892a87d323f3c8fa407ca63d607ba83dd21581153c465805cb01fd11fec0f7f5bbb011b911b688b6046501191bff424e91296095a02e491d781fbec77223c783e998f20046e437e237ed0de40dea037881cd00e4847ad63d603dbc0f728f7a6edf0f8f8f25040042b022a68099c466d23ce11bb58cd88d3f435031df919ec067c068701a1422a6118a26f4886f033d233e919ec0cfb03420352c0d4808af24c10f9b1bb787c9822e07f4821811e1d113e045c03dca1f490f92c66d8cd90fcf07d321ee92f98c6ed4378b1df90de4045e700d049c469fa1a8919ec067e034a01a641a4e094a637e212180bc424ba08028bce5b63b1bbd1c4c8e27421f01bc81bce06f106ff839781c8e17cc424802bbc0af0057a02cd232b82e04266c8e700fdf63a711d608a3a1fd2179c8dfa46fda379c1bd40e170392026ed1876060416770401424e215810860083a04f3226e91a7e86a1470b233d819f606f2034a01ad80de2094a4be623dbd1f1e87d04557c529824e227dc116e0fdf638811c99086009e6469fa1a898d4a0cf6033f01a501a4e094a4497225ba323c1005179c846e437e237e91bf686f206f3837a80e680e170713839680e4812454603026f9081c083f021082ced39d041120bc4470c07e783fd9dd4c100509388430041d027991a7e8cf6034a01a641294c6f9046d211788df807d003eb382982b022abc090c12ea179c86fc46fd21bc81bce06f1070b85f310be026fa292819ea116e118f08dd04f244f321339b75410010ac08cba427922799125c8691467b019e80d3206ea066522ad80ad084ba4b79186182d61198ca4dc15a1153f1a7a0b883a73235291adc0800c6cc09bd0583d09e4899e30c5056042f3232e90cf48cfa467f233d819f60cff06b50376c1bae0daf02b42156819948bab0627031a919be8c5e2ca5056042f3232e9153e469e02782583d09c40cfa467f233ec19fe0dd706d78332917b68c5f0312ba6b869fa1a8919ec067e033d01a501a4ee9b2133e09fa09600c6a849d21c148edc1aa80d5cea3216b4466f82d104004267013c12fce09e64206220a808284603427f228e909c013e608008560465d213381534056846b5235ad0d6c8cf6033e033ec0cf406a606ad037280d4209e64bf381031105404140523a14050cd80625190d0b5a09dc3a8ea333056082b021338153409e6469fa499035042ab809c049ce15cd18ba831c31ba0ac0925f429e0ef951b5e921c26f504c544db2ef817950b5a021d3b6382b021380155c482e8c5a19720ca2091e1796865a824e215818c7c855a02ac825291a56af95467d833e89bd412718c7c84b604a5234ad74f88cfb0249033e97d1518cd74a8463906cd03699d3ec1581197486b606d3015a119bc2f1e0ac08cba46b50365c0da2994a2ae01962191d026e8c468ae70b95a1c151c1e86f206f7839e81d0d13e2179ca52e1977461d02e485e3c282f12420b925b8a0b8405c603c4b185d4c54589e1736256643b7040145e72be1882e68937449b21c150e0c95f8448d01bc81bce05ee04132386c1c34083f24bb0558199504ce0a41056042d8114cc8baa84c00565917bd1d54077203cc01f60256e8d2b4959a33ec184e06d622c385f7c7db463250e088def073f83ae80ef5179e0c4a0bfb0a0312b7434a234ad0d2c8cf6067d833fc0d080d4b037001b581bb424b922ec03f389554309c593607f944db0fce079f45d29774840183fc8100512748560465db15fd184e458442a502a581d54077207e3812988b0e0fb6430d05f7d185c061807aba36a90dac8dae46d7a33d819f6067e067f894041a9606ac06b501b900d480dd706ab833f80f8c8a9a22ba916690e028e064703a1bc81bd406f60378837dc1bf60e1f0bcb0235d13dc885a1197040142b0224dd126c88ea047f824681236082647cf21bc514dc4529437909e3d155c102b4627013e5d46c100554d885ae8a2518c94382237bc1cfe2c9b2e2713b8075d03fda2bd43138153e14020ef4452107efaea381f77154e08028560444f822d88acc0826483e21bc5123606f207cf240ad8a52899b0557126082002158119748846048d01031126c89a60380a140509fc86f20627013e50e380cca42ad0c1cc8a523e7a3192c18c1ebd093a47ab83d3d2e2698c9445d01c050e048e0643790379c1bd4070503a001c241bf6072008ec8cb5411ae84ac44bd0232812f6187b0ae9040162482387d0dec0e078a590401439a239b90de40def0380837b8126e8936447f97e08b780560824e21581197484b9055b01791175c332a163e451a0f193e6708010a368951045c29cf0f3f075d83bda289c2f395f6c11d9059d240c4439c32de0ff1143a21181056272544f9490711460c6d0fbb026283f3c89f4c5021fbf093a437e237ed0de40dea0382838189dd41fe627e4100589c608264378a15108f5c3fd80a88beae0ff313aa170f06525f2032ee89d3065e0bcc8cba45eda71c95f7436aa080086e04371233d819f6067a0350a255a2738fdf82180e849273c3cfc1d760fbb07fb44e2848d40bb83c6213141dec0fcf43c90491222da17080b8c05c4223fa13b886f20ff603fc112950ff20f3f054383aec1f763d2d225e2ef3c569a1417077b05e3c2dc41796051b815817842bff35e5b83dfd153410334627c4aa82b023bbc1f9414171681828dc2dc43cb720028ec2c2f1e07b843e425e5820668c4f054d03df91b8c91dc7bcd093a42372bb70a48c1fe489340a872250230fe24fd12741f6c44961fbd3bcf15a683eee160c3ce92bb40c3f051bc09a85438f4b41f9e2ca315a68a9b07efc1005179c89ee568d89ef833d233dd19f48cf6033e033ec1ad406e006cf034ac1bae0c6e506f0636a2370f5ea23d8cbb834201a260cfc3359191cd6be0cf48cfa467f233d819f60cff03700375c1b5e0c6e60c7063682b03015d0a7840a25fc7a33d819f60cfe46b501b440dc00d2b06cf8375c19fe0c6e431b236bc831c837a1974c44060c3091b417968bca45d7906740c6c90331144833a819948dd7467d833e87ffe84ee051b81fe00ff20ef6075d83f7d7f22088f079fc03da205a4cb825660bcb45e5217502770440f03fc9104109dc4428051b910bd88600c3f88592ee21d6d442a475b2223e02a43f281e75109e1e7e0fcf884f43df127507f807dd83f7d111e0a87061f83fd80938c41449d624c1419ec094a46b5012e4172c05605e10af2dcb77d104519ae05c980e33c867d5f438e1ebd2f4b12c18c419863f0bfe875607f9220011008871c0e9b07a7a3b580f230e3e09dc0a3787eb040145e722bbc0af0057903ac81dd80fb20fd603f330f0c7b7d0fcc1d3d0f6a08028bce61f0a2658132e04cc03cf23ce92bb40c3f0543822e809ec95d2470f215b81bd40dfb241b093a61e8212a0095213ed0777abb8e160c3dd80f6c0f7a03b601ee51e4c07b857978223ddf350aa83c241005179cc3b84577815e00af20759079b01f641fac07e661e190aa83c550eac1f948a36045d016b887729421061f82cdd5499095a871c3d6a0802893a61c7a226811360e9703ae30e41146c43ab075b30e58871c3a6e8320439b57a5a19e919f4bd95467b033ec0da206e02181a375c1796a78406372311df57d0c7c8606c2ff067b036a98a54223c0b5c046c46fda37a80e484c9685541d26146d0e327f1e9390868d05e6615b83cf8862a8bcf03c6306480b60433603fc83eec12748cbb619110d2109dc437542e889f5df4d412711276095a17973c86a1b990d9c31b41b811b8c94c9467b019f80b920da71e9682f291fec3bab429b3d59824e231b9188e435a4368af76c19ec06941e96817241fec3bc35e433a93865d22f2d179485d41f57a33a84f088dd646eba37690cf80cfb067f81b7819f4069603182f4b600ad0d180f610ce60ac0c057429e1028919ec0cfb06b501b440dc00dd705e5a18d98088836e1eb68f661d3107ae865d30c7d5e96867a467ba33e919fcbd95467b019f019f60cff036881b800dbc0dd706d782f2918dcb9bc39a304301d0910c615fb632d205e5a2f29620cba2d499806e2a15c0f5e8368a5f99ee9d0c0486068cf6033d10c147ffe0f1b078f81e381e2e8f07596f3093408600f165218378583c42fe3c7abc1b440dc10c021f770bd285ba2f2e080086e043712524119ec0cfb0201010e01b5406be08923d57a16c82f2d1794c2b403fc90b750dc086e2467b033ec0cf406941eaca34980a6c07f8216fa172485c0bf6b85710f1f4c5742c45fb5878c865d231b90c6c8cdb856105e64368a36991b4e8cf6067d819f80cf40daa037501af81b8c0bdb431b218280ff207f803c630ae8150e42bb216003f79187e05cc813f42bd47f3a30fddf34e9985e8c53b25e962c9e0860229804478fdf824883cfa1554608a155c8ae417560c6e431b2872d1974865e0675079c05e542e5e0b9c172a151438991c4e86f206f381cd00e1c16a213df0401449d309e884c0881e040f82268113c04aa04ab01d881d94075c474f30a4108603a1202230e9ba14383a6d65bcc24d075b21608098a0a3602d74256828d10a10098a404a0df88dfb437f21bc81bd40def039a01d000e7c16a243bf0401449d21040082204720473012a009520efe03c081db10a884263024d21c050de40734213203b5965bcc24d10d20eef828d418c82180e848088c3b5a1f7607f884af04c5051b39ba83e321200126e96697f5704461eaf0fcf8499046e46fd2379c0e5005a942d4231180ba814c918dd416883ab040145e730865132c0997026603d380f3c8f26610e01510127484c5051b022e8845684f4470da1c391c3c8e1f43790379c1bd406f603828389c1bf60e070a94a2819126c89773d59056043c8acb79844241d51138a3ce90a741b6342400f2b915c905a018dc8f3a4623218582180e848088c1e460b6041c720e2907b9150c0a3720fb813140f74c20e07f5c1ae845d1082d09001f2a0802893a449ba1c050e048e0643790379c1bd406f1038281be40e120dfb196a8235d095888c7041321359b77c2f3919768c76063d03de91f3684c50240059a92c05078d1ecc8fee47bd23e6d65bc8a3602a08120083aa232c1fcf0f5e596f2151083aa07f920ee41b782d740f3a0ec81f2560643f7a098a0a3620a48821104bc32e9751c867a467d2f65519ec0cfb036881b801bae0bcb53c2031b919b6fabe838a0544838104301d09011180f5c84c58281056060d9213b80a7441b320dc23f9d69183fba836807b843dca13160a4c87683fa47474eaec3fd81ebc87f9051b81005127496da20c60131443b69849049b224dd2d4488ff0735a20991bd4048a2d8341990801051c2ca706e046e3233d80cfc8aca119cba5e119f04301d0927748b5115e485d5106185e5c158114f702ea26c42f4b831505e651348cba8380ae9917c5c2e1882d422c682cf414518dd05e6465d21b451b4e8cf6033f036a80dd40dc60637289a431b42f2d299206d14637218d919ec0daa03753a2997c60be2c126c89374200a24e9122e091a0a0b98b285d505325144c13ba0a94179917948bcb45d58175874389372467b035e81b6c06e00637218d90c50a2bc45e7817f01bac8591433e035dd7bace845170c3a8e433d233e97b2a8cf6067d81b4524dc16b80ff2054417d5c1449cde06368c608505c2b0a93af4a4104300447095dd0de28de6437a237b90de40de706f5037bc0e020708073d03a1c1cbe0e0e03a1039b88252ba115db183f9e08c424e91ecc07b107a7acb540958891705e72151023b221df424ca7a95183c060e02e0216e032d4309d3b04158112fc0ace095ba1a511a568696467b033ec19fe0d3f036881b8019f406d606ed103c9184e0636463724aa881fe843020738f5e83fa303dc0b600f5e607103f9c43b41ee24ef62f1a0b5c07f907fb01ee9146cde021ebc925f031b231b9255439bc2073a10c03ae207f9207207f482f3227993f3e4c1a81c00fe743b71d704eb8a18282c10852481b885191ecf0401449d22f3981260ef62025a2bbc0af0057a03f3216710b5c0e46439221bc81bd40705072f037ec25a2046e446da117080ee12b21a569c7024bf0560465d233297b7021394a84a2ad97cb4245dbff4e8617464a2db28190a7f02a101f490f92c057467b035a881448cfb06958375c74d0049c42b0232e912948aaf02b4215381994bdb82a130cfa036b4055854fa4b48277028dc8126409a811706482adf040145e722658132e079e601f09eb849daf968200a24e91134089b03ae216b854d8904608d90ef603fa2100512748bce42d70b30954d8857802bd039190e4886f206f501c141cbc0dfb09688236d49ba897b04bb8b7e85e722fac0f022cc21fdd4058451b83cfc80d28779557daa9b126d2396a80ce07e68097040145e7218c80b0405ae16612a9b154a2057902f80391d1bce0728073b831685a7c3b5a025419e81b54125f7f1f0401449d22268113c075c42d7016082648936a0b512cc20fe9079107b303d680f5cab2b456facc282b0214f077caa2db49bd2487492fc597d536417241fec3bcf07dd81724150effce09388560429e0497d185e0c2b06d5236ad0dac8daf467b019f019f60cff068d01a441a7e0d4b0358835a81b2e06e0068781a680d3c0dce06ef834ac1bae0cfe02b42252926f49db20b8cf72680063f9243dc21fc40fe40eef07e503f9c1e740fb6075b028dc150e400552c421724a0bc1724282effc67fde85c203fc8fff87f1e3d7a09dc0a3703fc03aec150e0ff61de783eec111e0f3f077b0505c0f7496e20bc7ad1f82f3232e91794bdb8066521ba91bac8dd74376233d80cf80cfb033f01ac41ad40d8e037001aa01abc0d9e06e701b181a9406364637213e018bc12c04623018900bf80bf71fd2a28dc0ff2088f0200212710ac085de51ff87880192e07f81e4302d7c1fec0ebb04b70285d7d5e85b644df823a808f00479020621544084a3f0402b4214d8476a09ee43872379c0e343eb3449d232ed0a920a9603db28c443e34fe3c0f5c8f5707b301ec41e9e879107ad03b581d3607b0045d016b8146c05cc02c10dd9116aca79f2f993f8f1eb70c3f1770a4de9d08c12710ac08cba5fbc0fda9184e12c74370290e819ec06ea06652317c0ab43f7945c7017847ef63a672a0f0baf0627be389eb93d5782e30f7247bb612b30963a2f290dc086e2521d033d819f6067a06930bd2dd16c15817c943ea91ef68f2187dee8baa1fad229ec49068619030b0f799258005611f46bd578200212710ac085e6465d2fcb926e48cf602e4836180dc00c6b4963a9e78289c0c5f096024f99199485fa06178156412dc0dd646eba2d290ff207f8033e033ec11560ebb06af0373819f4040c464b8fc107d382ba956800aea51ebc8ef67e5b3df37c710400424e215810bcc8cba49b9233d80b920d1a034881ab01b0c06e00635a4b1d4f3c0c5f096024f99199485fa02fc82fd80ab2096e06eb2375d1694867c067d822ac1abc0dce067d0355808188c971f8203fd8779e0a377e030560429c027282984158114743efa1f7e229d8c73c11f07df2125a0f349ee61f762b45790b0400424e217991974beaf521d04d8818d692c753cf0317c25808cca430b017e8185e05f905fb01ba91bac8dd746ed233d80cf80cfb067f81a101a960d8e036881a041abc0d7706cf037380d8c069605e52325c16be094a51ff82c580b6c896e023c011e4115e040c44ffa14050a1013e0042b2fa70086007f803fc8fae81d760ff67d6d0401449d210400950fa421f760fdf47af2fac5172c9ee6146e3c2378433eaa02eca2f290d98867c0da51cd026e5049c42b0232e90c4a12c01eabafa350ab2055a06652376919fe069678350a7f054387aa849d232ed174c0ba7077d81ff0129c0cce03f8a17315dd43b591dde8a37792d05e65f330fa0c1794a4cd0368a4cb917b68cf615ca3e729f3f84acc0c6cbdb829f1040042f32f9c97b708d2a4695a19f019f60d0f035401b5817b686087cd1040042f3232e919949c7246eb218200cf80d0f035401439108e1186093885e6465d224ec7ca88cf6036881b80179492c7425c02eec19949c7246eb218200cf806a80a1d05e6465d236a80dd40dde09b902f6d19948bca525f932e82f3232e9171c05c402f08f2187be63e3843128313c2a12b9be467b036a80dd40dde05eda92fc6654100109388560465d2f83119ec067a034a01a641a9e06c0037301ba81bbc094a46652317c18d68cee4370a1b892a0e867c067d81a981b0e0d2602cf0f84512d604600206222ac75240b4a441b010680a028564125505e6425d21439090c060c0c99040042f3232e91b0c06e00a84a31ad18dc944e062f84b0127cc8cca42fd037591bae8b4a433e033ec1156069a067d01031090a04600975056042ac8156827cc13bf467b1509865d235a91adc8cf6033f01ba81b8c5116093885605d3aaf720959c32e90d288696467b033fc0dc00dda7ba90cba4368a369d19ec067e0375037187b60332a0da28da646d3a33d819f6067e033d034981a2e136578413db675910560434a234ad19ec0cfb06a5835a80da206e0036b015a14f000c6b53cf01424497857ba09388bbb783517df490eaf4b824e21581197485d843e5056045150317c31b438991c4e86f206f381bc40e68070e12c42d1f97a312d182b0228ad252c15811974865e0673018d90c688a2b0c5111a609e90560465d233290c608a2a48db049c42f3232e90cf48cf7467d233d80cf80cfb06bd01b441b6c06e006bb834ac1bae0bcb45e5218d119b60cca45dd82529175e062845e7817f05eea1646080288ba0a94a1190104c918608ea84f482b0218d90dc086e246e32532519ec0cfb033f019e80d7c0da705e52f5650a783d5b5e96af57c1e7cbd2e080085e64575815d82c8c1e400f58f56245b68c8e26f43d7a0ac0bc19429b015980ac40564029e029ec14ec05381e3a02f2d179485d405dd0f495184e0636437021b8919ec0cfb06bb01af87a5827d702e48f4b41eae079107b301ec41eb407a943d523d6d2088864a032881cd127d6c2d6175c529e187e3f7e080085e64593aebb879b8880e05eb8b1785e72f4410be80bea03b103bf81e8e0fd703d8a3ea90f98bcdc03f921944172c0a370926a39e9546886f20378972e9e7a03d5c0f22079007b303d681dac0e9b03d601ec00f5287aa4200a24e979b80f5b432882e582b9211f21b5c81928594622ea065b239e90de40e5e61ff3ceb426301e681e6e0f4607a70f3701e748b9654390ebb049d232ed799e854902a502a581dce079803ec01f641f8e0f9e43e32f36d7900f2ee1f6c865105cb019284f428cb6473d21bc80de2071c039a0bddc533c1198146e3ca41e538f308798e0fe703f8bcba9e598f2f879748f4b07ed3cb483b403bac476abac81ddf07a103f481fc57966f2d20b92141712c40505c568a25744ef33ac847d7243a09d625d60260a0636467b01a101a960d7a0ac4aebb84972eb2215d40f361e418fca858f8223c792c3c9e47eb01fb9e11cf2650fac8f9b551a02e5964dc1fe0790a8b96568b0401449d2104411cc08e7025481e040ee08ede45e722e580ca239b80ad80572446fa29aa790812725ede9de61276be5e75900636521d23eb82002179978ec22d6137308fad101c05e905eb89b5d378c30a8185cebe20bcc86d146d32369d19ec0cfb033f0353c0d7c06da06e3018d918d68c2702fc0f18917ac3aee186d040042f32f0c1098c04c8026483a5c0ed00798079b01e841e8e0f4b03c821e591e54850c0793a157009cc05181e1ea96210de286f44379037a81c360e3e070701d0813d492d108ec815d1154c0a4a5ed90cbb5d1cae90c1c368e1e496881bc81bd4071c03a001c8023b22f5974953ac807efa1fe41e7e0ebb077b03d79146e088f07fb03eec78448fd605cb2a4083fc0bdbc3e5410010938a73513ae211a14e60252a5f2e252a75103ba707efa3f381e7cf04a090c090e77e13be5079f83eec781a8a371ebd3c0647eb01fb00fdc0f5a461f82e59de7c1fe01dec0f5e461fbc0182c211f7844783fd81d7607f9054382e58282e05604bc78b3082dc407f4568f81ee914560c4f18d715a508d90400424e21b451b4c8cf6067d819e80d280d26096a040c82e62cc29de3aef69266c32e90da28da6467b033ec0dd406e906652339c655415810a2c3bc7499a036a90dac8cf6067d81a441a56e84e21fe32aa08028bce4577815e00fb20f5a4a1082a1dc95c158109dc0516092fba1187dd81005179cbbb71dd922bbc0af00f5a4a1083f290fccae451edf07914aed03c991e74aa510f3d3bab454383d6d1e9e87a843d7216b9c234b3541fbe87f45bb207ba82002ede90d288d2a4695a33d80cf80cfb034881ae01af406d117cd0347c1abc0d77067d024bd125cbaee05e5a2f2977163ac802ca22c9d083404290819040042f3232e9099004ca0403820380bd20bd7058b8164916ce058149f3219d819ce052e0913040042f32eac075dc3af642630132009920e9703b401e601e6c07a107a383d2c100e080e02f482f5c765abb405db18ed843c8415810a2cea26150e0a371dadaed707598e84e75961a46164e859246138ed2c7426892f449721b4508ec0484067b03ca91a9e06ae1d8509621d85c1a450d248d26467b019f019f606b906d302f2d27580baf0b03049c44a52be6912dc0cf60497235d826e48692469322c5c0cf80cfb02c921ae41b4c0bcb49d602eb82c0c2f2938de86d146d32121019ec0cfb06a781ab81aec0d260497abd3d184e061a03c82b5e809388a371d8509620761a094a4bdc8ec0d5e9c096b03cb21c71143c06f21d198f27823b03ca90b9295d21bcc8de7071d0ec0d08ec0f2a42e4a53c824e225292f722f4e04b581e59143c0f2743288157009cc29ae0ac08a2e4e4f05e65d750eb20179485944593a18d10bf8eb6a080085e64575815d82c9415810bcc8cba5d6401651164e8636431a228ac0bf83ada05e5ae84d0b420cdb0f370692820021b450da48da657ab033d80cf80cfb033d01ae41a4c092f57a5010682c0c1b4519ec0d76162f3ac64617030a9314c1799197485944593a182875748cea0318236ed19ec06910368ba138200217991794a4cd0e37a1b4517b68429067b015f891841af91afc8cfb033f036981a4ee9fe0802a4a20a9a859dd1c36870e470f21bc81bce0dea037881be40e120e571d4a0209908c809ce046ba563822fc8502227104d63991096a12950400420a010585a5433d97cd475c5d454266c4ff4147052dc1730b9242d680c34e84a0dc086e246e3233d819f6067e034a034981b4e3a1317952f4b742705d9178f06944695a33d819f60691067d04de8497c25290ab215a20dc086e2467b033ec0cf40694069304de916c431a90dc0ba540dc5049c449dafac837e254e90de407342d4505cc6ec9040044d3a6070e80c105022cc17990fd010ef49280bdb824e22eb8175e1c7245dd894a867b033ec0cf4137a5f450de64ba00deb8b26ae8451ad4984a3ae30cbb53d42323c19ac8abb02ba21490533c1005179c8705470721bc81bd40e1b037a039ac547427be179c89ef44f724c8909b004e923030e1b2c510cba5d0c21978491e9e5d299305605d09a14e014ec8fae1974a48f1223a33290c48062e5f8d06d146d3a33d80cfc0dc6031b2911c63741799458c0bca51fd9372865d28c89271c1d1b553c9eee92bf049c8277012711974b2de42e10e7f909480545075583b981e5e079903ef03efc0fc4066006630cb11626a8536623f056059ca0e7b1173c0ebf077d01e881f7c0ff707fd843bd61e0933442a2014e814de0f9658108fa79b6281fe00ac08f3f1cd6214d80a78053a0537b9b39ceda1c050e0486f206f3838b86bf2871a2c710499449ba245c1234257742208dff90de28deb455301bc80dec0719038c1637865da5ff109328c8e0380a1c11314c86f206f7832bc1c5c071c03a0039fc5eda63622a0e12c32a1305e649bb8cba8906a16b9bbb41c711c7486f206f3839e9b5841e311f7604c507fb01fe41f4c98010f950400424e21799197493341b938db3c1294896a03dd2e5b07304396a1cc321978726605e4425c8657919f60cfa034701a840d7c06c6036401b280dac0dcf03748279909e49977460d013900818883608178fdf9490a2eec0bc885b072ab056042f3232e972f81911432f37fc820021799179e1fa4467b019e80d80059e1ca4a15810bc239331490a2ad8727c062e0c6d0b1f07e7b92a8200212710bcc85c41caa817911776096e025c8a4856e1236e70caf2279909e4892a467d8106419f4068e036b1c0582b0217990bc239331490a541c156c063646372dc243dea8bfa13cd05e449b92cc990c4c0cfb112a21a8413cc84f2441781390206417990dc086e24d1ba33d819f6062e06ef01a8419dc860c09e505605c980cba82a21718832f0336c19bc2fb308ef0c6e9651859c851b0dfb5167e0fbb02b023aec70968ef603fc83fd86e360f7f5c7ca2238087c08860be62235808d4059903c62dff90de28de646f725c910aa806f206f3837bc0ae20542053f81c201c8c0e76073d01c001cbe0e6e07d321240155e04861b9c2db9c176e092a447504b48200a24e97098078c5b7e8e284716804ac445b8155071a486f2037881cd00e80104408ec8e3740b388e4743922379c1bd406f90384837ec70d215ca2b1d040145e7216100b0a0bee441321818193e04640c88a19c8ae2410050df006fc0384039181cec0e7a0ac721190718a859808222e1a4e6541005179c863202ce216100b0a082646f725c911bde057102a1039b833a68bee43162327cadcc2f390e0a8e0e4707a1bc81bd40def0723039ac1d0c104408ec816710b080bee43030327c322286722b71093a42b022f391634058c059702ca8710e37fe425625f055aa6845a0382a3839155e04860379037a86dce06f80735824a917dc88ea04db84228200a2f39116e05541c2f21bc80df007080723039d81cf40e871c34820991bcc8dee4b922379c1bde057102a1029fc0e000e5f07370124017dcb738432402edd3aec1204084484b444cd8175013cc85e4469fa1a8519ec0cfb664d040145e721bc40e680740041322fb923b2048104db81920084486f946fb2379c0dec0e7b072dadf48262b786877b01fe41fec371b07bfa10056dfa38291c17a2c68706a88b7023721bf11bf686f206f501bc40e680724041324110927c24e96ffc84ac42c281c150de4dfda700a84641c02011b9116e045a6ffd0bce4447010f8110c17cc5bff21bc51bcc86f446f7222dc0aa806f206f3837a81bde0e46073b039e81d0e0700072f81d081cdc11d9082209db50a840a7f02480dce12bd20c8e05db89d745f741bf046d4236d0df88dfb4379037a80e68072439b90401480b093a855b02eec345a0bdb4d2a84a4c6d541005127486fc0723011b9166c88b7022d02c6880b410051274b7d24239011d009500efe03c081de50b5c37d402c1015816fac37da42a1029fc1dbcb76a0ee10bce53b985e3c45d4afa218760c375d7105c41a1f076687fb01fe40802893a5bd6222681136089e025501d710b5c05821bdc0dee811b48dfa46fda379c1bd4072803920b6840b34858c5d410ae702b837b6861d830dd75042f392f1e277302cd2163017dc864816d0a197127d41ca212748cbb5bc421524152e07dc445d016b80b04378b1bcca5f310de286f20713039180a0a859a462b37899536241f91c8e8e4a4573815c01bce06f60713839f80a0a8cb7462b0327d743430ec186eba1a0b18ba1a6edc84916f0505446f0905ae6f01093a5b7718b182d8089c43fa4ddd8241a92d14382a38390de40dea072301bd01cd6ddbe0df88dfb4379037a80de20734039204110ac2c16c06eb837640fe92773592f0aaf1b848279909e484d102681223845d0a9450b5c3704082224b440e6891a308dd093a421f022182f9886f146f321bd11bdc86f206f3837a81bde0e46073b039e81d0e0700072f838380e840e6e0256253c40aa811d9082205c910a840a7f02480dcc119aedce20b0405ae05db02cf82d442f390c6417cb432402fb933a695e942d7062c865daa4850ce40bbb066b2541c191c0bb71b780c6e865d2d7a825e289e6467b0267c0dc01fa4031b231b920660c4e6de5056042ac8dc4052429a2d062f818d90dc09a37467b0138918b432e90cbc195e4c88a33ec09c406a109e50d3f4350a33d819f6332642950705470721bc81bd40e46073584111536415c00ae412d14262038391bd406f4073585f3020882cc22f831c724675993c862306718587042288222bed91cd6847e2d8507c444cf82678911c15810d22869246932349d19ec067c067d819f80cf40daa034e01ac80d6c06e20caf01a880ad0863644f325bc82c264312099c35ea13cd0694434b233d819fe06e006ed018d9674c31ba146c08b7140d049c42b0224ec12b43480429b0158814f4053c029d029bc0b60dab60e0a8e0e4707a1bc81bd40def073d039ac1d0cdaba1cd407410822253a849d232ed6bbeb5ea1b110da650ba20ba603b003bec1e8c0fd6078da3e5d0c940480026282dd90e58b6781cb5369743b4b5b1849d2da3d09500efe03c083b790ee0afe70ecd36871b452d8811f8e36880f8d0f1f03c321929b42c1f646c401e2a12748cbb5b3a21524152c075603c421f19090004c50527a1c650e3486f206f381bc40e04c58a6c40078e03a481e191e1cb63f4483010010802893a43288c32c171e8b1f1b26a1bc81cf4065a465b215b015bc0ae608ecabed029fe0742425625e651bd409bf037a013c5104c899e0423027580818878549aa867a8200210050de22e104413226fc108c09d60278a1e15133c12c74206261283704100512748bce465da194461960b8f458f8c3690de407050391039780e802e10425624764137e091e032d213c51cf6899b06f381c680a528aa7066b22ef9af6c1b256bd01b2a12748bce465dad82917d60c76063b831e81d940bdf05f303e6d0facb08a02400d5610de40705038e012b1157409160a6935e31b03a1fb18124d2281274b5f107d501f11090004c51afca1bc80e0204994c64a245c202a95de197686f103a00d31d4aee24f745538572cb1142f396bdc8bde690d06516aa705c143090217c58f434fd0d428cf6067d836a80dd406e22555359503250731d1f1ed6626a8035d51ad88d7181e1c8f9e03eb03a9c0f88864a69af0401449d211c811cc08e7076f21d990ed8855203250293d0e348de703810131424cc24e91976b5b11adf215240a940a96183d07888200a24e9179cb5b0457781d641f1e878a432501200697a872c58078e5a980e8f069ad7078c862bb49485e7232ed6b348c76063b831e81d940bdf05f303e6d1ef4b08a02a901200149eb558438d21bc81bce07026a9735945aca81928191c07cc69f5064a0ea5348a03288d61c0f6887cc0b110c2286a96b4f503790d2e11cf40ae60cb50401449d22f391976b55343108188817bc05f207bbac228090005521aac21bc80de207051aa5a12b10e048704455d024581bce0def13d6a1c681cfe09bf0294a1969133604da0573013c5104cb4ff069fa1a8510b407c2467b033ec4f64945546d302ee89e2418c80e020739073d0d464e5e4c2282c44354b4379039e80cb48ade048db5148200a24e90de20705038e0bdc509588aba048b029ad3972d4020802893a45e7232ed0ba20ba603b003bec1e8c0fd603fe03ff81e368f9743ea23dd90c940552024002dd90e588e5a439721bc81bce0def037881c700e680e7b071b814a5136c04da05f7220990ca0048c0276319a849d21265126e8916080a931d8200a5888611409364e5c8d40d0de40e7a032d215b015cc11d94a7f81d0914d68dea042b982d8200a1bc45c208857104d04014378838ac104c89d6144d34f35a7aa5cad1c1c9ccb447f21e44c0cb4bf849d21944123618e61a70012b11574188a5a73a1bc81c5c0a3b47730701039c839e839722f2d1a6fa2b7865bcbc7111fc10055e5a0aba141a032dd104c8ae6042b9806849d23da90f88855202400d31d0de40701038c8293d0a3c8e2f46f5038380958972b396d093a4382838b80958972b028f0245c2fd2293e43a21598396b040145e7215e81f1e848016ef093a4b110c22869488e7a439f21bc81bd40705071701c700e8007200256247641574091602ba214d10aa428ee12748cb6432d2bc700ad80ade08eca12b129fe0742448b037a80932853447178120051dc32ed23b2150d19ad0458096505e6431422f6d22a236da1ef4ae0f4293093a425501d881d94bfb2179c85f260ad0e6e48a2237bc1bdc95de09388560465d24cd0399c341642488d1a80bc885d6025881760175e33d61490a18d919d6062e02b4264f11ad69d533f95049c42b021799197485e11a192197819d40ce7033b018d90dc086e143712371919ec067c067d819f80cf406c506d504bc40d380d8f06e501a840d7c06ca0374835b816be09e64279215a1153604ae1a1b22e1c688085fe05fd8b6e8c148321c5b7410051274847203bca1db11dde8544051b232c82f32cf8867ba9fd1171f05e65490a7e693f488cf6033d01a501ace06ce03750d0840c6c8c16027921a8519f606b6673306e14371237190cf80cfb033f034bc0d420d6e04f32d054279416c1a09415811974b3ec19950560465d2cebd19f60cfa0348034981a740d3e03508356c0d7406be036501b581b9606e904f3213c9378033d1063721b810dc28dc6467b019f00cfc069406b381ba825e20d2f06b70cf580bc8b3eb432f01540fa4c15810bcc8cba46652339c0cec0568454d8cf81194e8bfb0c8b33dd4fe88bcc85c7c179917b69829060d0271c164c2ad0171f049c42f0812c40bb00baf55c90400424e2179919748bfa05eda18303f488c16027101390138e0cf6031b210310d280d47036004bc40dc2882f041b010640cf80d2f06c3836dc67668cdb02589b4b82b0212c90aa027900c5106b606cf81b881bae063646372cbf8674c8cf6673305e6465d234fc3f4809e645fd0ce6d0cbc0ceb067506954f7ac32e93ec2332a672e277b0bc9049c42b029df465d410010938856042f321318131e04c80264813281d2e076803cc03cd80f4007a107a383d2c100e080e02f482f5c09e28d3f435021a850d448d46467b019f019f6067e067f834381a3c0694034c81ab81aec06ea03428346c0d4c0d5a035c81b301b6e0dca068b01ad81b4c06e206cb035fc0c6c8c6e59878cd200f04853c02e20171866aa893b5f71049c465d225296674b3261975824980bc88cdb0665233ac18be04620975049c42b0212440a88332304a52ccc011ee04c5199d214e814de0f2a4c008796865d2cc980bc88cdb02eca3329190c1033067582918c06c1581170c079c584303ca90a74332602f2216c80b62291a09389372425c995e824e215811974893b198a22e180bac079c42f22c21819d40f2a4665214e808f458ea6620079c597c81604c1742c7c5c7c12710ac08cba453d02e38170e05c503c121e7165f0893b197c8cbf80c50865e02ec07294caf4158119748c4e054f04d2866542ebd780412711974894a59758cbb41e7686260c8f24dc819d60c5f49c30b3f02c132e7824e211a14eb8a2df3079056042330852c115e0792427f231380ac213724273040042f32cb31131e04c8079781e8009e2b03a633108bb439b06d103703149834a234ad19ec0cfb037001b598a54c3b0658c853602a20c3c06588c42e63c405c9657d0560465d21980198c0f0f429e313599272cadd173c07a207df01fa81ff6c7566562854503cc83ebc0fbc07e26289093a42b022f391976b10b429d029bc651a85d205d303d181fac07fc07ff03e5d0fa88651048d82dfd1cbc8e5f439821bc81bce0def0380839e81cd40e3b098d22b9c15ae065a529a229ad0c92635208028bce43190c9cd0824099704cd01e680f480f4e02f882f9c1e568f2e591e0194412360a6a438e238e90de40de7039c839e80e8206204a75093a465dac98863be854a054b01f191f3cb07343288246c0e3886f20380839e826348ae72c770bce465da2fac18ec0c77033503b2817cc0f9b43eb2c8f06114091b098d2381d0e0886f606f781ce81cfe730a0ac0b0f019200c90c648c31df43f10c8f478fc15810f32323d1e0d056042a28c8f43c4415810fbc0f1b429e310b849d215811976b22845cf01748174c076007a301f780ff80ffe1885a29bc0fa88651048d82dfd1cbcb1eb1cbf056045e7232ed642885f6063b031dc0c780c7a033503b280fc40ffb18450c42d0a740a6f07cda1f591236c2460802856045e72c7f5132e099a03a601e640f3407a203d20c42d0a740a6f0795a3cb90ca2091b0535238e91bce07060b959801849d215811976b1d542a281528152c075607df01f8062168a6f07cf2194412363073438e238e90de40de70380839e81bcc0e6a098e84110284c24da1dcc0efa11dab10b82b02c7551f5e07ea03f60c42d0a78053a05378c0903c5415816232b1bb475f83fdc21de86d146d32369d26688cf6067d819f80a740a6f06d501a840d7c0dc607cb23e9d0c6cb14203f82165162c22c9e0ac0b1441885a14e814de318e58cc0c6c85fd879ae179c876205ef017c81f5487cc4325012000ca2091b1829ac228154c04994c0ba1c050e08899b0379037bc09e2871c073f826fc0cb4856c14d70cba469fa1a8519ec0cfb06d301b8817968bca539b0c6e98aca1b891b8c94c9467d819f80ba806be06d382f291774315a42ca22c9d15ec058918bda1d8862da1f325fd8316d0e63a1944123604c502e0a39791cbe86f206f381c041bcc2577126d064a0240016f10e588e5a43790379c0de20705038105cac4aee24de080085e648922182808540bdb42ff04f183f92fef865d218d918dcb14d46d521b59499a8cf6067d833a80da20dd727bb05b018a501fc98a2cc51c1796b106179506d14c99b108875b3027875583efd8944c4dc263a2575482221cd11cd686f206f501c041c1c172b5ee30dee4b8aa53c82f3259351ad486b646b7233d819f6067e06d50651c0d420dc60fd08bdb8f3581f69623e164d46b521ad919ec0cfb033d2fa782b0214e814de07c5581087ce95dd910682b02c3c0621c8f0f429e059351ad486b6467b033ec0cf4be8a0ac0b10b429e078c899a02f2d62062f2a0bccafdb60cb0cba46372336d1e3c32e945b6292157dd1372987b816f10904090602562b841104c88575a49040145e7216100b0a0bee441321638b1b415811e3490ef429e1334824e215811276093f0250025685f828536029e014e814de23b502e48c0e861641e320e680740082211ea849d21c641cf4065a465b215b015bc0ae6178e053fc0a5284ac44cd85e65137e13c60802893a4573815b80cb48e7a473da1bc81bce06f10382839785c20871a0256226fc123c09760278a17051336085f4fab065a465b219e4bf2424e91976b0a342e881748174c07d447cba194412360b7f4325012001cbc9ddc16ed0bce465dac20d17d605f6063b031dc0c780c7a033503b281f3687d658450c210610e091b07f3a1200093287014920a1bc816340e5e0b810ae70b95a527c32d4c1b82f345c603cd295d60bac908e12748cbb42d80c07460e2854902a502a581f3c87c6432501200149e8719437901c700ca2091b0a6905e6582e0c07d60c886d146d3abf6c19ec067e06d501ba81b8c229817b705e645e5a2f290bb023c74a7c2c02d179ebf7e179c85f403b102f780be40faa43e6219280900093a431901944123618e6024ca1c051c0e8704437901bd81bde0705071701c704f5a873a073f812b1137e0cb65781213c50c408ade30310d3f4350a33d819f606ea06d301b884f0818da2e54048012baa41110e688e6b4379037a80e020e0e0b9589378f3581f2160421f460eb207d047c7a246c31cc60065fd82ff15fd50401449d22f39132c099a03a601e681e5c8f2b4325012000a508719438d21bc81bce070503812faa97e3218b80c6c86e14371253250cf80cfb05d7817580d7206a1035f0bf985fec879a07a301e901e9c0f2e57f38f2b87fb01fe45fde87d907eb01f415fce3e3e0ff00fbb17f523a9d5fce1d4a3cd607c843e8a1314c00c10010bcc85944593a16051834083609e32fdb05e5a2f290bacbf520bcc8da646d3a33ec0cfc06be06e323a3820021799478e86e04371233d819f60d76035081af80b288b2742ff0542c58bc179944fc0bdb431b248386d5432e926680bcb45e5217604646a921467b033a8883c256808ccbcca2088888e226506515e39056042ab0158438d606364e4d0c6e8b9598c184ad2f328c6090448b95812b1122c12660d4206be04f3213c93aea100208008d260350824bd125c89e6427921064bf5c12710d2206d1264f046604ad2e07834a233d81a7e09e64e4004f2832e232dd0c9c14022bf118c12d45070148b52f868c608505c4a408bce4380a381d0e089671437901bd81bde0740070f839fc23b209ef44f728af465bc100523f22f3a08008426162f0400420b05818d8c04019145040085cb094f12ba42aec66b424e9197686f1437a237b90de40dea06f7838f81cf40e0e03a1039b8095892d108ec85a881574065942ba23278154e335a0da28da6467b033ec0cf40694069322d8858b8b27824e212e4096c71be23c210020800892e42ca210a4bf2c38391bd406f4073589620c0ec2f3915ce12d14382a1c191c1c86f206f3837a81cf40e6b0b51032dd44f0a2e00cb92e07461381fe9797416b977bcbc047efc2f39197686320300032380c408c1f060f05e651c748e3b46f3837bc0e820730066b22ef82e0c2f39197686320382a1c191c1c8e0f43790379c1bd40def039c839e81c740e2f0743047640cb4864a03000323814760620466b2307c1576299e14feb84a1e7cbb9e1a7e86a1467b033ec0d9c0da60371017914ef618da08028a3704478449d0e688e6b473721bc81bd40def037e038381bdc12d102372416d70a417240ac0aee0429e2ee1861f8ed6861f8e9b861f8f5e861f830dc18762ed61ebd0401451b011b911b6845a0463882694678a17426f4133409d38b8385d0c2ecb07f501d700ef2b93612748bce465da16b85d702eb942e882e9c1e8c0fd603fe03ff81eec8bee42c1022e80e6893670b512ea05ce30401449d22f390820041102390239808e80efe03c082fb90b040734473521bc81bce072c072f8abed16ee85d4032b0179117742dfe0802893a45e722078103e089a044d811380ec40eca040d03a7917dc8a36039a21bc80df80e1607130236925b2ae6a42b80315c137c864a2d43093a45e7232ed0a920a9703cd01f640fc00fc703db21f7117dc8a36045d01cd10de40e2605032141513360c4625332e6f07e7ae3d821f02218165e0fcf079fae6382b0228192596854c02b483118578431ba0802893a45e7232ed104c8de6437a237b91bce0dea06f78397c1c1c0e6e02562b93d18ee063c02df212f02e042f390ff22fba179c87e607f703fac0f3c2e3d45f724600be6416b8166c8e46439221bc81bd4070506fd94e8879f8b84d0b5c2e38451b07ba87fb0100512748bce43fc82fb90e688e6b47372b88d0de40dea06f782cac160e06fc0723038381bdc1b4e482b88268200a1cd11cd68e6e4379037a81bde06fc0723038381bdc0b36496882c6808dc88b6104d2e0e0fe90aba048f18d89517093a82c10fee85d78b2a40bc8aad002ef2644559561b3a5a528536056f815c00ae20ada16cfa10c00ca40a8702a1029fc0b922df31ebd0bce42c60165817dc8648092606588200215810bcc8cba56eca17b00c700639031d03e691f568476054d814890d588d5a467b019f00cf40d1e035701a480d400d6b0bad09d642b4415810bccad76099a0a33c50ba2dbe07e501fc41d6c0eef07f389d800fa293a716548af900c6c8c6e5658817910bb029214f7aa156017f4193e4273043e044301fe01f76040145e723f3c1dec0ebb07fb03cfc0ff20fa644132b5190de28dee42d7016080de40def072303a1c1cdc059a42c602fb90c9027ba2f9708ba062b05a987efa1720080085e656be22e385b28898f026403d2854b4b63a0bcc8cba5668218e00c7206615a33040042b021799131e04ca0403820380f2085400795211d81536052046ad219f01a0c069203692a6496a10b5dd6bc42a1c3c842a1c3d842a1c7af4b5650800856042f32263c099004ca05eb8150814fe0f2a43cb22a6c2fa286ac46ad233d80cf806ae037301a801ad606d204efa15a10ab013bf064b82f2d124e297e519e285d09bd04cd01f9e2d52053f8fa6877b03eec1e7e07f802a10b52c54d8b51a0e488dea06fd840485a5a056043e521fd11536af6a0bcc8cba42f6018e00c72063a03b201e000f4c0fc607ed81ff8150e0542053f81ec91f348fab4bd481fd954d8858202d704e1d116c41fa0ac0abc34295014e00ff4b456091c0b1a13a4a16710b088a3608028bce4922227b9135c04d623ef0b8e032a25fc5304c1ba20b922cb7079f01fe408028bce5682a2bbc0af007d907e523f580fdc0f5a5651850842ce4b3f55a000f3a03f883ed966ac223c0f600f57572f0fbb03fc03cfc1fec0ef602b023f7d1d760f5e4a0b89dcc2f1e16e2051b8b25d2f2c09ee52ba02ebc1efe89bf03e522ab808ec0a9b02b4235a91ad68d6f467b019f019fe0d4706a781b381a5e06d402592b34c08ac515a569a2b971eb70c5f13bd84efc2f2432e9171c2cc54368aa9e419ec13bf0a7c036a80dd4140e54a70cba45c70ae99525ca9b10b5c0e46439221bc81bd4070506fd84b4408dc88b6270f0f3e14678a17426f4133416550fdf865d29ded19d406ce5490a7d8519ec7e921f76b29e175e2c120bc92c6503fc01fe41e7eb28a580232ee592c2c97472521bd81cfc2c9b07e7a77385e7232ed18ec0c77196d2a6c0fe90401424e21581179c8baf02f222ee85824925f4617836a91b5686d6467b019f019f60691069b834fc1b0c2bca46cf01b0412be04ae054d82a780bbc859e0495219c80b48848413cca2bd8104e0ff61636215e00af40b7e4bc5859c8200a58c845d42773160b016711d764e3e12748bce465da10f8588c85d102e902e980ec00efb07a303f580ff80ffe04a705f310de28de646f721bc81bce0def039601c001cbe0e6e024802df90b1805960aec8bee824e215811974ac0c45d7817915824925f4617836a91b568dae467b019f00cfc06800348834dc1a7e2bca468f835781aae056104af812b815360a9e02a8024a90a38292153cca339c4f2a8af603fc83cfc1f9e0bce465dab06118ec0c77076501e052c3c8ba855f88401449d211c808e889c21974abe40637218d90c4c0cea524307f90200a2f391976abf74577815e00fdc07e642d7016691c8c8e4a437901bd80e800e7e08ec832dd0cb8864e2a550401449d22f391d760ff615f325e3c08200472023a01de545d4277302d7016080b34abc016ef0ff6079fa76d820021b8919f606a102792583d138e09c60d1ba1348206415810bcc8cba45d78179157948cf606d50609524be065e02ac04e9c24169a2d04e38bdb82b0232e91ad40568433b0a4850c4caefe0b92aea21b8c9c6b23bb06482ae306e00637231ad24be91a74ef7063207f5216b854d8858207232391d0de40de7038281ca01cb40e7702d422d3d2bb214f118b50fb656cb0fbb03fc2ba5832f2a8482b0232e95486866103390197855460f3e15c4a14f014ec2b6555caa223c1ecc07b156612b9356d30dde497f0bce42fa02fa80ec40efe07d521ec50f988651051baa3695ae21b451b4e86d4467b019f819fe067a06d501ba81b8c0d6f0ac301581179c8cbb55b2aada50c42062203b103bf81f5487b149a20223c27b42a3243e1226fc0ab4182c462d295415b303d695a94a9015a941f451eb68f3a07e503ad81dde07f207f3850815a2c4c1456382b4145d78179117742b4043fc8a550508016320bc78ad31566095da09f6942087af29ee42dc422ea075d8a81453743e9a0ca214170ae4856c151f4acd00fa28f5b479d03f281d6c0eef03f903f9c284017240b7105e3d4dd4a5500ff22b2c444781e441eb40ed6074da76d959381eb90f220f5a13b9aa6c8b1905e3c548027b90b7109dcc45d42a05075d8a6e854d81f4a09388560542e84de855a005e442ea0257809620baf1574a33d80d580d6a037001b9041b20568431b231ad24be8c2f062301b591b5c8cfb033f0375c1aae278f14aa01fe557bc3aed3b6c100512748472023a22ec865da3e990f9486510325032d91cf48e7b43790379c0e800744066b247653d7434ec1b54125f09d38ab894282855655b70cba431b2ab6818be0ceb03170272c905c71ad0a0c1799197486364637233ac3deaa13945fd033ec0d425f9e0800849c42b0232e90cec0cea155b233d80d220d37069f835a80dc00568431b212b815360a9e092fa30bc12548dab53cca19f008040d1f09130400424e215811a3c0daa092f818d90dc48dc6467d819f81a4c06a106b7013c90ad084ae0495210a0244c10010ac085e645c7029ec550884c604c7813201d2e0768079b03d1c1e960807040701e590f38aa8b430c813c139e206a149240bca83c82a98c111e0bcb553582ebc54d83cee09388560465d2a9e417948bcb5191219d8096210ff49328568865d21b451b4c8da7467b033ec0cfc0daa03748371821fe0caa4673063682d713b987232392d0de40def037881cd00e20a8fa08784f0a0da28da6467b033ec1a3c0d07069301224087824ba0c3204f0469fa1a8519ec0cfb06d31d3a92478cca8367277b82d70160811740b3b483f24d987234158119748b8e053d853e01796a78042ec12bb83290a5500ff4a8de0802aa17179d040145e7228dc248889ee4274813a09f7c1fe551641928196c8e7a52548e7e849d227b91c3686f2038281c70bfd410050ac08bce4bc78a86d098c099704cd01d300ed20f2e43288a3381e568a7614a5a57693dcc1005179ca997550722bbc0af00fca43e8250840b3886510723254547254505c2dc42773117503aec540a142014fbaa6e83cb4100512748bce4239011d01dde877049f6828dc13dc84e905f7219200b082dde08028560465d25080537407d1451b8491113dca57404cd89de40f888476054d8a71c19948cd714ef8a76d451a8584026c8a4a42ce431ec53828a4748a806d2849d232ed196c94a20beb039e91cf6873e43790379c1bd4070503a001c780e4004ac48ec8335915560abf0ae906ea46eba33d819f606ac06ab14ca863d8323850128a4745dd01ab129ec1792179c86510bbf8a6c0196c8cb7432402b9817dc84e913dd0401449d22f391cf48e7b43790379c0e0a0e2e038e01c680958891e0bcca14d109d004e9051da209917dc864a12b52241809b80adb0a53056054c90a6391d2e298f1d370560479b03d690a78a52e0ac0941713b98a6205296853c1ebd0400424e224e90ac085e6465d232ed131e04c903b401e590f3886510be60a1c92efe0e7a439f21bc81bd40705071701c700e800720025624b4423b2091e0bcca14d11476a95745dd02ef819ac8cd70553833290ae886ea451b033d80f248d4b036882a7809fc84b00bc927ff4bc5214453d9424e9179c8cbb463b031dc18f40eca03c089f503eb41005127485e014650a3640b6027cd1497211c808e80efe076b23bbd1dbc877051750a1740c94065109bd02ddd16ec8cb65490a16081cf68cd706f381cc82ee43d7950ba137a099a01fe54944217c4134505c2f1e277311750a03c1f4c8ebb522b0cba466521ba91bae8cf6067d81b800dac125f0fd2031b9395671ca1274977f148801f212f98a1ea0802893a45e7232ed0c940cb6473d239ed0de40de7038281c280e18071c03a001c681cde0744025624764123c1799547489d2510be0612041322fb913b48b0f0483013700b7886054294a19c00adc280e428884be865da2ee8177c05e4466b217500bb013bf4553819c519ec0c46037009e7818dc8c2f38e5040145e72265c1334074c03b481e901e568f2e4328a8ce8ac393058bbf8192814ce96c4196d040142b022f39147c0476054d8a24c5172899704cd01d300ed207a40797219442efe272d14cf093a544401f451eb68fca075b03bbc0fe4065113f62a1742f1e177f02ec04de8266805e445dd0a1e412748bce465b232dd0c900ade057302b9c23b28bee4afc053fc0e8284ac46f3824782f328e5f030905c1865d24c150da286d2467b019f00d5406ea06ad028e82c88332a127485b0143101ea90f620ed6074d83d680ca228340bc789dcc2f98177f1439239e90de40705071701c7009588a3b292f093a45e7232d9196e864808eca2fb92bf0074142c6012b11bce059c448f0397c16de17024fd88cd702ec0a13526f4867a467ba33e919fc8cf6033e033ec19fe0d6a036881b801b3c0d2b06eb836bc24be9e260802893a499a0179117742840141b2239808e80efe03b82194450702dfe08028bce42bc015e80fd807d04328816f91cbca72b1cbf0ebb03fca823849d21bc51bcc86f446f5a1bc81bce0dea037b039e81c740e0e038c032dd09588a3b02b614978bc789dcc282e280f140d21bc81cf40cb64be62809849d232ed0e0a0e2e038e01d0009588a3b066b22afc292e3e9a0ca23e9a196c8e7a437901d0023b2863e179c8648114682fb90b18172742ce237bc16de07300b7d093a45e7219442ef4178a4379039e8196c8cb74324047652bf00bee43a0a12b10b180de7048f0397c2e0c158119748cca43752375d19ec0cfb069f81ab01ad406e4067d035580ad0937a051d09d6d0a4484d1190d092a452b856883f8a30fc3d849eec294c32d91cf486f2038281c7009588aba292f0401449d22f390af0057a03ac81dd81f1e87d0432501944196c8e7a437901c141cbc04ac448f05c0848308268314950d8200a2f39132c09970797258a427b41af82ca424e90e0a070a025f04ac85538671849d21c140e3804ac455d0a6b870da387d0de406f603a0039f823b21966149c9624196d13670de305e64635a303863746098370427d8503c1001081889aa021409df820021008106e848944ef052e82cf05a482b0232e919948c8602ac028e8291431b90c6ca0de53bd82ebc2f2432e917968bca42ec134585c7043fc491e8c8a0962134a277f0cba467505de93bb056083b52505cb97414e014ec1f1227d03c1e1c8c8e4a437901bd80e800e7e45c914172f990400424e2158119748561066f033290bb28bbb13a3225ac4eac24aa4b6a2737430d0fdf8315067185ad88cf84efa4dcc29046d78081884d013bf2752451f823bc30c2277e0800847c42a8a100808320c4f0afca11890a1431ae196c85c14abe8e7a82002158119748568425d23378090a04860665210310c9816f206772277d2580272e4ccc97da19b64dca093888cf42342901509605f6e12d608be116c892b838e238e90de40de7073d01d048f649ae84dcc27014368a1b491b4c8da7467b019f019f6067e033d035d81b540d1b069301af81a2e08cf423429c184e208f2f2fbf0400424e215811294a60504b5871bd12568a760417047c820021271127e26d74407240582002127117948bcb537ca24fc4dae880e4bcb049c465d29bc51e5e0946066305f7d304836ae0938894a425c0233d0d12868a468b233d80cf80cfb068f26c8834a234a919ec067c03448365c0da206e006cf0233d08d08bca45e5a8b7c47fe31ae0938893b136382f29179684b0023421a250d148d16467b019f019f60d1e034a035d9335412710ac086d146d32369d19ec0cfb033f034781a4c0d1702342256cbecc10010938856042f3299c1131e04c8026483cbc100e080e134121b450da48da646d3a33d80cf80cfb033f034780d2806ae06bb01b980dd40dde034281a981a4c06be068b8233d08d0a695449d823b8becc12710ac08cba44a525ee40970096f04b58193038de8b1702b20164915ee04595252827f919948c6619dd049c465d22f29260a13ac467b01a24119e84b804a5234a9312a867c0675019d81a1e06a8028608c6824e232e94bca89460663047a0befc346c0d720d26035f26139330a1e981f8c0fff12f587b2932e23a581d54076112f58e9a932ba13180f300f4712f58790932781fc81e740fb613158f5b85e3a15a119bc17660ac08b5a0617030a80b8c25e9131fa3b3c0ee4077e03b5292cd0a6c0a7612c4294f03b7415814c50a62f42a281e641f5c0fbf0befa9621150e0daa529e033d80f8a8d6a053b164d9314a3cdc0fb00fd712c422a1cb6d49894befc3d580f58259146d5236ad0daca4cd467b019f019f60d1a034881ae01af406d1068f835dc1a560dd705e5a97e40800849c42b02981512760baf04af04f09125685380244a1008085205810b250400424e215811294896e0497224ad14ec047c420101068162e164a09388cba4982935692f783d5c0f620f0743c881510282e95de088c0f0603c701e204b108a87282f07e803f8243bd24a05f7e0800849c465d24f592fbe8daa46d5a1b591b5e9300067b019f019f60cff03448365c0da20db60370036780dbc0d2b067f011a14b7e893b025c022f8117e0bca42f221031170c22df0b918176518d6865e0c61049c465d22529096008a702f228ffc0bbc8c6b432f062882b0225fc098004c112c7896684b588f1e422307b2824e296941eac0f5f074d01da826f296464b4425a142230ecb8223074892cc21b5919f60d2b022303c3c1e344ade0f2084460f05040052c8a4fa12fbe840404078439c3c4c3d6d0f585f7e185e0c2b030d03f980eb4079c077721e38be98401865b239e90de406f12f990bab486b093a42f0257b82a9026ac527424b92784096e1295058802dca2ddd12ce17722fbc10062e56944a4aae2f3a08028bce52b5094dd23b2867903a0255340de40e1b49cb040145e7239e949f639fa179c8ae702b905cad0e0a8e0e4379037a81c360e7a0735827bd13dc8cb7515e865c92a622b9c2e56870547072383d0de40dea06f7839e81cd694164a3e11d9128609458179c8701073d094490cb88e0e4707a1924191e0dea06f7839acc31c1bd12436943223b294ce0cb8949f2e57065c5165253486f7082692820bce865da32dd0cb8864e06478cd68c608505c4a4087014382259c50de40def03a0039fc23b20cb743270327ca01c6268200c1d010e848e864379037a81bde0701037a0383d28941bc80e0a073412718100512748936449ba23f811f64da2179c86f146f721bc81bde0e7a073708de832e432dd0cb88c9f3127040145e7293d849ee87014703a1bc80dec0734070fa4e58bf1840185e721bc51bdc86f206f781c041c360e7a0737024dd13de84d8052582fb9193e32da27d0088e1eb709ef48fc89ee8382237bd1be432e919cc0462029719a98200a24e9179c8aef02bc01d640eec0fca43f323d690b388a3702d7041f91c8c845c24330daa436b233d819f606d1069594d6877f03b792c1c8701438221bc81bde073446f905e6460713db829f056882f3217e017ec27fa080085e644c781324100e453e189c337e0800849c42f322058102e08df023802f6d092c94941b5506f2037b01bc41c3e4c8a189c59da0b9c3c1e0b9c3b2e0df88dfb4379037a80de20734070f179686eba2bc86238190466fc5804ab1432ed1c368e1e4379037a80e80072008ec989282f3232e918dc8636466d8311c0cd80bcb45eda36990c120cfb4877246d123da1b811b8c94c9467b019f8175e8aca19748c6e431b2189044fc862e066521ba91bae8cf6067d81b900dd006d622390cba432f0189829b831ba093885e6465d21b891b8c94c94a7c233ec0cfc0cda03748369c194c8bca464d212e018bc060c0a1d049c465d2365c0da206e005e5a2f2918dc8636466d833a80bb28cca449d860906eb417283a4c179919748daa037508af125540cca46d3279c119cc0cfb05fb81ba465341b811b8c8cf6033f0369c9d6417991974a2c605e5290b89d642e6c0b983c5a19ec0d7a037001651164e8636457d8182819d471ca172e0b961e2d0bcb4a6481b450da48da64637218d919ec067c067d81b141b5406ea035c8363c0d7c0b5f0200217991974910611f982f6d0c5c0cca4313019b00b688b6b420d0aff82002127108a0095b020622138495c127119748cea025c05de867b035e80dc00b2742ca218d90c140afb44fd05e642fe02fdc2da41001125684ba423e210082314100109388cba51eba197819b605d8063721b850dc494f8433e033ec12dc0d1b069301af812568594420d047c820021271478e86e04371233d819f60d1e09b9234980d7c093b04af02c9d125684290913049c465d218d945120cea066521ba91bac8cf6033e0365c1b3c05d9449d85de865da1c700e80122a0a690401449d210400822047204730239c08e8094f0254012a41dfc0781040d88d54179685d402e4a3a182ca217f063741581471a8a76029e03b791daca3954b5121cd10de4072c03250b7691c781928471c8a4f48eca557838cc2b780c9458d60ecca3710262812650e028702438221bc81bce0def039a0385c0e34237811ab88df076f48ac44f7c2f392ce28c8f0324986382b025a881dac9097029d03b790c9414a2098a04994380a1c090e0886f206f3837bc0e68071a11b0215812d440ed6429d03b790aa489ba179ca357076f21548149e852644db02fb9191e5c9e0ac08a6e45dd05e64368a36991b4e932e067b033ec0cfc076c46d501ba80d7c0dc60637218d946788626062381de517b68c5e114c03b6d1dde8a2f465f05e6465d2332918be062e076da89f9145e062402fe01de50b280eef42e488ca80ecc88ba02629b6382b0229d80a780ede476b21548187e8c420dd475160bcc9d3a467b01b800dd00c6e431b232ad19548bf70304a27e83050b2782b0232e90dd4145542ad0cca84d5852682b022f390a700a76029e01dc11dbc8ed644d5814990e32871a471b21bc81bce0dea038881cd00e80070e071f839ec0e2811d90922227a909d204e605f7227d80c920a06432ca11a5176c62983b8414c82ba416e90b041de60e588e5a43790379c0e800e7b08ec832dd0cb88648451b0c07451b049c465d212c0168c8a2e1974865e3cbb082e0819049c499e9340824e232e917968bca45d58175826e48cf6034481b80119ea2c90c6d0c8f2a9b04b80675062544a541b451b4c8da7467b033ec0cfc0daa035f037188844301cafd432e917969346179506e046e32532519ec067e05d5817581b4e4ea209b004e917dd0400424e24c00454212aa43752375d1bb48cf6067d833fc0d120cfa034b12f58200212710dc08dc7467b033fc0cf406942603108d164f05e6465d231b90c6c862e030503329164e8cdb035f249205e5c2f392f1e55ca19b6176610dc4f220bcc8cba4637218d929aa0626113f218b80c140cca4c9997ef82f3232e917b69c7246d5233a8a4942f390e1c0e7b04f521971196e86112a4704ee44950ede43250b7783250a4f8200a15102e4817de43b70624031312a48200217990dc086e2467b033ec0cf40daa035081af83ae204f24fe882f6d09c80c1a020622be8817c5f9c206459e0637431b92cb82d2a0800849c4aa8059ad08d0972304539252859f8172843b48c27030d01864185e0c2b03fc81315119c88d824e41c151c1c8e0f4379037a81bde0e7a073583a190efc12e0117e1cd90bc9222b4200a24e90820047204730151030d812660ac085e6465d287bc441221e403ed01f900fe00bdb42a205c4d1b548dab436b210c019ec067c067d84cd01ad406c906cb836781bae0b8f05e5a2f292b12a1dd02eca33a83c400cde0ad1049c42b02179919748799079b81e8817b68daa436b233d819f60d6a03648365c0da20d2b06eb82e3c17968bca50ee8176512948cde025c856882b02179912fe04c010f1a87910f320f3703d102f6d26f04ade43a2876e0bcc87e4084d24de05edc2f390a8861c22af085d841b7054431631e9547f78843d0b04212a10e2a3bac1e6e852e08606bf60a885caa18360c1f144f061017dd0554023f21c6865d233290c5086ea467b0db685db04b48200a2f394358897e095ba1a5119ec0d3f036881b8018dc8c4610c1210c04364214b44cb01330146c861a0802893a423901510146c08ba36c70401449d2866508200472047303bf8111c868e208861b20a88049a4380a381d0de406f6039a039280b5c10441677217d467b034fc0da206e00637231184304843010c6214b865da1d000e8a576e08028bce44cb01330146c04c5045d048350a0893e11bf505e64fd2027993f340bfa3d57040145e721a500dd4214b44cb0265c099807a4024e224e90ac08cba451b013141174088e0906a851d0df88dfa46fda463d0ce406f206f3837a812d40abf0665238ac1c4e0e0604a5215400a088a06462302b6818dc893646e32245812ee067e0797214481adc079445570568844721498caf2139851b01314ebdc32ed146c120d5098a1bf118ae84ae0938856046e32541d0cfc0d6e06d3883482b4412710ac086b606cd036980ad085e4425885d9865da28d8241a9de3437e217680de45916093885e6465d21518151e0ee603cc83eb8127e06600ebf059351ad48d6b4bfca33d80cf80daa0bd5a2fdc146c04c5045d063b00f8a848002a09b63824e21799179c8cba4ffd882011f9c20d10637218d91fbe84390e76075c50cf48cf7467d233d80cf80cfb068d01ab01ad40db606cf034ac1bae20de42a302a3c1dcc079907df824fc0cc0164d447b818a112fc05440c6082fbc17ee18c945f721488193e07c543251622865d24adc40d00cba4665212710ac08cba4675833a80ad09509425885e48200210050dc086e14371233d80cf80cfb033d01aa81b5406ea06ad01b600d4206ca0374875c40fb40f3a0777828d8098a08ba1042082991336082b02062211841500826447f82c38084486f8437ca1bc81bce070506fd14ec8378a548437a410010bcc84f04bf38103110540416104aa820817b689c7051d01f452c740a7e03e42120049bc179919748cca5046a822017b698c944e3a08985c7a329d31928c96053f07d185c7a1900319285410f9107014a888e06862384f145ff410010bcc8cba5032a2bac0aec0fae02f401f91205e8d7a46bda1af919ec067c067d81a500d9c0db706d301b88256e0c6e43142197819b61f3432bd05e6465d24cd040580c6e431b28145179e1fa4460b033d809e48694036701a810cf80db7031421980256e7f860938856042f3232e93f341eab45fd02fdc13cc8d3f4350233d80cf80d1e034a01ab80dcc0d5a036607f2912fc097f026002b1c159612b7484d22a3c1f7e0cc602e281484192e07c54bff8151030021f3a0ac086e043712371919ec0cfb033f019e80d2806a1035f035b813cc84f2500c225fc0980109a4f6f87f44d1bc5934402a1fdc1fbf040042f321818183404e404e381388081884d0041b040bc39b60f3a03e8a1f21098a08ba053f01200126e8701438121bc81bce073407139f3382002179908601ff30fdd21e641e6e1fee1e75040042f323b981dd60eef499a07f71179e1f9f0fd2233d80cf406ce0ff0a1b8919f606a1035f1ed482f3232e918dc86364fd61ef582f327e683d569d6b0fe8831b93f948bfa095ba2799394c1a520dc086e2467b033ec0cf406a1035f1ec2824e215810bcc8cba4637218d917f41cab44f3233a819d606a142f2233ec0bb286b62fe5040042f327eb515d6057607d702f580fc8902f46bd233d80d2812b735fb13343f2d0cdb0317030580bc884f24350a33ec3c40657a0bcc8d3f0370013c9182c18da0bcc92b74a4da1a51182c73120ac08cba432f01980fbfc10050ac08cba451b022e810f40441041321bc50de88dee4379037a81bde0e16071301c640e240e6e0f8da19780cc01f480fb0831b90dc086e14371233d80cf80cfb033d01a501a7606aa06b381b141b5406e603750346c1a5e069c06c781a840d7c06ca037484adc13cc84f24cbba1584df2c15810bcc8cba4623819b819b60bdb46d5236ad0dac8daf467b019f019f60cff0697034fc1ad406b40695833f813cc84f2495b86f242b4415810bcc8cba430307ccc18dc863643370336c182c04f2469fa1a8519ec0cfb034a01b380d6c12b702b4278802f2410010bcc8bce437021b8919ec0cfb033d01a840d7c09e642792266c183404e4020621340106c102f03e421fc80aa40bee462b0a0e8200217993dda1efe437021b8919ec0cfb033d01a840d7c09e642792266c3e001eab460d01390081884d0041b040bc0f90848002a9015040c9414a60bcc8bcf35fb05e6465d231b90c6c9ef545e7872ad198c0ceb34290cba4bfc87aad0c50964d0317036d93266332a0ac085e644bf813003d9e1eab4f6f831b90c6c8628460b036dd09e4867c0d41040042f321b810dc48cf6067d819e80d2806a1035f042692c3084f2460d013903ae440be0bcc8bcf05f787b010dc086e2467b033ec0cf40694035081af8213496184f4f84f2824e21799179c8cba465da31b90c6c8c4605fd04b6513cc862204fb234fd141e0cf6034a036ec12948cc60c610554095905e645eda68dc1b548c6e467b1ccc85e722fb92d1e8c56030002aa8a86c10010bcc84d202ff049d0206424e911940abe0256215502ba41271179c8cba4f3b22e7c0ba007a203f403fdc197e0bc6499a274743ce0843003f822fbc146c04c502d7048350b0406fc46fda1bc81bd40734039202fb916768c1e166d1d790f3223bac1e6e0fd70f3607e4836925fdc6d3c19f01b6e18a20a88172a0b89a41111cd698c146f503838b95c32e93c22865e03300787c3cba1e511fbf049c42b0232e919b60cde06372371929f0867e06b70369c31a615a20800856042f3232e9179694c90368a36990da893344637218d919ec0cfb067f810c00cdc0c47062d819e81b5406a106b7815a117b68556060b031783008040c4423015100802893a45e7228d8098a08ba02d70483536c686fc423901bc839c88e2b04cb81330144c1e52254412720ac08cba44bf84add29f006944695231b919ec067c066d81b441b3c05de178d0560465d276443c0084c00a4da4add0d288696467b033fc1b2e06d106ed0176419948cea178d049c42b02179919749ddb467b034fc1ad40d970368836d80dc00bcb45e5231b90c6c85d94314233a809620bcf05fd033290ad084f046eb228580cf806de0c610a360262822e80b5c120d45ab255486fd41bc8396412710ac08cba4687034780d280699069d81aa80d5c0daa0375033293b7e9d4505e521b491b4e86d4433e019f819fe06cc06e3035bc0bb286364258934a8200212710ac085e6465d22f2d299206d246d321b5126689cde0637218d90cf80cfb067f833a819cc0ceb062f818b81ab406b2068381a841ade0bdb42b422fe817ee17e70278221dd08c409cb44150765912760a9b028e17ff824e225290aa284ba42960a46824e2158119748546054703b980f32093f03ed216083afc056846b5a35bd0cf80cff036601b500bb22f2e12fc0a360447016b8374848363a641d1d0eaea3ee8e8b41651164e842a041b040c8c15840082f321a840d7406be0e83961882f32365d0d988d9b467b019f00cfc067a035001b841b741618463722fe83144127119748bcb45e527549127e06600b26a17651ad6867c0d99049c42b0232e93a788cf60375075150cbc0cdb066f04efd18dc84b923bd049c42b0232e9199493724675019d8096211de0c6d05e64e800cba83750127119748bcb45e5273c419949cf5277f040042f3232e915d6057607d7017a00b228d7a46bda1af919ec067c067d81a501b6e0da6037104adc18dc955117971334421c9cec82f3236d80dc006e80a7c8c6e82f324add293686944695a33d819f60d3f035c035e80dc00cfa036b0586118dc8bfa05eda30580c14180402c08591841b0594869f836d80dc00c6e431b2336c0c508cea05fd03329275a586209720cda0caf24938655c32e919d40ce7031b2499c655410010da29334467b1cdf85e7232ed18ec063c16ef0401445d0223836c69041242d086a246106d14e5d933488220b3a87bf228bc3dc412710ac08cba4abc218c10cbc0ceb0bf905d98675063082eca33d86cbc1a2522a24c4a1b6c18a2232041121cdc91fa104d044122cd0560429d029bc3e2433d81a7e13ca179c8cbb4319031d818ee0bdf03100cb6867b019e89b6c1005126c841c09330917093304014b95062c520888734473721bc81bde070106f7121782f322fe8188e09e64ca3a33d869fc1001093885e644c7827991a7e86a1467b033ec0d9c0da6355b040042f3232e919b61c9044c783d2813cc8cca4c998d3f865d2722409e48d3f467b01ba80ff4332a0bcc8c16050b0720c13cc9c6d1a7f05e645fd01fe8e39410010d288d2a4695a33d80cf80cfb03488347c0d680cfa0b488103108326d7a0bcc92bc19750cfb0dad092e4bed0bca867b036ec318410010938856042f3232e90dc086e143712371919ec067c067d819f80cf40d1e034a034ec1a8e06aa06b3836a80dcc06ea068d834bc0d380d5a035c81b301b940d26035081af80d9406e906d38279909e490ef04c78266c137e1b5c0dcd8700836881bc94e09a31bc0ec8078003d303f181fb607fe07ff817a8197c0f1e4e0ba24ec0ab20aaf025c812d8267a05d947c32272d1f568bca449522cfc0a3208460201029fc0b8405c6023e23f99147c04ce0328974a824e225292d22095e36bd0400424e2179919748cca49dfa1760175604b9025b02f2937c8892a420c811f1081884d125c7049c424886ef10ff41be543b901df00efc0eff0250858f4346e899f026883b5d0edc854102a901200098a0a360325014a50e32871a43790379c0e800e3f23bf1bc94200215810bcc8cba466524bc4277e85d8066d02eac19b605590557828e831d81bcf45e7817f81396842a05931acd82f322f6d30520c1a030602c98cf3c1001093885e4425c825292d22040c420c820bc2594100108d088cf44179861824e22f29179684b90b1e81fe80bcc93bf446f03a3c1d9e0eea0d1ba267c0bfc04d1076ba16500edc8eee42a901504173404c5302f06fc46fda1bc81bd406f10382838180e48054426a90400424e2179919748408022483a381d2c0eaa075783af80ec20ec6076382018080a093e0251033292c7a0cd705eda2fbc133e0bfa02ff0134417f6074e4b2da1d4517560552023e06d780e9084c502400150436e0059403ad21738c0bc2f390b84064a0294a5a840e32871a45f721bc81bce0c9f03a0039ecb0e416b8111c0937423725988703424a914b412260ac08cba4330819780ce80676055b015680ab005e445e526cac36880eba369708db459d248cc968c179909f21b3b05eda306809c81b12367f0400424e2237c08e0092a1d97049c44a526c1112bc5faa0800849c42f322f3c0bfc0bfb04e5a329c080c042a021402529205e05d604af024a85c7c1001093885e6424886c7417b689cb42ff02fec080a04060215040bc194e6b3e0bcc8bcf060d013901d746c56126c921502460826827c86c480ef46c120800849c45c301714164c8c86041b010310b0288df02388168823fc052213550400424e21031129484d002eb01914cf3c10010938856042f3232e935588a8e02b086afc359086e0437123719346e8cf6067d819f80bd2067a034a0359c0dcc06a1035f01b280dd20da704f3213c921de0bfa0269017f817f6040c4270827180854102f0d66a19d00cec0ab60653817911794894a42eb0b8f8ca3a596d156e8bab0caf98da824e232e918dc863646758616430c018ef48779ab18200212710bcc8cba4575815d80fd019a20637218d919d618590c30063bd0cf80dd606652336c254417920800856042f3232e93320866206630197834289a8e4819a313c0dc086e143712371919ec067c067d819f81b0e06a106b7027990ad0898f027e04bc515d60aee1695040042f3269d515d40aeb02bb01d600fb007e907b7266881974863646750664809388560469581ad81b4c056842f2215300ba80baf34b1049c42b02179919749a2d0d1b818d919d41a5504f3234fd0d428cf6067d81a501b5406b606d302f6d0ad085e4474b81e601e6c07a103c921530096205d404a5225a8098a60ee0800849c42b021799131e133405eda17911b548dab436b236bd175e0cf6033e033ec19fe0d3f0358835a80d340d2b067f013c90ad0894a4b7901031109e04280975040042f321b810dc48cf6067d836a80d420bdb44c789e6824e215810bcc8624063721b810dc286e246e3233d80cf80cfb033f01b000d640d870350835b80b3c09e642b4217f809a20b4a44af85518200212710ac085e6465d266a033a085e9099a067990dc086e143712371919ec067c067d819f80cf406c5097881ac81b1e06a1035f01b280dd20d6e04f3213c90ad084d202ff0134417f6040c42a8a10a8096204ae081782f2d0bc8965d06738329c5c7c12710ac085e6465d231b90c6c8bfa0675027990bc886a04350a19f019f606cc035b015a1096205b00bb30e160713026f8507410010938856042f3232e9327898d244c7813200994080e067b027991a1c0d1e034a01a640d5c06a04350a19f019f60db7068b01ad80dc405684637218d90c508ce606750317c13f60a9e0297011a012948462024404ba82002179915d6057602f40668533241b8a18dc999b04f32351919fe0d7f324905604cc9815a113f4062846dba19f01af664920d6c8cfb035f1924820021799197499320cac232fc0cc0195e467d833e80d1c06a1035f01b180d9006ca036b0373c0dd209e642792263832ee8aeb02bb19248200215810bcc8cba45eda311c09a405fe026882fec18dc840c46e3227180854067e0817835b80ad08cde02a80532511ec165d0a800b8f82b0232e90d6c06e202b4219b8637417991974993a0ca8a3cbc0f4005e9326b05e6499a043bc32789947467b034fc0dc009e645fd0c6e82f3232e91b5406ea0665259352f5686b645fd033ec0d42279a0bcc915231a505e6465d23eb80fd005e806652634919ec1baa080085e6465d2647832228aeb02bb03eb80fd01922066521ba919ec0d7a0817822383f241898175c0c6e4b2e16518200217991974898f079781e8013cc8d3f4350a33d819f606ea037118f082f3232e9266810ef0c7c82f6d0c480c6e4bd581b810dc286e2467b019f019f606c003750361c0d42059e066522799175c05fe168f0cba46d521b5919ec0cfb06b501b801bae164d09e38c6e836f01a800dc2614208008d1b06ad184d82b0213381534148615ce0ad70b95a1c150e0c8e0e43790379c1bd40e7a071d038bcc6c4127130b2634e0ca20534432d2192851dc307c5f7412e45e5415811a7e0d6a06db01b8013cc85684637227e83144100512748937449b223fc08fc0917048d10168200a24e90e688e6b473721bc81bd40def0380838381bdc0937449b2245c1234189609590401449d22f392e48186c049ba24d911fe047e041321228c3d42f390e0287044379037bc0e680740073f84764196e922f03280bee849ba24d912341890447d0826834a24798695419245f7415d11554335a0802893a448b8246809589881104d091b032886004126c87014379038b80e380a3b0a6907054707a57e10de40def02c31668855516c0825621c151c1c8e0f4379037a81bde0e7a073583a1823b2065c432403238c31c2f390e0287044b38a1bc81bde0648064701cd02e4e2fba09c21032109e10320d9c86d0467b019f81a7e06e006df98508368a36991b4e8cf6067d819f81b7606a106e3013c90c6c8a160c61052142912106447bc33d833d42f3908fc09374380a1c112d3086f206f781920191c073405f725a88b93c12e02f2421e80802893a4220820990de286f44379037a80e100e0e0256211f8c0d42c5c59341bd041342a782b4421a8b0a45fb02ca41001106c26aa0cf833de19ec06ce0bbd067c06cf05de8707237a80de80e6b0b1385a88a9ac10011056269e116e12d222624112133604800325014a50e32871a43790379c0de20702098e893782b021a810d42867c067d81ac80d6c5b0e14d694fe2e6304004279220ac278412000c945ff20a5c8a5e44e3090f848d81944b62c5e64256435ad1adc867c033f036dc1b8c062818dd04b10ad10b8e0a86065486bd01b440b2285a117970428081904891255071a499f049989238400867b0694857d040c8b509044849ba24d911fc091a104d15540bcd0441043d0826824b22f2d2490349a1256892f429c04898200a5ad1282e0442043d8826829b015081e5484760a410580168f17c308030cbb4378a1bd10de40dea073d01d082b961962110c043e104d07054afc21bc80b080e46039601cc41cf4578e0ac085382f6d08ae0b4d0400424e215810bcc84c8026503cbc0f40094a45578121852dc593524be47d60800856045d782a6c08ec052243562356d19ec0cfb033d01ab80d30175a0259222a8206419441574091e14d7040145e72146013de89ee44e7827389f7c1cd12a9a86f2033c95d48abe8e46849d21c140e18071c072f012b1123c0a6b42e0a16301634276a1274856c055d82ae82b7012b20802893a45e7232ed2eae8e7a473da1bc81bce0705071701c700e68074003a281c68095891d906778247819ac8a6b429a2323813ae09d6051da2fb9104c8aa7026e02418294c2718121c297e17544b6a179c8cb6465ba32380c9011d94aa681d0517dc8de702c60275c0e70309a0f7897314379038981cec0e7a0b9e241111cd4873646f381bd81c7407182e5f040143190505c196c8cb74413232380c900ade022d018b0507438b80e380a3b14cf040142228110041344d4049d44c751bdc97152e490cbb473f83a18ab2c5c885e74114823441bc51bdc963248f921bc81bde0678064d839e81cdc5492263a8dee4a0ba37bc1cdc4112179c970342610245c2d6c89364324032380e0287044aa681bc81bde0bee43a0039fcac5c24e9179c96f64324032382bf0154d025622fb9130e047e064f848a449bc24e92d6c8ae704c3967384cf013402a8c29b8153415a21236065102ae0139814d6871c471d21bc81bce0e1b073505a88b144386d1c3e95ff437901bd80c900740073f11ea85e721bc50de88dee4379037a81bde0e7a03a1039b823b216a2065ba58c90cb88c9b2a47162746f72505d1bde0e6e2d451622093314f51cf505510ad10dea070704ac85e7232ed0c64073c03a001d1419ac864e0677a306c318c59c4226659ee179c8cbb4b5085a882d5086f203a00476419ac864e0ad805518a8b42f391c360e7a04f7a32d9135c55ca205a2f3a197687344735a1bc81bd40e7a03a1047642cf8335a179c87014b38a1bc80c3c061c27d906f1104d09c602708ab78200a32ed0c64087a022081118104c86f1437a2505d0de40dea039c839e80e84062048ec833590c90064e0cb504014a0b859c490bc59705a5c4404a18c4f182b041d21150c3a6a0cb8949f09590701438221bc81bde0740073f91ea89b688cf849ba4cf838d439181cf40e8602ce2476416f632de1bd437ee09cc09ab22fd0e4b46f7871085af8b6e892d06e1865d21b810dc28cf6033e01ba80ddc0cdf199505310a7d064117b7040042f322bac15dc2d1e09388560465d21518151c15a208008b47420c0b4b83a00cd682b0219080a9c148a0800849c4225011305a5c271c09c42ade0c94196a0ac0854e0a410aa6028f0a4f848f85c185bb2197127d4396a197686f1437a21bc81bd40e7a03a10335923b2573a0ca256c20a30580208028887043f0826873da379c38d41c050e0886f206f781d001cfe11d90cb5049c422b0256c8eb4100113cc84f04212810e420644de813cc93a70268855189bd09e68200a24e908e408e6024d076685e721c051c0e86f2037b01cd01c3e0bee44e789ee827309ee85e72386d2b6086f2064f93ec83088bee845589ff85e721c151c1c8e0f4379037a81bde0e7a073583a18ac64179917b68c3646d5233d836cc1630193e059a42e022dbc32c42a1ca12c16710bc00648032e232d90cf20b7a02ee15d986778cd684478f3a832405b98200a46182ba490212b150c8e073d065c84f7a4cdc503456c02a1456ba191c19721cae8dea1c3d064e19ad0464104d07344aa6a1bc80cf20e7a196f093a465da56e00958958e437e237ed0de40dea03a001cf8ad8c323832c432ed0e0a8e0f4379037bc1cf40e860a950658870da545470fc10051274844e03b103b280ea08a870ad0840491bf6951d46f50273c997c2f3915ce0ad7065ba39e90de40e2b039a044ac2894123049b42f3919768c7609fea3e1d196c89ce073f240884f744b44116e235e17dc91d92a45045a104d06d10abc0bcb89c804de899a41005179c9031059da2ce917dc8b07058d882683790e5e862b026b813de9337140f05e6465d236d80dc00c6b42fc1551864f8bee82c60bee8a008e4a85e7232ed1c8c8e4a437901bd80e680740073f02fb919ac91d9064d8cb785e722fb928f695260e6906f20e81093a465da1528152e0f574a4ea273813dc93c30a250c2e06150bdb86f38728866d8628892fa48749b6c53d470dc32ed0e688e6b4379037a81cf407422a7b0401465ba47c81cfc86f6070f827bd13dc84d623ed11d9066b2193865bc37ed2a3a948246f5013a8997c2f390e0a8e0e4a7321bc81bd40e1b0735827bd13dc89ae22510c8e19ad08ba27d307054a7321bc8139c45320cb8864817dd0c9f196f06f206f501bf01c1c53b2179c86fc46fda1bc81bd40734070f054285f741bc80dec0740073f11ec8379037a80e0a0dfb29d905da0ce312491795042a09e309ae13df0d97036895018370a37190cf8067e03660369c0bb217921934329e0e388e3a43790379c1c7c074123bf11450c5106e04a64a33d89dfc1bc838e4158118be055a1437093a445d022dc1fd407dc095907f807dd81fd11fbe92d1241b05ae08dd04014382a38390de40dea070d81bd09f841799188e147618dd0cba43702532519ec0bae03750cca895b8bca8312149e82b0232e914540acf05e5233a80c608cca436f219f06eb428e829041b811b8c8cf6033f01a501b4e12b7179714bd05e522f2d175e0bae296b05e64368a369d19ec067e06d50371829522f6e093885e6465d24dc919ec06e00a5482f6d0dac8cfb06958375c9b7430b80c4818d2175e4dca175c062605e5a492c31a42b9c25a2865949f5870586170c6e8a4b217249fec1581159e12b74a498636848f053483fc01724a3ac33d8348c483834a447f05e5422dc256410010bcc86e04371233d819f6067a06d501af808188bdb421a030a80b142c9e080286fc46fda1bc81bd406f1070f13f085e72461817dc89ef48a5073482fc8cdf8200a24e9179c8cbb4a1e020990de28de643790379c0df80e1b072301ca81cf40e5f0733827bd13dc918643088184823e48cb7465b212980cd00ae7046ba236d1174510e09f0143219748d4706a781ba809f00cca462f850c865d216790b4006c04361233d80cfc06e00376031ad18be332a0c6405e005af217800b388bbf05b785be849d232ed08b404d604f7a1c39285c8de702a482a5c1c4e281a13de89ee44e791868200a386d1c3c86f206f501bc40e0a0dfb28010ae7196f06f446f7237a81bde5042111e3f2a0802887b0447811081f6c07f107f383ad8104c86f1437a237b90de40dea06f7839e80e840e6e281510ff45c7036a923f82f2e179c8cbb48f924764193e064e032e22fb90c8c335a0dec39fa104c92d1022d08d78200a2f3919768c76063b83de9196c8e7a473f21bc80dec06f1070f84b244134209909b22fba111e3bbe0e682fba0de439ea1bce39ee25a2235e111e04461e2d049c465d22eb8175e4dfa139c209a1bce389e0ac0856402b0853085e5a336c6654303c677413980ab809ee49e18a2682002179918540c2e05eda36a91b5e8cf6067f81a2419fc08ce4467a105010cc10320c4c332a153e27fa0c7c2e3e0bb01792229438ae09388bcb44af092f824e232e90d2806ea0969094a8907893682c10b3b833d233e919fc8cf6067d833fc0dc00dd706d792aa872521bd8703c4ae467d41710260a0bcb45d584dc85e5415810bcc8cba429e04bc519ec0d3f06b501b8013cc84f24637218d917f40c160627027e817b68568436b233ac9a4439192200209a0b884d8a1634209a0da28da7467b019f81b5406ea06e313498200a39190e4886f206f501bc40e0a0dfb082d882684a5233290d2c8cff1bb512000801094a480306d6862f0317c17b68c4719950a561475049c465d21a500dd41302129504004219010d820641ca11bce391e2254209a0de4393e225e4b460800886b0218840c824e232e90cf48cfa467b033ec0da20d2b06eb84c1417968bca4981894a867b12c8849d22e68166c934e42610261c25641005126c8937442f121686758568887f92aa867d8375c66542eac19d4332a146c0a3707bba4b6c3d8c252911dc24be1bce1c0a080085c40497a24b908f0048508190e2746f3870e85af8b6a8368a33d81b54125f26330cfb1a4d0e1e13dd06d146d3a33d80cfc0daa037503718955424b912dc2f2a187e058202e60b3b8200a27bd13dc89af027408268200a111010fe209a090012660bcc8da646d3a33ec0cfc06a106e3130b82f3234590d188cfb067f81a841b8e04f244f3231b90c6c8c1605fd0bdb82e2017585e5c2eac1776332a0d184bd60800849c46d521b591b5e8cf6067d833fc0d120d2b067f0233d08d08451045312528200217990cf40daa037504aa90dc48cfb03508279909e4899e04cf8103109c82f6e0da28da7467b019f81b5406ea06e30497c955417105e5c22e8146c05044282a15484df4252911d624be0bb0332a12748986026204ac8200a20ec107e0506456d8504826b09ef8370031b90c6c8625062712c0867b036a80dd44aaa0bcc8cba462f0317c17b68cca436b233ec6ebc2eb85e5c12710ac0897f0260094a834a234ad0d2c8cf6067d833fc0dc006d606ed0179919748c6e431b21894189c0bdb43170cca825c85de820024a5519ec067a0948a10310c4a086a0637227990dc48cfb0d430400493e85e6867b034fc4f3410010bcc867a06d50103117b6886a02720162809e486a04350a35190cf80cfb067f81ae40dc40d7f081990a1869f81b8013cc84f04637218d910d40c160312921f8215102f82b022a68099c056846b521ad919ec0cfb06d501a8424be13c21956924e0dc50cf61ad511511ad50cf6033e0351c0d4c04f909fd05e64615921884f7a13d90a30276e0cf8361e0da286d2467b019f00d800d8702cf0b4b84a5222f8206447f06d54161459dc33ec374c192865b42de85bbc37190cfc369e0dd28cfb1b4d04f0421289e682aa0505851b89ef867b0353c287410050e028702438221bc81bce0def037881c681cfe0826432d223f815bc293e23504112080290181275067a08190cbb48ec81971196e8646064f0cd68380a1c110de40def03a0039fc8f6410010bcc89c704e302f6d08188daf467f8cfe86f501d088ecc44bc256430bc5edc24dd11fe209a12748936449ba245811f412b223261a82122e12b219ec1b820b5c08ba08dd040042b0213040ad08d6a435b233d819f6067a0350813c910ce086f08190c4f08ca1033867b06d1833e06a886f78dee826c026bc17dc84ea104d0d6e4637219f86e341bc50de886f206f5039e80e8411d9196f1130126d11d90cb9045a140d0daa46d5a33d80cf806d106cf017785e5410d00870103223b215d21b8c8568433f0d6e82562232889c432ed0cf2067819ad09a70a41093a45e7218c80bc008d7423722328143e11b3437901c140e4c0734025622cf817dc855405032389d0e288e2a46f3837a81bde070e072b01be80e5209ef45af22ffc0c02042244b385aa849d22f391c360e2604f7a1411140c8bff02aa02fb9095890131cd711921b3d0bce45f7245ac8d141bc837e424e9179c8bee48c3239a91cd6846406f3837a811ae87160707022dc0a0444d6228e14020cf81a9a0cf836ae2296209a1bd439ae127486fc46fd21bc81bce07050713812b10aa8281a08028bce426b026b8104c8bee46f7237bc737410050c6405e0027a2386d0e1c8e1e43790379c1bd406f1038281be40e120dfb072b84598104c846422d306fc43790734846ba236d11742d7a0802893a43190178008b410fc446ba11b9084008ca05af212b1169c05540969093a446ba289d116e055e09590402115f0bdb467b0daa833e0d5a827f227f9189e22be1c3627ba0de286f21c3709fe463721a990cf81b8617ee32ae0802893a439a239ad1cdc86f206f5037bc0df807010707037b887b424e90e0a0e2b0256215782894246849b424dd0e6886f20e0306f20e0b09ef44f7226b8139e2fba091412b20c5018d209d42fba179c8c3e061d0bee8200217990b288b27488a818280818857e17b7056042f322f6d0c120caa4653229dc322c17990cf48cfe467b033fc1af406e006d782c9d0c6c8c6e4305017f05edc441831b41b8031b417990b288b27457d818285edc27384f741bc8378c17990c28061617b7093a422d0108911ae88fa046504ac849b224dd104c88fa022d012b112ee235e09388cba45cf817402f2424d9126e8917023f04ac8200215810bcc84460447040390a2c1095085e810310cf48cf7467d233f919ec067c067d833fc1a6e0d3f06bd01b801aee0d2b06d784269213c0b5a030d018d918dc90c445e7817f0162e40be0ac085e645eda305809e284f2429d09aa820021799088c088e0807242540818867a467d233f919ec0cfb067f81ae01af406e00695836bc21348b5a030d018d918dc903303128427817b6860a0817a2c9d170c160609388cba4663819904a5412710fe007da12950bce430104de82002179915d6057607d701f91200a902f467b0d7a8200a4204126e8e064703a37a80dec0dfb0725011b9107c2cee0802883b0210011b9208c2cee0802893a45e721780126c870147032381d0e0886f206f501bd81bde06f1072f039980e680dfb070f839fc104c89ef44f72107809b208d745f7218440c2405c1465ba25ec0cf02efe1274846e446da1170118e12b20802904b049b238191c0e8dea037b037ec1c9408db442d8b3a8200a10b010bc08db459d237ed1bd41c92179c8c3b061b8bee8378a1bd10de40dea037e01c041c1c0936449ba24e908dc88db44b3025dc256416b0189e31ba0b5c0b0616770b5a030d0b26830f018705f7410050e020e1b049b227bd09e8861c02170408441341bd870fc2f390de28dee4379037bc1c360e6e04f7a18785f7422d808b80826425621bd11bd4383a0802893a444d0226c46bc100109388f5603d603d7c0818894a467d233ec695c10010938867a034a010310fd0252a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19427 23522 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19427 23522 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 145, 193, 206, 213, 215, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b72 b96 b103 b106 b107 b124
