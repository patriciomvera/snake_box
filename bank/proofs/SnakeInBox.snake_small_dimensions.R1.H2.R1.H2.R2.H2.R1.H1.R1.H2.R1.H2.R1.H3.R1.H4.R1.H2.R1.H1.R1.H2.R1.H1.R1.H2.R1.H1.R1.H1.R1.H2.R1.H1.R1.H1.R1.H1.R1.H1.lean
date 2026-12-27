import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789811215)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316510998665)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128105521160359) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802102669463) (.fork (leaf 100617327796375) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 119311039013061)))) (.fork (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 121510062301381)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 122609439695047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 134704738771093)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 119311441748119) (.fork (leaf 122610110881943) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 1777753) (leaf 53332287348809)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311307448473))) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))))) (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 140204310323415) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4505991) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4473273))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4424153) (leaf 4407775))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4440565)) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 94569274638376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38790381618)) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))))) (.fork (.fork (.fork (leaf 5128809) (leaf 5145195)) (.fork (leaf 42820592185) (.fork (leaf 5227125) (leaf 5309055)))) (.fork (.fork (leaf 43625996859) (.fork (leaf 5390985) (leaf 44297167421))) (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 44968337983)))))) (.fork (.fork (.fork (.fork (leaf 5489301) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 46310679107) (leaf 5653161)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47116083781) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48458424905) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5997267) (leaf 49263829579)) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127)))) (.fork (.fork (leaf 6103631) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc89974c2ecc14d630909e74c7904132215789a74c7474621124e9861e8252c14d60cbd06018580c17f12f698ed0831843b0127698f758755414e61fca99b4c7f2411a238b09eb4c79243b2a0a3d04d18337414621d31056882344180a39a9048d8236c3bf60b870fe48263414fa0a150abc82aec2d761ebb0e8d85c6c1536093b06838266c180e16b904d685bf413fa0bc10e9485d3273531e490eca828f43c760cbb0b5c82de42af216fd050a829f43f9237810fc34b2a6147a0a7d1c248a2a27153091b042d4a2a63c921d95051e829f4599217870fc385d443a36171b0518856ec15b61d9104bc8fcc272530b110ac8889247fa12129867582d8a7c531fb30b254b8a63f66154b1c98498a63c0608a29d14c5bf414f92a298600828f4134617590fac879043c36091b042d878ec19761e47051885ae43e860c050b7e82de2679316bb11e4c5c6c13353dc98f248765410b60c5b048d8746c11b60abb1f64c7f24142a15789b64c25c4178126c98af58a3c275930c3d0b65829ac2f8a3cc98689832f259930c01051e82c642e3228c98f208c32614fa20c9864d82a6c188d2f4986008792413460cdd0f9c878ec1276153b048d8746c2e361e1b0ecd8236c13761e9b0aed8296c160e23890f2085d446091224985b782bac10461fb30b25859e27093085b048d82e1a60930a310a9888a243b2217910fe4826b43be217cd055048e2618021e490eca8268c19ba09911788828c43a621dc1056882344135a1fc90f268ca26142a17289144c79243b2a0a310582876443d2a1fc89444c296c3a6130898ad287f8c4e113f098639824aa5e130cbd1b84c2ecc14d527098bc98551456131deb0fd982b2a46131db305d9825ca5a130879063c8208c19213909908482ae462132d311ab8484263f322a090be085d647262155115484a82610020a3d1ab88c3c42d720be91cf885d3c3eb20b59053e832bc2e3208990ec7820bc110a0879063c83294104609450ba08324273e30801051e87c1457a21df905fc855442b461621063c8763c2e321d19053e820bc19b2347106574a3c616260b929878c30043c920b870fc38311c1236171b054d8216c3ab60adb064d8c9c26ae30c010f24878ec2a761d3b048d85c6c11361e1b046d8296c3eb632718f2083124149216c11a584d1c6194a0bc49238c2004187a08030fac832f42e9e0a6b0b3582ecc3f661773052582bcc2a9608790efc8af4419220a010aa84c6c63c760ab890d8c246c3c753eb1863c82d8c6d63164b0fd982baa75630b630ebe85e4a656316cb05d98332a796316cb05d9857aa69630c711608492c619060a7c9c58c79243b2a08db04dd8fcc63f921e950b024dcc612361d5a9398c5c8c76631d6305fc833ac1766094a9e98c246c13752d318f1d8fb044a63091b046d4e4c63f32175915e885d3a42631e490bac85d4415720a311fa887644170e1f87048d85c6c3ab60adb1c18c312450631df10fe44c0c64b220c3c9018c2c8c19793fd184c8856443b1e0b6f04428d70257a31f050f9182fe247a30c01042d8296c4f02091b0b8d8786c170e175b0a9d8fd4418920a49055c857043e421e409168cfa8456421e409668ced443c8134d18b2e87dba49a31e3b0f9c4e34612360b871fa84c34612260cbc9068c2b6414f93f51851e85d0c16860a7c93a8c55d419793b518bac87ce256a30801061e820343fea2151048187604156a0cbc94a8c5c8c1979315185568890242a30c3d0ed9859cc17661e730f15833ac2ad61ff50eb182d8c12060b7d065e4e1462ea21f5115c885d3c3ede094b0f9182ecc19d61d6295c8c5944432133918e9682cb42e5a1f6f112082dba4b231d6305b182c8c3b860cbc90c8c5d443ea2174f0fb787c8c3ff13a918bac82ae25523174f0f82877e245230c01056885d6414621e41042d8a24612361e1a9848c30f43f060a43065e4bc463c92099105e0828c418e208d10fe448c4618021e490f1d854ec3a76091b0b8d8226c3c3608db052d87d6c7d820c4905248790418e209911608c7f243b520a309208c59243f261f1d044e85f7240230801061e827842bc23881064288e844ec21d810ed9821cc2ce60bb30639879cc1916098b0f15833ac1a16156b1dd08fe843e5a1d430eb182d8c51c20b7d0ff68203251c30c3d065e8340c2c721e3904d2854624ec30801061e827842bc2388111d0876043b6608730b3982ecc18e61e730615878ac19d60d0b0ab58ee843e5a1d430eb182d8c6b820bc31fd0832f4120615b518e04fe862c921f9304a98554c2d913ba18b248267c2ade16c891d0c2004187a16350f1a829bc2fde340118e082ecc3c553ea18600892841492175b0fad85c6c11360a5b04fd874c41382088c9250c30042d821dc11850c74c45442088c9f90c79243a62153105c882d443f912b2186008f8841892175b0fad85c6c11360a5b04fd854c42e421f0c9f10c30043a4208a11310c54c43e1a2a21852d8c8862e361efa9110c300410b61d5b0a9887484189138218f0d82c6c1236171b042d8756c15b627c18624829243c921d310a98854a43b521fc89ae0c5cb410460b629ce0c7ab4176a088c98e0c7cb43a8617f49f60c30043c92153b0e9d85c6c11360a5b0fad8312414921d210ef8828c42a521fc89860c7fc411b20c490f9c87d6c11361d3a9da0c30043c36173b04dd879042b7216d90ba8858127283314105244a5062aea1ff498a0c28f43ab60b5b048d8746c170e1e9b053e829d4178122418600879242a621d310fa8833445083159105c8881063c823f818fe482c6c6f03171b056d49e06147a085b052d8246c2e360b870a9d85ae43e721e830ba1829f2630308010b2485bbc163e1f5f178049a06147a0853066187b0c3af2094e9e40c30043c9216110f08828c2710308010b248583c121e088f1780c76042d92087306398342a56030a3d04e2833143dfa0c45053e85eec113608469480c28f43c361f1b064d8246c11360a9b0fdd85eec188e0c45053e87bf4158934018400859243b661e0b0ec08787c2d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20e519da820c419a21fc904148d5d43b0231810ed985c5417662d758ee58c9d26aeb1649062c856843e6e2275051c8ea9413160bb30f058e9d62d921715193ac5f943aa92275860082fa42fd2172f05388eed412361e1b0f2085ed43a9a0bc111e48201a776b1d5b0e8e82922676b0c010f24858c42b222ec50f2087ca43c36151b048d8746c3ab616070496829742f523cb50ad08d952796b08010ec08c6043b660bb304b982eac12c20c1d179ac5e7417b937358400859243c9217c10fa8833d43b021e2d0ed9821cc140e0bb306398246c14961dcb06758342c10b61631058882e443f921f290b6482f943aaa1fc3181ac258c3df216789feac200418021e49061e8a9543b0217c1062c883943c72098b0ac582e2c17661fb305398782c12960a6b0fb98592c14163b550f20856442c620cd1150a87f243b4620650414832f4192208190bf2879e276ab1e490f0d8546c12361d1b0ead85fec2c0e3a550496858c45d8a17a9130a8d9563e6e26558e8e8312274ab08311f8a4a9565d2a0c3c992ac30043b2a16a10af0877843ec216e10f9b82a3c3c8216690ed28546c3a36163b0add8a6543b9e09850568824141a0a0c950eec4a65610020c3d124a876045d2b1db30b3982ecc3ce6098b0ab5824e43c720819052c832f2492b0c590f1c82e2c14e60a0b130a4fc563b6a1d4c978ac20045aca20150b50857843bc21f370547859a43b4a3d250535855ac17661e730ff9859cc3b0226158f78830743d112a158b24879242ca20cd1040287f242e2a08290b644a0563c9239e50eca480563c921d9518f287d4419ea1e2d05038581c12361d1b042d8336c448239e58ab482da43f9131e58600879243b2a20e51120855a416d22ec50fe48236c15b6091b0b8d85fec16361d4d0bda8790241cb0c01042d8316c12361d1b0f0d87fec3c8223658bda856443a992d658eca82e144acb154305474e59610521fc894b2c300470423ea10f204f9963ef216d505bc4d996163216b89332c75d43fe93a659f8487fd254cb0b850eca4c99610521fc90668828c258cb16490634829a42d9138658f058a19617660ceb13d2481962e460b230ee782b443abd27a58fe182d8a774b152118e04ae96187a1dcb0fe58ea9417660a73040c829ac3dd60cbd0b918758a7d4b09e50bf48ea943aa926a58b9487f22754b1dcb0be582ecc18e60a6b0ec58f494147124a58bc98e296444a16ea9452c2ecc3b9530a59b848772a414b0bb30e95832ac151a1dcc9392c2ecc3f66178b0b25826e410f13d25861e8310c7b0935258fd987caa4a4b0bab0bd582ecc3f661d2b0f9585a34109936259e3c829aa4c4b0bab163c821aa544b1d95060a85ca2444b0c7305f54f0963b5a0c6c9612cef143b293425843a82f02484b1eeb1c12c29cc10d52825863987eaa604b095d0b644809614720c21049c4bf163b2a1d8505c285662778b0a150bbc4af163b2a0b850b5c48f161766094b04024b716111a091b057d4971618021e490b978ee143f5d21c58b7e827f43e992ec586008a1043c9126c58ed987602758b0c4905508756c12361d9a9e62c3004147a22210a988246c14b60b870b8d829f42eb61efb04fe8312411420d0c99a2c2004178a16cb0f6582ecc3f66098b0bd98ba12628b2f090af54851610020c3d0f2c85964197a1d810ab58c9163ce616729122c2004187a1d810ed9859cc17661e7304b98262c2ad60961065e8206412713b8585f88ae1614e21e71102048e164a621fc89ec2c790c19792d8584b8879026b0b1e4906248292417e20c710fe4486163ab60c489f42cf8a42b152e858f1c89214147126858535832f2750b0bb306754aa163d5a32858bc8874c2450b16ad1e42c2b442a612c858ad0821843b01248585a087602710b0a3d04d1829f411863f0585c38246c3c8d37058600828f4553234f90e9c87a0c7ea2278105c38311c6722091b054d8326c6df238050f82822142e9e1d8f0bac8790413220a3104688301473513805922c87ab42d5a090d05b787dbc43f21dc305b1833ac3dd60bb305398252c3f9639310eaa8c3c42cd20c3690fcccce46f3230f1061b4dbe63caa17a50f5289164186e0caf04868236461e134f99b4c8a1e442f215a5041789de42d7234e90bd2830da4ef30be91abc822641236085b19c88d6e450713579851e8786c170e2e79053e885e619b21ea506574b9e618020c99044c87904105e08d90652832ba78f30bb305d54b1e617660a73053587bac6061287996ac82fa463b20c3716ec8ce44717223b90ec782f0c7d6123b98e8c820bc103a30889adcc28f414fa0c47054d8326c48b21ead0b5682dbc3ede1dc305b18fac419d61d8f05d98b324129639309c5ccf8e466722cc90ec78fac410460b6f0f56891643a3a3820999cc30f42eb238510ba7854c44e6216ad065e87dbc5c52166a9f1cc2004187a08030fac83364197a174f0657859ac3f660af30aa587b2c74312839851e8746411321d8f1f588208c16de24710f56829f4419224589eecc2a6c19352dd98e8e88f426bb308990f8c8e76614fa0ad90f204c766187a16690f0e875543b960bcb0be582ecc3f660c7304a5829ac2c960beb0bc982e4c56b20cbd1d648780c195e0bf905ac85d3a56b30c3d1844875f46c32082e96acc9e042d7233910f1d8246c3c3624590f5682dbc69d20c370b348de643aaa1dc30fe582d8c14e61eea922cc30042a621d31059087904132239290ec74de66187a16690f0e875543b9617cb0fe582ecc18e60a73053582fac3dd60cbd05c98780c3ac5369986008792469321d94954cc30043c921d950bc18846469331f05044285d3c3b1e17590fac8b3244f0216b90f1d824ec12361d1b0f0d8236c15761e4104c8828c411a20c051f644846673d2174f05218f0626c330c790e8c8763a74332bd10efc82f142c4215509e0cc93a417660a4b1848859ac3f660af30aa587b2c57a21df90fb7859442d5a1531042d89e0412360be905c38e7c273d30b59065787a946122166b0fd987b2c162617c49d74c79043d22) (ReplayFast.packedGroup 6 0xbb305d5833ac58c615a31b714df8e2ef20b5506824ef8e3b3e1ead13514cf8e18e623e38f358c2427bc717dd0aae82b34109a172b045582ecc14e61e0b0b0d8918a6dc70c3d0b21832f414d60bb30b9587674107a15f51271c5f74159a0b8c9471c59243c161d9d0bee85574159a16c905c6858a41156083305398586a5ac7165d0bee4d58e3a560cab053582a347f4531638b24830f42aba0acd0b648342c18e61e6b065e855f43b3a0b8c9631c5f0c2ac534638bf2831e248c716490b648fa8c3fca37a3041e4fe8e57460c3c97d1c5fc4189137a38ad182a4c10653ba390d8826ea57471dcd0ab18280c3cfa0cbc96d1c30f43ac60b6305918f6f253471649041e8868e145209889f51c59243c1636a38bce85b224d471d9519ae8aef4162239430452857543baa175513e187cdc2cd226230ac88805448fa2ec51072854c43abe165104688773c3e461db5191183434111a16750bc18758c414a0cea9311c3004170224231911c5fb42f22201504a78b1f43abd242385c8891f45ffa0c010b908e7f4715215309be1c307468f927c38600876543cca0c650b3282a3c3f5e172f0aa18b50c3b6a1d1d19a18246c3c360a3b04dd8930c17023cc3123e8343279870c010b9082e4473f924c38600879043bb208510f028253c3b9e09e5068a82164574a1d5499a1c268c15f61e47111e4b50e58ca1e0b0bc88f4f2728728fd0f9b8d10c58ca1e0b068585e4417660c7304a7833ac3cd625dc9e21c75f419792c438bb48765268871d1d1fbe830043c921d950bb485644172237fd10c18e0843c822221048d8236c3f923f210ef88296c1892171b0bad4860e3b2a1f5505c28261410620a8f0ee78b20c2f063c838eda82232590727a5067582bac2dd61eeb05d987ecc18e60a7305a585b2c2c961d8b0fe58fff412361d5b05248312411e23a030bf482794134a0a39043c82be43aa93a038bc28d00c4b8a0d15042c82a94178934038be087fc43f5e0d15042c82a9466893ffd9cfe8bff63b6a0d0c9bfec30043c920afb04fd8246c11361e1b046d87d6c70621e409cfec30043c920cdd0f0d8236c17b61d870f2087f2411420af5067a87d743f512cfd84468292449fb09fb1c7ec226c3eb528fd8b348b5f45efa3f7d8bc88253a5efb2b7d1dbe8e9f4151d3b7d8ed288c7256fb3a7d12b24cdf615f6237d9448879027afb0bd3041e4b5f62f22094f1d3e82a3c777a1db30b3982ecc3ce60ceb0ab58e07274fb1d9505c2880543abe1e1d163ecaf7468fb165d0fee491f618020afb0f7d8246c2e361e1b046d8296c7e421e409ddecb21410012bbd9c1e8e8f4437923bd8b918f6f62b860cbc96dec200413421fa10ec04e6f650621e4094dec5fec637b2531140a486f63b6a1d4d0bfd87fec12361d1b0f0d8236c18b60b5b0b7d8b4f43e6e28150e98820043b2a2a6505478550c10c215a10ec0876143b663d3d94328253a5a7b1e490eca874741a1a3e3d189ec25a43ad21fc89f1ec300418920a4904508b612747b1d950aea877547879223d846182232787b1d31062d8746c3ff63f149c1ecc7747e29283d8e8d82d6a607b09d30bc9480f615761d1b049d4bf7617560bb305358f4947ab92bdd85d5821ac17660a73053587bac4bbb309113d24e7762a760ab894eecac8452c931dd8eca85fec3ff6091b0e8d8236c18b628150e9887614170a094f1c6e82a3a49bb0a7105244e3762a8627a5067582ecc174a3d1c97aec30042d720ab90f8c823643c81335d8b508a97246bb3e650eca4f576187a1fab0435831cc14e61d8b0f75878e412720b630eb18340c74bb177d065e4a976180216490af0877843ec216e10f9b82a3c3c8216690ed28786c2a360b1b048d8746c2e36083b065d85fec2b761607056d8c074129e321d140e8757c7e2a0c310be88bb143e52231d1e92829ac3cd60bb306398772c19d60d0b0b6482f943aaa091506828773c3e46331d8fe18558a463b28651e8ec2004187a1db3053589e942dd60c730ec5824e43c721fe9040c8760412b20cbc990ec2eac10d60bb30539829ac3dd6381d9e9289e92503b33ad0f244c0763b2a17910ec282de42ef2081505cc4efb618021e490eca874b4165a172d0f96822b43abe0a5f0ecf89834502a3f6d04a785e443b0a20150fb085b8441ca1e4104988786c19a2091b0fe4832ec58493f6d860082ee46d5a16a10af0877843ec216e10f9b82a3c3c8216690ed28786c2a36091b0e8d85fec2c0e206d04318bc547a4a1fe90535879ac17660c7305258342c6b1a3f149036c792464aa1fe9049c8762c18e61fab19d6c96b419a217d10fe482174169925ad8496878b414ba0a0d04a6830742b3a0bdc9b56c20043b2a0c3d100a85754130a0b850ee782a3c425a165504aa8b1943c160d0b05d9831cc13160a4b0f358f4945fea1fe9051c824e414b21541065e8c4b617861e789096c30042c921e49174688394174a35cd1e7a825043fd21e410f0d8546c12361d1b0ead85fec2c0e3a550b18824b45d8a1f290bd48995466193dcd8b64876c4131135cd8600859243c9217a304318bc547a4a1d3f0a9f825043fd20a6b0b35879ac3ffe1e4105d987ecc18e617ff0f0d8292c3b96154b068582cac17fe091b0b46877fc1076163f0aff876643dfe1fdf057f823fc2efe1d7f04bf879fc14fe087f0edf87afc2d7e0cbf1ac6858c42ca20cd1150a87f24107208290aef85b24167e17150f9f875543ff21fb90eef4d6362c920b111762879e43e520be50b644fa366e620a489746c79243ea20cf50f168281c1236085b0ead82bec2c620b910fe487ca4174a370d0bc18bc363b6a0b0c9b86c59246e6a1fe91b068cc363e6e0861049c8262c17160bb305398782c141616c90ed8830741311360d8ef8899524c1b0c01046d8336c15b6091b0e8d85c6c2ff61607058d88d94601b1e410fa88ffd619ea1e2c97fac2004187a0c6905348215412aa2c6518c08782c12160d0b062c82ecc3f660c7304c58552c3cd61e39051c87f041032295104024f3d610021e4905d28ff546e6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d809c5dc30043b2a0a3d0f4285ae415721f590bac8d44a76770bab1ced82bb2667708db0fe448cee3a36089b04bd85eec5275253b8edd879ec527708450a924c4ee18021ee10470879025c7716490f0e85e943b2615eb05f582ecc18e61e0b0fd587f74107a283b8aae82e742d91203b8ece88b6a7fb71d950f3285a3c2a860ba505b18e2942b2523db8f248c4f43b292ddb8b2e820743fb925db85d58e76e176615aa94edc329413ca1d5490edc287412860b631c528264a4db71fed1a3e4eb6e3f921d1b066d4cb6e178a0c96916dcad6c79b70a1d04a1820f4484a0b629c6dc5c6414f928db84f085a3a61b72f5b17558af2a7eb7376b04264bd6e2c86375b93128af2a4eb731091dadcea4479252b5b8400859243c921d95061e8a46c2b021f69047482ba42c4e09270ff38305c18ee0a7704bb82bdc2dee15f705fb824043e02153d0ebb8275c57960bab0bd587eac10d60bb30fd9831cc14e61e0b0fb98592c14561f2b0eb987bcc3dd60b630ab185e0c3e4615b71a8d8550c156e1d610f4282f8466360b111a3187adc46362e0b1c8585b2410521fc904b48a72a663709b5062648c6e2c92094919e5822426a371d950f328550c156d291b98958d3ac7435211b8f328f86e2a86090e970dc7654184e1e650e934e86e187a1f931ff587d8c11c6241a960dcb3ac1491341b8bf48c52a48372d630fd5831cc17d6081d0ec94ffae14863eab0400830f42c6a1fa70ecb829bc3c3e262b0b9587cac17661fb30bd582bac107a156305498862a4dd7283d043d4ebae2e360a5a9575c2f9c17c216169175c57ec15360b3a9675c8df43ab534eb84008315474d616010f00834044ed60a431f554ddae6a4a0aea93b5c30f43f2608e306718254c2aa61e93041e8eb4c175617ab0ab182ecc3f6615ab0f958e6ac48553a6b861e87e4c76561fb3051587cac1836202b13158c6ac11c60ce304a98554c19ae1e3d04da82e3477260bb30ad587a4c75a615631cd5c2b34199a08ec98d5c30f453263eab96b18baae187a0bab043582ecc14e60a6b0f758e4aa7957372b05754b2ae41560b8d0f9587ecc2f5624111265482ae191a34cb0bd58dcae3f66272b860d820ca765717ab16b14acae187a172b0f9582ecc3f660a6b05758e4ae197a0b230ab14c4ae16c61eeb0539821ac5ac5362b866b8fe824c570801061e858d4126a0b8c9115c59243f261d6505b2875524857080105c6823041099302b856385b4a405708010b2487f841422084c93e5c796414b2089495e5c207454a533cb8f2887742479735cb049d4f72e3b2a1e8514a54d72e3a36087a92e5cc72c3c1539cb98788fd42539708d105184c72e176617c310944fb2e10020821061085fe475970825044a4ab2e10020939051c8308459970a610ec04d32e782624cb94c58568c619528cb8b3882922619708011848829ac1766172b0ece8f78c772624e304608924a7a970c010f2482ac42d6208490bf34a52e16b20ab898a5c279418f1214b860e87f727c9709b30b694b92e3bc20b769b25c5ae4407a15789d25c78ec2d712a4b8f6382a6c3db5224b852d8efcc2e361f591cee4912e502a1d9105184a12e18021e490ec887f2411b60cdb056d8246c3a36171b0f1d856ec16361e410bac88a4c1171298b97458c242631715430b874862e51c61d9d1ef14ba2e14d60bb306758b18a7517390b15424aa2e18020a3d1ce0822343e1a0a7d0bda85bd43c81288b851185c642d72203d0ebc4bc2e147a0a7d10298dfcc170d2b0b9dd185812661716430421832f27a171d1b0ffd4b42e3fba083d0aae8fa8a72170a5b1df98f14c2e360ad91cee4b82e147a08db056d88f4c1236171b0f1d87e1c2d720ab90b8c8834270170a3d0511857f416f1200b8bc88a44a7fe708db11e98dfce1236175918d84efce147a085b052d8246c2e360b870a9d89dcc14f939f38eca8214c15721e3b048d826ec158e0b0504ca85b4a55e71f9d0e994cbce13460cdd042d8241c135a1d309279c7f742aba31b29479c9f4c502a283305188cacc103a3b7293b9c5c642d713b73861e8e9cc2aba1fdd05d587eac10d6273305d9831cc14e60b23053582fac3dd620b3065e4e9ce3f262873041e8cecc63663ea305d9857ac70e715d31f994a1ce3c920bab139982ecc3e461e0b05678ee84576708d11cb24cece14d61e6b05d9831cc17560d0b041e85e74774131b386758eb4c7d670bb31f514bace12361e7a9b59c75c42e5126b38b9482d6c55671d1b0aed4cace2aaa2c651e59c782c1a160bb30639833ac3cd6309116d1482ce17c63f33984885e4c3caa2da29399c79241756086b05d9829cc3c161d2b065587bac151a0bcd0aae8ee8410521fc9046882b3c3e0a35630eb14c8ce15e209a89119c90cc3c913c338f2485e443b222433862f85dbc3f9128338aaf823bc3f3e1e9f17e9ca054550937d38f56874c24fa7169f0acf875bc67a7281518a848f4e180208db056d8246c2e361e3b058d8b44a63a71e6f048f8287c62a2081e9b69c767475a526d3963287f7275a70ceb0f7582ecc14e61e0b04358b194107924d38ece85f0c107a24250f314834e3c921d95042982b442d5a1d310f6a855e42dca1db89ea9c7a7c15a20ace9aa9c555458ca3a530eb14a54e3a5a172d0f18854c42f22176f140a4994e17661ff29d29cea143c152a538ece820f264a71d910fe44894e10421d809e29c300410b60a5b048d85c6c3c36153b16894814e147a2cc9053e85ae443620b869dc9c2eac19d617dd05668558a7b270c3d0ab182c8c3b3a0cbd14c9c25f410653193861e82eac2f560bb30fd9829ac3e560cbd0ee182132452709790b024f24e2d720ab90fac8b322492730910521829ac17660c2b0b958bc4e136a0b8c9b89c21346a4a17aa9d89c77843fdd2b1398488787446270a6b1e3c820f25a2736650f204d44e3c820c99053e4e44e3bc20c569489ca054146131138ef082784126d3e138eca8799410ca08369309c21ac14e61eeb16314c84e2d9233e306854f04e187a08430b21832f414d6) (ReplayFast.packedGroup 6 0x16490fc982f4c3fa60b630f758c6cc14e61fcb04358f2dc3aa9352f8400830f4107a3ad305d587eac5fba0b630eb182ecc18e615c30ed985aac2b560a6b0ec5832f42b5a0d030f018240c73ae1d81041085bb24f9f0801061e831a46aa62c6518d98782c12160d0b05b182ecc3f660c730ae18262c3b5608730f55879ac197a15ad06818780c120616ed1ceb8894c3c7130cf8fa68833e7a160c5a9fa7c288c2bfa08f89ba7c7e4c689e358f1cc788d3a669f33d7040048d3e3f26083d0fee8794c2c921f931d2782ecc17a61fd31f5182d8c3d5227689d27c8c3c3f252a4f8b2487e4c107a1fdd1e878fa8a689f0801061e87e4c2c6a1e350537877d43c56092b05d9831cc3c161fab0b758b1945b1f3d7d05b14d63e5fba0a6110874e63e3ca60c3d16328d54c3c160d0b05d9831cc13160c2b0f15833ac10e61e6b156582d8c2efa0cbd06818240c73ae2f0f8ada877d26e1f0bb30675857ac2f26330f84e982d8a461f0ceb167b4f43e3d5215d31f5b888942f25390f8f2987e4a521f083d130787f72421f080105d58bf74176622f69307c7e4c12ba3cf69507c7654102a1665054c83312581f0c01051e8216c18b6091b0e8d8786c2e760b87055d879043b720a7d042887a641446235c96fbceb4c73ed35f7851e89bdc10a539f78fc982d8c5b460a6b05d98274c2bd61792937bc5b8c13c60a6c957bcd2dc49fa0d0c917bc2e844d893cf798d98b3de17a60b629a7bcf7643c8124f7855685e44126128f7867088e2261ef0bb306398fa8c3f56083c9bbbc2ecc13161e389dbbc32b411192b7785d98262a66ef165d045148dde18e61e6a9ebbc7a24578e1fdc9abbc22443f1925778f568578452ef0a490e98885de75d6175a9f3bc20042c9217310f988322417cd2a7786008e0842a62085b052d8246c2e3608db0bad8c1de189235850ff8879025f6f15e1042b4dede10020c3d067585bac17660c7305358762c197a08e9049c4e6de12361d1b046d8576c4d493eb78fc985f2c2dd61d550be982d8a556f15e10bf74cade2f860b62915bc76e42ef13cb78f5487f72596f0b150fe24d2de18021e4905248312412e216710bf88202440813737860087924170e1f8706238246c2e360a9b0ead82b6c19360a49062485fc4101238370fe44d8de14920c4904b8859c4737932378eda8b4f2446f3b3b0fee4f0de3be216d10fd44d0de18022b850f244e0de18e21e40941bc792410b60a5b048d85c6c11b6175b126e87f2257af175d0fd44cf5e17422cca91ebc200416821e1896ebc55143a8a0cc10f0c4e75e10021e3905a0828e243af15e50eaa4fb5e1236173a976bc78843b0136d78b04879024daf0aa10f204eb5e404a0800956bca49c10d20c690534859a43cd208550b2a825544cae0b63067582ecc3c162b570f738d8aa56af080116ab82a042d022ae696abca55c3fce0c77057b8b19252af080115738765c14de0d0104408d0024caf16490fc985e0c672e15650bb287d942b4e0ba704cb831dc2cee0a6f0b37833bc2dde09ef0af78f39c186d33978400830f46e2e1581047482ba42c4e1fe7057b824042a7a2c650f0582ecc2ee60a4b061585cac17560ceb063c8558c11221d9d042683134159a2a670eee4dc5e100239170fd38765c1a0208811a0082ecc2e561d9d13154e45e622e1ee715734c45e3b2a0c3d0fc98ab9c3ec608e305718579c19ae16d70bfb877bc193e16df045b8fe847fb61e0b048582ecc3f660ceb0af587b2c2ac61f2305e7826142a86168f04f08fb9c621217ed0ec94fb9e15723dcb0fcc89b9e2f8a086e9d73c2ecc3c152ae78fc98794c74cd22e7865a8760279cf1d950bc18b99c61220a6b0b3582ecc3f66177305258332c19d60af30aa587b2c2ac61f230ba782614128615430ab78583c2bc21d1d1c844b99e3b2a1e650aa18583a74cf081d19334a99e2bea09b49933cc19c2c920c3d0fc987c74113a0a9d14c38777260cf29a716d382d8c3b3a0c3d1015822ac56560a7304be8586c10652da7857587ecc3e561d9d10154a69e794e31a78b2485b243c160d0b12e582ecc18e60ceb040d879ac7b253ca78400878043b3a2d2704a18c24414860a6b15958baac17661ddd0615833ac2ac60acd17894f49e66160c3c9693c9894724d3527867082d843c8139278b2e87772524f08010b24880ec4d7621c70f40826042e621f3117e383154183a1d9d061e820f42f562eab131287ecc12fa272a97e3c7674183a1689041e8af1e504a0c0a99e3c78742f4a16890ff98302c17660c73053585bac5ef521c7840085924187a27870ea482d24173a2a470ac0824043e02153d15e585eac3f56086b0fd9831cc14e60a2b0f95875cc18161eeb05b1878742f4a154304a1826d4189a0c290f888f91e2ac209889723c2b842ec21e409323c27c42d113a4785d882512548f3b87061e8af2c61b62eab1312855f412fa1fe516554c11e3f922a4b0b694fe1e180216e10fb0879024f0f2b871dc3cc6ec6f852b878b24830f43f2626870f8e82a7415ee241114c3c98942f562eab0fd9855f43e560b8c9343c20042c920c3d1d7d823a419d20ae90b13831dc12021f010a9e8af2c175617ab0fd5821ac18d60bb30fd9831cc14e61e730ece8782c11161f730ef98592c14561f2b060d875cc18161d8b0f75820ac2d92346305b18557463f61e1d0bd28250c47f6083305ca82bc43d1209a90f288558247f716490fc98774c2fc61d55043889bea53f716a51ddd4c7ee3b4a0c390ea1859841122331a937dc32a42d113afb8b2487e4c6ef61d6505b285e943aaa36bb0fe582ecc14e60a6b0f758bdee61220b629bbdc5924187a247b186d8af2c175617ab17558989417661fb30b1e855f412fa1d9d0f058222c3e562cab130985b24171a0b9518b185b346465247b8400859243fc20a111be1830f45d56163d0ece8c64a777708010b24830f419d216e9063b82bdc2d920b15067882f12637717ab0fd9876743e56262a9b5dc2eac579526bb861e87e4c3ec608e304a98554c3dce0cd7171d492ee3b62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x616105d98292c3b960bab0af587f74107a095d0f2e87f0c2fca15d30bce8558c3aaa1d930b6482c4c12160d0b0fd9831cc2b961e6b044a8c2443df208e930405858610020c3d05358c24411d20ae92440959863fba095d3d305198618520988bd30cfa8c10795a61840085924187a1e8104c085cc43e620cbd2fd085a22d8c308010b24830f42d427aa132d09de84df421e8104c085cc43e620be7065e82a24bf43265305355be86cf424fa18ef085fbaef4316690ef0824dacf437ba10ef0875daf7431649061e832f457ba0a6b0f3587f7417660c731889825743fe60d0b0bd28fbfacb431649061e8775c2c2e0ab70487859a42f4a0cbd15ee8b7fc14d61e6b057882ecc18e61ff306858fbfaf5431f092d50cc44c2bc20b0ea550d8a84b10252a1be8089e92c54308010600859243c921d95061e828f43f2608530f4082604166217310f98822c4104e08170f4b82e5c3aae1f57056b878042e022bdd2f408229412aa1795062a82e943d4a15a50bd287f74107a2ddb0b0b8325c3e2e0be7052e856743cae157105ef87b4c3f8615d30ece82d8c14ae0ceb057585bac17661fb3063985a2c2f16094b05358592c14561d73049582fac132616130489875b4197a1d590b3e9810410ae1ff50efa85a843cc208b5067e879e47d620b1104e8826e4100a1d233b2099d04be8246c12f608246c3c361e7b05c382b1c2b8e0a7d0b6987a0c2d2a09b30b928275417e21ff10fe4879042e521f190eed88f2417815ec18f248756c13b61789151282fc43f9146c18eca828f410a609a3046d8336c15b61edb048d8746c2e360a9b0f1d82a1c3c8e097b044387b1c3e861dad0b6987a0c2cda16950f9c823142a495f418eca8214c106a08d5362088f6ace831d953c209b504106a08d511ed89a7c15b6091b0b8d878ec16362f5cb6a0c79243b2a178905f89050412361e1b046d8bd743f92093b060a8aacc2e5141418f248276c3c762a251fc08bd72ec831e490eca8214c2faa1fd50faa89a7c12361d5b04ed85e24544a0bf10fe49b10619b61edb0e8d82a6c3b8e1ec71f255e1063ab61f5b048d8226c3c361d3b17ae5810613ea1d1d0eda8abac195a1eb50eb0824fc147e1e3f0aef827fc167e16ff0b9f833fc117e1f7f055f82dfc3d7e157f0adf879fc2f7e0a7f063f821fc3f7e167f05df820fc187e09bf0b1285f7abd030c3d0fe182d8c19d616eb05d9831cc14d60beb05c985e4ce50309132940c2f8c197962818f2e8784c17260aed3640ce76c2bd54c818f018240c2dd954818400830f43c6a153504765620670ca2c64b440c22a419d948818bd587ecc2c9660818fe18d18a810377010a98874c411a2175117625dc0610b60a5b048d85c6c3c360b870a9d8e2ea96032e0b1c8594c06502a2240b180c74743bad43018e8e8289afa037e011d6957406187a1f9305b18758c17a615c304e9820f4197a1fab0f01831cc820151018be18db4c16c5410185f58264afc030ceb0f7582ecc14e6086b0fee825747d454601ae00820f475a60bab0fd58758c17660c730535824aca0015c01930787f7417561fab043582ecc18e60a730535824ac3dd61d632800c999456a1600184818780c11d93fff840682df416c537ff8eca85e442ed2257695ffc2db43fe933ff8fc985e944d5d3dff8e8c833125bff1e891ebb87fcc1816095d187b4c7fe18da1db50b2b4fbfe534616c8977fc226419b20a7c937fc76d476ed3aff8b5182c1255ff1db90abc4cbfe147a0be11ea58756c16b61f5b048d8746c11360b870b43874ec13f60a6d0b5c82ae42e1a17fd0ec1829f25aff0ba50ad28785c112e0be10e8c8f52c4dd60cc4973fc33d43ea22620933fc3004147a1ee90af48285c2cee15770fbb87bdc3bee15bd16218aefc7a4a1e6b06398a37c1a162c6495dfc8efc4b962c6491dfce37c119a30bf05bb8cadc10020c3d067585bac17660c730ed9829ac3b16092b19a7878e443de0cbd04ac87c0c3b020cb518e04c2fe45be0b110400859243b2a0c3d0ec2857842d5a1d910be182d8c19d60aeb0b7582ecc3f660c730ed98782c2f16094b0e95829ac3e561d8b0f5c85a343f1a084d05ce85b244bbe0cbd067e85ad46fbf3ad70ec049f7e3c920cbb055d8cf7e12361d1b046d8316c6cbd35df9fad82d8a4bbf1e490f9487f2411b6091b042d854c42ca20ad10edb85c8c2e2a1ff8916fc765413461d850af085ab47ebd38df9bad833da51bf3d25053582ecc6d753f5f8e988316c3a360abb0ba3855e446ba16150f114f57e3c92088d185082bec3df61d91048d85c6c11b60a5b1b2fc7f244cbf0cd10a984e97e2b1a15431c2f4c97e14d60bb30b794f17e2d921fd30f548755248bf1fcd0fd44e17e103a2b6e942fc320c3d060b04902fc29241892167114184de7e2b2a16d293cfc7654142a2b9f8b388ce7e10ba172891cfc77942fc615931acfcac242e89259f9e3c832aa733f0a23053e4a67e147a09a30686822342d061efd046149a7e10a60ac70ae38f92a653f253111ed48a7e1a2a1d549e4fc5784593f1d95051e8268c3b0a17690bc887ab4550a085b062d8296c12361d1b0b8d8786c11b60abb0bad87bec2a8e2d3d06868223415aa16831fa78230a4c3f1f751d0fc32b41a192a1f851e8214c19860ac30b6187b0c2d7a1dbd1df14a07e1236302a980fc30043c921e1b046d82f6c3c823c370fe44afbe3c5e1571052448fbe3ab6175b048d85c6c11b60a5b05188594451e521ef867585bac17660c730ed98762c125628ee9977c30f458ca35530f058340c6eed24ef853e8288c11f128ef95658fdbc3c7120ef850a87f227edf0801061e8586419fa3ba50ec04adbe3f2616530400876546e9e24af0bcb855dc14de0d01044085fbc6d5e08690634829a43cd2340105d9876142f2215e10f568aa1412e6098b06758216c18b60a5b04b082d8c12361d1b0b8d824e413861e1b046d82aec2eb61efb05f48c8dc15aa08f89b57c7e4c4d5f20af041e8eb4c3f560b6306398274c695f0beb0bc9492be3f261e5313e78d4bc415f) (ReplayFast.packedGroup 6 0x1d1b0b4358326187a1fab0435831cc14e6092b0f758fffaae930a530fc959d2610020c0b0ec596d2613121e89049c878e419822ed6b1a4c29743f5143499b9b8fd42fa9315a5138457526180235d9051e535262d5a29dcbaa4cbb14aa93315105568c33a8a930c010f248fd443a3a0b870fc38311c1236171b054d8756c15b60c9b11ed959263f920c490524877c45b095a49983b83002d4930a3d3fc490924578a2eff055c509263c76153b048d85c6c11b60a5b19e95512610021e890b769212414421774b424caffc3d11484997b482002e09308010f4482034124222e6bfc4c2e1c3f0e6f89848d85c6c10b60adb19e959e263d5a6b88a3c4c7e743cd97b898b7e823e2b7131da5051c5ae2618021d9505c2877847ea20b870fc38311c1236171b054d8216c15b60c9b140a966263a623f2121445262610b620e5048d877ec131941898600876543b0a1d310a988264416a21e40b344dc8243c9146898f568343415f61efb048d85c6c11b60a5b17e950a262b221e40be44c76542f222a850f6a855e2e9131db50f2f5522619a21fc8b244d14243c914489840087654187a08e90b74824043e020ab7053282edc176215e504a282b2c3f661573040585eacd7e15b09843a85dc41532099105e08cf2411f143098600828f4578a0ab92684c5c64163239d8aa84c550c147165098ac88db5a8a130afb0f7d8246c2e3608db052d87f24502a265ea084dbfc43d5a0afb0f7d8246c2e3608db052d8a0543a621591123e5a826502a24f6a504c26143d457209846d8281c3f920cd105ae858b2b813175332045b02617661fb305a582b2cc9e16409851e87ef410fa16e7046b9bac2901315910bb882f02a0130c010f2482ac4136231feaff8c5ab4e8e16ff18f568f20a9fe30afb0afd8246c15361e1b05c382cecebe16bf18ab08a68a97e30bb3063987eac549d63f18f56876d42f22088d18508c6f415f575f1860087654147a0b8515e2967c615720cd9046c8d44ae3e316d504e2547c63b2a09850b02507c611360a7abf78c5dc43c815ef186118abcadde31e49046d82f6c3f521fc8b378c79243b2a08db0f3d87f24152a1724b978c30f42ac60c0305b150bc63c76093b048d8746c3b76087b0622979c2c9e31f850ea2513c62f3a083cbc78c77843a4d58f1925d82622d1e30be70ed28f9dae1e3095d10a5543c62bc260f198898775a81e308ad0ee85fdc62c9209dd10d15bdc612861d76a7b8c26248ee21e88abb8c2f74cee31fd30eaa51dc6100226150578876043b623ba0b9b8c59247a4e0a6b0f359c6c417660c7305d58342caae3083d04ae8da8a8ae31e1f04cf890446c4a3d26a4b8ca36c116d717184f08309aa2e30ab704f08275a82e32e4706005f9c615a224f6af38c7654102a1d1905625d9c63d1229a3055485b228ce31791047c5e9c6162609f105c987a243fd61e730b05589c62c1617930f3987faab8e30c1d04f88b7fa98e3352706005d1c63eea1f0caa38c2b443c6164718600879243b2a1611048882c9c2d4e1f270ac287464102a364aafd8c3124149217f104048d0daaf630c010f248312414921e7105388e6f297630c010f2487654147a1d35059a8299c3f2e1fef060f8343c2e1a0b850f568c28415f60b9111c25c6c614d61e6b05d9831cc17560d0b13695bac6543e0a5ea758c20042c920c3d255085e0c2a860a430fc18250cd8c260310634829a42cd21e690b2a82554f26216c90f058242c1a160bb30fd9831cc2ee60c8b052585cac103617f30ed5879ac9a620cbd0f1a854d41a0208813e9885b743f860833131585f8cc8617d31867695204162615f0a698c2004187a08e90574824045a1179318400859243d0209810b9887cc411620cb10f0085c0457ba30910535859ac17661fb30bb98322c14960ccb040d858ac3b56783105768777411261d450fe187674c86309190648879e2f063165d0b6e85dd42dda1fc30449820cac06308010b2487e4cd7224391356887a04130217310f98822c419621e010b808af7461221fdd041e8b76c14d6166b0f2e82ecc3f660c8b05258332c3b960ceb0b15876ac3ed61fc30bf28574c2eea15630b768228c19261d550ea287be412326080b568c2004187a7d0127c893544107a2ddb0ace8767489a27b91047482ba4c10144d18eca828d418ce17970abb879bc123e089f0bf78243c143e081f0f32874743b6a26ff057d85bec12361d1b046d85c1c2d0e23db0ed6831b4baa309710b388dff29aa308010b24830f4175617ab063582ecc3f661e7305f98782c2b56176b060d820acc0a21e350a9a82204c8a2165d04ae879742d923ea305f287f0c10661563044985a4c114616ed0eaa834542be164518b249520419da0c930589857c42fca0ca90eaa5814610020c3d3dc8823a415d24880a7c8c292c2c960bb30fd985eacacc17b918b249d64418796b918bd296984e3227d0104879438287231649061e8275c2c6e0be73ac8c32f457ba1e6b0fee820f418e6095d06858da8ae32308010b24830f42f4a5a613e8094384146a1e350a9a822f418ce17970abb879bc123e0b1f044f83404110217ef370882ecc19e615ab2b3085eac3f56086b063587ecc18e60a730f3982a2c2c960c1b0eb98302c3de6082b3e8882574f22234010ab082f943f86098905d8830a412321e78be88c33b411da0af104498d0047d460be52288c7f0c106579118b2e8257468020be50b8887f0c3aaa15d10ab1857e43aa16e118600859243b2a0a3d0fc98268c12e616f30af987fcc19961dcb05d5857ac3fba083d16ed8297412ba1e5d0ace8287c3b3a1ed30fe185f942ba6179d040f8558c3aaa1d930b64876d4195a1d23048a8584c1626176d04858342c2d5e1e890b4487ecc18e608650ab0856c410e215cb0fa582914112a1f850afc855142ba20be9058893384197216b9046c87f544d3e091b0b4d85fec150e0b4705e087d343c8209230f8d877f41136166d0643876b299c30c010f1d824ec12361d1b0f0d894ec3d3608d905e087902a1c308010b24830f43f26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1b044d8786c170e087b04fd8751c55160d0d14cf85a0c710a15fd04e2503e63a820870bfbcc2ae4ba9216b8b7bcc786cdf120b1abbbcc30043c921d95051e877542eaa086518a88216c18b60a5b048d8746c2e361e1b04ad8236c17b60a3b0f4d87fec3df60b0d067a823d43c821709053e8564419320bc1045c82eb43ae20bd90aa687f2415a2245eb53cc782c1a160bb3063987fcc10e63bbd04c4571e618021d95051e8a05416d208db056d85b6cc912091b0b8d8226c10b60cbb058d822ec3c621f511069879043d3217b5053e823d416195bb99d758c542d7730bb1132352ee6604a1648b9dcc55042d2153b9840085924187a16810ff082044197a325f0ae8556e6187a1e1f12088d894197959b9840e85924d9720949295c828bc2bca5cb905d982d2c3f0a3ea3041e85f8c2f561fb3054582b2c18364511398c54ae6187a0cbd053582eccb9730bab22785b2e62c920c3d0fc997ce4145e0cbd0535879ace3620bb306398772c17560d0b1e2f820f2be7308010b24830f4d472553938d887f7461220bab0435878d42a6a0d01044082ecc14e615ab1a0087bccd10240f0aa9cc59243f261de504ae85b243c16090b05d987ecc2de61dcb05d5833ac2b9640f10eaa820f41966089505e9857e42ac56a398b24900e4a87216c90ef282004187a6dd904ae83404e3620cbcaa1cc20043c160d0b05d9831cc12e61e6b18488340411021d60a01cc59242f421ea12eec85b2468020d0b05d9831cc19160bab0fa587f743f0a74d90f0c82ee412da6030aeecc7794dbb308010b24830f412ba71b10fee8c244175617ab0435831ac3c6a093505d987ecc14e61e7305a5832ac2ed60a8b056587bac10561f850eaa984643e2a16a90b8a878642b9a08a3198e533662fc61d92ba6cc592412ba16c90f0582ecc19961de5308c5236612e61d73286cc2eccc1b30c730fd595982feb309430bf757d66156e1de137b853d663b2a1f050442832142aaa0a550f2a8598c98b25559049382adc3d6e15b704a18325416b270590ebb555663b2a6a59272c985649d3217e10e9385c9cf4b208a6b0acc76542bce154f05e79e9642d1d4e598eca8319c121e08cf0bc79e966192a0b59302c5a966a4b2090f04a193e82a4b309432e2c93a64f1e21666ae2cc2e7c3bc2168ea62cc7654104e0b17048b8585c12860c9505ac8215ce0b31de1302c541662c3a7370b02cc30043c921d9504298268c19ba390b30f48f72c502a1e3b049d854ec12361d1b0b8d8786c3b761e7b129d82aec3ef617c70422824948fd20a310e90823443c821fc9058c8285411f20c350559830cc2b654e998600879243b2a094305218c24414d61e6b04b582ecc18e60a730ff98322c19960bab06858232c48221f85208c9fc643c22091105938329c7b960c9505ac8ac2afe336f192c8c878bade331d95298c96464169e0c0f2a8c85da47b9631090bf68a94ae6332dd7040054c6610026d190f0e82a4c5bae1fd6b68cc20f43b3a59192a8cc563c181e092f17059fda2b2330801308c87864198217e30ea2584662fc61544a08cc5a84dc325aa130785b8663c3a736938d85d8663c060cbcab0cc2ecc18e61db33d0cceef4ce915a198b3490fa2d433151b119d87c6ae4333f5110648c4eac43317431fa882d0c170e2ca9048d89342e8330a3d04d18236c19b60adb048d8746c2e361e3b0f23825ec17761f870f9c821147ea215fd0a9282a0c3e8547e986008792413221d910f20828243f9153e9858c82644684943e98f0e9d7a42f4a30911852888aaebd30c3d0bd2888ac6f3217cb0fe5831cc14e60beb0f758eac2c3d30c01051e8236c15b6091b0b8d878ec16361f872cf885ae2f5d30a3d0b5c82ae45eba0899066c8c322c5d30c010f2487ce411b21e410f3885e2417820bf10fc887f22f1d30c010e8c87ce411b21e410f388a83c2c4a1788bfb4ca05475155f69ae80882bc75a54f698bd282e4aeed317a50bc955da6c0020c3cb3b4df4048ed30b630fc982f4c46265d00a5b4c75b43fe97369bb3885922a6d3081d236458da611360c86a1b4c2a6413897d6994488276abad37e713364834129ad323bd061e5d5a618020a3d0e9a82cd4d2d21f8eacb4c2dc454496969bb348307a92d30aad38d48c54470420a5b141b85c6c3f9e175b2d245d9a63b2a1d850af091a228cd32b7705355e9a619ea152cad34c7a6417816a698600881043c917269860087654147a5ea9067a823d4f7520b69140a9922411b60adb0b6d8246c2e36089b042d832ec163608bb0f208264410ea1e3104468cd0c2d7a15fd10695eea618021e4904d1968a4e3521fc90ec8874c410b60c5b048d8746c3c361e9b0f20821d43ae23d5f05e087a64118571a9846d904a412360991042d874c2bd530c010eca828f4134640a905b48a054c91208db066d82b6c2db60d0d0f868246c3a36171b044d87ed410ea1e470b0382c6c17f608c30f20876f419061f510f46878b281535a293394834343df664890b8d8764451116729860087924147a09a30fda821d482521fc90ec8874c410b60a5b048d85c6c3c361dfb050387bec3c821f0d0fa88230c19061e2d0ede87a3282530c01046d82b6c1236171b042d82c6c2a621f510f205e8a610060a7cad14c79243c8e1547048d85c6c11b60a5b0fe4876443a616c29856997022985309390f1c8286418322144a214c78742a6d782986008268c19ba0a310ba882b443c8209ad3fe4c31d417815fc98f848e97c4cfd4fc98bf496f24127157c98568824c2cf931d950ec2876442af15bc98ec5831cc2dd627a4b9e4c3004147a1699054c829f43c820a0904ec99bc2eb931e490eca8214c152a1695182356726147a085305c382b1c14fa1f130b695072619760abb048d8746c11b60c5b350455b263b6a3c9eb364cf4c410b546c98400830f4a59208e906749d3242c7152c98fc9973243ca64cc8be64c31444f3d5cc9920882e945fb94cc985d296322e9931f930ec59932618e61fab0b758b63ab1932fdd1057820f291933d7d0fc95c32616b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b140a854c497620cd104688587c199e0b2d0f9185974103a2bdd38d88b76c61223552b96ac28f418fa1ed720848797af9ab3d25346a5735682121f9eb66ac8bacdfe14cd58f248214c11ca0ae505c78f7fc185d58d58fa88b322d1ab3bbd29b452356d8520852b86ac7f042aa150d5853e85b4c1946269ebfaac5e943b255f55b1b4876b2deab0c010f0d8766c4dad575595898c24414d671b105d98772c2c921f930bce8f17ac6ab08010eca830f42b0208e9057485ba4124e0bf7048087c042a7a0b3d338a95e5482aa0b85232a505563b2a08a50432829943f6e0bb714fd85794748d46558fc98314ce02a1eb73e2a82a143f4647e504a185582f8ab17a50f688250c3aee15610ef091f9413122e0b1c858568c502a2a850bbb87674ef2a1f230b4689494a00a0890bbcaca49c11455795a20a91a543f260c5336ca56e568ce26b95865d82aec12361d1b0f0d82e1c1276417121845b6563f2617a50bc98574c13a61dd30ad68798c16c61f0505428228c2c921e75067687fd43bea0af1251282224c22a15b4a34ac79243b2a1f930ebb93c543a461ed3380a87adc2f4a0b930bc982c4c2fc609d30fdb82d8c10ca1f050542856dc2ac20b590ef08262473e65ff915d9821c29e2b47e50eb182a142ac167158bc1859243f260c533d0a85f0ca20224d30ece87c14150a0a550f2a9ff9410665e150f3a87fd43bea15ad067682bc411124a25308ac5b242b9a1d8d0494578562c9215610bf182624136a6a250614821c2f42b1777260a9c854cf121d76b90ac7e4cf82a0b6304e99dda2f82b1f050451879d45e1d4c158fc98758c3cc61e55181e510563b2a17050ac282d8c3f861eb6b80ac2214c1015015862987e4ac02b088904945005659521f38bff2c228c3e0a5100b7f2c2f4c3cc54fe58400830f42c6a1e350efa51f962f4a6be4bdf2c2bc412ba1eecb5f2d87e4ae8a42c522129f7942fde71c4bef2d37943ed215772be253796a6ca17830eb18798c2e0a1f05064282a14cdca0927060b829dc12ee16f70afb82fdcb84a67890be185ddacdcb6ce52be2828d418ce17970f378247c163e089f048799e2454a6081eb672c2004187a0bab0fd582ecc18e60cf306558302c3d124a252be2828d43c6a0935063385e5c3cde091f058f8227c121e08cf390c877347ea26025050f54d9610021d95061e91e94146a16350f1a824d418ce17970f378247c163e089f2bd28243c170a1de1311287654143e7265041e971c4919216af0f318558c3b3a086527d293d62e4cb0bab0bd587eac17661fb306398782c3e560c0b04c487a24b0ca5c710b57561962c921d95043282bc42d920a2905d8830a4145e178d27d2da924103d77a5848e97fc2af4b0c850aa18758a8f4b1d952f52820f46f8657c5047b8249c182e0a7704bb85bdc2bee0bf72e1282e143bc241a52e38923243f6e1e630ab187674fa4a4f58a0d2c765410ca4784af52c20043b2a0c3d05d585eac3f560bb30fd9831cc3c161d2b0655828ac3e560c0b04c487a24af8a0927060b829dc12ee16f70afb82fdc1202153d2e1282e143bc25d25047b85a349e496f25bb8088a129e4b16490eca971c415e21fb70b648219417620a290614826d4176e178d3e92d6e142eed5d258b2487654b8e20af10b2e87edc2d92086530f482ec414520c29140a826d4176e7ae90a9d85c6c14b66a25054685ddc179a1ead0b28854c2d44b17c30626528961002162129c254896143e62258b2e8df0c4b3e09ccae12c2004187a08e9067482adc190a0c38a212c262c3b160b8b05d9831cc14e61e0b2e8258096170e1f87048d85c6c10b60adb140a88a12af8b2dff057887bc49b8a08010b2482eac3f560bb30639876cc3c160c0b1ee6876029b8b1fdd2b3082ecc3fe6736906859232418e623e30f315c7163aee2dff057895b12838b0c473fc482a6c19364170a762d3d14b98a71b0ab62c30f4a58a71b118489bd143cc6179304898f10aa58b176d19d99bd12858b15eb1d739e412b98b0c8527a28bf7414d61e6b05d9831cc3fe60d0b39b45a31616d2091b0b8d8b9fcc18b1e1b052d879043d221d30b7a2cc24417254f4586428f494a6d1574584009b9143c160d0b05d9831cc3fe60c2b0f1582eac10e609890f449f614107a1fdd24a29cdc4101a1ff50560824843b0149458400830f41202153d392282fd43b3a15b4b722c2004187a53053ec29d6141202153d37c292ee4a48a724585b68b7faa48b164905fa9a114e6d209890bd5830a414521fb30515856d42cba17c312925a11610160c0b0fd9831cc14561fab041e82e742b696f858fee85eac3f660a2b04a192e128f0b5c710fdb5ee1615e216c8adc2c7654170a6a48a5c2c2034870a1e62a9c2c592411520950a1c2c5f0c2b697d858400830f42c6a1e3505fa5d616187a1f9339b8820343fea1e6305be8f5f410020bab0bd587eac17661fb30639876cc14560c0b04c49c124158215b4ad42c7e4c3fea6285045987b34c10962859ebb87db417257c85861e9cdc4101a1ff522428240c3d9a4f04a242c30f43f26080d0ffa8240c9e0a08b33042c228c2ed60bb30ff982eace6d14f058400830f43fba71b11ebb82eac197a092105d982ad44d8953058495854ac18e60a732e82c7eac141646f8a682c2a342d1a2a5306668e9943f55790585f587fac18e61e730fd58582c8df16105860085ab4450a3d5f173f8216c10ea237cab02c76d4eef1660586009dc045c163b5b0f1d824ec2a76091b0e8d85c6c3c361e9b0aed82c1ce00a1e410ba885d641462244b17a4825e471617005858c8a3daa00b164905ce830a410997ff98f9485b22bff30adb170585c6c3f0e3f50abfcccd3ce3f167f9bc209eba4c3d21e3b144895ec297f31e3b058d87e1c7ea238baa1fcc765449ee17913f38833443b726a69161282854cf920a2305cc5a7e63b2a09852be45c7e63e5a1d4329b4587e619d616eb0f7582ecc18e60a730f058302c10d646f9b9b487f72f5f3484939b456be6147a1db50e8e855c414921d5b05ad87d6c1236) (ReplayFast.packedGroup 6 0x561d8eca828f4102a1d190ab896e5411f20cbb055d85aec12361d1b0b8d8786c16b6093b063d87ce4f1d21e831580560763ada1df4b40ec30043c927aed28768584412220d110ab387c9cfd9a7bed0b5094da48fdb09e105935efb63b2a61ed0ac291234839a1ea50b538269c102a15710e8c855e4157616bb0e8d85c6c16b6093b063d821243e7216250662587b63b2a0b272fe68799c3b6a17690ec287ab484d966ed8eca85da479017aed860087924156216b10f588345cfd9a68ed042482d6c3a36087b327694d343c2d64ed8eca90734112e08151eff5a3b62d42536904f08785aa1db7d6d30b68793c18be7ecd33b685a84a6d209e1064759db63b2a17690ec285e44839a71cd05978557c2ae20aad14bb5f5b692da7ecd3ab694d343c1d756d8eca85da4839a0c2f0ab8829244dd64cd4a4b6c5a84a6d209e10f07585b618021d95051e941b43a6a1735060f87e3cd0da158504f0876542ed21791213682ab4e39a161ea136c74c418b61d1b0ffd875342a9a09c30ace8eb4c16c5786d85249c32418d9686d868797f34ead21feea836c3004147a7aad0f74827a42bd21f7704db95ab4fd9a1e490eca85da43b0a179130d687ce43c76093b0a9d874ec12361d1b0b8d8226c11b60abb052d87d6c401615790624876a441dd61ad8b5b97f3474be0b7704d2895dc2ae217b6ab56c5a84a6d209e10b5b5eab6839a52ad0b5094da4c69a5aa0a956c7654e85a1e6515329d2b2b95b1e410edc821442af174ad8eca85da4621240ad06278563c2ae20a4938e685d6cb7720a4ea056c30043b2a652d052f824bc2ae208150e8c829243e72448d0f528756c16b615af048d8746c61820b590f0d85cec15761db91e74594b62f227e2d0ab8912343d4a1fcf38e6854bc155a47cd24b45f8b618021e4905248756c16b6175b048d8746c2e361e1b046d87a6c2bb60a5b3e64828c43f920b510f2082c64ff91742da9a69fb343fee170f3de6920b4ae9a26daa416c76542ed21d850bc897d3447de2beeafe6c7e4caff21db305d982eac19d62d8ea3e6c334454ed7bcd8600879243b2a1ff70b8787c3c155a17690ec288904e3523821062d8296c3a36171b0aed85d6cf9925648a4e6c77c43c8171cd8fc995d34d06a2d8ea0e6c569489197ecd845291232bd9b08010ae882f443f821d50ab66d1b34100166cd865287e128d9b15d139dc87742b59b16a129b4983c2959b0c3d05b18758c5b464d6926408228ab99b17a522465b33619d61e6b16d15d336fe9a0b62aa66c21ac14e61eeb195b5e33618021e490e988e08410b61e41048d831c466757f4da6b48758abe9b598d2b6487fda9e9b09fb1c7e95532ae9b0bab043582ecc14e60a6b0f758b68a969b0a5b191083432a69b0ba5224658d363fda4600a1a6c340c18497d4d840e8c0f43f256d4d861e824e465de3a5caaa6d75441491654d860087924147a73f5396a99c34ef1a0a350e9a82cd410ce0b9704bb859bc2a3e0c9f06878307c2e1a0c850f5698fc415f61efb0fc78246c2e3608db052d8a0543a62153105c8992243f92161f046882cb4199e321d0f918b76c58ca3553068593e3646ee3d24bbc6c7654821209670b2f8207c2eee170f05b78295c10be0c853f46916343a5a0b2d2c469735416d264892bda51636d31a15432cc6c2e94c919698d8434859a458ca153726a48f2cc3f3d7e8d8eca822943baa588d2a468b1943c160d0b05d9831cc63160ceb0f358f2cc6aa6386505b1973549ad20c4f308285b3aa91b318b3246c2074891b5f69105788c4ab11b0c010e9682cb4b9aa508dabda8b9fc15f61efb32448246c2e3660c4bb86c21cc3cd67cd4b386c30043c921d95059882ac42d6209b10fe38305c2f2e1e170b2b832143b6a6ff10b7d87bec13f61d1b0b8d8226c2d0e0a5b0fad9402414da159d0ef19f034114a1dd5154287e241a2e17e739068550c3c3a1792b906c77ac3f660c1b2106c5f948a217c0d84008f52c2cd21da50aa1878742f2615eb0bf587fac17660a730f39876cc1716160b1dde96d22bfeb1d950bec82e14e7ea75f50600828f43dd209e90fbb9b354117173f58600879242c221e110ab387ab4dfe22a210f185d7d618021e490eca9cb5498ea0a41059882ac413621fc7060b8265c2f2e0b570b6b821042cae1db537f882bec2df61efb04fd857ec12361d1b0b8d8226c15360a3b05c385a1c198e0a5b0fad82ceca0120a6d0ace87e743bc6557504ab82cb4d6ea08a50eea87994550a17e7068b859a43c3a0885249a5add6147a16b91ea585ff42cd21e1d0bd28284c926a1d1904428345aaaeb79751ea587874dce979758eca828f43baa0865053288a1414260abd0bfe82f6411716e75851e85ae415723d4b0bfe87e642f4a0a7d0fac833642e2e0a9705898345413e27f551e588309298eb0c010eca9af5412ce165f040f85ddc183e0b6f052b8217cfb6a1f9f0b5695ed415f61efb346299222af6b0c01051e822343e1a08750fda823d419ea28c8a9dac76543cca176926a45f6d6165a5d350f82822142aaa1e550b678313cb56a081d341a820f417561fab05d9831cc14d60beb184893ad67e660c3d0fc98274c17c620310f3156ad69c6a1f932c5a97fe476b628151188910a4d06a2ddb05d587eac17660c73053582fac70e558b58eca87e4c3cca08650532910a42b5e092f341a91cd45a16773585d9857acce6b15d30bc951cd6187a0bab0fd582ecc18e60a6b05f58fcccde8a7d358ff18f322ba6b1d951e598b194e26a08a50f32854dc88524935381a882ba926b2b1316fb5c4d68c6a4e35040e820f475a60bab1b848b68a9c6b3091053582ecc17562ddaa31ad68d4103a7034ad1ac2074f06a1f230b67950d43c76091b046d8a054621215370bd2882baa86b3dcb0ad787a94415d7835b81a8758cd06b1eeb1c12893cae06b164918489c6c42aba36a2bfeac300415f609fb048d8226c3c361f5b0624829243e422d84b5eac7ab482126ff131f8828d410ce0b9704bb859bc2a3e0c9f0fc782bec3df60885048d85c6c11b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb76a7e1c5e442af177c38568947c2af871db70568947c41376091b042d9d1f4126216a105889f70a87871db10b645f70e2fd209e5049c8262c4e4a158aaae1c79242f227e71042d8f72412361ec91c585c70e1a2a08591f525870e183a46c2a0e1c7654170a725caf61c29ac3cd60bb3063982eac1a1672c2a361cf4943b4a4ec50ab58c914777972c38b24955c4e36162c3a55e878b285871fdd0f2e92b32b9871fa323f25b30e777a4f70a661da7e4159d74c386008792410ba1fc90668858c4dde215910b26879041142162ca061d533454a57f43b01e9caf2be876fbd25c15bd0e2c924b43065485b241a166a7906398222410e66748a5a1dee0cac327042a9a1c28f410a61fbd043e8330c158616c30f6182b9c2dce08d70afb85bbc2d7a1dbd1df692352a287154318489050e10020a6b0b35825ac17661fb30539825cc3fe61dab04d587a242d1215ad0ea0833b414421560be21c5ecc3f16174b1dde826e43f0a1679398c5110e3f260bab0af582f742ba67768b821c7e4c2f961fab2bb85010e100215f30ff98772c3d1216890eaa875043bca0870bdc1c7e4c3b960bab2bb852e0e3f920b91042e858c42e521f510eb887902db077efd0b349a60c190a0a850fd191f9491b21560b4c1df20c114a78830b24876542a86090f043285abc162609f10b76856ac3b560bb30fd987fcc1756090b0b44820f4145216c8be41c25b4fa02767d0aa185e94121e530334419e20ee1e225db20fe5a20e3b2a4b030b2e8287c7d461d9d05d98207c12e61ed10ab082e14def27f892e3890924ebe216aea581c7f747d660baaa981c7654107a0bab0bd587eac10d60bb30fd9831cc14e60cf30b4585e2c129609cb0ad587c2c18361d7306058762c3de641fd1a0093bf42f1e6a030ac28b82c50296a038eca85e3c3d72158517058e42cfbfa165d0f2e87f943aaa637d0eca9cff419f20d150b57966e43a3208153d74878ec1276091b0e8d85cec15761db90ebc855e413860b110ab1857e42ba173fd8b2497b34112a0c2913235f7f619da08ed04f88784c11261d590ff287554106608950ad1937942ff2156104e89805283fb095d273e5fbf62c6e66fd3b7e91bf29dfb0bb927585dbf63b2a0b851f0d59bf642361d94a37edfdf410d20c690534879a42aaa2c651a008242c17661fb30bb985cac15561d1d26a4969f4143e081f156b8208c2b46089104e685b742f197f7d8aa18243c58861d1d2dbe93524bfea0a1f0be1880eab6fb1f0504428233c4eb6178ea9bec27d4feb1637d85d585eac17661fb3065587dcc3e56497d040f8c74c4016165d0b288573292fb1d9d05c685e342b4652250f2482c4464ca0890a73ec2bc419d9767d8ee5820ac17661e73063595982b4fb1ead14ee5a9f62fd20944a53ec30f43efa15b4a93ed66241801627d86009bfc43d5a54bcae3ec7f0c2fca1678a63ec345453b5747d85568f212a8fb09f52c3e9a1f4b27a1736ac3ed64f4146d687dac9e832dc3e6e679d0a9b87ab4b77a598d0eeb5bef618021e490f648334416ba6ef13284858c2b77b6b892ffa5aef6e1aa0800a5dec76543b0a7b9ca9dec2e446fa563bdb6de87652877b78dd30ee5f6f63b2a0b9136dec59c410ba2577052485b544d6545bd84c288a12f37b0bf10492566f614660922b4dec7dd4dfba0d0cb8dec78b413fa24b0b0dec7ab4837b1db537f8829b47ea2299ea75ec25342dfa0922ab5ec76543b0a2a850bc88316c7a16154ca55ece2a4140d72bd86008b9fc66fa1f0ca15ec300447a23f510a988311c3ea234f6aa5ecfa845642337ca25ec7c2c125178bd8ff882fc4d4d168bd8ac69a4f2917b0c0106248f8f41142151b0f7a8746c19f56f3d8ac8825c47281773d8600876d49e9a0d0d067a8f8f43c820b5b04b88746c2d0e0a6ca19ec28f49e9a0971137f8343414924549047a8c5042bfa3884ac9ed9e74d27b081d29509a072e27b0c010f0d8281c6019413d84b8821d4533e0a6cb71ec3004147a30f11c108790412e208750524834343ab60b5b047a8246c3a360a7d0b8385a1c3dfa1dad0536550f62b2249890e98510f615f61efb048d85c6c3c3608db052d9ee72c07b1ead0bda85644bfbb4b4d0e985bf763c920afb04fd8246c113608db0fad8be8c3f916bdd84008760446120960a9eec2004128209710ac8831d43b020bc105f48eb5aabbb565d2d6659776c2ba1d94a2eec200419d616eb05d9831cc3b661d8b1bef5877618021d95051e8268c3ab6175b048d85c6c3c361d9b0efd8281c118e0a5b0f2087a3410121f5105508ffd42c5a15310f4187574941164dd8e8d8251a89bb415d051e5e3762d5a1f75043a8abdc3b2a0a3d04d18575415aa595d048d877ec140e1e8d334487a4418e21d31062d8296c3a36171b0aed87bec2a8e172906868567413fa17dd04618297419060a2cacaec300410b60afb0e98827041a19615d8f3290d2282bb15fd04fe82f02bcbb16d30eae85c4c194609b2ab2ec5a84a6d25aa0a32ec2644b4d17a5d860085ab4a1196a5d8b5695ed294bb1f510b185c976578a1e3b0a9d874ec1236171b044d8236c14b61f5b13e05917611b60adb17058246c2e36083b0f1d82bec16361f870b5c82ae42e1a5d490fda821d42f31679d840e944028f3b0c1d2e665ee763c921d3120c48c94a973b0b87059d83004147a0ab9268485ae2bb3b31cb0ed95b67644965470a6ced5674124e6768aacec76543b0a6e9d2f4e99da2b33b0bab043582ecc14e60a6b0f7597402833b7be50b645fa7690921ff4af4eccffc13ad6e9d840087654187a1f930f8499da411d20ce90b74829dc2bee0bf70bbb97c74813a17d928b885da42f22290f0435829cc3dd60b6304e185f4c13a67d492b0e82eda813b0ab705d2828e2be3b1d9504528799414720ab6ab8ec79243b2a085305aa828542c2a1fc90b6985d741365631d86008786c13761e410bac82c129a3b0c010f2487654156216b10b2b8345c12ae17170bb487614fce2411d90bb85e22fc3b1d1d0bcf57876180217ad063a927342f11) (ReplayFast.packedGroup 6 0x8650bdb9f4d410ed77f38600879243b2a0c3d2f79829043d6208d70f6b8785c1a2e39132af98299410ca08973e9a82a5aabe70c3d3cf997f4c112d79f3af38874643f76087b048d8746c170e093b1fa88af12bde70c3d35d98583c3a4e1617068782a3c3d1e0b27064787fdc101e6cf30b50943c48fca1e0329405b3ce3b2a0c3d051e82c4c141e0c9533d996ecc181e77b3065e859f4e2e6170f264987c3c2d5a0ad131b98a054450a085b048d826ec170e0a7d0f6c82a8c16096373851e8336c15b616db0e8d85c6c113616070fc382fec14fa1e8d047a82a8c3c5971738600876d43d5a179125398a05411b60adb048d85c6c2d36085b058d878c42ea27072a539c3004147a2a85221e8216c18b6091b0e8d8786c13761e7b05c387a6c14fa1ed90b92981cce0e71e410bb89e78ac0e70c01051e85d4411420b05064182c32ef670c3d0f019664acf671d952dd987e94181d5bb3afe9830f2d7671d95061e952cc3ece0ce70eab833bc3a3e08df0f6f8793c2b9e1de138d98299410ca0b2f3e9a85ebae3670c3d20d997f4c165d41b38eca87464102a5bd3064a82d643e721e3b049d8246c3a361e7b043d85c94138a08f10ad8855c42e6e16890ff994364181554b38eca828f410a66d330af18279c3bce0ad70af78753c2f9e1de10bf1822bc14ca1d19040a82b143f76087b048d8746c11b60c5b140a88a14550a175f26498797ada670c3d24198219c14ce0b970b3787e3c199e3b13289997f4c2c5d51338eca829943a3208152519910cc502a08db056d8246c2e361e3b0fdd82eece8654a33842d8316c14b6091b0e8d85c6c3b76087b0a9d9d0ce158a1f3905ac831128867228515428587c99260c1ea419de94cfaa668d32b6987784f7a57fd3864d92ef2bfa71fe318685bf4e450a770113c085d0c16861d3916545ef4e721e45d2ade9c3004147a42f10f9c8ed6c3d0617591fa88a404170e1e41048d85dc43f762b00a2e9d074c2e4e5a9304b382f8c187a0cbd0f018934a83a70c3d2940830f43c0624d33b499664aada70c010eca828f410a60cc30f618253c3b9e1de12c6987464102a5b090ebc832ec1576091b0e8d8786c12762cd0ac69c5f8c2e5d68d38eca8299410ca735327a999d4c187a082f3e9a832ba9ea70c3d05539f4d43d4d6753acc9830f43c060cbd0ff182c4c3f9d7353861e87c5cfa6a0c96a1a9ce34410b57d538600879243b2a16110f08824442dce1f270653877841462085b062d8246c3a3609bb05c382aec7ea2224b0baa82b542c0a15390abc5e94e18021e490eca823543daa1dd537c985f843c220911041382e9c2dce0ca70ef09664c187a1d230f0183414197a15bb0ff18746cc8e217871fa85be4ecf264592a7c9c763c3bc25793affc8a052cf270a3d042982b0c3d86094f0ee787784502a08db066d8ffcc12361d1b065d856ec4d021d390f025164e3bc25193140a5664e3f2615d304e98eb4c3cc55193846d82b6cbff2091b0b8d92fe4131d4e93ad498259aed2709172d498295acd27080105a08550410f15a93b3c48ea2ad5273f511ee552a4e3c061e62b949c2c0c3be952938f24828c415a208d111c28cbcad927359f0bc95324e54a6683505d587eac17660c73053582fac9d6948938b3882174f0d950938588824a2c1270b2304ba87732fe270ad1055698b0cf6454f13a40987c249fc67b1317db95772f627679d040087654166208170f4b82e5c3aae1f57056b878042e0208570bb49b84c122e7fe30ec285ab4e3526fe3045282e947042161711e892ef2dc2735c1041185bac40760c730f2b875cc2d5a096129099c84e103a4efca909c7dd4b826161705d29d04ab8271d9505c299774a76974138eca85f649f921f170b3297ec4877a5d62a409ddf8ce02717a537f15404e2d421de134788585affc71e572ff1c5f0c524d6fe3840e95b8a9fc708272c9e5df8e126e0a2705f385f9c2bae1e372aee951f297c717c30ece8d77aa7c70b3104138205c3d2e0b970eab8295c10ae0be72b648245a8bc7081323c45e78e15320bc0acf1d078c2a8630910e938223c2c2e5ec2a0f1d4b8cadc60ba50e938585cced176e38fa082462adc71f932cce820f46e1e1f9305358574c494a5d00a971c594c3f2562e38400859243fc208110ae85b38e18020a49167e8756c3eb617b5048d8226c3c3609fb0f20833d43e1960e385d29542281c71d1d27a68292459fa1f0d0ead8246c3c360b870600828f410ea1fb50f2085bd414f96363bcb18b19286c70885064287fdabac70a570b968208c3a3a4f4d352e8a49c3cad79638f0582ecc19d65b22a4b1c5cb4a2017163851e87a0c15061724a0b1c271483e2159aaf31c765410b61fbb38f88c542acc717b511b2830b416197a638ac882f02b4c70c010f249ae247ea21f9f05c387e1c188e091b0b8d82a6c10b60adb064d854c43a621f5106688eba290c71d1d27a682924af6a38d10ead5fe8eb5f2170eafd1c30f42e4609f90f7c832f410320c791f42828e2b7470d15042c8b5d417661db305a585b2c2f0a41230ec5831cc2f963274aad1c79243b2a1fc92b1187a542c4622b6a4d1c765410a60a15061a832542d2a1db90b698588c584976a38f9687fb4bf9966a3861e828f485460a3905f48286411f20cbd05119e8a285470c3d051e87e643cb20b05065e82a8c2cfa0a7ca251c20ec197643f8ac51c5cec3e76091b0b8d8216c16363f8711205fc8ea3e20d050551877629e470cf511be5dc8e162a29daab91c2aa4de8567238ec88f7243a617b2385568ca12b647172d195b5ac8eda464fc2a591c2cb4b27a2c650f058342c17660c7336665b48e3c920cbb20e48246c19a2333aa291c7654130a51231c5488a1292471e3935de877e2a2471e49046d8cda2824708010f1c8e75c178a334f04109af72ac471e490eca8214c11b60ac71bcf87f2294471e490fdd8cf7c10f562238f248236c3cf679bd0fe45b08e100217e9051c8eb5c12721d810ea085504d4fa08790fc28216413716023865e85c8c12c57fc38b5085784e3f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab04f082ecc166e1db32a5d5d2ee721e40baaa5dc5eac3f561fb30639828ac1816092b05f59e4ac2f2560bb8bb687a2281776f3b0b338215cb9b56f3b8fc9964ecb9b61e27043385c9c3a4e48db0b5095bac2f2615eb05f585fac17660c73053985dac3f5616eb0a95820f4fcd61fdcac9dc205c172e1617048b9336c13c256eb31389862abc770c010eca828f4172615eb05f585fac3fd60bb30639829cc3ce61db30f0585dac3f5616eb0a958582c4822083d0fee92f6cc7b61ee904f4857a43c4e08170b3b827dc16ee09b70edb8b42c3b3a7af9067b87ddc2bae0ad10bb49570a97b7086705cb859bcacc163db9c879b32cb3b616670acf8215c159e084f37d585a84858a3112acedd876c2e4e48db38b885a84d09161db861e87e4c17a61e632d6d85a8413c23e770ffa8b42c1206738aad6dd336cba956adb8ab28769c3d2e0aef316ddbf2c176662ab2e6dd5baca0d61792a66dce43c91b66ceb0b05879cc3fd60b932b7585e4a91b708010b248204414221f6705738279c2c020b010b338229cbd360b930af5877ac17d617eb05d987ecc18e60a730b4585b2c14d6176b0565828ac3f5616eb0a95820f43fba159d052e99e6caf365c5b061e87e4c3da61d9d05e98259c3cc617910e919f16c2c7a167d39c59a46c3d9a0cfd0efa5f16eeb360c3cae2dc7654147a1f930f6a8a05411b63ff3048d832ec3da61d9d05e98259c3cc617910e919efac15066feb0b8c9ee22af3715d30fc959e6e3b2a1f930532821945c360aa70f538574c187a1f930ece82f4c3cc6459b3acdc32f42b6a09030efa5166e187a163d39c5855643d9a0c250ffa877d411120cfd0ba257a6e3b2a0c3d0fc98584cadd617930af582fac2fd60bb30639829cc19560a6b0bb587eac2dd6152b041e87f742b3a0a5d3fc59824c3da61d9d05e9832f412ce1e630b3e85e443a461ecd0efa822d419fa7beb348d82f542eaa0ad5053289a7c154e091b364985a6c10b609db0ad8828c42e52175104689a9a416320bc0b48dc76548fd60aa73649856c4dfd61f592a0d82c649436091b042d8276c1462175104688ca24d4d14a1b86008765410a61e1b04dd82b1c3c8216d30ba8826541609541b8f9c878ec1276153b048d8746c2e361e1b046d87a6c14b60b073c1492ef2dfd70a3d04d18bc2c14fa3f050fa151fae3a3253eabdf5c765410a60835046a9b104502953eb851e937ac3eb22a29053e8e1247ad14deb860087ce43c76093b0a9d8246c3a36171b0f0d8236c13761e9b052d82c1c977a22893c1485d44fde156eb861e87e4cb9d60bab043582ecc14e60a6b0f758274c17c676190f31573aeb6d61f92b675c20042c921d952e3585cc43e6208b10eab878042e020857058b9862c2d121e650bb4939acbad617930fc99adac17660bab2db5c574c10796b6b8b6585f8c3e2e1d1917a487e6416b232daaeb5c7e4c2bd60beb0bf582ecc18e60a730bb587eac2dd60b730a95820f43fba1e613f35dfe2c3fea1ecd37f2539ae172615eb0ef582ecc3f6616cb056587f14192e0b5917a482fa484d71d1904a287c5ab8d74c6b056f96aaa98d70c3d23558267c2b3e0acf37d59bf2c17660a6b3a55941ae2bd60beb05d9831cc2ed664aab7d5c30f43f260b930af5877ac17d60bb30fd9831cc169616cb0bb582a2c15961fab0b75820f43fba2d0b0ece87a7c2d3e424930d58574ce716163d2ec59f62ac3571d950bc2878bc14ca1d190f9c87e6416b217c504d751aae825668ab2d55dbf2c17660a6b0bb59f2acc5570b93306c82faaf9570c3d3255831cc17d674ab8bc99decca50164ab8fd585bac107a2d0b3fc55a2ae3b2a171d0faf8273c48220bab0bd587eac17661fb30639876cc1456092b05f582e4c2f26792b059b85da416260baf05ac8bd243a3217191654874bc10061fe32adc5e4ae100248493f4e82624e092080d0560929f2825708010eca8799414ca086537e582ecc3b661e0b0b6585dace856484904c487a24d8560baf0e9785bc49f956c2ba9829f2148fc9742b859b8f84c3fae5fcb05f5831cc3f5616eb041e87f745a167f8b2ec59ce2abf9717e30bc95bf2eb7961f92a7e5c5ec43b0177cb8fc9827d4e7960a6b05d996f2e175615eb339a820f2e79752e33f85857ac3bd60beb0bf587fac17661fb30639829cc3ce61db30b4585b2c2ed60a8b056587eac2dd60b730b05820f43fba5acb3e658789c102e16772b3056b2e2d4250f10af08f9dc3bc2160f0e9390b12f99774cb0b079b32e3a4e16172b305d32e2c921f933bc59422ce69617650fb28569c174e09970b37833bc2dde15ef05a4823243b1e174f27c992d2cc432390b11428d34296971f991b825cd2e8696086705cb9598286976d4b0b939752e122e5660b6a5d552c13ce0ad72b305552ea2960b3104138755c3eae57932d498767414ad514ba5259f54c3b3a56610fe387d9c15ce4e92bb25c792410a6099d0aaf8317c2d5a1db52b5e5292eacc217e10fe387d9c15ce5792be25c214c98960cd333c95312e3c9208532ffc95e4c44663c3304ce8557c3d5a1db50aa682b44809720cf0f185fe2e187a1f9305e992a4ce715778b8eca8799414ca086530c59922c9d16798b2b305ce2e3f260c5305e98228c3cc57d8b8fc29cc62bb171649061e87e4c7d460bd3055490d343cc5798b84008580416021ea7061385584f4e1618b8400859242e621f310b4482f9a9d1708010b24830f43f2617650ad385a5c105e0caf061b85f143f8a16f10ec0855642f62163d04a288f5c1311648b8fc985ccc187a1f9305e98798c3c063376a845c55943b4e1e972b305fc2e3c921d95061e8214c172617930b098778c8c160ce50572879dc12de1eef05f78783c3e9e0b8f0ef09e42c14ca086506179f4d4155d790b861e9e7cc185e1fe3065e8344c155e0b590a92879ec12f6091b0e8d878ec2f0e6a92a305c30043b2a0a3d3bf987ba413d215e90a938285c13ee09b70b5b876dc3bc2600b3205c7ce488171e3b049d8246c3a365123055d82854cf91600b8eca830f414ca) (ReplayFast.packedGroup 6 0xcf5058657e5e100216490f35855ac18e61e730685859cca72d5b978400859243b661e0b29cbd0f0c3b016397861e87fcc2c160bb30f39829ac3fd60cbd04899bd128b2f08f50651833643e260b82a4cbde9c413e230912fd087a22832f61e93d748a054dd2f1e3b0a9d8246c2e361e1b052d949f2f52f390b17058a54caf264b16b94bc2c542d9152978ef087654bfea17ed358b874743a6e0b853fc492c04def242491c5d82f5cfef275f10beb85f943fae7b17041b85f8c1a2a0b130eaa8764c444a17cabd8bc56943d4a1fceb58bc74742a6d4b178e9883344786553178400859243b2a17310f98822c414ae1e5733c482e143bc26f79212492c04838a16b9055c9d7c471767f79048b82fa43f320c97058b87c5c13ca0d1506528251465620bc4b90bd1a9c98ce67e7040e9bf9c81855c17861e876742f8636d3041e9cbc440760bab0bd582ecc3f661d2b053587cac2d1a0cbd0abe82e32dfcf3091053582ecc17562a52b3f3c20042c9242e70b9887cc414ae7ae720f39a79c103a6de72ef3c5e94adc56de785f395b8c2b4a1ea53e7387c5c192e2a6533fc5a79e103a7d6705f39479e2f4a0a4323735079e187a17ed0e8e82f9c2f4a33c72b71879f48dcf1f832d305eb9e2d422aeb3573c5e943c3a09892b718cba43fe542e7bcb39e29af9cf0c010eca828f42faa23db046d8336c15b661e9322e8246c3a36171b0f1d858ec16361f871c5d82ae419421d8305ec55d9eb27a77e2b3b3c2bec2bf6091b054d8786c170e0b3b1c5d54d9e4dfe6367857d8ca7c9e997d678eca82e14eacd6d6784b69c84a9acf1d953ab3c5da4b4f9556785a299b342e894567940a949f2f2cf1de137335659e3c3a5666b4b3cc24414d61e6b05d9831cc17560d0b040e9cb0adccf5ff50bf69d99ebd863090ab33c5e94cccf30910f35831cc1a165754b533c54dc4dfe1d36b933c2bec2bf6091b054d8786c97395c678b9482dc43fad4c678b24821a418d20a690b348595412aa1de13ad39819c642550678be18c69ac0cf08010b24876542e6208b105f382e148f4e41a7052b51e9e61220a6b05d98332c3a3a53b518848795c55ce16b9041182fa484d60916bad3c7654fd4e0be705c29069c14ae081d0e8e94ed43cae17c314d35069e3a3a5a7cbf53c59242d921e0b05d9833ac2bd67d4d05b151a9e2f063f51390c82e1c3f0e091b0b8d8756c15b66f273253859a417ce636333c4854dac94f78a7380982f9af14f081d33b45629e3a3208150f9c82d6411b25cacb053c59c48a9140a7850e8250c964d5f27ad0c830dade4f23db0e8e8a32c8a9157278ee585f2c17660c73053582facde894b27840085924ebf608a50f2a825542f2a67c70ff0828442c020b010bd282e94924e7e072a135249e9c4e1fab04359832418e60a730eb987bcce84d4e278fc9820f43fba1e5d0ae18574c16c621db04f5855b42eda1d6d0f399ae1ce00e1ff504f99d09ec5c61e60aa13dff1c187a0ceb057585bac17661fb30639829ac1456092b31fd5ff1e16c61f9305e9820f43f563f092ffd59f1e100216493f4382cc43e620cb1066482b24104e08170f4b82e5c3aae1f57056b878042e0215490ba49271c2f4a0be6a4e3c7c24174a161704f09e11c187a096d20618295cc58e4769067582bac2dd60bb30fd9831cc14d64e073c0358b1e187a163d0b3e9521c3b2a1f93067582bac2dd61eeb04f582ecc3f660c730539879cc19e6168b0bc587dcc12560beb0435827cc107a1fdd136d8567414ba1ed30ae98264c16264efd0ad28584c3ada0c970eac8245c3d7256cd0f8b877d42b0a1d190b28875442ae208b51d988748cbe8244472e2383144f9925ec10aed8776c12361d1b0b8d8786c16b6093b04cd98ba2b88f1e490fe49d72417e26ef11b9885e22888f46c130f45e11e81866b870f309c61c9b0e0aeb0b75983243f660c730fee828ac12560beb0ffa8203494fa1d6d04c95ae1e12e61d7305d9831cc2b560a6b0bb587eac2dd642c2a6c3de41ce30e1fdd067585bac17660c733c03824ac96d1718785b18cadc3f260c5333035fa1e2c921f9321439d21c113a0c9d1208956e41756086b05d9829cc2b561eeb2bb48758a850f54870f75829cc10d624113a43ce43cced154878ae182d8ac90f0c010eca828f43dd209e90af48549c142e09f704db876dc13c2640ab783c3004147a1ee904f4857a413ee09b70fbb876dc19ee0ad12ae154c1e10a61d1f0b8f82a7c183e0ccf0b0f9881ce8fa16a3140f8216af20f0c3d05d587eac17660c730535824ac52820cbcbf03c76742f863713041e5381e1456092b3fbd5581e2ce278bcb303c7e4c17a670070ae197fec10794a078eca82e14130a080eb103c30043b2a0a3d059a85cd4183e1f8f06678587c2d0a7f12bc03c30f42b560a6b13a885bb2e00f1e2b049582ecc18e616eb25fd57fee175617ab043582ecc3f660a730535828ac3dd67c5b0eb152fee2b560a6b0bb592b32c7f77dfb065e50fee3cc2080cbefdc30f42c7a15b50aba877d2ebf708010b24961ecd6f61fe1050885804a5f60b930af5877ac17d617eb05d987ecc18e60a730535828ac2dd6152b05b18758c2f8615c33e2d54beedef60ceb057585bac17661fb30639829ac14561f2b049582fac2f260c3d0fc98274c2ba60be304269fdee197a15b539495bdee187a1f9305b18758c3c0609d30ae18c5142f256b7ba6bd82e4c2f261f931987833ac17660a6b3940830f29af716490fc9857ac3bd60beb0bf582ecc3f660c7305398782c14d6176b051587eac2dd6152b05b18758cadc66a7b0f8e822743bb96a7b8fc98794c10021649061e85f0c58ca4d6916d187cc419621e013e2d858f4c50208a2ac3dc5c143e0a0885064282a142aaa1f95052a87954ef966adb3f5d9daec16621fc704cb82d5c18ae1e1737e59736c17660b930ed98782c17d61feb0639879cc3f56160b041e87f74f5f22d0b2095876742fce09e1268e5faee2fc2082705d38239cc5b576bbaf1d9d2ec2ece15570f7b8547c2c9e088f12088267c99b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d50ab48a05411b60cdb048d8746c2d36155b3257575be3c920a3d04d18c54410b60c5b052d8246c3a36171b04ad8236c140e1e9b0aed85a1c198e1547226e82f043e861f190b418320cdd1e1e490f649643cad1e09ed0684509be3b2a0a3d04298268c8b5e3151042d8316c14b6091b0e8d85c6c2e7609bb0edd879ec158e1e9b0aa39137417821f430e9c82c643e320a8306418213c2b721e2f042282c9413ca09af0f699fcdc2da60acf1ea9826541a0945af8eca82354502a08db066d8246c3a36169b042d8791c12f61e3139578f54aed5f08010ad885dc4e15e7fb70f1782084cf6e0988b957c268c89ba0bc10fa182c643e3271630427878bc9f9e09aeb257c23c4121270af05e0874e43e327418b857c56c42ee2168933db878bafe5f0c010eca828f413461e410fa89df3c11aa1ed5140a8236c19b60adb048d8746c2e36085b041d87eec150e15870f2382e6c2b76097b0b0382eec110e1e310bc88213cf05e1f432d8787a0c1506168306419cd3c3e720b050a96878b4159e0a4d0b26930bc3e8a152504d785f94fe6d4c2fb217857b43bda0c6cb217c3374163a3c24bc17c28f42bfa1efd0f9c823642eb20c4504d782b3c158a1e2f27e7c2794fe6d77cf860087924147a09a318a8904a410b60c5b052d8246c3a36171b0ecd82f6c2e760a0705638576c18760abb0ffd8551c959e66cf0fe49dd3c3e8615fd0f9c87c84dd9f1ed32767c214c2da6562315eb59b3e147a085d05c8965a4438a5b0ea567c79243b2a0a3d04d185e44819e1f430f419cd3cee9e1f39047887f243a32085d050a878bc2e5267b73067c56c42d1140cf851e857f470161f391514876e2ee9f1e49051e85a0c1906768f39a756d3e147a1efd04fe829b2e69f0a3d0f419003ac69f093734a78255458ca6d4f8f058342c17660c730675857ac3cd6081d20fb5a53e18021e490eca8214cf21e17ed0a8e9258c2d3e67690e9682cb43d3e311305c285da484926f7918a88216c18b60a5b048d8746c2e3608db05ed85cec140e1707056387a6c2bb60c3b0b438331c2eb615470ed69b63c3c827d8f0bc89f3243f921df12f0e85e24175a55490b1185b4cac46175d1e1b5f63e109e15b939475b63e18021e49051e8268c17020971063a856442f120bc1226e87c643e861683064195a3cdd1f1fc90ed49da3e2f52152cab47c792410a61ec9042e859b4ea920a3305095ca3e18021e49051e87904d11e17890f90877c43e721fc90afe8217417222a250bcc5a23e147a15710b38878bc2b4a450f056796c3c2bfa1f39046c826bc1a2a0b132b938a76ab61f0a3d04d187d0c2f321e830f9c58c3e12e61d7305b982ecc18e60a73053585bacca1f17eb20fb5143e2eb25122bc87dc83caecd590f842987e4410ba2a25226e85ca43cda1e3305095783e3c920c090bf8826bc3f9208290fc88217477422a252507ddc8c3c5d720f8600879243b2a1d2d059685cb43d3e169f188982e142ed2382118a88216c14b6091b0b8d8236c2eb63636a007c5a0c15417ff7858c8214418ea36c8a7fbc786c1636091b0b8d8756c15b623db1a5b5afde3e5a40a6a5fbc5a7c155a1e9ea9fbc27d4e42e1d2d059685cb4a62e7af704aa8b1942bba45f78f058342c17660c730675857ac3cd641f6b0fbd698ca36d41f7b7a28c2442f266ef7861e87e4c17c609d3065e8780c12c57af7b8db8fd44e4321f870b8d82b6c82ed62f78eaa87be418f17cf78b24830f43f2658b705f18574cc72e537705c98244c197a0a6b0f3582ecc18e60a4b0ee582eac19d60d0b0eaa82f7412c617150bb687be42d9216890614859e2a6ef0c3d0af582fac17660c73053585bacc045757786009629c3b2965778400827c4932e2647165b8209418425b96a8bbc76d4123a261ea0bbc7654170a28152d315b9de3a3a1d36a73bc78ec2a76091b0b8d8786c11b60a5b22b35a9de18027d37051e5c9de3a3a5366a93bc28f411ea0cf5053e9b6dc5b8a0b86a63bd41dc176615eb37a2859ac12d61fb3053987b2c11964076a83bc2d2c2d9640778bc285f12ff6f08010ec0876cc176609730ff98f91acf6f1ff30b0582ecc3ce60a6b0ff58c2442fc67768b1dbc31cc2fc67ed6bedbc79242b520d08b6dbc30048b6e0a3cbadbc57acd8121deab2dbc7474111945b78bda82ed4519159b7bffc87f22d36f2615057897e5ae36f1ed33b5b546de18020a3d0ef093adcf52e7d37062753aded66e0a4ebb5bc7654a52e1e1d0bd287784e66e1f9f05c29acdc149e17e52f9b87b3cfe6e1daf30f48a054b16e17e30a979ba5cf5d158b7bf6b96b5c18e6179d056e9c10c2e2a4ed6bf9bd6f5c453d5f37a0408a05411b60adb048d85c6c3c760b1b0fc38e2ead66f390b17058a0cae66f1d9526eb82e14f52e4536be9bd0714def24249361b82ae42f6a0bb51cec514def46e15af0627968dcb7ae17e50eaa834542d9e7701056888a14502a08db31b98246c11323a4abd1bc76d4d86d5a378497856bc189e17e32deb9dc8cb5ae179d056e93b5ad86f0c01051e90714def242490b5c9c0dc161a08f5067a8d44ae06f1d950f7d992242e360b69052d94ef2dfaf0afb0afd8246c15361e1b05c382cecfef15bd7861e8772c2f960bb30639829ac17d67ed737a282f8c79914dd7bf2b90b5ce3ae1e3b0a9d8246c2e3608db052d94b5ae3af1d9505c290714def275f0bf6bc79ac17d630913bb453b5e2c923ea30b6482ecc1a1633e3222156b5ee41a420d3bb48cba4103552d78eca82e14a60142d7860087654170a7a9727f8987a4ef4a28153fab9715c1236085b041d878ec3a6216b90f6085e62feaf0c010f24828f43f6a0b0d067a9e55c2d720c990bfe879043c361f1b048d8226c3f36085b05438321c3a621dad0528854a41652166cbcabc54ecf0ae171b052d874c42a621e910668888cafcaf1d9504d182e14f52e5b853d74878ec1276091b0e8d9715c148e17470fda82264182615230ffe5715e147a085305c38591c158e0a7d22cb85b4af0af0c010f1d82cec12360a9b0f0d857ec3c82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc600d820cc244656dd041ea00ade05bf02bf817fc085ab411edff818be18ab5b7f031ead0bbb77e079f02af8153007be06d2ce6768d7c0c5ab4143dcf81d3c087ab4bfc6081edbc0e32052b02c781051aa9e06103a8d80e3c0c30f4103a8d81058f8227c127a1d3d610097f8c103ed38119ff858dba7031d950f32876543a3a1db531b3822347ea24549305382e1c3ad23e8ce6c0c756c14918d819e5999da4e06a231318486560610021d95061e8560411d20ae904bb857dc17eeb68104eb87994103a5fe30bbba06042f0674c9224f831546d5d81818eca8b76c2f561fb30b259c0543d6e15853933876d4cb6db6818f0e9a0d46f860bab0bd587eac17661fb30639833cc3c1616cb0e95832ac2d5615ab0bb587dcc3be61f0b0b2582b2c14561f2b060d875cc1816092b05f585974c6a98c818400830f55c0215810474833a415d216e904bb857dc17ee09010a9e823dc103a89010bc1a6405720209d74e8085ddc3b6a9f012bda82bec123608db628067c063b2a4f91380a87adc2b0a9b01053282194176e1fb70ef285f8c162609f10aa28cac410499b01b93382c3411ea0cf516648814c2d720a23049d9e15c3a3608510f4d87fec3e9a0bad05e0674063b3a17c3041e82eac2f560bb30fd9874ac14561f2b0b468bc4b8a031d9505c28a054f4b9b9018eca8799592019901845285e9413aec9018e8ebc4031203510158807c406c6ce57b4d880c5dddc202081d1b57784063b2a08a50bd28569413ae0bb7393b855c5a4024548d700c30f54c02093d0e9eb18043c3a17a561008dabb4c0369673c53718063b2a0a35058f8227c143e16370f3287474c6ce57b522a49829da4031d692431648063f060a4337f3b080610020c3d051a858d43c6a09350a9a82c7c113e0d010440ad0062f066d82ea00c76543a5a0b2d0b96822b500020a35058f8227c103e0a1f5400dae24170a703720e29bde49cee9001b53b8aa2c3cca77a52b0260006a686777f247f8a99412da1d9521ff9e7fc3cca1d370a9b832dc838a4e7735c495814b77943ff8600828f43a6a0b350f1b8307c2c3e1d1d381b83432f3ff1d95051e8214cf5ee16e304f1832dc3cbe175f3f0e85da4def2773cbb7fc5924187a1f9304ae82f742ba61fd305e985e4c3aaa15eb05f585c5419520bb3063985aac2b56176b0b75856b412c626290576523fe3b2a097705fb8275c2eee08f72fbfdae243cca0b85353b5ddfe3b2a1f090f0e85e94cafe097705fb85ddc11ee6b8905c29a9dce06e4e7720e29bde45516091d2b02595fe2c921f933e6f9577c8bee65bf04a494054c0fe0b950f54832a42e2a0b1505ee8574c17a67ed70639823cc3c9608eb0b759050c187a309120fb8258c3bd653bf045187ecccf6e75b70bd8858f415160acb0f4483244f885607f8b2487e4c3aaa1fd30ee98779417ba7ed70554831cc2dd653bf20fb829ac17664042a9dfc20043bd61feb0fd9879cc3be6160b0b44903e43d1165bf8b2487e4c2d920c53061e87b4c2f3a1fe505ee960fc9a7e0a5d3e5f89b24176616ab0ad5829ac2b5a0cbd0589827c4c72e16ed0b4482dd4b72d7cbf8400830f410521fe50eaa960fcf27e0bb30ed9833cc2f16094b05a585b2c13960a6b0fc2822549a7e0cbd31cb8244c2e464f690ef594ddc3f661fc30f8587ae4ba7e1d812dcb9377aba7f261535de8fb2a9a7f0be30ae19fb5c10660c73050d5e4fe3b2a1f930ff9833ac2bd6179305c98778c2fc609d30b099bbdcd1be09630b358748c3f6615cb044a9f3dc2eda2a650b449e77c2b620a9f0b0f87e3c2c5e7beb040a87464944609c4ac1fc200410c61f831848829ac2cd6096b0ab582ecc3f660a730f3987fcc2e16081b0b15876ac135616730419856b4112654490f7887604bf2e4ddf84c49d77e2a820928aaefc772c2f964cdf0fe55e77e147a08533d7b8578c3cbe175f0457831bc3a9e5e713691939dcdef21fbb1f6b9d5da8dbf0c01051e874d42e6a0c1f0fc785e44ad7a29bd0aa65f37e17561fab04359337e17660c730539829ac17d61eeb20fb5637e1136179ab46fc765414ca08650fe75437e9ed215eb0ff582ecc3ce60b4b0b658582c2f0a6576b3afd5d24fabd475f84aa8b1943c160d0b05d9831cc19d615eb0f359d97afabf5c1f210f9c87c721e081d344f87e4cccbe095516328782c1a160bb30639833ac2bd61e6b0bc99d97c3e5a330ebb2fc75dc2fde41f6b32fc765410a65a9f0ebb8767c2f3e1fef0bf79258c2d3e67690e9682cb4115a1e9f05c29071484926f792ccf822943baa17550f328299410ca2241049b878bc135e085b062d8779412361d1b0f699fcdc13760ac70f4d8f54c159e16d30b5198c74160a0941063a856442a72799fbb5782f02b33f4e9f28cf9c07c3e12634ea8cfd647cfef217cb0f17831cc2fc634aea74fc5e943d4a15a531a7826bc832e1e2ead4fc7cb4e992529f394fcd13cd7ed529f8400830f42b0208e90574825dcc93e4c1f28809b7bac93f0c55224fd4404dbde1fc31f585a27e2f067f5937b88c24414d61e6b05d9831cc3b960bab040d8342c58ca6bf70ecf85e7c3fde72c30eca874b4165a172d043187a7c2d3e0b8520e290924def2591f04529787ab23f38bb25809d7c4fef20acf0427826bc98fa1e2eaf0fc59243b2a0a650432878bc135e17e30ef2820cc3aaa179d394b5c87e15ee1e1f35fb8267a843f08010f409107ab83f080105409507a983f20af0fe18f36aa83f168135fb8599a883f080104c09607ed7ee0856b40fd3f94c992092ab80fd6fbc3f4e1d9705378787c2fde1637050e87cb49fca17a50f1592fc412555befbaf78589c3fce0c77057b8275c3aee1e1d0f968cffadbdf4d9d0f5b537be2fc67d48baf7dafdc3b2a085304cf8599c2ade1d9f0bcf87fbc10ae093723ce878742f4a1d2d059685cb4115a1e9f0b4f82e14def242493077877542eaa0a65043282ce462a21e2f04d78216c12361ed30ef2826ec158e16d33f9b82b3c7aa63afeb077c30043b2a7f2f05c08250418ea15913b57909bcbade) (ReplayFast.packedGroup 6 0x8cf5a00a3c453fc21636c788c76543e12bd110eea8299410ca0a2f0b57bf444103e67890f568aa143b6a4109273b8216c123a091b05c382c4c13e27779111b85974143dfd11fa1097f2b7a2357932d499bf4c103e0a1f15299a0d42f561fab0fd9831cc3ee61f2b0eb98302c2ac24f1504c482e8ca00a3576d488f844415ee241105d582ecc14d630912c3d7844610021d957b08bd0443d021f57056b8245c162e587b28f3a7f8417cdf61184008592415021fe1050882b9c2c020b010fc9961ec2f060a4306318c24414d60bb304b987fcc1856172b05d5857ac2ac209b5041e87f743f1a75f50e8e8574c184e60bb0ec97d04727c208534c088234c17ee15ef065b961ecfc3a1783490097fd330231d956bf0b00442bee1f372c3d879942f0692010e8e9359c14bdc0118ecabfd843d6e15b704eba7f863cca17690e8eb3f86621223d11dad884c47395d7e18b24876543f2617650fb2831dc2dde0b49046485d3c3b1e0c370f3285da4969662191a7482ae327c316490fc987c2503c21765063b85bbc2bde174f0eca961ec2f060a431848829ac2cd6156b05d987ecc3ce61ff306458332c17561e8b0f65859cdc3c20a650432820bc9d160893398c787869f266f251be187dbb03c308010b24b6385fec215f705fb824043e021eb70adb95e4cb52617777a109bf4c11ee2a53341a82eac2f561fab05d987ecc18e60cf30f0585b2c3a560cab0b55856ac2ed61f730ef987c2c2c960acb051587cac18361d730605824acc6aa15610aae91f94131217c30b6482b34a009d8e18eca82195fec20801048087c043f6e4489607082ecc12e615612e38703863c1616cb14fd7fd86ecce587adfb0c79242f222a85042d8e6dc18b5cf618b24879243b2a5c1f210f9c87dacc21dd5056a8799414caf6614e30b398502c209370ebb85e7c109e1e2f33db931ac14861fa318488ac4c8fca0a6b0f35825ac2b3a0bb30639829cc19160ccb05d58342c119623d715299c0d42d3e1e9f25fb85e4462a271a9062d8746c2bb6579b2ab3856c4145217292cdb7058611e26ef0c0b0c2004187a6bf704a1823a42dd24def05db73986143a1e1d049b7d9862fde0a1d613075986103ac2617d3085bbc2bdeff216e307e987e4c2aa61453082fddd4c36bf70bcf6a9862bee6bf70ecf62987be42dc60f930f8984d7ee15f705fbbd183c4c31d9f0bcfbd18384c30a6f0bf79fd65ae424fe4ee30eb18538c30c7735fb855bb58c3f46104eb9afdc126df4618400830f43f2684a1048087c042a7a0b3d0ebb87adc2b6e094379d0bc184107a77352b307c186175617ab0fd5821ac17661fb30639829cc19e61e0b0b65874ac195616ab0ad585dac3ee61df30f858592c15960a2b0f958306c3ae60c0b049582fac3dd615b531aa960741725f3a18b24876543f26158d7a1082e4c2f2616130ef1bea8454a60bab0bd587eac10d60bb30fd9831cc14e60cf30f0585b2c3a560cab0b55856ac2ed61f730ef987c2c2c960acb051587cac18361d730605824ac3dd663550b99876742f8624d30bf18228c159a0bb70aae821343a320815251985b241622082929497ea86502a2e0b152982eac2f561fab043582ecc3f660c730539833cc3c160cab0b55856ac2ed61df30f85828ac3e560c1b0eb98302c12561eeb338a829743da624d30e919efab09436bf70427961ec2f06309115898b82c72160a6b0f3582ecc18e60bab06858a94ce06a27d3275b7fc863e12390f6f90c2004187a9b210b1a878d42fde7f590efab5c863c56092b0a9582ecc18e60a730bb585facc9560b92cd90c20043b2a0c3d051e85da5c242892135fb8250c11d216e9048087c042eee1eb70adb85e44cc0aa5213ea482edc3a32561d17a485bf43eb26fead290c7e4cb6d617ab0fd587ecc18e60a2b0eb9824ac94fa43fac490c75dc159e084f2c3d85e0ccc09e1218ac6bd0853c42178304a182b3ccc0a084ecf10c5e4c3bc608012c3d824043e021d770f5b856dc54a60bab0bd587eac17661fb30639874ac3ee61df30f85875cc3cc21d9d5610820a42fc61d9505db87ec43a3208152519824a416225292d610c2244fc0e4d0512697d08617d60c730fd58a94b28431d95061e87e4c2e7a1f3d0bb187d8c11c60ae304a98554c3dce0cd7064f8277c3c7a0bcf0aa7820743b2615eb0ef582fac3fd60bb30fd9831cc3ce61db30f0585b2c15160acb0fd58582ce632083d0fee87cbc14ca1d1971e082e7cf5f208b70bb48bd243f320b59137378f062c9257932d4989e04450a165f141d82d7b3b83675f04fa95d2410021d952971add058382e1c154e085a0413cefec10e9682cb42e5a1d6754008259b538308010eca8e43df6820981056bafd04a7ede1c18b1387f9df681c1c1843382e5df681fec18400859243b2ae0c106408279c2c020b010ea4b33043cca081d0ecab4b0410d209553e6f82e143a3a9cc10eb3859743bbab2c10ece8259b65831ead69c074b063b2a0b850bb48747539821d6716ed82eac65d2574cce60de9742d5a60a7243173306184e16690f0e85e94bbce7cdf318787e0c148630910fee94ee414d6156105d99ab9c2be61ff30af587a2410e2176d266c783063b2a390f7da082b5ce42ebf4184528799414ca0be70f8b859a43c3a67b730c56dd0615ce1f577da065d069cee6b8920e29bde4e06e9000fda0ce43da08208690634829a42cd21e69042a8595412aa2c650f058242c1a160bb30fd9831cc2ee60a4b067582bcc2a961e6b42a0874b4165a172d0aeeb1804a686b24122fb61507b882c64174a094d0d64823cb2f4a0c20043b2a0c3d051a858d43c6a09350a9a822f4163e089f068082204127a1d3d0b1b8207c3cca0b850f569ae24b5265a7d0bc785fb4db0627a4e320c765514820a35058f8227c143e1637040f85ab4befd8a41a9a19b53d64831d9504bb82fdc13ae4d310f5b85ddc3cca0b852d497710610021d95061ebfe051082b041067482ba412ee15f705fb87c0413ae4d31047b87adc2aa21e6505c2877e4dfa615b6c420c287c2d5a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ec53c66895dbbbe30c010eca828f583e21e41067a87d4563e2091b0ecd82e1dd3e215d53fa19c0dce69e0d0d04fe829f3d3e30c490fad8226c13f69ef10f866c7c63b2a085b0ead889042baa0c48e0f8c76543c366f79048d8575443099ef18600828f41a1a09fd0bda829f43c821e830fa88eb13cde30c010f248765414820ab10b58826c43dae17e7062b8595c2ed21f890ead82d6c3eb6091b0e8d8226c170e168704fd8751cc3799cf1a2de87653d9e31d950ec29ec8b99e3158d0b96832142a8653692ece953345b7a4f12e278ca17c147984f18f24876543eaa16d50aea93fdc696e1d5b05ad85d6c12361d1b0b8d8236c2bb60a5b37de87f257ee30b9115cf77dc6e3865ba2cfb8ce2143c8215fd379e73dc63c821e1b048d8756c14925607062479dc618021e490eca8987c15f616fb0f7d9c0dc12361d1b0b8d85f543eaa16d50f0d8236c2bb60a5b2fa170dc6103ac030c1b8c30043c9217d967e88290416620ab10b5887ac413621fc7060b8265c2f2e0b57046b85b5c3dae178174b89afdc18ade97184fab12c41a2e0885040eb00c594e208a50bd287a942b4a17e7054b8225c3b2a90310e8e8595c7a961db50ead82d6c12361d1b0f3d82e1c2d0e3f5105369178c65fe0c130faa967243a49ca71be6f9577c8bee9cb1423885f9d20621d1d0b2b8f52c3b6a1d5b05ad87d6c12361d1b044d82e1c2d0e09fb1fa894024111a159d0e96820f308e31d950f6882e152062165768d88225de762b0712cb395b8b60e308010596b6ec461220a430431829ac3cd60bb306398322c1496084b0bf287555cf6209b90b3c9db8c18f1e7b18b2487e4c2e2a58b70b648574cb07ddbb1c5d882a5c2fca1d55048aa1ac317630b13286f7cec63b2a17831fa891234170e17870fc382cb412361d1b0b8d8255c10b61fbb0add825ec3e7615b90bf287554122a99b10b8b9d1f4ef861ed50e9c8331333630915068a82a5c124a1d390b628778cb16dd1b1852282794cf6e1d55048aa2ac4891aa6b11fa885d0c170e091b041d878ec2f321f396d5882a5c16b2fab0d358f6ac4152e86b1cd58beac62e2ebab18fe19f3dbb563e4b10b2466ac67b960b590f1d8bacc12498ab18b248c244b2ce0863053582ecc103617e3041982b742f3a7b8528a1672c62c921d950f328299410ca17e7044b82a5ccf6ee4b1bb919aee42d91c4b18b2487654177215856598822943baa1e650532821942fce0897054b859a43c3a67b748188595c3b6a1ead15428216c14b6091b0b8d82e1c3df63f510586859d44c8e0b1305d885f8cfdae1d930639857ac1a160bb353c872cc7c662081d6018a40c42cae1db54e9878cc63b2a17a50ad285f9c112e1d1d040a8b5fb3a63de310bc18c2441486bfd10535879ac12d6089705d9831cc14e60c8b066582eac1a1608cb449885f9c3a3a32fec498c5e443d5a72c30ef282cb42cc6095736ce85c5c2fc67f373ec5778c63b2ad0310e9682cb412ae17915e188fd44170e1f87048d85c6c10b60cbb0fdd87cec550a1e310f6a85da415a220d31eff85f9c2e2e0be9044b87c14abbe45f70ef2ba0c3786316495fe89b674ebea08970b8b874743e0a17e72aef917dc3bca1d55068a85c542fc616c93bb482ec4eb6de8318b24875542e2a17e30b6482ec4d925d031ac3d99da32063172d37f3961eca201c03184aa855548bee2c64dfe8c76543a320815066288f2c2d71cfd1cee085c143e0a08850542855543f2a0a550f2aac6443a5a0b2d0b9687cb42cc60a636ec8a974317a39b01393389bfb67a367b77ee874f46147a0b190428822e411f21f591ccf7f74610020b1304f89265c4c8e0b930bd8857ac17661db30b658760418420c24d2e8c7655d3a2084f04a78753c189e974105277a7463b2a0a3d4c68875dc2cce1d9f0bcf8215c2fde0acf0b4f87a7c7aa60b9f0bc8939dc838a6f7920e4878c410b60c5b052d8246c3a36171b0ecd8236c2e760a070f4d8576c2a8e28154668824dd9cc2dcd15e6885d5415aa9391318e85ce4154624eede68eb3444495dcd184a082c6418ea799ed668c3004959e1e40c668c30043c921d950f3299814ffee7cc90f2088a44819e1fc93ba79005331a31d95051e8214dd722f3510be785b3c3d9ece9130fb9698c2f227037273b90714def22a852c5182f542eaa0ad50f328aa2c10b60c5b0edc8246c3a360ac70ae382aec2af217792b0285c642c465e5d053e7cd463b2a0a3d0429b1e4534a217630b7187b8c13c615e305fb8227c103a1e5f0baf9d2242f22703737bc82b443c62085b062d8296c12361d1b0b8d8236c3cf6087b0b4385d6d22a20cb70f328c8db22a31d957728979c4115e67b76b28831bc16b20c950a927b9463b2a0a650432822bc18de67b76b28c2c4c4c8e0b930ad8877ac2fc6166d0fd9856744e559a518ecabda459d2261f72d31910f42eaa0a65043297fd42fdac851056888a1410b60c5b052d8246c3a36171b0f0d82e1c3d36153b49c895814a7d2165f0a9b856bc125e081f0bbb856c4cf6e2646e428c592416be1d370ed7854bc3ace1e5704af8287c3f3e1f6f047b99edc4c8e0b130eda82ec417260b0d0af5859d417661e0b53c8c56ac8339c791edc88797c2ebe703728bb76e479d225a635f487ae46147a0853066182b0c2d860a5f100a8757b27230c01051e87904c63a175905518e36c1171dd918600828f410a61d350b9a87e3c199e161f060f87fbc15a21791236f878c410b60c5b048d8746c11b61ffb140a8753412665306d8c8e50853d220a35043382e5c12ee166f0a8fb7a437d23091d2ffa77a46103aff60cf48f3d8413ea081d424873a463b2a1dd52bc97da463b2a1e650bb4b3f84a326aa911fa898864121a0c470e9c82a6c4f027fd2d548ddc0476b61e3b049d8246c3a361e1b0ecd826ec3d367b9d0f0685835d9220b1917887b24618021e410bac85d441542228905188912c71621df105028a12b092308010eca830f5522216350f1a824d42a6a08bd0fd38765c14de1e1f058f8227c1a020881049e874f42f1e) (ReplayFast.packedGroup 6 0xabd0b3e857642a4a161305c987f0ca6ede3699d3a8592346d31e49051e8214c13461d31042d8316c14b6091b0e8d85c6c11b617070f4d8576c2d0e17470bad876b5ecd20bc10bc4826bc17e21fc93e6482174ea92166d05fe966f322d31d9504c287614159edf7104277f9a63b2a15d50632874c4135e0c5b0e8d87a6decd30b1305c9857ac2fd60bb30539876cc171653dcfd34e49a4b3c61705064290d8c3c2e170f2c3d85e0c128663f10587649a618021d95051e874b4165a1f2d0456ab6a41a1e0a8f0f478785c161e1dd70b8787c3c2ed28fa905c085ed42b22cfa90aea85d54c07a7f8911208c28411ea0a7d042d8316c2bfa16fd048d8746c63ca1e9b061687f341782158906389bbc39f5363bd219e63ea61802ddf16dd4822943d4a15a505078303cf17a1ff105388b06bb7530c010eca876d520922c9f1d0f90d8c3fee0cf52aef87904def216d50aea9281d23927fa30507931f4181dada98600879243b2a0a3d06428550c174a7cdf2aef917dca686e6f17344b1aa43a6a0b350f9a826f4177a161f060f87fbc3c6e756906868cd0c2ed209fb381b8246c113615d504c28236c3eb64893066787f241892df7105f887abb8d530c010ecabe8a43f3e169f0f2f854dc2ed28f2905c08765412e208756064ba2a5c95215d531b3829241a1a1d5b05ad87dd411ea091b0e8d8e2142e0e16870ed696d3bc9531d950e98a7ca43d2215af324483194d37a6e3cf454c216c18b60a5b048d8746c2e3617070b4385d6c3df61547209e87e241a1a0bed0ed667ca739e21d310b6782645e6518f2986008765532527a5d7a94831942b5eb3290f208786c1236085b0a98a73c419a216cf3934bcca7bee20c4ed994c28f419ea1f510a988216c14b6091b0b8d877ec3df61e8d06869c4f43f6a0c831c427d4a618020a3d1c10879043ea222211e628246c19061dfb0f469c4f332530c010eca87d542baa09850ec298d9c2d9e0c4f352eb7dc42b5ebe29067ab3dc37c530c01051e834343f6a38850f4182a0d8c521e410f0d9a8641236157166c0718a63ea21ff11d627e8a63b2a0a3d681485f542ed20b690ab48a054126e0cb70e9b9922411b60cdb3fc49bde412361d1b15458216c2ff616077c148e87c176a17b5053e9a9a419061f510f16829343c61f8298600828f411ea0cf51c42879045d8a16fd11b2830b43c61d0298400830043b2ab8c90bcf824dc3d3efec945e48575418ca166537bc826bc3c5e1e410be082c4c172615eb0bf582ecc14e61db305c58760498520c190ea088e7b17930c010f24af72444826f7920948296c3c82171b0bad8817b7b930c010f24876542daa09850ec282b3c109edf7104d7a47243c821f510ff8ac7c41892091b0bad8236c17b60ac70b8d8296c2c620b9168e4dbb3c3f9191c98f0db07c4123678bd04edafdc3fd931e490eca8564412e20c756d64858c43a620cd10aeaa13c414921d5b048d8236c2e0e1fc90ed69224bb5931d95051e8214c10b60c5b052d8246c3a36171b046d85c1c3d3615db0b438331c2eb60bc1052487e242ccae4c90ed6829b418da17fd0b198284bc9931e490bf89783c3f92279f04276e3278092b1490baf876d418021d955ba482e0412e2c0c95fa4834354092603ce064c7654ca9a15d520716fd263b2a0a3d0b418e2142bfa16fd379e85754a879b74984b687654793e0a4f7da4834354092247cfda4c30051a92091b0f0d85c1c170e1e410ed682285ba921f8905ad87d6c3a36089b0b43827ec3a8e41bceea4c56c42ae2152f56a4c5fa413caa408c6a4c30043b2a0a3d042d8756c15f66ff10b41922f42baa0c650a9894ef43b5e17213534b7dc411a21eced8a4c30042c921e490eca828f412da1db51e4fa41241a1a26ff047a833d5e8921e410f0d82c6c3e366f79048d85c6c113615d5042d8756c150e3343056d8321c14921ebd0f7e876b42b6215710b38821b43f92159d0f94833442d9216310588824a417ca15e50ac77d1263b2a0a3d0ac8825c5509238850afe91374de7a1e9b0aea8746c18b62240d424c28f413461ebd1afb8230cc9ba1686c824c7654e06ea0498aea98d9b80930cb70e9b830043c921d950edab1025cee2c9090faa85b54130a1d850beb82f5dbee208374c44a6a242b62a589048d8786c11b60bdb0b8382b1c3c821dad067a87d44743e16fb0f7d8746c2e361e5b0b438296c2c620b910fb887f2414124ecf0fce8204c10d9a5898600859243c920a3d042d82bec150e6a670686823d419ea33430f2087bf416361f1b0b8d8226c15b60c870ed6821b42b3a085d05ee87f2412ba0cd10b64858c417ca5092f344c5c2c3e16c68985d987ecc14d60aeb0ef5907db35130c017e448246c15f60a8735338343411ea0cf519a187904b69e5f550f8d7f22618021e1b046d8281c2e0e1e410ed6833d4743e16fb0f7d8746c2e361687052d831b4e986159d052e82f7331130c01051e82e042b22eb09048d828ec3b761e7b0b8382e1d06121dad7d84821142ee2a709053e823d4743e16fb0e8d87a6c2d0e0bc10462829b34e13099906099058c1781fb09851e824943a4a15830aec7ac26147a085b057d85fec2c626a670686830b411ea23656184c5bf4710983098b248256c2e0e0b870684876b43e520cd10b64858c417ca0c5b052d8746c2e3616870f7d8551c837ad9098ad885dc43faea9098bf4a902392130c010b24879243b2a0a3d381b9fe24def2224132a68343410b60c5b047a833d412361d1b053e8790412b608db04dd82b1c2b8e1e9b055d857f42dfa159105e09552463ca15b10e9485dc43f3a0c2d041687f343f921fd72b119bbc43e5217090b6485795481217e905eb8b03c11f20b0504ea87894ae39a4098bf19b24b88130c010f2487654147a08530aea82f542eaa0ad5381b9fe24def2224132a68343410b60c5b052d823d419ea091b0e8d85c6c14fa1e4105638571c3d3609c70ebd857f42dfa1efd2f78856441782554918f285b4c3a5217710616820b43f9a09b304b282894dde1a3f1953b833443ea2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1536eedcc206462599db98525b1a242c95adb9c1ecb00e56e720b110bc8856441722b9d905eb830042c921d950edab116412920be5495c85f043e42a1b90beb826148a4658a30adc686e63c920a3d6fb8820dc14121fc9046d8336c15b6091b0e8d85c6c15f616070fc3bcae52172167d040c82f0c14fa1e79511c8292c14ba0bb31f5182f73e5730a590489b67a4172592b98600879243b2a0a3d1762879042f521e1b0a8d8326cdef2091b0e8d82a6c130a0afb0b038311c2faea239053e859f521720a590b918244c172615eb6cf482ecc16ea0b6b0441642e6187a0cbd0fe185e7414d65377049482ecc2f2615f3052585f8c3cf21fe90fd86dce63c92ab39066887d44123a0d09622c8556c10523adaed9cc29642e4623c516ba6ace63c921631042d8316c14b6165b048d8746c2e36089b0f0d8256c11b60a3b0b9d826ec3b761e7b050385c1c170e0ac70f4d830ec16f61ffb0b4387bec11f6ae39041bb0f642f520c3d051e824743b6a1709511c82c4c2f820a7d05c9859f42bd6d9e905d9879644d09ae398600859243c920a3d501c87f243e5217a90f04828242d921dad0f20876d544720a7d691c82f5d1473465d051182eb43e99d23985dc82f942b72c238d11cea2641479c2398eca828f4157af4390b6a826142faed90905e0a9c25b6d1f439ec8487654147a085305e0913742ffa0bfd04cc82c342cda31e50422820b43f3a0d050b69878542bb20c3505598549340730829622c700e63c921d9504298245416aa1f55066a82ea43aaa58a311208216c18b6165b048d8746c1136095b046d82b1c2bb60abb047d87f241722c3d90b4a9268c2da60bd7062e82794b8cdc3d984b682c2307b316490f248765561b20b110bc88564417220bd75ceca1764122a1f550eaa904a417ca59b6c2ece136533b20836dcecc33443ea22ec4ccecf136412360afb05438791c1802091d0edab116417caeed91762879042a361d1b0bedbf3643f51eed98f24830f4134617c1067a82c35a5b208c30b3ea8b643f920cdb0e8d82e6c15421f996cf482e4c12262245065e919a473add2d9b8b19cd3cb1be157ad16cc28f43dfabcd97e6cc29745e69bcd98fd485f6c3fb61d1b044d87c1c3c0e1dad0b16859342cda15b10bce824a389b3f6e90f24613663b2adf710beb82614450a6f79042d8246c1626ae1905c96c366100216490eca876d588b209490414ae564106e0b1305c9857ac2fd60bb30539833cc2f16094b0b55856ac14d60b8b0ad6bb565fab217d704c288a1415a27f89042d8246c13766ef12151829743c72d9e90510823b3fab3df71068a821643d724922f6acc7654122a0b550faa87554b146224113ef82f9410b60bd7048d9c6a4ab45b9598f248765522b209150faa82a543aaa1fc905f29c6a417ad9159d0ac87d4514b1a1598f24828f42c62085b062d8296c12361d1b0b8d8236c17b61e7b05c382b1cdde21ffb0f7d87f249d9e1f9d0aa687d343f9a0c2305869c58c14f98a598f2482b4419a217d70fe49a9a411b60cdb056d8250412361d1b0b8d8216c2c76097b05dd88905d9e2fb0905eb821142ee288e8e22cc59242d92095d05eeba1643e2a76fef42cd9dc43f25a8598600876542baa0bd50baa82b543a3a1e37065b854dce06e58a33fc49bde44482085b062d8296c12361d1b0b8d8766c12b608db05ed828ec13761dbb0f3d8281c3b0e0ac70f4d821ec3ff609c70ebdaf2643c821f51067aa66655c320aa10bc98778d2b320b91051e876d410ba0b0d0fa69cd3c745195998f24828f43f924ecf2f78876d414fa1e8305866666618021e490f90bfa642f220b9105eb856e43f9251f1050485f5dbee20836ff4cc59243c920cdd048e876d4161afa99050487f241052085d0b64a8a642a5a08dd05999dbfbf5331e49051e82594188a0b090bd49dd3c2a5a0a7d514c857f43dfa0bad0f6268a66147a0b0d0fa68320c7451bc99860087654170215910bdab6c6576321fa5051287f5dfe320bc10f24828f4123a0d09066885ea5e1320a7d544cc23d4161a0c830a967c266147a15fd05fe85ff4bde20b0d0ea6820b44d3dff198b24879242b62091d05d6834243e9a1f290bd485b242bcaa719548482f5b4e330a3d04298588c144650d4dd8cc24742e11db19e68caac642ee20964d58cc76543f4a08450f24828f43f5a0bad0eb8855343f920cd1276787ea4bde21fcd053ea44641619cd198f2487654147a0bc1508c87e94108af1190586823d414fa0bfd0bfe95524acc65ef1042e93b3c3f91f119851e91374710a91198f4182a0c3e49a119841b8259415320bd70adcb7dc42fae0ad13f916b86618021e410be087d4419ead9e90fcc9bd53cc331e490ecaaa984d7ee09370b4f82c3c3fde179f0bb4832142a860ba52cf19f37cabbe45f70e9682cb43d3ec2e9580c857542eaa0ad5063282e244482412904d78216c18b6091b0e8d8576de0321fc9180f87ca414ba0b1305eeb206617263eb30af57c0661722339ed80cc30042c921e4958f49bde4448241290f208216c18b60a5b0b2d87d4412361d1b0b8d8226c17b60ac70aed85d6c11f6e3e90bc487fc43be209af0fe4820a41722085d3e64965a42d924a0f042778fa63c921d890bd6855c4175a16710f1787f243e524ecf1dd0857943aaa091562f4955242f229ae90427717a63b2a08530a99830cc1869d9e98400857ac2fd60bb30539876cc17162e84d8f4c76542daa1d8548b48213c135e1e494d74a5ba410620b913c5e85e243ab6091b7b74c236c17b60ac768e465ba61802cae90bc49e2f43fe2085d0f209f5a42e519ae98ad8855c55a921e2ee574c30043ab6175b048d85c6c3c360a5b252e8790385d30c010f2487654170209410ac8bf9a42a3a0c7504b8a8da43eaa09850ec2a45a4159e084f04d7b8da4105288e90fe48334417e2411d0b18623a6147a08db066d82b6c12361d1b0b8d85a6c1076163b04bd82eec3f0e0bc105f491775b6d20999053e8200c448a3ad753b4c262c17160bb30539829acca1ddb69851e8bf14108a) (ReplayFast.packedGroup 6 0xfd258400830f5d04a08e9067482ba42c4e1fe7060b825dc2bee0bf7048082adc190a154305d29838c1316158b0ec582e2c17661fb30639829cc3c161f730f858592c2f961fab0b7585fac58ca081d05c985e4cb9d616130ef1874b4165a172d0456823dc2eee16490f24876543f26c45905898252410521fb71f5187b4ce02a09d30ee985f8c17ba1eb705488258c176e0a5d0ec2824a43a4608150fd29fe24def215b13df59288dd9e271a904e28216c3f92091b39e47a096100216496322832043fc208110608828443f8e086705738279c2c020b010ea487d243a4e5c1f06428550c174a09f559e282074c61e59e30b34879a4184e09610e8ea411416c64be30fe18259cad921726d9e2c74b4165a172d0eb38259d638a08690b34859542bba0c274edc830043b2a0a3d0eda8747520923c9f137f8e87c2e4e1683067a821e5e89217e90f2082a9cdef216650b6a96be3638b0c010eca828f4103a55df4edcb0a143b6a501579628309c2ed21d1d48248f27c4dfe3a1f0b9385a0c19eaf4490f209bde42daa15d504c2a4724b5f208a70f539c70c154df2c58eca830f4147ae34575a282ecc129616cb04e585aac2b560a6b0ad6832f41006091305c9877ac2fd61fb30539877cc18360b8b67a28229c130a0ad13fc4829f5418a1d55044a827c44c8e0aed056ebdd13418b1ee50bf2877942e4e0aa70bc89072414461699047c73d162e460a590bfc7dd1610e21de50bf187554106627cb0ed1878e4b71217f90444859147595eb458af9857ac88864f690bc985db42fc608714ec278d163b2a0c3d051e858f42cfae64505f18570c2e4e77693f6b876151bf21deb06398e2143f661d4b047585bac3d060a830ef9828ac3ad609630f5a8228c15fa0a19055394efc10e208f104f8826243d4e1fd90fd2877e4122a17250f3d825ec12361d1b042d8336ca601e645840c82f0c14f1c645840085925db0a0b310b9887cc419620b970fab82b5c3c0217010b0b9107c190a154305d2827d4103a630f6142a761417cecf850f3482585208a88452d918295c3a3a1ead0eda94f8cdace0b2d0f6e8795c19da90490b3a8e87b108b15ab0ed582ecc3f66fa84c822c30f42dd60c730ec582fac12721e390bc982e4c11fa17031bdb73e163b2a59e30e9682cb42e5a1e57052b85da418021d950eda87474a7c69049352e8343419ea08f57a2487904def216d50aea8261523925af9058b8325ce3861f16cec2c59a42d11ed85e1b8bf5e43c3a17a50f68ba615830a1e1706428550cb3c67cdf2aef917dc165a9985fb02b1163d30b6bf705878550c190ae20522fbb0a1418e616eb7d029b30b830b09f570fc9678cf9be55df3187917ddcd129db90e9682cb42e5a53436142b6a155509a68585d987ecc19d6fa858af5859ac83edda858aa18343c3d1ebc04d542f11642c9209490414bd8141a1e1e8f0f87b32142e1dc2858ff98302c2c160bb30639879cc14d616eb49027321618021d950fc9bf815320a9b0505d9857ac2f260b9320fb8778c2c260b130f09859ac141e1fb30f6987f942f3a09d30bf18572c3aaa0bdd04b18303c112a0a5d0bb68748c3f4a82050b449efac3fee15b12fcb87614102a17c137bc9288c86d21e40cd82c20042d5615ab0535856b47d461fe5518285584b72e75ded182c20042c920c3d0f78828842d1216ed05148244c9a7e0cbcc682c2005040a0be504dc87554cd2615610f7882884c50216ed058982253320b0c3d067585bac17660c73053582fac172609131f51832f43fca4d3ec082f38143b65fe058400826244c2a1db12dcb876059c0b0bb30675be813ec0b08017102831cc2dd6ca057d02a8814777a58f0fd02c76cc2ce60bb30f39857ac2ad641f6e502c7fcc2c160bb30f39829ad240b1feb20fb7881610e67a18d102c56844c29c205848eb9dc3040bc45905f2aeac3780b08010600859243c921d950bc18c2442a86086318c5829ac2cd6096b0ab587c3c17661fb30539879cc3fe61dab04d5859cc2b5a1db546fc87fddfbf20afb0b7d87bece06e091b0e8d85c6c2faa16d50f0d8236c2bb60a5b79fc82c442b220b910f2087f242f821f292fcb876042d92098905a082f943cf1f3f98600879242c620cd10fa887f243c82085d1b597f7e62c920b0d0b3a907f42d921fe566fcc5e74b07d8df98eca876142f2263f1381b9fe24def25c7911208316c3a361e9b0ffd83004147a1db50586833d411ea1e41451c829f3c3f317050f82832143f2a436304078343c151e1e8f477c8598dbd218ef98b24879243b2a90312c3d85c3c3a5a0b2d0eda85e443e1e0ad1381b9fe24def241c90f188216c18b6091b0e8d8236c17b609bb056387a6c3ff6281549bc8283c192ad0f9060799edd5ef20ad547bcb23e43f921f290b6482ec42d1208f127678588c3f3a1f4ce47cc59243c921ec90414a1de3a1f30c010eca828f4102ae3790586833d411ea1e41053e85dc48cb9af79b3dbbdde51ef363b706857dde62c921e490ecaa6de43d920829050aa1de610ba16c95fb082bc4c19d9b798b24879243f92a1590f94823c42d920bb10b4464de767a28bb0f1bcc28f589e20a7d0b4c9ee23faf3081d4818be9a43da295790f0b85f9c190a15433b518747418ad9579f30c827d50af20ba53180615e62c921d957ddcb2ee5777259e329a19f37cabbe45f77344a76e411aa1ed50eea85f542ed20b690ab48a0543a5a0b2d0eeb878dc196e1d370a9b9922411b60cdb056d85b6cff126f79048d8746c2e36089b042d8556c2c7615bb04bd82eec1176091d0edab11641292e879041b82c4c172615eb0bf582ecc14e60cf30bc58252c14d60b8b7eac85f5c15a242a30f18b67a42f822ec4f43cf7ee4162217910fe88bb1417ae15b90be082f95bb72bfb90beb85b642c09bfb9f95ca42e3bf730c01051e878c415a21f510f209f6ddf61208450bb8a9c2414fa08f538b182c33f773154331806eee7977259e30e9682cb517726e76e5dcc3214c6018bb9a9a19f37cabbe45f7734498c0550b21d1d0f1b832dd5b72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172d0aaf8317c170a176911e8b0b543a627ae90ac890af36bab1d950b82822143c9e176911e88aa1520620c5edceac5cdc2f4af4d504428793d20620c5f0bc887ab43b6a154d0bfd87fec12361d1b0f0d82e1c2df63f5115457bb562fdac0315b6a73b56190a154305d2a9e536dab1d950e8e85cdc2f4af4d50b8287c14110a15cf0f27a40c418be1ead0edab7a44ad7a0b2d046a87b543baa7c4ad16adafdc2b3dc2d58600878ec2a76091b0b8d8786c14b615310e9887d448511f4d5faaa85e0c2a86309104a18323c14d61e6b0acf82ecc18e60a4b0ee582eac1a16084b1632b6d542fda1d953961874b4165a172d04318557c18be0b850e8e85cdc3b6aa6550f2785f943aaae7b10ae7826e415a2167905889012c2a99db558eca828f41346081d3961874b4165a172d0aaf8317c170a1db52bdaa99542df61d1b0ffd85a1c2e8e094d0436877f41245f555d3ca8323d14aa081d0ecab00c492c67cdf3187917dd3b72c2852aefbbe54adc60c5f0e9682cb43e5a08ad0aaf8567c170a1d950edaa99543c9ed6550b9b879942ed2627d215e825c4f0d9d6558b24b11641292ea54d32ac76542f22764b0aa6877542ff638d145e87a95617ca8205542a8755314ab16490eca85fb5806249633e6f98c3c8bee9db961429577cadc60c5f0e9682cb43e5a08ad0aaf8567c170aa3950edab11641292cf950f2782f95040a1d5577caaa157e0aa08956d58a2ec3e0ab1f930f2e87ccc17ba0b933fb8857ac1766178b0b55856ac2b5a8d04f7cac272d4d0a15cae7cac76542f22764b0aa6877542ff638d14d8069e562fb2081d60189258cf9be45f761429577ced4659e3062f8567c3a5a0b2d61caa6615472b1d1d0b9b70e56147ae99540828eef413121db50ad8831b4150e16870f438246c3a36171b0f0d82e1c2df6080706868aa2c129a168361847a6563b2a0a3d04d185cdc2ed2764b0edab9a543c9ee9650ef1821b4150e16870f438246c3a36171b0f0d82e1c2df608070fa393af45515e6958b24876d4ec961e4f622c825243c520a29654a82c4d9031ca958eca85ebc18ca786d0ab8aa424165de2958fc9a0dc42ca6dc94c14ac59a5c40a282505ee77256721ecc94ce4ac5e4415a266a2d64ad1b0cb999cc95aba482004187afd25051a878d42a6a08bd0fd38765c2f2e0b1f044f8340411021d3d0487832142a860ba5678a85fbc3e5a0a1d27f2878ac12560bb306398782c3f562c65152773c5613ea081d6b8a9258c103dd7158fc985635862a0c690534859a46802163705d987ab419d615eb05c985e4d262a0a1f05968cc3b262b1db5539282c4c2d5dc3158edaa7454143e0cad0f68bb4533a2b0b2d1b577b456119ac2057192b04542d5e0b1305c9857ac17d617eb05d9831cc14e615ab0be582dcc171654810b768257413e2340104b087f943c721dc50eaa704563b2a1f930ae2a9c942c6e99e50f69aa05547ca88150bce87f9411aa1ed50eea85f54502a0bdd3fc49bde4e06e08db066d82b6c175617ab0fd5821ac18d6091b0e8d85c6c17661fb30639829cc3ce6085b0aad858ec12f60bbb04e58592c17d61eeb0415b7ee42f261d55058885e4413a60895181a85e3b502b41fd1ced9110b102b1e490ecab6d94145e1fa561f285e3c3f8617e551f2820a42f3a75c905eeba594175617ab0435831ac3bc60bb30fd9829cc3ce615ab0bb58592c3dd6082b06768258c3aaa08f1045198bdc3df20be969d2859e347cbd9e51a0070f963b2a08530ec2bb3c4102a6f79042d8316c2cb6091b0e8d8226c140e0ac70f4d823ec2da6169559b287acc1869d9e585d99110b33cb0a5d04ae87654147a1ed31b5782b75b6ca0a2f0fd2b939411aa1ed50bea855a4502a7f8937bc9c0dc11b60cdb056d8246c3a36171b042d87eec2ab6163b04bd8581c1776dfb9058885e4573b22ec50bc7a88e419eac1650fe185f95d2ca0a7d05868748c3bc615fd04b18271419d60aeb0ad882ecc3f6644bd1a007939618021d950429a2994ff126f79381b8c74c10b60c5b0b2d8246c3a36089b046d8281c158e1e9b0ffd85d1c11f616d30b4aacd942f1ed9650fe185f943c823b410fa8b0594119e16b34a52830d5baca0c1560b076d963bca17e30bc9857aceb6e0bb305d88d00366cb0c010eca8214c102a0c350b59b05943c820a992404775961802085305dc87f0c2fcae9650bf1828bdb2ca1e411da0b0594119e1d230b59a0595ad49d9658ac8aa59592c9e965b90685e4b52cb09992404725963c920a3d04d18248c14fa1f4d511c82174a911c1658fa89e9a302cb0c010f248258c19d616eb05d9831cc3c16094b04e58d00418161d8b044a820a42d1260e3150a87f242b620be9377882824f4c61e40c532c76543faa1f550b6a85754130a1d85046785e3c3f8617e54a52b5a95df4a09630b758f2ac18e61de30bf18302c3b160beb05179838c17260be90bb685a242b6209c52f31821ec2cf6091b0e8d82a6c3c3608db050385c1c18b609870ed69d30c2cd9efa58f248748c3df2dda505c9857ac3bd6720d05d987ecc3bc617e30ad58d0042c960a2f0b76820a418f21679047882fa5a74b0b1150ac833443ea21fc935348236c2ee2d4a4eed2c59242c26176d134f8246c10b6b9a50fd98242c2c9616c90b3c820a416224a5d70d26e6961016158b0ef585a24c1c617930ad88791417d21de32f31828bbc34b164b060d8d06c18f216792106828bc17d20b110ef1858c4bcc60cd10bb89a9a3ad4b1d550ee582f2c2f961fcb05d987ecc18e60a7306798252c68021f0b060d8762c17d61eeb21069838c92460b9304b18778c2fc60be90bdc8584c3a460a2f049489a7c2b62d4a5848d9798b294b164950528258c13f216f90eaa8772c179617cb05d987ecc18e634010b258302c18f216790fec91983414b0aeb0b7587bac3f660c7305398592c18160beb0fe582e4c3aaa176d057c87a243fb20c78d392c30043b2a0a3d0bb4831943a3a536731b38343547e21683067a85b55e89291c90f2078c963c261e5d2a409b2041725) (ReplayFast.packedGroup 6 0x8eb4c426c20057f1a16810bf08599d809a0c85402670137ff1a804dfc5a8749bff1b17d92cf16fe37ef1a17d906429678d5f1b0c670ecb8247dfb69f78dd3c68319c3b2e091f5cda8243b4f1bdb8d6f488209c2c2ef8b5042b76e3792eaad8d65c68209ddf01cb8d840085925681aed8d5e3a82cc42e621f310eab82b5c17ce72170452b0a153b09ed8d8b0bb8ed35b1b1e67042ba8ed31b1b09f57cc67d6362cd215550613878dc13ae0c37059b8575d1be9f98ded4687fb5431a918d65468775c121e0ab70b0b8749c2c1e9bb4c8c6c7da42aeef1b4d0c6c32155d1a1f690f138205c2cee1577564a8575b5d1bcdb50400830f5876a08e906748589c124e1fe7060b831dc12eeba8d8b7bacad3b51b0af70f0f915c5d7ea0b36e546c7fb5651a0a6f4e306ca361002a28d054085a05e369a28dc75abc6d4146a0c670ecb8247d436aa3f4f646fd43413ea1f2d7c46a22343ed21e27040b859dc2aee1ef70bfbb7a43f11b15650ed387a5c14ee1e6f0577877bdbd21888de18682785de1ae08d0b6fb9c33c11be70d0b8e87d9c3aae16f706778247d2e1a1736f786c5f84104e092705d38319c11ce15e76f4865c362c3aebb4f386c30f43f26ce615186bcc343ec608e30aa987b9c19ae08b721628764be61b5c1f210fb098538c28eb55cda68c3619be721ee186c243c156e16170e938223c164e168f06478583c3fda8db4fa86d71656c1a0d0f048782adc2d6e1e0f0b0b8749c111e0b0f040787fdc164e1e1706478583ca1e215e11fc38786c1636091b0b8d8216c15b62815060ebaed4165a172d0f879f9c42e1db60d8600877847626176105708278472262e4b0b338267c3ade1e670ab78567c10ae084f0ebb879043c360b1b048d85c6c10b60adb140abb0359cc2a3b4f606c2cb42e5a3d530f4f893dc2d3db40d851e8214c3f7a087d066182b0c2d861ec3066982b4c15ce16e70fab8235c2bee16ef058f87d7c13be16bd0edea5fd43a5a0b2d0b9687cb477da1d5f052f8767c2e0a0c85100a87784151d97f5d3fa85555bd21a7f5c6fabc6d43b3e943577c0878742bc21f36f5fac5875a769abf58eca879943c3a15d6f9fac31ccee19b3f59dad8a22c3c76a275178568fd7bbeafdf546fabf6d3fbeb1f2d7c5a85fbbbbebedf50f0e858dbdbeb9435050e82f842fdd8df58400821a418d20a690b348255593ea0c670ecb879bc1a0208810b1ba50d42d422010e4fac79243b2a0853607ab6bd419ca16e50f4b8b1943c160d0b609a82ecc18e60b8f0675879ac3b0a3d2516d198d8c6aa674cd047785dbc3a461f4f0568975a3b5eb0c010f2487655a1ea2c650f058342d826a0bb306398262c19d608730f358f4945b46355305b19d3343a4609c336a685a84669e94350b088784412221e67065382d9c3e4e168511428216c18b6091b0e8d826ec157637e2e87ac209c17ce94350af09107b81eb1d956bba82cc4104e1e970eab87d5c15ae161705f387994a7ee581eebbac765458ca1e0b068582ecc18e60ceb0f35bd5d42f4e15970f7782fbc3c1e0a370f3282e1413c2c0311e598c245608217ed050e823bc70ca176f0eb782e3c47a2ecf0fabac7655e36ae9752d50a50d43bce1e6705938c244170a74cd1c329f54bd2eb0a273078a50d392eb0a35053382e5c12dea6010434859a412aa2c650f1b8782c1a160bb306398262c19d61e6b6b3a8343c13c29434eb3af04d47a4a63630eb182d8ce99a2da30e919b5342d426206f53ad9d9c9fe2726737eb87d3c155e0b8f493ad31f4185de2758656a28d344eb0aa30fac8246c13761e04de3ae50d5476a0be1663ab26d52769cc75e4da8289b18eb0c01051e87ba413d21527050b879dc13eed7b52cf1bc6d416ee1d9505c2b26d43b2a15d70f3285da43e721e3b0a9d874ec1236171b044d8236c14b61f5b67da874744f81cfb58f5685ab43eee5c171c6f75ed62d42bbb50b5bab254e3f215d70af082ddb776bf1b5172576ed688161d94cddad4165a769ebb5f1daa4ed48fca1fa369da877854769d3b584fa92c9b276b17375cda78ed6191e8db4d1dac567dfb69c3b584fa8750c964dfdb5dcdaa36d4121e0c8505d28550c6d5dcdb5f0da87e4b1b6bd5b504fa9cdc4964dd5b5acf183214161ee825681885a84b98650f0dcdae86d5c52ab1b578da8c44d936b17a5333391e73e36b09f535fb6c6d69f4209f529be9ca7bc36b537d340f686d63e0a1e55714a85a853d6aeeb5681867ad63bc2f660f75ac250c3f4647e5188963ad610020c3d0fb4823a419d209270ff38305c14ee09770b7b82cf5656a0c85055b82075286a16a1615a6cad6103ab8b54a1a945c4beb233fee15ac7c143caa5171216287784beb2776923f2875dcb9d60bab0fd582ecc18e61e0b049596a13896b1f2d0ebbbe2d63bc29434dc5ac5f64190ac335059687cb411ee1d774a1a85a842bc23f8704eb8546c16361da50e8d85c6cb84a17db056d8262c3b160b8b140a82ecc18e60a730f0587eac14161e890478859243c921d9504f882bc43f6e16c904149fdc43f920bdd066882a54c691c33585d28550dc269fd358ad385a5c14de09ef0b0783215746a222ac69ac310c7a4a0a6b0b35825ac2ad60bb30fd9829cc3ce61ff30b15876ac13561673510285dd42b5a3bbd20fe97e5c1311e135ba64828e3426b61c323ce704d61a164f8d1c327f8d7dc6a0a6b05d98292cb8f9ee359e92b58d4172a1fc30b3c8dac5a469d635861eb6ce4197ae6450b2587ecc17963274dd1ac772c2f960bb30639829ac7a4ae204c51ac22343e1a0bb5293b748d6bf460962c91ac5fa4c101e2358ad5907f46801c235c14a82f746c4a3d24de1ac7f0c2fca0963067582bac17661fb30bc58592c13721678ca1ac792410a6e2950b8e85a743d3a099d0fb38755c2eae16f706778247c3a3e08df0b6f87b7c139215c90ea9a8b559daa0c8f776a820743b2ac0315cea879956baaf4d50f52856942f5e0b2f71eaa40c42ae20c5f33b4876d42f0630913c369c6c42faa165d37eb89bfc2abde3d58eca874b4165a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0e8d85c6c10b609db041d832ec2fb615bb056d87cec2d8e28155e0eba474166e0c270b1bbb073d23b16490fc987875fc3a1f1d044e85d9c2aae0af70f0f8337d846a088eff0ec20055c3aac1d054087b9d9c39ae1d8fd3a67b39c3b08010b2487655681aac1d0ff08204418221d2752368550d208aa769049c878e417d21f995bf687655681a15b90b93bf8d4114e0ad134fcae6b42c09bc1d863b830dc3c3afd34f60ec2075583b0801061e87e4da03a1f3d0fb18238c19ae168f045b8764c2a8615eb0bf587fac17660a730f39876cc1716160b2da4740763b2ab40d69f6a8fb413ae60f10aa1a41154ed209390f1c82fa43f32a7ed0ec2adfb62f227e7176368205455fda7ed8ecaad0342b720bd7040c87fa528da21450beb820dc130a0ad1064a85813a7db08010f40b0a14a025a3edd2f682addc76ac2852aefa76e48bee630f77ca9f37c13121e8972f6adab5acaa1ff6f2f6da6dc6121a5ed8400830f5b3da08e90674ae2d3b3db8d354d56667b610020c3d5a06878d42a6a08bd0ecb829bc1a0208810487858dc2a861e1d5b56856e42f1e94ed3d3885abd55da0bb30af987fcc13160bab0af5826243d12093905c985fa42eda2f3504386abb610a6b40d0ad5b88d483fa082905f287b4c3f866a693ae485b4c19a2175d0fd4823c43d120ced0505a529414e60b8b0f1c653b63b2a08cf04c282b44d3f20b11176287a541a0a1d235e1a6a3b7461ad0ed0bf787cb4143acdb4e876e55b482e209e10bb095d243c36151b058db3984843e5c1f7fd6a7185b0dab9b5048d8746c2e3645f761429f37cabbe3113042d8276c2fb60adb04c487a24502a15b10478af5b42c921f29066885b2590da7f7150366f5b62c921e490fe48bb141052085d0b6485ca530da1ee50eaa655b6ae92421f2e0fbfeb572da6bf705876e5b63b2a154338fca6ab4126e1769067082d8498e21e1b0a8d82c6c12361d1b0b8d8216c13b6083b065d856ec15b61f3b040e87655681a904553b4824e43c721f995b56856e4109e08190ff488514135e946d05678f54c192a51f0e936c5d8c13ce0ad705fb8227dd4c21de10af087a3d1d5a0cb6f636ed0342dc23f870fb08786c1236085b2251651b618b20a591122691b63b2a1d8504c285c9dfc6a08a6ec36c7cb51b19986d8f9485c545d8a4cc2e436c79243b2a082905f287f24109e0cd17b56681b63aaa0bdd048a98d23ff5b1d770f96b9d33bf5b0c690534859a5ef5a0b3747d6f6ab54619f7add3d6829bc13de0c376d56a71834f5b93ad061e87e4c3ec608e30f738335c7f421e0b05d9857ad286a15930aa1925c3275b16494a1a85a852b5a15e104f09707c843e16c90f0582ecc13165c2546fa87cb42bba475ecad6fd63413ae0c2705f3858ddf35b15dd60186e6b63d2a2ec4ecd6c28d410ce0b9704bb859bc2a3e0c9f60d6859a42aaa1e376d56b3d33835ba9cd67a6b7ab5b55a1e36ef56c5e95286a16a10ef08343d1d5b15434d567dab63b0a24f6db56c79243b2ab40d0ec285e4449ee43f90668abd343f91daad8af0a50d3355b08010f0eb0a15208aa76904c487a243c720939066087885f40a1d80c156c2c4c10b20d1510eb931db395b0c01051e87da43dd209e90af4877a43c4e1527040b8285c2cee157704fb856f42f7a8fcd0b5bbb8b5d39a09f50aa182e943b2a1ed17996ad4b42bae17697b968747599e21f770f569a2f4165a972d067b7dcb63b2a09b70ec2b74b32e5b1e490eca876d46686091b046d9f6f48a461fc90edbb7dc410ee0a9531117ccb62c9216a13fe18575c3c3a45f7614287a25ec0a57230b64774b7025accf10fbb87ab42f22952d0aebad4b68f3a0b2d7fe6654b63c921d950f8485da496462a853783833dc10b63dc977e68207412361ec90f7282d54abbe62230eaa8345410ed812d8bf6a31d4165affcd0e8e8575bdc5b1d950452857543baa1755056aa6734115a1d2d059685cb419ee1f77541685a84ff8615d75616826dcde0e6b230414859242a861e1d22fbb0a15c40a16c90f44831cc2e2a0aa938216b0b62a861e1d22fba76e4f9be55df7102831cc109682050eca826e5246a17b70fd2a2ec410eda82df7e6826dc3b2a15437fe68575c18ca1665043b85eddbee257c2ffe6c78748bee7cdf2aefa6613df9b1e49359187b24ce458fcd8ecaba73413eac3cd0452857543baa1e6505328219557ea15d70bdb821dd18ea45f761429577c165a172d6d5887794fe6e6f06e1e6c79243b2a2e4b05c287ce43c76153b048d85c6c11b60a5b140aa67343a5a0b2d0b96854c419ee1f77066894ef43f9199cd840ea31d3d39bf1b505bb6a73618021d95051e85c143e0a0885064287955c59a1f690f74827a42bd21e270a938205c142e16770abb827dc2d6e1db704dbb6ed5b59a0b770f96be6343cca6486ed66c765413ea1de10f9c877543ccaabf5742682cb42e5a6f06f166ef334174e0a6f0b07be2d538c1bccdd6668249c156ec4b564266b337a99a1fa706338243dfbeaf84cea66c30043c92b40d4fa6831042fc216110f088209c3bce0b27065387c9d019adf4d0ef0b7a443a5a1e31042d8e344449580cd8eca87754faa6df4db5fb8799b3e9b943577a6c5a85d919af4d842e965a39e9b1fef0f96b25d3ee9b6bf70eb76dd3618021d950bb488b43ce9b1627063ba3ad38e9b1e490becb6d343b929434eda6c79243b2a08535a06a50d42f9215650472833942dca1da70f4b829dc3cde0aef05a987d4d889a1d2d059685cb43e5a08ad047785dbc3ade0b8564a687c14110a1f4f05c79464c15a2b3f521a98a54b929b1d9504d183375681ab64d713a87becdfae4ff1753a85c6cf62e55df0fbd85f1c3c3a15b3051b85da41869b64d8eca8268c19bab40d0bc18fd44170e0c47048d82a6c10b60cbb0bbd82bec178e0c9b0ad9830d42ed20a370f0e85e948bee630f4edcb0a15df2a55df3e6f830043b6a0d0d067ab59543c820b8f058c9f223889b081d4226f7a45df01f84d8633855dc3cdeddf557c67a137109ade91463a721362c4e) (ReplayFast.packedGroup 6 0x547cdb7eef8f42aca1da70f4b829dc3cde0aef0ef7a84d375fbbe3d0ed387a5c14ee1e6f0ef7874b4165a172d047785dbdd0fa1e0f6e7e85a842bc2b5dd051b773f7b2fa178305d2a09f43b2abe3d051b85da4103a1d1d0600876557c7a15650ed385e9c3d2e1597053b879dc3cde096f0577877bc3b6a55df3e6f917dd88b28f7d05c7876142f2237ff6a9e97f7412e24f22c7beef8f417cabb7d0f0d8246c3ab60a490ad8855c552120c2eddbec3004147ab40d5f1e85e9c2b2e1e7704b782fbd86fa3a1f067a823d53ee1c37d8f248214d7c7a0ce50b7285e9c2b2e1e7704b782bec13f67fd5048d8226c13761f5b3be1831241492c67d0fa7765f63b2abe3d513e85f543b0a098505c787d3d84fa0a3705d287475681abe3d0bd38565c3cee096f05f7a28d4d9c60afb04fd8246c11361e1b0fad831258cfb0c015f1e85e9c2b2e0a770f3b879bc12de1def0ab8825c4185e1e4138e187fc4155da27dfa3eb09f63b4a827d860eaf8f43b4e1e97053b879bc3bde15434082b6373e8fb1d955f1e85e9c2b2e1e7704b7828dc2ed2d53d048d8786c3a3ab74cf43ec7655681abe3d0bd38565c14ee1e770f37825bc3bde0bef0bec82e143bc2c74d0bf6a66f42f06fbbd051b85da475166f25184882e3c3e9e0a6b1452accf3f77b17a50b24ad0357c7a15650ed385e9c3d2e1597053b879dc3cde096f0577877bc17de1db54d808c244abbe45f705c7859ac12d6ea750fd9829cc161a1dab04d5859d42b5a41fd0b6482f959bf199bdda06af8f42aca1da70f4b829dc3cee1e6f04b782bbc3bde0bef7a9eaf2f47ea20b4305c387e1c1236171b0bd29577d3b72630f77cab0a14f9be45f7042d832ec15b6eabd6b2a82e3bd57b1e490429ad0357c7a17c90b7285e9c2b2e1e7704b782fbcf91258d514a96f2f63c9208535a06af8f411ca16e50bd38565c3cee096f05f7abcf4171e390b0bc89c99cd72a15790f1887d44599208f51786622f618021e490429af8f419ca16e50bd38565c3cee096f0f0d826ec3c82175928f86bcf77c7a0a770f37877bc2f4a45f72aefa76e4c61eef9561429f37d7c7a15650ed387a5c14ee1e6f0577877bdaca9b33dda06af8f42f4e15970f3b825bc17dec2d56a9e8246c3c360b873af89fde524ea0aaefa9eef8f43a3a0a36ea9ec79243b2a085304d1833757c7a08e5067282d4c3ea6177b05e3856cc1869893ddf1e855943b4e1e97053b879dc3cde096f0577877bdb3b9be3d8600828f50fba16410fb487ba43c4e1527040b8285c2cee15770f7b827dc2feeb89d4e56821a418d20a690b348595412aa2c650aeb8782c1a160b0b05d9831cc14e6098b05258332c19d608730fa5879ac1896afdd4a1e85785d399943dfcd687655407a16b705c2ba0f42f063d27641e82ddbd07b38653a669921b907be03d20e185ab43d5a0cf7283387ddbc07b17ed6018680f63b2a3d25609a98d8ce99a2da304db87614de0dafdd8eca879942cca30910b5b85edd80626c230aee97f24136d87dd860087925dcba0c410bf0858443c220d1105e48209c124e0ba706338239c2bce1de70fc0ae2750bba16a16aee857843bc20a270593859a56bbb1da54756757763cce1f2d46fa9c7e48fdaf98cc2eef6775be9a09f564ee7677610d2166904aabe6b593e9c9ddcc6e87c242f4a1e1d44269f37d020a1d2d059685cb416ce15676a6eabb742a86d8dcd76ec7654147a08535a0682c9c170a1e31042d8316c14b6091b0e8d85c6c14760a0705c382b1c3ff6153b0f7d876d4161a154d0ea6823d42b3a1f9d053e82f742da60bfd052e85ae41172092d043285a8c17b1d4dd8ecaad0342f06d8dd059382e147ea238490f1876376777a9aaccc6ec7655681a0a270bb4aad742f06b15d0e9682cb42e5a163105b38559c10b60c5b052d8246c3a36171b050382e1c3ff61efb1fa8a9d743a3afb5cd3aec28f5681a0c0d38de7ed76147ab40d06868753411eac308d5aec7655681af95d059382e143cca66ed042d8316c14b62781048d8746c2e360a0705c387fec2a760ab95300828f5681a1d2d059685cb416cea15d0ab37e5762a860ba548ae87ab42c620a5b0b8d87bec86026ff0d8aefbe042fda4fe2c8aec559c2e5a6fe2d0aeef97414fa08f504c1878b37cbb0a3d05da82ff43a99ee5decd695d25bb3aa65d064285555713ad86d684e8267b4cbbaf9d0e9682cb42e5a1f2d0456b817504baf25d0eaba49742e6df25df12e82cc42fce925d8b34a7173c4bbc05d4e2e859a5ff39825d8fe387d9c3acee89d04b367177286a16a1722e85d5c123e1737782e85e951d5a0c8ef22ef61742f2e1637040f8287c2f4aeb1cec2ee1c7590ba8ead0bf3bfe7390bbb05d1c89bc1763bc2df9cd82ec7c3c2e1e1e17744e78176182e16f74b4e7017614aed89d0f2b7fe763a6ee89d0a9b77e762b3e169f744e87a7b5f3bf58d6c36ace75b73a17670aab8787c133e2411059bbe2d43f56f3f5044776e762c921f9379ce8759416ca0a6f2f937ce76103a884cd9cec2004187a08e906748589c3fce0c17063b82bdd7519dd9d8f84a667416621fc7060b8265c2f2e0b575c4eb16743e5adaad062b716771bea9435422685784143a0c56cccee50d42d42e19d0b8287c14110a0c850aaa87955d919e19d8400830f5f53a08e906748589c3fce0c77057b85bdd2d3ab2b50634829a412aa93accb4ec2cb42e5a08ad047bb62742eedfa9de14e87e9c14de1e1f048fa4a74165a172d04568287db13a081ec94ee37d55f1a0a1d155b70a763da28fad0af08278538c25c1f210f9afdd45aa0b0f438e8550df13a1d2d059685cb43d3eeb1d0b4f7e2771bea55dcdc4ec55555399d89d846682ab5d13beb1d04aaa427415ee1e1f066fa1c73a13bf8b5044764277013a0c770537827bd0e39809d861ea3c74117a1fa70ecb87c7d47ea0ba5048763c77ce3a871d73a6b12d4174a0ab6f38ee50d4174a17a524b861c76174a17a54a1abc6d4b542e974f58ef7eb5286a16a16936aa3b413ea1de10af085b847f0e1f610f0d8546c1636))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d1d5f1e855943b4e1e97053b879bc15de1def667885dbdb7fa0b2d047785784103a81052aefa76e4f9be45f70f248214d681abe3d0ab28239419ca1da70f4b829dc3cee1e6f04b782bbc3bde0bef0589b1164172615e54156857ac3bd617eb0fa782ecc3f660a734e7885e2c16960a6b056582e2c10b60c5b36118246c3a360b8f04dd82e1c15769c94edfeef8f414ee1e6f0ef79bf8b97fbbe3d053b879bc3bde893d7ba6827d43da2be3d0ab28769c2f4e1e97053b879dc3cde096f0577877bc17debafd42fe8783c3bc291fd63a6617f77c7a15650ed387a5c14ee1e6f0577877bd6dfa0a370af0b87f523fb17ed4226787f77c7a15650ed385e9c3d2e1597053b879dc3cde096f0577877bc2a86) (ReplayFast.packedGroup 2 0x171b05c3a22f41576153b1fa8b4f43c6071d955f1e855943b4e1e97053b879dc3cde096f0577877bd97fa08a50aea87755b3ba1d955f1e829dc3cde1def7ba6827d56c061e0f0f328219414ca0a370557830bc3c3a67b72aef917dc2c92be3d0ab28769c3d2e0aef0ef28991c3aaa0bb1394b6d80e2a86827d0ecaaf8f4146e0c650b3282abc185e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb40d5f1e823943cee096f05f7b8c0c2e0a1f050442832142aaa1e550fa782e3c3c1eef4d0e9682cb42e5a1f2d047785dbc3ade0ad10bc8878c410b60c5b052d8246c3a36) (ReplayFast.packedGroup 0 0x17c7a15650ed387a5c14ee1e6f0577877bdc60615556f488792410a6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scIncC 3 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 121, 125, 128, 145, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h106, h113, h121, h125, h128, h145, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b60 b62 b64 b72 b106 b124
