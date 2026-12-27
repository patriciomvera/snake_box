import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943))) (.fork (leaf 110512261111941) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 10671579275) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 65425170161715)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849541) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 113813078204559) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 114912858317001))) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 51132995624981) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804116164759) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212113) (leaf 123709890961569))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 151729562424653919393988790) (leaf 151729562424653919393857718))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4309319)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4473319) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11677425710) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38253281302))) (.fork (leaf 38656098346) (.fork (leaf 39193231434) (leaf 39327498320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 40133034092)) (.fork (leaf 40267268206) (.fork (leaf 4964915) (leaf 5046837)))) (.fork (.fork (leaf 41478251061) (leaf 5128759)) (.fork (leaf 5128809) (.fork (leaf 5145195) (leaf 5210681))))) (.fork (.fork (.fork (leaf 42820592185) (leaf 5227125)) (.fork (leaf 43491762747) (.fork (leaf 43625996859) (leaf 5390985)))) (.fork (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 5489301))) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 45773742657)))))) (.fork (.fork (.fork (.fork (leaf 5653161) (leaf 5669547)) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5817021)))) (.fork (.fork (leaf 5833407) (.fork (leaf 5898951) (leaf 48458424905))) (.fork (leaf 48592659017) (.fork (leaf 5980881) (leaf 49263829579))))) (.fork (.fork (.fork (leaf 6013653) (leaf 6062811)) (.fork (leaf 6095583) (.fork (leaf 50471936591) (leaf 6103631)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcbbec8956073581d481df4078643c403c5edf7c11f91ffe5dec445d812140e64075103b121d901d9f6fbe08fc865147ff97595144c0a27028a014541cee0e7a03ac81df81e9e07a807ad81eb91ebe07b007b303d9c090209070653832a8bb1e0f56613c03dad0cf004ec2ed4217e817de0bfa0c06a14481b0c8d874363219e819ee0cff068381a201aec0d7f0368035ec0d8406d2067f010011ffe0afa084c976401dbc894f1caaae42911748a17050d019080c6049a342d20620c3d6413100a240afa1cac9764920968ede46ef21b841c6e05a1081c908d00f58986d435921ad10cf4067e033c8345867a0fd46bb2050e96dd7059c93470aba026203b79bb025d8507b5a2d3c0cf0051221ac4f6b8324833a8baec2326bae10947053f029b80a74053c053d8412d1bbc89db03708af1aad1436190cf40d57050f8276c129e694ebad6859c076f22cfc778e1eb26dd68b47076f21eb1143e09dbb0b95c1542ce175851cd5703e080288fe47ff974910824087f048d839fc1d1c874903a501d309f7cdd2a03a136ee484f005fa05f7860350e9c8d8646c3a1b110d8c85a4033d033dc19f40cff0733a3a1d0d100d1e0359035d80da006d9034081a440d2c0d7b036101b481a360daf067f106a124744a220bdf048600a540a5a050d5a4485a782d1c0e9c8e674743a287ee8a43ffcba0e873103ae03b190eca07682e88a2d3c168e0ed6474fa3afd143e04ec2c05a8c990d8ca7be97d3075e613c03b590b480e9f475fb70d5b49c980d452fc1a8ae82a3e7ede1c3ffcba008f7743df01f06df7c3ffcb84a5cfb462316fbc3ea43ffcb8bc0fa607d501d181ebc0f7607ff81310b8d207c56e721737513ac09de2c05a1e510bec3e462e728b199129f4e5a0c935e261ffe0509028901dd11f568cea027656d687ff9735c1f568cea027615bb163343ffc0c9205a5060303e590ee889db04a79602d7bc45cb0453f029b80a7455a244331721d1ffe09ba07a32285c7eda515a170c21a210d12867a067b834d80dac0d3a04cf83ffc1e8c84712670961ac0ca2db3cb0b90651432923ffcb91688661585236ed0dc086de037081c081cae2c1b2e4601e517de0515a170c21a210cf406d62e48829fd147e0a4e07a32197908e24ce12c57a32f9a6143ffc14d45864079b333847a343ffee4443ffcb8de5c8644dd0f912a94c3ffc0f28ae7b43708381c1cae3e442e3e029fd145efdf20ca48fff051f829381e8c865e423893384b1720f366c57afe3418cd052a58368e57687981b8484103746aa530fff055d109e089a885122e3010e240f2889d7b8bf09d62e02580badfb96fc0b8b48f6ab7df5c2e455d109e0b85085a42e2683bb81dd45a426ddc8275813ae2fcc8f8505c44328a13100a245c414302030380fac0b8e02e51674d13af677eb8685c38226ab43c513ac09d70c06b0e2483503c9a1f34c1a80c068276ec05c297c0a605a426c05a3e69316ae02209d85a4243e423bb9169e571b0fb5427803ed12822d21417151ffe0baa060381d201ef40fae07d3a276cb0168eeb44a7913541f1c8b4f218407d8adfb170411ef40fae2df28eebae06a1e000f196edeb812875c03b416f9474fc3ffcb7fc07d407bb16f9563342ae884f00afa0c0c0dd0d13bd09aeb7f25bf72df7a3118b7ca3bba0e985bee1ccf0f7fb7df0fff043f81cc41cd4074643a403a5c13b7690a1ffe5be5473f81d700f0007b907bb23de81eff6f02b76c85092ddb96f6d0eca0512076b2276c129e3d8bb01708fe6dea2246c0e92074a27df2276eddd419491ffe5bc54603832e819760fa744ed9602d97d405f6028915cd90f48c278974f5bbf6de12276ed78d6f010fad6ef213b767ae1ffe0fa603e70276cb0168512b70109da05fd580b84eddb768276017110ca28fff2dbb16ea4b7548c070302030380e920765b6635ba8b0170f9fb5e30fff2dd1a3b19b73c3fb01dad0fff2dcea3e9db73c3fb00fb10678b6ef065247ff96e01b6ee86780677033ac1f540e8e07af03ddc0cbc8e57437081b80b706980d436221b1919f40cff068d833f824741218057d5acf87ff93dd956141f161ffe5b79074703ead19d44278050fd6689fd801d3ab9b41926dbac1e264c84100511fc8fff2d89215e8b6748414023081188118c08c7048b812301d8c876503b301da4b01685f6030e030ecb49c075e67b5a21980988094f2d44214e8a4240ebf42cf1395c0ca2d358141aab9bc7eda515a034421a250d14867a067b833e81d5c8682036b01b680d0a4ce125d203aadb6768629187e814d15e2b62beb5ea19420b88865147ff96c50b5e25b2b4302030380e9207b107bd81f58171c05ca2cef8fa68200a23f91ffe580b6d8fa209c12340e8e474d13d21a44e0bfab58f0fff2d8d03ea81eee0afab5e905c5432936909189c0c4f032e37fc83a502bea908c17150ca48fff2d7ba2ea817560c07065d032ec0e94076607d3b602d0bec5b02226a8f8e857f16be108028a7b25eb21b840dc00deb03840ac29b98cd211ede56bc4129f6bb25d92393e1ffe07c55f784f7787ff81d140ec207ce43e8da4287ff96b990e800eba07bba1f06d08c19491ffe5adb432e03a680ed20faa57b3a1ca10dc2057e70c55ace421e16b3d0b8886514302030380e92076503d882e380b95676a70c9602e1ffe5abe2d6296b1cb3d60fa627bb87c583a493ddc3a141438142e3f7d447f3684512344f7d0e850401447f23ffc08c2046204630231c122e0ec643b281d79b016b82827b5a17d810cc4e5729ac10fe415fc0eae5ca396a2ca42e30d6433d019e40d040695036b0ff3d0d12868a6267033dc19f40d5e06bb81b680d0a5212022e32e901d7eb8ac256791e113274862902908b67187ec1a310cf4521761ad1a332d361395ca6b00eae56b2038dc0e5031a0538fa18e486940ebf4238969e0ae0223ea0d10868a433d033e80d2a06a0035301a14ae02045c65678e2b141541870788a86e12909038dc6340a71f475fb5c040c520639272b8a0d5a6b02e6f28ad01a210d12868a433d033dc19f40682036b01b680d0a0eae65d21338461fb62be301a86c44363233e819fe0d1b067f03a7d2430123ab4870afab3370afa72cf5a3843a201d800f0807b903dd03e780fa050db2bbf87c48200368c10818073403a803bfc1e1e0f16afb105c44328b6845173c0c470312032ac1d2c0ece03e016890897a3e3e15745a1403eca33a8b426859c05a381dd90f988a1f064ba36991b56867a067f819e67cbc2d3c09884ca70eed0400423f367ad0810040a022081cf01cfc0e8f2c05b07e40e82d9f42b8ea19e0169e4f6b44330144872020e66474324321129e073a42cf01a15142e0471881d057a061d967bc1d36d6ec1ccd067805a793aa50a2515de0b8886516ce922e6c0c080c0e076381ec41ef60b8e02e503ba9b3b407c66ceda2d3e65455c6c7d7c2ae884f00afa04a7810f0b3a6b8cc72b94be7893d59ca43ac01ea40f540edf626a83d5d9d294b1ab27e8aba2cb6966e40ee0580b4c06a36190d8886c6433d033e819fe0d07068d833f815f4dcee080085c4626aa15000a8205420543160c517ee0bfa03e1219e00a2459aa021e59a982ce599c8d0f8253c0ac08d6646b3a33dc19f40d770342822e956a018a042d2015fa7594100108fcd9841445b663408d008ce025f02069121c8aaa02b022169160e621e0800847e5445a11a0119c081a448722298155565e6080088ef023805fe910348549044b815816a4c0b1f031805898328ad494127e8caf432102d9c45bc8b070583016100ac0861c0cc90400423f2205c08bc08be023003adc8600580b43b5217d8301a8bfa033c036191b0e86c4433d033dc19f405120344035d81af60daf074f365309d24857a021e099f186eec4ca8e8f065142ce0169051168ebe42af02af8161e85954593a162519ac0660206b0400423f3649d102e045e045f03adc1d76d80b474f29a240988592d433d03618464c076a45a7cf7d8344164a10b384f6b4433441484a788f7ac90a15001eded20107c3233aab78560d90bec585a07b7133110b3807726c8b214240a243532b0af04c42c69a251c14fc0a6e029d029ec09540b7e0825a12a416f615f106eda37790de0bde2036f01b840dc84e9406e7837580e0a0e4e06fd838dc1cb442ce5545016901f0ed8e44294814a8a2b43f6d182801e495f16886603d02a0d50d108689433d033dc1a6c06d6069d4ced83d022798142e04712c5301e49959e2f8b43cd2e19413f4c4fb177f89cf018cc089a02a85205ac68a299def153a50859c867802d203e1d87e407a04238962a4b13c8a3f04a7962710ca289e72c5596171b17228356c57a1a2118fe067a036b132c88d7a219c19ec8cfb467b819f80d2c0d4e06a3066c4c9c4a0d55f3a8688626484f1a8ad0fdb6c51c62190a40094f28ad0fdb4a24819d81fa8a46bc0d10d85f3405094f2c4d9558c3cd4279c08fcd15a1fb69620d235e8867033ca33d919f6867a067b819f80d10069606a70351811ee84f10467024390a421a21654199b1941aa1a210d12867a067b81a400d2a0d36035001a980dac0d3a027894da00f24899f2c3221b840dc00dfb06ff8dd1913cc586a4294c3068200a14d132748a2f0cd8b13ecd4e437780df006fc07038395e27c419e80d2006d6a6e3094f1fb68534ac2813df0b0ad512aadd9614e129e3de22b765852a658b6ffa514132c47a75610d0cf0100643e12395d0bf806e12a2521b80143e2b0a27a7a1672aebd60f10b380b4f03b821f09143e05fcabaf4f6b558521b810dc20dde0825cc0fac05a3db9b06451b30f850ceaaf650f6e6c1681f0973c35c2ab03a859c02d201dc115f4094f021e0e64131408d6646b3a33dc19f40d7703428ad4045d42be80ee0894f021e015850d648d67433d033e80dac068506ad01b382f7c045c445d215f8a44eb29e080288fe47ff95c24afc28414045d81188118e0917024601cc40ea40ec643b301da4afea075e457d03a7d129e38287d490aba057f95f909ed688662bf2a19240cf00e9f690da14c42f7c86d646d7a19e819f5487e7bae3b5a169e0ed66bdb8e9f87ff95f390e680750077f81e100f0c8788078b909e40f02d7d2078da33a8add83b5e0c920ed74289100ea91ec17150ca48fff2bd822ea817560cba065d81d200ec80fa76bde943c51f1c859c057d12faa22e42ae870a057b645a781f611dd68ceaae053dbc65f515ec40fb0d702a8950678a4430fff2bc403ea80e8c076207bb81f38af3057a4455d15e2d0c935bea1ffe07c56275214b014bc0531053385ef9335e0daf467d019f24cf41670af2250fb627522be82f7ca41a82d10fff055d15e2d0c9207745f78570b87ff83ead19d55bc6aef8874403b001ee80fa2577d42ce143c515745187467556ffa86dccd78200211f9ae8a845e045f012100eb00eb70767810180904576903b5233a884f043006bb502bfdea0c1671b2c419240cf0576342ce02d3c9f923aeeae940ebb67b5a219815fe0e9e6913910510d10867a036b05ef8a382b862437081b800e100e1f0713838dc50522c0302c08167858143afa15f4057e074f2253c88193c1e0b8a86526b9215ca8ae6ac2782b9b35ce5189c0c4f032e015fa91055cdda1af280a15f511720f6d2e860b8a86526b82143f1a1f68c4e06278197015fe52282b7d87da839e039f81d2e3733457d132143a0c1670ae348e971b99b43c515f40b4f074da399919d55bb2ae268aba28fa343c514ce0afa1c140eeea87da2d3cae1a85312b7d928a2a2555c281ddeca27a4010ceaadf30401447f2104812360e6ba1e94f7943e0d0fc850fd6f994970167875fc1f111dcecf7c2b7651878324d6f1a911ac668324948ec84f056f45ecb0eebab7901d7ab76cf11cadd9512a1d7407be2b76077183b923ffc143e56d643a201e100f7407ce47cf01f440f88ccd742ce02d1c0f94bd965193236190d8c867a067f81a2019fcfd460b88865147ff959a10b9c06040302830381d1e07b107bd81f58171c05ca07d321f19ace685f602fe132c90b380b4707cba253cacec3f6d28ad15a18506a86884344a19e819ee0695069d81a800d4c0694069d01a90ad1e54f95585236ed1b7c86e046e3a1b781b7e06e1037201c081cb60df7071d81c941bbc06f8072b81c70209610062b4b2279d3f8c3cdd09e20f476527958c51e54896ea95709de079535a1c09e22f986527814a42ef8432e18b6c69210cc11af6a7ca19e519ec89de033d033dc1e54869c06cd01a7831648459022c1103c4db414401e6ea7ec1e8f177346cd21b390cf40cfa033c81a289964859c05a38fd447cbc10010b888fff2afba255c0958095b039a03bec1dfe0786478b81e05ac9e094f2b2221670168e0f064dfd81de90a205632443314895e85d58bcac86d648491d21a310cf40d47a50d564442ce02d1cac1e3c1a982d3dae0ef4851004a79584113bc5633078322d1c9ed6ab0a437021b841bbc0e5708258401a193c2cfeb14c3bdd08e20c7b55c3086627b5a1670168e0f0644a7811f90ca28ef74238831ec4d0686a646a721aa50cf40cf7067f81a201b4c0d1a06d7035f811ee8c9744670161018ac090e42ca216d0657d4b083bc411f90ca2d28642348316c1a8e86a44352a19e819ee0cff034601b580d120da7035e023dd192e88de063b01640121c8caf42d6058887ff957d00e8d3a4e09880400423f33a4d08800441022101cf01cfc0e97040301d05129e42836642a1670168e3c4442fc88c990c380d86433d0349c0d380da613e9a279c12ce136a080085c447ff93a4d0a820542054303dd9101e0b97290aa2d1c129e05f603dc356a5137455b903cc211a418b6058946bb21af10cf40cff0350035e80d4a39088b3b09e72ad423cf91af686be46bf211c418f60cf7033f033fc0d420d2e0354813c412fc9a0ea80a1e42080085c442a102a180f70b9081e7d0fff27b5a1670ab2c8a26039e01d600f520f5e476fb4b19143efe3e0800847e47ff95619102e045e045f012140ec4a88c074f34894169e0eaa43b522869fc9411f90ca28fff2aba2289c0a280e7707a781eb91dbcd22505a782d1c1e5e8f6b43d6228687eda693e1ffe552703a303dd80ee8ca2707a32285caac40f366ab40fe3c7d5c3ffc0c9205a5291d23e59a24933861ffe4cf428798fe3ca33a8fab42fb154a57f1a4c03437081be00df807302aa721c690dbc06f404cf2e430267417150ca4ccf7437a237a90dbc0dbf06dd837e81bfc09e62a96154e90968096b026802eb9139c861605f32f04847f217150ca489f7427e2125899d80c66031a024790cbc8bae4250018583394171509842acf7f1d0fff2a0187948200348942096cc0705a782d1c1bb68dde436f01b840de80e3717da8133912dc550661041544908140e9b46755505aa87a33a80f85289e080085c46a7fa1508150c079043e121ee1a7d63cfa1ccd51f2841054ff4743239b90e70caa20e7554fa07a723e6d1e74d1240f2d28127b2f05c44328a3ffc17360c07030283038195c0e8f076381ec41f3c07d602e503e991dd4cf6b42ce02d3c168e0faf47cba33a8143e54df6912a7f193f8a279c99e850f3291909e950bec0f47463d811c4129e3f6d28ad02bf8a986896e2a51236ed1b8e86de037201bd00e384cf7079521480138cb957141f047e447f213390de88dea46f5a1b781b7e06e106f7837d80e00071a071d01c900e5c0e070717952ac1e548520029a228bc146cbc220b8a8652627c2293814d4065e464782d7c2f08afa20802865244b715208082c8a9b04b50703d133c86e1037a237a91bdc86f8037e0381c0dbc0dbf0372037981bf40dfe0385027980ad08558291ba261d89f08a4e05350720432f4109009820f2a4290149d533d4271a1ddc0ee7076f81dc40ee00e67074f94804a460cf6b467501670168e3a656a31a279c1436546844a39519de224f42d464c8d86433d036993e3c3b6d0a20522511ad8f42d464c8d8646c3a1b110d8a867a067b833e80cfc069c06ab81b641a9c0d1b069b836bc1a8c177f2a0c0267ea0f4399c1d3e0eee077581dc058cc877129009335d1dce0eef42ce02d1c74ca8cea11ad8f141464c8d8646c3a1b110d8a86c6433d033dc19f4067e067f81a200d380d5706d301b641a9c0d1b069b836bc1a8c0cfe0bbf95060133e541e44f3a7ce823f213c40edc8c7b2183214a5d10411f90ca2b7b2430e030d8a81a8529052382918195e9165121d047e4328a14d1146c0a370487232bd0b68fee6a8068f7a7b17040042e223ffca7388cea02fe02fb87b16854002a081508150c0e7f03ae01ea40f720f7647bf8203c0b4453a303dc34e9da7994f6e0a4004711c84235e91af68d7e433d033dc19fe068806ab81a840d5208f7429a2a38e527c3cf972108d7a46bda35f90cf40cf7067f8351c1aae06d90350836b80d52377b94f706514346234690d1c867a067b833fc1aae0d7606cd01a580d3c0d7b0361036dc0db0390829dc228d85e4444ee0ca2897f29d414eb40a688a370657a30982028ba1e022c06208294829185628a86b447722e3857bb980879f211c418f64f4111f50b4727b5aac290dc086e1057f12f58ffac3ffca72c854003a003ae8a3803dde1ffe536707d503b181eec07ce07d5af7880a244f7742ce016941f2cc4101fb694568a6f691af433ca19e80d10537e429014492541d4b710b8885eaa5e52e6f170c21a210d14867a067d01a400dac06851baca11f90ca2bf67029a228d8146e090e4657a237946041480ce34100511fcd32b42310231c122e048c03ae01da41dacd22f433c02d3c10cc3de202e2213100a240aff290903afd0b3c190128ad0fdb4506ad129034421a250d14867a067b833e80d2a06a0036b035dc0d0a04f1296e217a80ba285d802ec81768a666097f6977a22781376045a426a05348328a148008e21a1657cea14d108d00c7f945305c5432934c8d189c0c4f065b83a68a3461f6aa640874503dcd187a98c94c6ca63852c6a61752c30e9d0e7f03d4d30c829602978187617be4cd78e0a10db087c2467f82d3c0d1c4f6b443340c3a962017119ef84cd74262132c40b380b4707cdb45687eda52dc42f50e5b10bb005d929790a0d5a5de868a44dd8137819f4053443428135022d4219c235e99a412ff047e541aa1a210d12868a433d033dc19f40695069d81b680d0a097f444f0e98108b8845a461b0433970cd4b4d235e8cf6467b81a788fea8c36022c144e4272c11f9506a86884345219e819f40d3b034286811186c3f670272ad4f429a41ea49ef81eda0f848512a47b040042e223ffc12ac095702560256812b60e6b03a903bec1dfe078403c321e201e2e05cc057f14a981e36867805a793dad9e0c8ed74433014388946131a19d452a3450f8ed7a93013d1d0b380b47076ba3c19129e5252694294a450a520a47206c26bf8186c0458026ca5e044e3c11f9a518867a06ab9491c29a41a301a7628be44e3228dc186d02c618b6a4160ca28a4602280237821028d3b434f234fd0cf40cf7033f0355c1b5c0692029a2a3009965293d0a400c7b023881a991a9e86a84354a19e819f4067e067f81a201b4c0d3e0358835f811ee8c9754530155a901421985614c147076ba1b810dc20dde072b8412c200c31a342ce02d1c1e0cc0c2430e030d8a4928a46046f0271911f493451a77047e6922a28d8146efec608fc84d96054834e9121c8cf7046701a2447dc2ae8169f3dde0c92efeaa30e51eb42ce4f4f82e2a15900ab02f9626710bae829f143cc80353df0777c100511fc8fff020a012301d8c8b4f9e9f0b4fa441050902874e92853d933d0825c3ffc7c893dee578ee18a0a24dff20a240c060344019f2909d395ca4008512060301678a4243afe0c920cea7ad14ec36885065283b3017150ca48fff05d5832e819760fa743ec23e39169e067893b70619070b038f8d44416102cad462e7be547ad157451f128fba22ec15f40e9f44a7810f21034100108fccfc72275343c57d483bba08008fff020401cc40e8c8e97a1d10400423f23ffca3828440022081cc41cd4073c073f01d100e8c8748074b81d051d36b733433c02d3c0af44f6b443303999129e045a5c3121a150dc20cfa037001c201c3e0e27071b81a28505208fa56018160458140e864238873a826251bf83e0d18c87ff946c91176075103ac03adc0ec0076243b203b3c1d76876a45a7cc8582e2a19491ffe4990287db46750bac0c4e0627832d8196e076907d521f69180c0512033c02d3c0c9ccf6b5e990e4e82e2a19491ffe519045d5832e81976076607d3a1f610cf00b4f02bf49d887ff94484a3148f7747c322d3e651546005f98518447ff81f399ef81f4a1dde8fff27bba2d3c3ba4253c7a4c0fff28aa03ead99648b4707cdb45681e9c847128b8b44900a4019f27dd3047e68ada19e519ec867c467da19e819ee0cfa033f01a201b340d4e0366036bc1a8c08f742348233809e2090e4290c1a388d7cfe883462346d0cf40cfa0344019f1fa8c3ffc0a24512203e713ddd0b4a0f965fb6944b5235e8679467b219f119f6867a067b833e80cfc068806cd01a441a9c06cc068d836bc1a8c51371e8d0a460523bf56823f211c411ee84690467013c4121c8521029a266ee0d1c3ffc5cde3ee927f40f46a893214a4148f424e08fcd0fe0a6904710290508985a7ccb28200a23f90ca48fff020a01188118e0917024603b191dac867805a7830180a244f6b443303a7d129e3d2602bf144001d7eb973055782dbc84ea2acc5eb9a389916be0dbf072b065e97378fba687ec8c72844d3fa07575328a66bc3ffc0f8a8f6f07c701f100ebc07c8a1d5074a9f7d0e576679072ca87403dbc1f1c07c403c101d0413b64cc442bf50d1a13c0276c15f4373324c814354a1c0857e9f8150dd42bf13efc775d435ca1b2857e27df8ee782bf14346869c15f89f7e3b7e10f4359d6ea336eb429e4c908200211f90ca2859c2854239dc1d5e0f5f0483832a81eacc27807b5a276c15f405a403d623b7935361aae04a7810f0302486b246b3a1ad10cf40cfa033f019e41af406c1036881a141a2c395561fd214c4142e187811d0081a827613f481d760f6f07ab81e080f8c074127eba253c9faa4a271f4f0f4989fb207c9433c016900a240f87683ed00d8328a1a210d12867a067b81a300d4006d603520afc117cc1945143404691f62014d111ee851a028c81a210cf406d6283d0cafa814141dc87e4fba608fc868c03483f848200217110ca28679467b219f119fcae6f433d033dc19f40cff029502968142e0a1a068381a201a3c069c0357035d81b1c0d9a036801b640d22069e0358035ec0d9206d206db8346c1b5e06c6281f223bc11bc281942248d49808b48caf4613030f90c1405d14318018f80cdc859102c702f790b1284de1a288a97823f21945511688ce0487211406a4a045a4657afbbd182e06110842219080c5c06644583016140b2a8bbe42ab226989a1c46bd10ce0679467b219f119f68cfe4858a19e819ee0cfa033f033fc0d100d57034b01a781a9c0db7068d836bc1a8c06c621f90fd9c5e401576503307924c4313fa510cc11af5ba3219e519ec867c467da1b840cf40cf7067d019f81bbc06f8037e0381c1cae068806ab836681a9c06cc06d78351820964fed227c01e691434a056147e07a0450b811c60d341e81142e047117698b9bc87f4bf054344214a40a30067a035001a981b2e06d60278c1a383248287dfe5c5f307f7f0b3a129e087702873199a13c13f391d1e0afa6a630400423f33f249f8a844183f30400423f21178117d06b6859ccfbf057d016906e9e3b9a0ee2894f8fc90401447f23ffc104c0827043f824680e640e7a074721d240e980e9a27cb216709f46c27803a72169013b60afa0743a399d3568043c04a785ef99c441d09169e0b4703a723a1d1cce8cea050f8bd5571e80dab467f8345dfa8c276c9f1e857a026213d200e9cbd971ccf4f8103a133dad15fe086627c293d200e9c8e674675361aa7c1a19e27c151d885b061d3a84f0074e42bf013127a442bfa7a442d3e66bd3dad0a251cca9ede4f7197d547329ed70fff07d383ea80f9c4f4f0f8b0f9f03e8ccd787ff83d790f640f6a9aad0fff27a7a31181d2e0e9a076781da41e2e0f6707bf81f581f5489db27a8a19e00a242344472721ca51ddc86de06e30253c1b76070924e3b83383ed33a5077743ffc15f64f474513039e80eb24f390f5d05129d250fff279fa1d300ed007b4279c87d48344240942cac3ffc9e6e874903b281ec41f4cac5e1c8f4d5787ff93aa519cc0cea0296029780a620a66053385ef90dac8dae46d7a19e819ee0cfa0344034bc1a8e0d4e033e01b109e38873c073d81d689aac3d7a080085c4675833b089da84f1044ab812b01e368ed76783221dc26353bb09e0a4f0a2783a1f090a253aca10fe0e9b428944c8a780a144a469d3bb831804ef1277f81d380ed52e860800847e6777a1178117c08bf0399113210a220e9e43ab23aa908f4a8460a09087f21423733957949d4873f8dc143e1410010b88853c276b33b850a820a86073f81f090ee088778b094ed9562b21b8497ac887f03990399d5049270e0e9c0e9b03b549f0a74901d3a641c100511fc88bb02310231c0e62075203ae03b599ade853c162b23a7d0dc211af072b9390487f43afe14f60a77026213ac89d76875224698f1ba75a222ec0e620e9f476b2e0a19a2ab15a91a6074e63fb075c246987c287ff81d181d1c0762076301e181eed340a9a8604ec0200a23f91ffe4e914209021fc123407320735839fc1d1cce984733b32b40a241d3a09884e9203a72399d143e094f7f1f0649991f0fff26a993a140ec40ec603c303d781eec3e8307ff83ead9a12fa72080288fe66ada22ec08c408c7048b81d480eb8040e0208012209cba8509029e029e814d60538176503b597a82a32646c321b110a20067a067d03aad1d5c8e9f4344036981a360469062d81688247408f7464ba281a5505396c9cb03a7e200c8e574370ce54a72b2285c757539450c92f8861bd60708071bbe92876b2b1590dc206e9037c01bf00e18070e071781c801cae4e3b44a7821dc9c82442e1d7f4cdf45578a0a555988e3646df8e268603122345db08650431c818a4908289470537012a808fc865166f00f49899be0ebf42cf0fdb49bfa8469270c23ab908e23ec24290023dd0a32051a0344219e80d180690036b02439518032be1d5c84712702a23dd0d1086894345219e819ee0cfa033c81a300d2a06a606bd01b580db406ce08d7b10c8238823dd0d10868a433d033e80cf206856f8106524755b141018cc43b442b4a19790e348e3642ac019a40dbc0dbf075721bd01bce04710267225b8130e89ba26f2a46bd9b4ad4f2328008fa5f82a1a210a52f5f60ca4861926c5a1870186c4cdf075fa16780fc0bf6d26cb83aad09a24504063310ed10c68089a02b4a15a90cbc871a4307015440cd205ba066f01b781d5c87e15eb9a1f890de80471056f03ff8099c8fbb646ea1ff812dc089b07fd83fe80ff80ff603fc83fb81fd40fe703f901fc01fbc0fdb03f603f580fd20fce26d0246bd10ce086e1fab21484c94c10011f6c9940177b83f1910b407e4040d2223c7dbc11a49b0a8eae42388148011ee8688433d019e40d1806d608d7b0c2a66f83afd0b3c4d7444dd1361199c23aba0ca286524755a13446f8c0c66026801979604286690757225b808e23f314294828dd3c041d518fea11af1fa8a448d486414480b8aac564d1981b841c5e0e57086ba2e19180c179c42b4a15a933c40e4e4267226790dbc0bea02f32ed5a6ab132106f588a7a942106e09a5b0758077d81ea666bc100108fc8fff02048102808800441039881cf00e8ccc84162f113210a240e9b61438e6684eb029ec0a7c0a7707ff934e09a6688bb039901d6094201d8a1ffe087f039881cf068f01d1a1ffe4d2b473581d481df64a100f0d0708071bcccb87ff934951cfe075c03d48d1e07bb423f91ffe4d14448b0245c1d8ccd1d16640ed683248f59d464c86c4467d0346c2efe43081d3f06e1788b08fe42e2a3ffc9a1c891a1c938e8e87ff9335c9a108f5e2682a14307a343ffc99ae0f5e7d430fff26809335c7d063eae080288fe47ff82218110e0444022283a39091448860e9d05c544cf29e24bc4437791bbe86e106e3038dc381eafb54f85099f860d065261da231980e34865e436f019100de8099e5c8584cea12e071a82388167a567c2abc0ad28e0f4384a1b781b8c071a0394a926a66221f11998a0afe25ed21c591c5e86de0370836ec0e34070817da928110ad48a77193221539451c2bfe643d32d11eae84c4265e81ed91dbe8a1f996506490289132d90a604cb766432d1da6350edfa399015b1fc1d2fa80afd32c2991d31360bed2e9e994c84c426552287c129e3d8b79554ba142894c9082621323a6355328d0a784c830ee52d650ee5040142e2a3ffc150e054403d501ee81eee8f6f65f501dc5129e0aff264903e198610f5c20cf0391a59774a1f433c48d3a63a0253c990c8f9e263c02bfc7c62bd7197b54c81057fbd62829e029ec67592f5a0f624c7d03db2144a63d4287c8532857a978b07b6663ba15f21fecfe0d8e648a170f3d07b403e8131c114f6b59698dc104b5acb0dde437081b801c6f2852989a8509052f8285c143e0f3f262e21ed00fa00f2b43eca27780cf04c51899107a2262a21ec41e548faf44ef019e098a3116a0f3c4ba1433c4996853d8412d1bbcabc75199040142e2b3071150e054403d501ee81ef607c018381308510cc09db25f5130ac986e851204cb03e191e7ecba702bf3d60a61a03e190cf112760c924327480321ca90afc3d70436f017d81c1e2b3a20968ddb436f0383c98440f8642bf0f5c10bec2b3a15fcb2ee6f74904b46eda1b781c1ed77a981c87b403e803cad13bc4c08558521b810dc20dde072b8412c200c0afe57cb4bd525f2930011f3c0f2a44ef0d1e10a78104b46ef21b840dc00e3717daaf8a847f2194997da85a902d503c9d97cc4bee25f981f4919d409db21454bbe833c030180a2405c1486caf8b857f2dab9a3c214f014f6b50619d5280a5d6888ce317d09de1e5509de1e4f2b0a46dda1b810dbc06e1038b0395c15fc4bd625ed040198d1c23f90ca485a902d53d73853f2df3847f21949091c0516051701ec41e3e89de25e0a219813b6094f057f12f140f6c85129785064906750f62deb0517883db4276c129e4bbd057fbe3182be0df486fb6428a1f4f21ed90cf0051213b6a1b840df8060c044b0fe187090862048d7a30780cf284e8433d0226d3c952e790b3805a297430400446f811b9ad041f681f0c07d8943f4b5144a3814f014f6104b46ef2377d0dc20dc60370038dc96d8852025bca8c9996ae4aa006c32361d0d8886c54363219e819ee0cfa033f033fc0d100d5706bb035381a360d46035d033f80a6884f194bd07da07c301f600f92ca1f45a38ac281f369c0f5fb689f080a6885181e754b64119301f681f0c07d803e4a1e595614be2a1b0c8d87436221b190cf40cf7067d033fc1a0e068806830346c19fd2d5a95412a0a4f8a91af046f811b86468c83a0800847e655392c75464c8d86436221b150d8c867a067d019f819fe0688068f0355c1aec0da6068d836bc0d740cfe091d12c9d11be04710237020690b00090e42328bad108344b2e098f85348328a14a40a440a06103f232bd0cc0325e0800847e447d223dd0830081a442712c790a42455a9540644694f28b1b02388253c959e4af822080fdb40a68cb1143532e4186a7528fc961a868849614b03847d223dd10dc11af4433833ed334e067e133d23519471c19450d10868a433d033e80d400d5a0278814d10a0ca8ce26590522029092bc50d10867a035301b5a576c100111f488f7420c3f5382e223ffc0d1086894345219e819ee0cfa033c81a300d400d7a0360836180db40685027886300235e45911adb31d8c16dc4ad142f40e5b10bb005d961fb0400585d26838200211f90ca28469047ba1a210d12868a433d033dc19f4068c034801a540d4c0d86036b0347c0d480d5e06bb81b681ab418c01a7312aa50a520522029092900195e890e57e5816b018bc352642c52107054bc11f9947819460a40094f254632a8094f28469028c3ec2823f21945464c8d8646c3a1b110cf40cf7067d01a201aae0da606a70346c1b5e0534480b81464195ea325121d4a73253d22c6c08e24a4d48d7a19e50cf406880cec3f5191932361d0d8a8cf7033f035381a8c04f1949f3d8b03ed03e180fb007c947cda2d1e508c1b591b5c8daf433d033dc19f4068806a7019f00d4406c4027888c980fb40f8603ec01f2594228b472529a11c47cdc16000800847e60cf3294d084c08ee023702069121c841a263f0400447ba99e908d064d608e20c7b21951901047d21a210d12868a433d033dc19f406a00353035dc1ab44a350a6904696ec705c442f501900507c14d1202e2327428c832bd71583525121d05c44328a64e909e21a1642f50432908d005d1546702a580bb22e7c195f0a171e9d17be61d7a36bd19f4067c235f123a090c0285e138d284514f6104b46ef2276c0dc206e0071b928500f928afa7f352b0a17da82bfa5024b5965054af94634686e10384038dc5f6ac13e0f92c4d644eb0275c13b4426b0f2d040164f785c58673014b014bc0531053385ef9335e06d646d7a19e819f40d2f033e01b1093be07d803ed03e1893d727b21bd60708071bafc99c140eef82bd1279114f62df3437082be80dc0d30663468afa17b401b845aa81f260b8ac9d445d5927590af40afa07c72e189578ef6f270503f966f1505c564e0a17581ddc851217b3a39390e5286de06e3036ec0e123828457d01f21180c2b0a6ea518c017cf49baa4cc92675934449b95412013219340263e8a9edd16935e057e18d1a1b840e10040142e2a14488974b523903b040142e2a14f020968ddb436f0383c93468a8702a203dbd0afcb2ee0afd234e243005a15cbb04005c8e05c4857d3f968262014480afc077191a70c3b0c60060364cac2bfa469c14480afc48d347b7ae0a166f410050b8a8fff020a812b812bc0736075303bf80f0a0f0e43c503c68103c041105d38175092d6c97324ba2144892d4859c05a7816900f04876c639a8f07a49b078e8284814c06a40c96a45a781e090ed8857e8fc9496092d3057e9293496303c7233a884f007825a233d52833c014480afd24fa0b38494f24aba2d3c0f04876c44a7810f015f5081a0f1c8cea213c01e09168e076c4783afa31e55414c00a622f7d45a781e097d4e1db2927c8ce6029f019e0200c878e4395309e00dbc0782437a4930a49701e3919d4427803c12276c7aa4b51f119321b1119f40d1b0bbf8f62c3b64f5490bec13320c9209db246e123680f048c06047f2e1450dc206ec06ed037ac1bfe0708070f8389c1c8e072603940133113368650464fa29ec0a6c053904ef0277c5c3c2cfa175521c591c5c86de06df81ba80de4072103740385c1c7e111b247a21159121e04a1044d123f5158e44b60ca4acbb42a60160470ca2acc0be1819210cb018e211fc86526474219608d4a8645247322b7c1134892e1a8f057cc31c418646a3a192211fc8652466f833780c8a0579447582b1c128cd46a911c194a095404f088c70afa0c0c81de513bc449d44a391f903b64100511fc865244571219910fe0886044381110088a07320735839e81cfe0749040d8207c09144886453d8399d913648a803a131e4930320e6f6458821f84eda86e1038601c381caf22a60ca486e5437321b781b7e0e1a03950385c46271c3e1574476063a48b1590dc2070c03870395c0ca4c88d23678bb618d4a197a0ca48afa03a1230188e922c56437081c300e1c0e5724468bb610ca0c6a58e1f0e4e4394a1b781b8c071a037b01c25f49521f80e84acfa16b1a1b841c6e31a06362a71f82e2a2be830320e6f63cba277859f42d636324a8c4c0dc20e56471b81c980e500dbf081c837dc0e020c9f5497019218c348be64ef547ee225d3214c908c8eaf077d03d3c1ebe304604ef03c79720e0f56457d0e5641dbc894f0c050603622f4100108fc84090205011041d1e3046073332124720e1d0615f439555caf3733a40f120ec1d3c484019dd87728cac10d7857d03ba80ee0181904ef0eda8200211f9129e481d455d02be808784830440b81178117d1d060b8886516411a2e6c0c080c0e05c70172813bc0f2a60efa68450a551d02080085c463f2215040a84ad52677709ea9036b3bb1edd33bb0c4323aec0f8c480058d1a1b8450b02eaa43940c681207207165cb98327d87e406de07c3ab044652ebf6703950fdb41876053461da014603cd4e0a087e447f508d78681183bc068547c3ab04419f4068a72210679433e219e819f40d0706ab8346dbd44251c14f6104b56f9a1bc10dc206e4071b81ca01cb51f8e15f50b36080090486277240e480cc06290433115dc193e863921da11f4884f447c8420501d0515f5080e08fc8651428a014541eac8ede43d623ced842242088977427a23e083ba80ee007724d3290e2476d419458410479f07b710ec80f40879a47c3a3aec0f8c3f6d02388c18c875e2ed3140aa1a210d12868a433d033dc19f4068c034a81a981af406da03428b1958f44461d62190c36030e0c3f5861410010b88c211057d11e610a820542567b423171d3479217e60c6810dc20e6770a3043c04a7814488f0a8a7b23c391e290e931e1a72ce180d1c143ebe839904122399cb5918d041448180c3405432821b841c9c8e4f4394a1b781b7e0dc6038901c681bfc06f6038483a7d129e2d63429d029ec13f40eab450d0fa4910cc0469160503afd0b3c30d6447da19e9876d185847d4b3ed0a1d1cd20a240c061a02a19410dc20e4e4394a1b781b8c071a037b01c245a3a85c556b1a29ec8e92056a42b4a1339133c8bea02f30baea3992285c73b4100108fc88bb022f022f80e640ec772ef094f021e02cf83408b0d64342a19e819f40679034601a2a178d06a0c06c253e1fcc412e25d42198080288fe47ff91789110c088702220111412340e6b073f83a39103e04890245019e015fc0e674603019498bf2463f431491c1d8e1c871a471ba1b780dc20e1607270395c193e86452367865e9e5222abc16de0e1b62c5a36fc1caca4621d0e859e03f030ebc5cde0ff703fd01fe0129e459121fd2fdb40d108689433d033dc0d180d360350035ac0d48373e07df21fd80fe80fe603f891b9514f609de167d0b58d8d7446c5583105c5432931a81137446ba236611b144e3e86e103860395c0e602d63453711b3c0cbc85ba08e902bb9175c8ac702f105718329219980cca15ca1c36870e46df81b841cac44d118d2073982e2a19498d4646a505d7218c4153405e2032f215c579521caa0ca48619038d238d91c6e86de06df81b841c2c0e4e070d81c881cae0c9f635191a940c30065e4577a1998158e15c20ca48cdf8bd305c542ac02f98577c39bd133e07de47ef83f6c0fd8468c438d238d91c6e86de06df81b841c9c0df7070d81c945ac68c9f4537461aa33da1ca91cac8e57436f036fc0dc20e4e06fb81c041c360725138fa8c4c8c3486484617277a82e2a19498c928a6e233789c7d0dc206fc038701399462604c2503705c5432930ed00e728e764234811c48cc286e1037e01c3809cca31302fa281b83760376870ca08ea07dd23eed1f9e8fd603f521fa01fae87e503f303f690fb88fc703f723edd0fe088af03f923efd1fce8fef1fd70652567d06db546260e2e432f236fc0ccc0665070b85729a02a19410dc20e4e4727a1bf00e18070e072b839780dbc0dbf06fd01c681bae0dfe1c328f2901d0e859e21d78b9bc129e43fa5fb681a210d14867a067d01a300dac068516b1a29ee30a41480698a9017240905c55189813990be8192215ee43e9899d05c54329229b80a742c656304839bd462604e6432f21309a8cc17158c000bae454d015c5178e3f67027f0bf3c39cc15601cec89e6085c8148013f434c50e73065262f421c691c6c8e37436f036fc0dc20e4e070d8395c193e8650561c818c80cbc8cde0af13ca6470b21c310dbc06e103954586832923ffc8bb286780677033ac1ebc065e55e38e57847f219498ab8c56262bb115850a2c0a2e03d4819640cb40afe02e2af74056148dbb46df2371d4e4e894f036f036fc0dc80639070781c581c9c0df7039281c700ca0c59022da21918175c85e40557acbb87ad216785cde3f514344219e80d4006a606af835ac1af445911b9f1168114f609de05c323c7d0b6414677bd505c562ce2174832448bacd6ec1715584a8bae44f382f980be804f103cf2273808e210ca1e3f057c87f705c5463382eb917ce054c59770c9f472721b781c3c07122fa1271f548a34058825ab7cd0de086e10372038dc4e3eb405472d10ed00c522b251ca587989c8bc55d8200217110958095b077d8253c180c2b0a5c80836ed0dc08dc7478321b780dc206e402cf039381cae071c80690edf22af2412d578e377a15fc196a56150fff03c303d781eec454b4bdf21b591b5e867a067d01a200cf8454e0ee93d9c88590fff1c8090fe87cb43ffc09880c0615852e4040ee88dbb46df21b811b8ea72747cb2253c0dbc0dbf037081b901e8c863907270386c0e2a072506ef0395c0e38047102cf0194111f4aed31fb6818a4876806884344a1a291e6c867a067b833e860c60469034101a300d200695035001a981af406a406af035dc0db40685047f215b08a0c0afb22740247909321054428c814d145f230fd56ce2187188642bdc87d313361c1e8709436f037180e34072a03948327d876819420802883f021009f7847f2194914fe8a3b051d01478123c84d0032f222ad19d41bc1519886e4072d2c1b87ff8fa983e2c11f911fc85c54328a243c123e090e429082398202e0caf43348d4950b780648444d8156017cc15e684f1096a15f4fe6e1ffe07c5613c0fab82888d01587689c7e89961a2261ac88fb433d43d8829e3902833d06a082e22194586808649225d22e78173e0cab074b03b3886368afa1fcd87768238af9d820021711894e449f42a0015040a84078007a781ef009d83b4907b72687c0ee0894f021e0ad750becad1e12ac0efa077f8ac4613d434bd1dee867a02901a298276449d83c4c37a8200a171586e6446a4543815100a8a0e7e075b83dec891a857a19d521b840e100afa6a4344861b75a1dc50b420f6f457f0b2f59d5417d80afc33aa437081c20159c0f6f4c06a36190d8886c6433d033e819fe0d07068d833f811fc90990bbf811711174889b170f0b3e8088c0aee487510518200a171588b484ae04af039a80afc076c622e81e095fe085f602d0b6eb86032ff09f5f2b654bbfd0eb8881a857a19d521b841c6e072819d681d041d7607c6175521c590dbc072a03b92253c885e4446450d3145a033040e4628a8f87432830ec813ce3ec41831818a46dd6c3af140aa1e81186c061c034421a250cf40cf7034601b6861fad31610cc9db67b3ac3553181040042e2214b014bc0c3b0bdf266bc0dac8dae46d7a19e819ee0cfa0344034bc1a0c067c03620263d0990c41418c10a2b91074639e0800847e422f022f94574f650c60414a4272444ac47d4ac461fc4143810ee2c9f1457211710d10868a433d033e80d040d86036b01b38318042776dd9094f1be93f9382cf43b682cf3910843bac9d83a083aec0f8c077244a790fc5142e1e8287de37394edb086621f301e4983bc057e1608b15f8613811485a2c117211fcc3db42bf0e5cc50b00b8745c3240e40b6005b91c7e891ea1ec8b045b75c17da1e941a2919f40685022e21144113ed6da0afc294319d52a2545d54acb9142c0c5150dc20e2e44f3811a45822070607070391c0e500dbf047da38fc0d148cfa0342822e908b88446044d8e4f5a954b9bc6194fd460b8ab0c40ca50e3703940a499608c14c572ec100108fc8aba057d10e20873c84411b99a2fe8301ac38906c3239b90cf40d071caa9a658200211f98360439561cb0dbad72a889ba8651255f301b04c421c490e44729cdbae301a86c4467d0346c1b5e17be21bca48e9c30426ea12c417110ca28604060703a3c1d8e0b8e02e510dec86f4c1ec07a3a1480d08c10f077550ca079543ba81d3d0672167c0ebe04a7815f9c74c11f90ca28514028a839dc1d5e077e03d403d7c86b20f56457d0e5641dbc894f02d08dbad301a8d864363219e819fe0d070344033f867a0d04a6e0a886621a98e4043d6414380b3ce45a5614a727476f23ced0c72094f02388285c0b3cbe760b8aa926432301ca9175c86de02f201c58159c8b2f170d42dd443310bc0866c8f4f03d403dad84f00f564bb5b3ada19381f081e360e9b03b503e181f5e07d904ed8ac440f928afa0c0c81e59098909ae08008cea2190210301dfe42781588878182e230c69173c07c0213c0ac447c7c171186288b9b07bd909e056221f1a85fa428f218010c0c86188f6e44ed82be9630509e0860e877244edbfb0850fbd8b9b84b6eb823f219457e4a14d20800840a213c074182002205c84f03aee1574040142e2aac45150e0544057f8f5c1675485f6037081c205674b93447dc10050b8a841504ab012b812bc077e03c001e3984f00cea03c12bdf4688c3d4059d5217d80dc20deb099942d943c001e3984f10a0285ae8eff84ff428c21478276c859807c2074d81da81f5e0f6b212d07c9821e389c867510a45129e0a1f214a109e00f8c0741075d83e3c1eac42b503c930aec5b9085f61b9caf8b82bd0c68d0dc242b642fb2f8b9b8d36eba14ca15e86346a8580370837ac5d54871846e310aa86e2adbae0bec232644cf236190d8886c553e1019e819f4067e03cd2351c1aae06d9068d836bc1a8cddee5ba8ad3c169c0b5817b008c9a1efc1a1f1fcf0f6e83b8109e03b9415001edec2781f0d0aba1bdd37ad84ed815f0129ee0aa13b6428342bd015f1f1d4dccd4d50b95d464d34386bb70400420603c6d84f037ad0f0341670f034167455d400883442a5c9e7e4191455888c9f545607128200211f9729888fa42370237d55fd09890a242fcc43b503a6c0fb20faf04ed82bea0bc43ffc84b0076a074d83ebc84b63eae2f78267a13b60afa1fcd8eef87ff90805128e0a7e0537014e884920fa603ea01d180ec409db057d01dd1087905ae209684a90af88376d1bbc86f0556f01b780dc206e406eb039381bf60e371ba323968207208661c3282798846308ce0b48e3f613b60afa84570400423f21178117c0ec7076741aea111a16700b480b7e2112039981dd5083e8406e3a62090b8fd064fa18a40c72375c21089084d0b888651610190841173405ca032a0e5a1a98c39981dd508420b42dc1a841a07761c32359982e221945841042064312b87e850b828687974d13c61ac988467110e9613be986c8200211f982ec867820f9211041d1e0e96057d0dccd301a8d86433d0341c72aa399a83b88ec704ed82be872b441e91dd50a670bbfa5f4cc59410f0129e41e120f1a169071883e5e83be8b1b718905311fc318b287cbae5cc0afcb97a0b88865160d9a311c0c480625031303b38172c09db057d1073d0b421dda0eec843c04a78e1fc5f3630d65b75a19e80bec068c034a81a981af407a55c4fa14842080891f20db81f3172e638fd02bf0e511728411c40b2aa6834555097e8200211f98352845e045f106a81d3ca67c4c42bfa582d08e9e8276419c9ca622339484c23dd0a68a8e30328a141951508c7f1d310caf850b8ff3975a42be882f0419542ce015f85d54b9736e0d4189484ca19e50cf88cfe433d033e819fe0d9a06d781b182f7cfe7283028a670bbfa346d19f4067c036206035f5b505fc70c8dbae0b480ee65c320e3b86b221ab40d572d17821e0253dc35c3ffc1f4c07d403a301d8813b60afa07ff81dd10878094f1cb3860347050fa9a6b22fa9a080085c447ff8255812ae04ac04ad0256c0e680e6b03a801d481df60eff03c201e191e1e0788078b03c5c101c05cc078da19e0814a85f60289013b081b905260c72193a15f4414644a78ed7a07a01de1821a4141204ac140a01d0ed7877ba3b5d8268859c02d203c1908e208fa4344219e83cfe844936e7373902e2a37ac1c6e07282092a1941145e05a1203281de90c6809f605d721308266411f911fc8e3703940327d0c7205a1201a21ca91cb486de037201c080de00a7f451f814985f3a8505448f211b81a9c891f067baaa48825b02541dae8ddb46ef21bc10dbc06e10372039381c6e0e5a02d083bdd142e403442d203c1908e208fa434421a290cf40cfa0d499e7fa06f229680a524095076ba3bdd08fc86514d14a19e81a0e08ba481f02498121c8d1a4d8ca33dc194c0d4e036906584282502a4812b032613bc0778457d10256067d02a481621cee433d01a7009b084d94224830dcad8c3b5d129e05a1206122968815240c34683a1a110cf40cf70f1828bea059847e823f302e52bd00a370e7726c640cf4090e4683903e823f302a481621cee433d0341c1174903e31f506740d0ba1a711a74867a067b81b580d58fd160d189b19433d01a70d0bc13b0811a852c052f014c414ce17be4cd781b590db0867a067f81a200d1c0afa204a210f076bc11711dae847e42d0823e911f6893722ad405e028902be880d8859c02d203b5d1e0c843c04a782b9c80f40778603ea296880f8735e55d28c17146a402284dd100e81dee8471047d21a210d14867a067d01a080d4c06850d108115022e43b5d129e043c02d0900e80afd01921c6ee5b608d3005270a2a8580370840e40e502f7b806909470537014e80a780a7b0825a12a42be20ed746eda1bb91bbc8ddf437822be8087806de06df81b841b8c06e406eb01bd00df40e4e072d837dc0dc00dfb071b81be41cb405a11545040e480728a171def4034601aafe1d70cb00c2802c1dea193eaa70031c8ab8c78342dec0b480f06601001de12a042ae9460790098581e1dea0ca497e6032f219a459c4103e35fd40120268100580ef48ef744f3011c413ee91985567bf9482348146011f6ac0c13dd400903bd211a411f6913143452226c19f406ce7d6b09e64e79040042e223ffc0c920cea05fb8ff890958095b039a039ac0ea00752077d03bec0f080786478781e201e2c0f171ff32251c1dae89db057d010f0143e0b4615da8b9d50cf406d61d6d8ef7876ba287c168c09db7a1705c44328aff61188e0624032b03a581d9c09db057d3fad9feaa276c15f4fe867f7e8a1f05a30ff40129eff1e0a64ff3211f688fa4234194d82760ff1c1d76074107ab3caa9fe18fe9415f43f9d6a570e7707578d02915f4d29a0ee48e66074f03b7813b6235c7d45065146c3a1b1119ee0cfa06db836bc24c032be3632243a464c91e1050fbe1c93c2019291b4c86d44d67a19e819f404386e6f0400423f21178117cceea0b8885ce1ba507c685a32b169cbc87418c06ad1784a7bf9884a383bbd0878057e71392aae484cb866860f09ce9cadbe9e9b2ba8c99268c23de7b16f65a31dc13f21c9c8729436f037180e3406f613e1234086cd2b6d98584a30048741d681dfc07aa03db22bfc169ef8ce1ffe3d1a08fc865147ff8fd410af40c3b1f50a16700b4a0f965fb6814d11e8c85220290bf6386aba35690cf40cfa033c81a29fa8c11f90ca28a4605238fd587ea286884344a19e819ee068c036b0347c121c8caf446701125a934b9bd7da2886e04338233884e446bdc884fcf57e88867a06ab8fcf9235e867c467d0346c1b5e17be1bd08534833c81a300dac3ebf4bdf0de84cd7c341cd0243ffc0f28b746437081be00df80fff02688df18705004d007a3211f90ca2bf20433d019e40d180d36036b046bc133e2c654cd7a14880a420caf448721125424c19451a0e0d570365036680a68852202908fc400c408c170657a36bd19f4067c08d7ac5582e223078179e04e845fda226c6ecc845c42248223c10ce42720b8891af13e2ab9745da606884345219e819f40d7a03608365c0dac0d5a029a214880a421be551740bde10c809dba1ffef9120ca28679433e219e819f40d9a5ead040048d7864045e042e5d1c88263790d1086894345223380892067a067b833e80dac0d1f034283568633c3526022d220690850477e0ca28679433e2b9bd0cf40cfa04370219c08b20d1e06d7842716a4c32be1aaeadb65f25047102900475447bc46bdbaccd4f02132386a46c321b110cf40cfa0683b5139ab42ab78310a30780802beaf4274a1131566c10050c44862146078307809b884e942103946821e338887ff81dd1129e043c70bd0afa6ee30fff1f418fa707d5c15f0129edf767d28a3264362233e81a36177f07ff8f62c3ba43ffc7b2c1dd20b8aafb502b5215a5099c8a9a5f6d123a459f81a310cf40da6064da326918ec063c3f613e43160d8f9180a240fff1b958f8f00ee885c5432923ffc180c3de1576c2194113ac09de03ca2253c1e8c85201f3383cd90c680c66032f219107c922eba1ffe05181f2c014d12f7cbde21c1421b590db08c3a033d033fc3268068803473e5087ff8355d1ab4867a067d019e40d18068a08d78ab2d6ea48e0f436f01c68524cb0720e3486de0707b75287ff81dd1142e3d1a0e548e57436f01b841c1e06e0071baecb87272dc78394cf8d07ba4873c03ac01ea409d8f8ce1df6f74a7c620edf7ba508fe43292f7587ba4848e051301ec40f68065a1f12233980cf03e210f6d3e1b03db233a87ac0a3264362233e81a36123a7b170c0602890dcac58ac86e107178f78514f609de16f622e1970a68e0f4384a16c80dbc0dc6039201ca45db086391efaa46bd19ec867c467b833e81a9c06b0035c035ec0d6c0ad61efb0b9781eb4859e7bd50af7205d0ae7172f03d690b3c2e6f1c8821a210cf406a606af835e80f3c86484290011c4141e8bce02cb225dc2ab430edc144f7151c1e8709438521b781b8c06e4038d01ca41bdc9d7a19d4f5f2143e0a171ee62f7407b9e8a7b5b690c060f6d3dcd16992da5829f2db49ee381e785aa287d2433c2d32853d81e796da410057a5c856a42b4a1b78153606f4020b210c8267419491ffe0c07065d032ec0e90076403c401ec01ef40fae07d3a13b07b408947053f014f014f62df34775a1b840dc007081ed1a287d6eb4f6850becdd4a7afeb75a1dd6bd951eccbd9b82cf3198857bb7549ecc23019ec6c19e00fb08a1f04a7bd7f82fb3d9382cf282184a78f641143ef63e7b1607d8433c0bda07afcdd4a0b44232646c321b190cf40cff0344033f8235e08fb4234320e93df06c686753caa9c318708833d193a847f219497ae085a902d501d840f0a07ba16948170114fc2dfe7a641c5a0b88bd6742e803d3c0f780f7e03b82276c143eefea7ac0895603a903bec1dfe39191e55ada59ea9228981cee075903d403b797aa68a7e16f9a1b840dc00708071bb4ce82d136eb9ea0a39f81d6e0eba03d503dec0f803d461bdd2c1e914fc17ae5be7086603b8a287c13b6094f7951235c1e9ba3a580ed0078c03da0f2b1723036eb42d107769e9621cf00eb007b102763d30836f036ed58543b7d129ef2aa1b76071a57e704ec1e90239a80ea20ea603c4bd25857bb6ef9e910dbad0b44f27e128e3caa0ed93d0a1e8e222ec0ecaf11e79588400420403a3c79562d5356a8a1b840e100e1f03888389c1c6e2bfc02c08f28c4f1c3bfb76bb3d0743988e461d674f3f90eca3d00453f0b7cd0dc206e06d3136eb42d10eea9e7d222ede23c1a2146b01a2a79a0854c1e73229f80952104b56f9a376d0de086e1036f01b900dc006ec03840387c0e220e37038b03969e50c10055ac6ae1e1b75aa2540dc206ec06ed01c201c3e07110713838dc1c8e2c035e4e05d5516de3c59421701059107cf1ae080288fe42e2a194972302d63570f0dbad512a06e113eda1c201c3e0e27071b81c9816de0aaf02c08f1b50b32842e020b21084107c0ace42f802eb9177e2c1742d80247909420c8e433b03379e40ce47d14f6b6a20b44e8660dbc385a0b442f506d1d0b5b02a6057085b7aecd82e2a2abd6ed4100577c6194a0ee2076c1605b91f8200a23f90b8a8652441f810590ab2042e042d8f1b50a980b5b1601af2000b042c1e42f002eb917be3c8245bb02479125c08d6160ba1994637c430459f415e611fc85c5432922dbc2ebcb7360a29a480c59f42f8605df82b990af2892e066f0235d779e865e45352f6f93eda2dbde29417150ca4a34845ad8da402a08af86059702e1d582e85e0038b21994175c86de032f22f7c778880860b8abc524baaab00d2a088aaf02f0145393eda160576a416705ea03c4a1d0c03bb81ccef112129e177f4deeba659db1a168874fc15e96b1c1670168e2f501e1f21cc474303a7e0800847e5e0c2110008820442073501cf01cfc0e6647432efec5eaabae046d321b510a78104b433d033e81bb68dde469d81a140dbc06e1022d21bd00dc00e3704330bed45f10073a4267239b912dc0520202b3a18076f81dc40ed83a654dee8bd551b4c867a036b0efec74c6853c0825a376d1bbc8ddf436f01b841b8c06f40370038dc56142fb503b7226794f842e2c1db70a7b77710fff02a001cf81cfe0eb603ae01e000f5207b907bb23de81efe3bd5429e029ec2096877046ef21b840dc03bd7455d0e871dec4153016b62bfd45bfa2dbc0b7417554a4021979107e063611af14d0662f0f6e45a33a669de903db90b40e99a7780859c1de48770847f217050e2c86de06ed81bc9a14c2cfc0f708afe0ffa8ac29b7ec1949149e06701c7f975e9daea14f814ee07705d0e0eee50af4c7f66e68d1e20800847e5dd1210240880044102210dccd15f407415d6722d1c1d0caf5546d32369d0cf40cf7069d027781cdcaf3245ff0400423f217117708894f1d0ca255812ae04ac04ad03bfc3788891f1dc32ee1d10cc09de03bc22bf85b4a8b47078326f74121c9b10422801164dc842778e6741e0513bc4fc21dae3a5f1b75ae99537ba177f0328adbad74caaf5553d306f741b4c86d4433d033e80dac0d5a04ef03b6973128ca61db5a277845dc3b6a08fca30604ef03b69148e2e23429a216d099ac1cc40ea4075c17a803a7d129ee86274d0894f1daba1cc40ea4075c7433040042e22eb810a8005420543017400e7c078002020172074ccbb001da40f3e857fb3ad9d882ed1110cc3a1c68f1047e4d2401ee1168e3b2e5164244dd1b4e8daa46d5a500d19ee067e067f84cb80d320d1713a8a23e90938050104c7931b9d8c044dd08fc8da6436a236ad2806867a067d033fc0d18068506ad0345c75e40534447d21270121c8490045d215e99d6c40190e548e57436f01b841c1e06e0071bb5ea823f21945195e86d6436c219e819fe068806d301a3834e407b845a38ebcc11f4950526393aee079f231dc0a440c9a46d3236ad4ea2867a067f81a301a2e3af244333478823f2500d11f484912639047e4328a2d1c0f708c760dee832691b4c867a06bd01655164c88de066db98b9d690eb7573be1d067432b9f70f0306514f3fad0840c44bad40657a57d0daec1945194c7cc215743ac81d670e85db75c39a81cfc373342bd0b58d512ab5560800847e4328a3ffc168e3a80420481100088208060240024186e668e8657aaa15f015ee0da646d3a1b510cf40cf7067d01a800d4c0d7a036081b580d480d5e06bb81b000d0a045a443b8ea51194c0c7605ad0ea5d0b888c5b02348d95d0b148471054ba8bac0bbc836609e2073a4238a8ad82e2219451ffe0b6e0657a3158750a04f1039d211c418f62fc042cb243280bdc841a08d2051a1b2ba13e108e28bae080085c45d0ca255812ae04ac04ad83bfc0b9205cc0f6626fec14de0a7a033b040190b7c077a472ba1cb173d806e106e3038ddcfec39980ee0e98e343e9ef20ee48b471dcd0e9f74bd05c442e319a2844f22ff857d352b823f217110ca2b9f71d0b8dbad746a077245a383b994f4c1bdd17aaab67d1b4c8da7436a22bdc0cf40cf7067d035e80d820d97036b01b681ab40caf5cc48305c146e0c5603322a19937caa2e802d602f5817ae090e5171059683b922d1c1dcc9bdd17aaa31d82efe0da6436a219e819f406a0035301b581ab4076e423f2b8b00a4404f1029a21419146c656a36228a475c350b4703dc2af7479f4bd40235eda3a080085c447ff8103012ac0957025603bfc0f08078643c4017240b980781476ba287c3d988a7a08032395d0e5886e106e301b801c6e0afe15850deb1381eafb505a389f09400410010b888651455d0e755194c39e442560256c1dae8a1f3cc9065246dda1b810dbc06e103810395c200c6c9e73c08afa13de2143079f4e77915f4dcce0800847e457d0ddc06a78399f0bbf8426471dce1aa73a49a1f1cc739908200217110ca2b9aa0657a1b591b5c8daf433d033dc19f40d0706cd01b300cf839b444ab812b012b4073403a80173015f406224310a6bf93620061442288e55476bc11f9735c8484075b82be8732e188a15f4399d5b99842652a7c305c146e040042e22e68912ae095a057d1cd78200211f9733a845e045f3658857d0dccc59c406225bb8091fda2841945182e060a0657a953d10cc271321330400519f85c48328a1ac92f2e359e121c8a364ea306514657a305c146e28665710218440b58166f4ea30651461381881182e0caf463b0291dbbe4dccd17ee3a6e1d3c85a11b75a621533e41c591c5e86de037081c680e54072854e105c442e8a2fed560e361a72b4e2ee1b0c86c44363219e819f40cff06838346c19fce522301a913c1a0f374b342337db709f39450f8d0f56421e0ede869f233e86a7c276c894417110ca289db1ca7218100c0a9e3e0b4211471db5394a0d8d046951d10cff14832eb49c2a11289bedb848842f041682d08eea847f21ca91cb486de037201c580de05d460b6008fe57552b87859f40716471721c65123c86de06df81b9016ec05260379037bc0e540e5f070b81cb80e081190128d2d63437081c201c6e2fb502b4a15a90ab0dece6dfcdbae0dc22df3634704b20258a8348bd738519605a29f8578eb7ce1b0c86c6433d033fc0d100cfe02002253c4f8aa90e11f727890260af9684ed8253da09411c4d354ac29b82c19e819ee0688067b27c59c7e904b86030d0d158541005085c11d21bb68dde437821b780dc206e40727038dc1cb4a49a0cf28cfe433d033fc1b4c06c650510d864363219e819fe0cfe6b0705c44328ae27117340b8e02e501950098838dc07d7a287c17ee0b465e81064902d08d4c5718a0f2a5c66062c90a580531186b219e80cf2068c0c83a41f508d044ba1b348d9f433d033fc0cf2068c0687107d84dd38bb986b2d2985da6067a0c5921a300dac0a5e1876a33987a3a285c61ac867a033c81a300d2a06a0035301b44685018b242960e2a961dc13c608008429336304005c4fa19055c3084710345299e951568cfa021481a148944be750a0a88df336305c44328ae1ad188e0624031281e300f6807c003e803eb870ee07d9433c0e1cc7114859c1c3faf9b9c28a1b841c6e0728081c816840ca08c9f5c3f0412c5268e1ea142e1e960de086e4072d0a4600f9887a5450baf3186750287c17ee35124f1105090289014400fb2879c467502fdc168cb8f27050e18261602d17567901171595a22ea5812100670ba60360dc208fe46ef37f09c2e860340b42ce221b0c86c44363219e819f40cff06838346c19fcb24a58fe22ea1e3e0f2716f9ad53857f8f8e9be30e121235e8679433d0341c1b34de960b88b7c603060225861600620445d22f3c1a0e868442e8a19e819ee0bb61bb3234d81ad606d606b706001338a267e0b8a865246270313c0c500cb7032e015f87050e0726fb623266fbb052c052f014c42f7c99af06d7a1b6119f40cff033e01a38235eb24a700a859c1c0701f69143e38105193236190d8c867a067f89ef586b4bd40235ed88a169e05a403e423e69087833884c06a6405142e1e9a6ff607c8421e0dffd17ee37fc0fb537fc03ed22d19b114dfdc47f423f96fdc361903ed219e0193c8e4e439421b780dc20ddb07178b7cc827c17d86fc207da450f88c991b0c86c6433d033fc19fc11af186b22cfdbdfc19e0193c8e4e5bb007299549046bda22c36190d8886c6433d033e819fe0d07068d833f9be3c14b014bc05310bdf266bc1b5e86d8467d033fc0cf8068e08d7aafa834e234e90cf40cf7033c81a10235eb1961f34ad86455781c49329c15a6080285c54543815100f7407be1ae78f6f854d0bae9193236190d88ad38169e37ab857f0b1759d6c19e819f40d5706d78de846f1214d20c18089603102b46c45bc11f90ca2852905230291c121c8caf42248305c6f2408b744df01384136c96e60c4106844687233dc19fe0d3a06cf8a125137e188259bc3e3a08fc8651451b828d8195e890e461301140116e84d404d788bfd2808188216cc19ba0ca28518029a2291c0a400caf51758305c18ae131409f105a06a57068c468da1a390cf40cfa067f836680d8806d811932d1782e221760176c26de0b888bb602ec84fa836f037181b7607096ea505c543292bbfd861c1001207c045c482a222796384d7396ba0691215f6b7b26a58b44d6b3f1a9b0d5706ad02f7cb45e0a5862ca1f5ea782067502fdd3b8c277973dc14c414ceb2761ffe0fa603ea01d8830321e520b88865143030ad6884c85dfd64941b840afcceaa0cf2dc2216de057e2183086658c10e8f074b2a8382b5215a5099c899e42190211c20b417151b768dc75393a1b780dc80e0f038e0a0a40ad48569454d02f9c5d741b781b8c071a0384aecb82bd0dc550cf00afa1b8487c9857d0a160512a370c1b8481f252072293416088772853b81448698285a20ee50d1b0bbfb514859d0ee6857f0c68d57ca06e10384038dd7d9c14487a742bf811fcb6f44370837781c5e0e57080302e1958829f6e0dc00708071b8bed45bbc9f6e6b1435d008d7b5cb885104549aee2339814de0a76053d014f8200c8678033b033bc2be2072a472b2395d0dbc0dbf037081bd01c1e0e46070d81b801c6e367242bd0276c15f436b6183d0db2d0ea22d3d1d7734c15b63a1e245a7a1f1a2fca36c342860b1743d04daf46d78b4ce17a8046bc5a7a1dca5a7a3e3e699c2f50169e81dc9129e34660f41040142e2a21986d1436a54257012c00ea2077e03c481e300f1caf7d03b62253c5ff42e4c1ded0400423f2da7108bc08be024283b1c1d9c36580ed534c15b4c0da5d56143e3e56141f1a56140f561b49a287c3b94bd400ee4894f6d1d0b5b1755975582002bb141034b20e636f040142e2a2a1c0a880546075b81ea01ef607c005d303e191ede8ace43b8a1324143e094f18df8b93011f6879942320bb0818dc13fa0b8886515b30a311c0c480656076701f650c948da6433d019e40d1809db0bbf8d449235e1dda0800847e5b2b21178117c0485076381da913b60e9e44a7b3b982e2219456c8a86040302832b81f5e861e46cd219e80cf2068c04ed85dfc1dd48a1f08d7b42882760d8f91ed68ede44a78287c694cd02a6c0a36185b0e0d89c6c6e076c1585077295070aadd689a35680bbf8d60d6aa6867a06b3a8fc91b0c06d6067d01b380c44b5921ddf094f1b1101e38561433880f930a1f17a80c3596850067a16c4062287c321dc5129e0a1f5b91040142e2ad83d150e054402a28d73c1ede857e6bb5360b0bf28d7a86b301dca129e2d361aee8ce200f928a1f682108661af40d7b5235e843c02bf019e519ec867c467f2913d216224845ae80b4d80cf40cf7067d033fc1b4c06cc06d781b18531ec9966bd207724bf282bfd5f9cd4f084cc10050b8a8a8702a203e196b9e0f6f484ca91fd4c68d66a15fcc1ea0afcb176115cd416468cceaa6b222a0e155bad134113635680577a5dfc183c23f26aa734370b890aff5a9135b21ac50d0cc080085c4584f81171113e0451163c8d6d90cf40d9a0310a8d3d0c200dae436c2174519ee0cff1551034180d1cd68208008679034101a31ad0410010ce80a670bdf29d94613e06d646d721b610cf40cf7067f8341c1a0c068e022e2227c08a2323410350530050b358182988299c6aa2d6464c7e99426b22344d15070aadd6ad0177f16b608ba9ac285c4853385ef90dac8daf433d033e80cf8d60e1a0e8d0e433d033fc1b3ed08a4ab423fc0ba30d070359355382002171159e82ab755070d54d0d648d6746b528fc90cf40cfa067f81a541b0c06ce034d018896ad485c605dd02639085213020b889a344e73040042e221a311a348d1b4347219e819ee0cfa067f81ac81b3406b0036201b600ac4b4670c560188517ae042a155d0ac65a8b856287ab2a4fc32da3546433ca19e81a5e06b20264215890964d00e0800b50f440d21a610d348cfa067f81a141ad46a2a146c699a0cf2867c467f292110cf40cfa067f836681b5e06c65a070cea0f9305c44328a18100c0a0ec74b8b087a5b050cea471b2f631609abd7d183669c20a38455e0a4805b4127f0a8702a20b2ec7b7c1e390a181df214765f0e0c300aaf05b7857988262c1385d722d7d77dc10011174b2f508b90685068dac9286d321b510cf4c3b2080084c844c7ad4210d0a8cfa06b3a9368200222e95b0011720b8886515a37a142414ee34f34623819581d9c07764289014400fb2879c46750326d5c78adb61b4d09db1a5c215e8634686e1037001c201c6e34e403b601dc415f42bf30ee50651538db4c28200211f9697834d9422f022f8090a0751075b8cee857e63aee129e0afa1a66a2198235eb07a033e233e81b5e34ce0bdf347f83bf34ca9a64a1df80f502bf31ead34c7467534c69a5e81449a60c1945202e30c2463f8caf87c301e380f92ab0a5b692f506919078907bd82be857e61f1a0b8886515a56218100c0a0ec70775230fd68dc094f06cd24bb1a144d2911d5e0ede44a78d2980a24d02a1aaeadb6683734771a4a81db00ee2349e46752fcc9a4ba21985f98af50084c81dc90afcb6965f98857e6553094f1a3d8d20c61ac867a033c81a3061d4348a57260d199079c14481f0c078e03e4a15f85b68af685615086608d7a10f00afc2f50028903e180f1cc996689e91af4bea97be857fada58200211f908bc08be074f2a230129e33b94e05057e680f05c44328a18100c0a0eea44ed8bccc8d7cbd982e24100108fcb456047da23e911be046e040d21194121c868c433d0369819348c9b463d214c868ba33fc1b560c9a592c0c9b820f04d892dd140b8bdf24b0986b419e519fc867a067f81ac81b3406c64eb10aff0f05065155490d0e90cf40d0706cd0abe90c44868e546c03058947c1a300dacc36e15fc1e0a19fca44f55512f6a97d627278bbfa1a311a36868e433d033e819fe0d9a036201b611a9c251848f41b391b3e8cfa067f81a281a1cd04a5b0a188608fc86ce4a7d833e8121c868a51cb0d5746ad2356d0cf40cfa033f019e40d140686047d2cf7c47dcc3590cf40d86036b05ef86160b45e08fc8651428a1a5398220cffd9e5c38dc0e50a1d60b8885d1556a217b8ca7c11f90ca28a27028a014541d5e07a8076f2276c129e33db07b5a33a8143e053446aba35691ab6867a067d019f80cf2068a0343046bc4f8a88fb59efac68d15f406e1199c0f568200222e908b888362d3d33bb07ab210f050b02d53437081ca020720c9f431c8cf3d142e3cee1e76af9d42388a4b83d64100108fcb3b7422f022f81d6e0ec7076703a79511809db04a78cee40ed4b3ba075da65a99bb42be95684287c637e23de66be8a5f0298014c46742077603b88ca980ee48afa4b9533aa437081b8198bc381c1c5e10d745c3223f90ca4aafd487c219c4da94287c142e337503d2810050b8ab3934543815101ef60f8659c403dbd60b2b2ee671e0faf19c40b55c3e4cce2d662c07c6457d277199c40c118662a1e820800847e457d0aadd229a2a0e144486171117488ff081e012405eba267c42140206908a8a77b19ed2b0a66e9086666cd2c564d19830180ad485694370838bc1cae10d745c325e711c9c86de038d2fbe821e0cd851f0c8f6f582cb07a9932ac96c3d0417110ca2b32a4623818900c4a07c003bb2276c129e333d4433046bd08780679467b23e3d0cf40cf706d3035ec0c9807d9562b2301834662c480370815a50f988e2f02a882c990b642e1a666eb1a3457d01b841f1e86e05aa930d6433d0ccc40fb2864c587606d498230ccb85aac3e3e50b0103917988a4b83e6417110ca2b3104302018141ef60eea44ed8253c6626331e198c07c6857d030fd0d9c9ac8467d04f60d6f4cc597d34ac295864c11834662b0a611b0866021e0b6943e34ca5c0ee209db197a233a814ce17be4777a1b591b5e867a067d0341c0d64067c197fa219994f4cbec0ee4996a1585329e820022be8555c88ba4563215890838aaea654804c4195483bbd653cb046158501dc915f4114d155baa8381db4a858165c8b54d113609de081c81b8433c40e0e039301ca00ca08c9f431c89d19183c32b41967219e519fca484433d033fc0d6406c6474b04004200a17151034882e02a481059158c885e03592aa7c5fe084e9433d01794147e0682034601a540d4c0bae43b7211512efe0bce146923528200a17150848041642100b3e8525c04cc42fa015705dfa1922654c0772457d2e17942c0bed5630c2198653c0eef57a8042645b4a1dca634686e1162b09db50ee489de08a68eda992ca219813b6094f021e021dc235e8867033ca33d90cf88cfb467f219e819ee0cfa033f033fc0d100d5706cd01a580d3c0d4e06db8346c1b5e0d46036305ef85ea03275583d2c968384411f964cab1a34370838dc58ac276d481c827780f24ad17549703e1d5e40090e5828157696d287c98200a1b801bd60708071b8a920082cafb5176b099b962b21b858d1c13b192bc31e90f7c10016336322842010253c5d8e322a1922a5ef90dac86d8433d033fc1a0e06880347023ed645c23ea64001435434421a290cf40cfa034101a300d0a3234424c8b19563469a4e03708a1600e10c7a208fc890e4447040f108b48af708a90400423f220d808ca56ca19d431bf286b0400591023e19129e320e06750bd40636e206a129e320e190e233a990dcc8018fe410012f7caeed036b236bd1f36867a067d07fd40d10067c18e525a7847d410011b0c86c443632bad10cf40cfa067f8341c0d100d1b067f023e963cc206a1374175408d2aaf9569141001633031c8040d2c78d0d10868a58df819e819f40796436b01b3813bc2fab158221b840e100e37168ba2be857e61f2608fc88db18be090e8200223ed11f4847002140236c636e047e47cda7fd46394867a0346034d8121c899f02480124462f88684467b834e8136c84d84305131b8683844a18e0419e55ea0067a03cb2c35913bc0afa17d58b5583e4c1a211a2ea2da033d033fc1b560c9b516a216982e22c6c91a2ea2da067faf23823f2171111f688fa44670236c121c868c433d0369826880c9a42e8a2f5891bc146117cc23f91bbc0e2f52650e37039410428328a28d8112ebaf6129e317757708c6491a2c867e034c813210962ba22080088fb447d2c6250cf2867a0697813211074ba9e0800aaf4434c233e80d0a317c023430228200211f910ac081a441b8aba822d4100108fc8490023285a7822d410050b8ab0b818b0a2a1c0a88316c457d03dbd597697ae560930d6433d019e40d1806d60bdf0b54d0dc20708165d8c3a87b7cc4d5229a065158230c360628aaf9218318a1605aa697be081c81b84525c072807c3a327d08d20639047da1e810d108520033d0405c0d180caf461330c282e2a1949608c30d803cd2a1605aa6aeaa481c81b840e2c8728036f0327d0ca0872a618905c543292c11861b030f7457d0a1605aa6aeaa481c81b840e2ca92e039401b781f0e8c9f432821ca85da62e5d031c818a40f408471047d21a210d12868a433d033dc19f4068c034a81a981af406d6036d03568621830c40f3506515884218683528c30a080085c44328a30f961fa10170507a32bd0bd8097e433630ba823f219450a52052102910c2e44874c3590cf406790346036180dac17be18750c3a55596868a467d01a15632ca225562c17150f34a85816a9a40e40dc20728064fa19410c680bae432303e1d5da6b45e0ca2aafa550897ec95850a8e15864100108fc8d070344022e908b888fb447d21240106c0428049b909c834421a290cf40cfa034601a1557d418d018cca44208fc8651429a2405c0a320caf4487216d1482410b02cb49d04657cc24161542858144a8b54d0dc20708183830ab86cd2367d0cf40cff06872c6595f9b06e8200a1715229a30a14543815101ede84ca16a38ace942c0a25584e42bdc08a4114408b904ca15850bf355cba292e13a4a640431bc8a360467023ed22c41a2a60d0307548a6b08c96b8285a82e2a194950b02d53437081c200e50307a142d01e6920720c9f4328218d018cc0bae575521910ba9c10050b8a8a8702a202b3c7b7ca1605aa686e103840c1bd13bc1e4650b409de081c81e4915f418fe14970f26983185ef860c809de609b09ba60c52e440dad040142e2ac135229a30554543815101ede8acf46030383d0e1099df0e132d53437081c2050b42fcf429007a082b52bef82b4c1e4460942da50f250afa14448617108d423ee1b8e99ec32af040142e2a12b812bc095f025801d440efc078903c6020780822076c44ed8253c5f9c302018122c0b0605a99ee44ef045343bcc2779757410f0605099ee0675078e821e046bd33dc2f500f1d17e556b80deb9747881a861789ce84330bfc95fea078e5757233a85c9809de077b2bff114d4051e051d843e10dc20deb0713813310aca300a0783a69203be423f90ca497a9048f216e4170c8716436f037d80e5404e6432f21284465c2cde5ff4ab051bff04fc4be1a18a408c82db819370c0617f8214e57f7c21f95ae0373a33c41332099409de03bca45340f04aeaa56a9a1c590dc206de0376037fc0e50072a176c219410ef8852017ed03bd95ec8bf3e0ca497c346350319808c8046c432f2bad0123e06450c6f0f0797c9223e850b877c88a21a0482890eef860b014693a1415a90ad2afc44423817995f4c10055f78099a421904168d39231ed3f9c10055f6817160b8aafb502b5215a51334854e05f50bae93a405c582ac28488200a17155d98a82902ac0156450c015aa0c8cb0c20dc086e1157ea43e1149c6d660b888651430201814195c0faf4775233a9734ca090c74423e955be141a0b480776579887cc826cab9c84b3c10050b8a896b04b52d5286aba35690cf40cfa033c81a300d14ab2e0dc00deb071b81339559e267a11fc872a472d21b780dc80716037802e195c5a2e1e0ed88a1f0f1d072a436f01c59755411f90ca2868c036b02439195e88ce060b8bdb061f42d7c0b84a32f2f0906ce4895a88b867f81840c5b4b40847f48d103ed41589552caa125cba1db2080285c5421089e442a84429822364352080085c4457b0aa7c5df22aa31542856286d797bb8328a326d1934a828462b27a797a60171119fc92f4316f05c4433ca33f90cf40cff06cd036980d8c0c9a464da81e8176e4ad219d428400bb9a36690d9c867a067d019e40da2068a036a048602ed4326a55aa30fe146ea1260800ae6f17940206908e00aaa02caa35e95dea35ee08d0054902c4aa3a127ea35da1b56464a119c05ac161f05c4446f0291811ee85344c9a2a38c5e28860a0282212f02e8c31fc996411f90b888651430d03318135404e44657a6c45093c066e45ed897f8487229fd09322ef1123d065e4633064e823f223fc094863da12d6063413f705ba0617857988d88306857342bd8553eb9d20d008681433d033dc0d100d1a5c3108fe4487816c02f9614a214ce17be436b236bd0db0867a067d033fc0d10067c089b21a39726c299c2f7c86d646d7a19e819f406880697819f157a430180a24327e086415a60e342eba155e166a1b3486ce433d033e80d18068a5c310aaf15dd0b4f5095282957df05124ed70dbf06ff09fa87c3233a808d01403175a2eba85ad816980a98058c49a990d7824aa14d10b5844ea0b888c9b4316031580ba2a31127e70d864362219e819f40688068d93f183c721de519d45d5216de430611fc8b874dcb2cfc8200211f95d1008fb447d223385d1e283a440d242710cf40cfe424e034bc1aae0d9a067f814d1099086c6026b028dc0964295d187d0400423f2215811b6098f448725f84697c10010b888688468b219e80cfc067906c301a64103484c84c73098f8663858a8370037ac1c6e2340481c8ab3c26741ac954bc2bd8154e158a080089b6441b84d9833ca19f10cf40cfa03440346d70c4100108fc8c3e5420036690d9c867a067d019e40d18068a24fd05a420a10400423f2299c2f7c86d646d7a1b610cf40cfa067f81a200cf8068e24fd08fe4329216910cf4ab0847d419455c6a2c6f064da7d2018ae0caf5178a36bd0db0867a067d033fc0d10067c03472acb82e222e78173e0e96076709e210eec8da646d5a71d90cf40cff0252019e41a2e8c6216bc414608fc8651428c09d450a4205220487232bd0b585eca0ca286d6089d2757862b028dcb0ac1bc1372c86e4072d100684d505348ad104e4891d2835823f219455b8cadc515da836991b4e86d446d528d6834e82de80bbf819e819ee0cfa033f019e40d040d5e06bb81b000d0a0d5a036701ad008b888ba431129ea45b3888ff049d869050a688cc630fd08fe4329237781c5e104b42d4816a85bfc10050ad48569454da6cd82e2219451b4c86d4433d033e81b0c06d603670aa20310c10050b8a856a543105698567a2a68175c85f05b0d07d846032dd1885884510215ab726080286e006f581c20099c856942b5210c93a5c46bd6b0416885b860c9b462b018b13a3c36990da8adb8433d033e808d008ce033c81a14348211af08b90da64a01a19e80cf246be11fc865256d4216a40b542dab16992170114f4b56214fc053c16ac0b7f96d2a14f05a7e412e0b8aad5356a8a1b8417fe06022ec927a6059d8b630311411f90b88890e54592223848e285dc152f068c468da1a390cf40cfa067f836680d8806d85a2f26eb064d236990cf40d86036b2d0385b7a78a86c301b591a7c28785afc177f593b08370214881a83462346d0d1c867a067d033fc1a5e0d9a033e01b100db017be0310ab5bc31141b856a9c1711343c9a354e392c6556568b22858fe867a124223669681c2bfd6abc1b841c5e0e5708031b6d823f21171207c089e04872b1e42078232629a52b0d1c5f289516a9a1b840e10b32e1caeb50a51c4105a587ea895080321ca91cae86de03708383c1c6eafbe159e8e0f438421b780dc2072a0803287f8825a2bfc1bb6ac591bbd28955a470d0748a2219e81b0c8c9a1a36ad1e215b0652477f01e141e349d0211fc865242d4816a80f0a0f9f03e88170515fe07164717a1b780dc20dbb038d2d1f962e8a1fd50b006e103842bf388f02326833c03b9d66f41711210884e005db22109681862282e22341d0d0a8d0e48a2219e819f40cff06b5835bc0dac0d9606cf82b5855f897be0310217a40c142fee59c819461b7686e0436f01b840e2c0dde209f104d170d077159e30e1a470da1b781b7e0716072b1b6d88a20b3a822e4b2c56714b3b11d3e076c07338b344825c3a7c0ed8b38e08fc903e044f0b1e4318010ad58f72cb125eb0e67590306514683a5fb10cf45bf611fcacca4254812a00ee20e9f076f83bac1ddc076c07338247915fe0ddb46ef21b780dc20e0f0370038dd5f9c3a7c1cceb31e5236b15a080285c5565d22a1c0a8807aa03df01f0415fe287f437081c20180c2b3a1ddcb2ca1bec8df7436f036fc0e2c06ee072b29678775ac8482e2218850c448c1f31830daf436c233e819fe067c03472c7f823f219450c42862244d5826bc135c1d1c0a690d0754b92970964825ef90dac8daf436c219e819f40cff0683819f00d1c08ba563f845c94b8022e908b8ac8a0c600a5054b241b110d8c8cfa067f8346c19fcb1fe1dbe076c057f0a1605052b1860800847e42248223cd1ec53492078243a0800847e436221b1919f40cff068d833f8121c903c10350d86436221b190cf40cfa067f81a201a360cfe55970fff0ee908ba422e21124111e69065816b0fe0800ac350b890a7a029f040190e548e57436f01b841c1eac2e0e10a16a080086514657a1b590cf40d071613022e908b8881a44d7026ac089c6bfa11fc9a33142d21b841bbc0e2f05c3216e00b72a4be15fe2858143faa2540dc2070857df065243282327d0c645e620a82054205430203c172eaf721b7686e046e3a9cb90dbc06e10372039381cae071c524b0d07521b05121585236ed0dbc0e460727018e032842d6c0a982c5e0b3c3e5a0ca48cee0675865e8370a71f85732b04d1c2c974e200d0b8748620ae682d0816787c3c11a411f684f94d8f8689944aab0a960405c5841f846c855782dbc159c8599454d28dc8200a1530159c8aaf02ac8438cbaacafbd0b8a8b5b02a602b3d34d20aaf05d7216080bc02c5e0b8aab0a13a42bef862f0caf8200a17150ad48569454d02a6c50f02eba175c855806170beb847f21b81295286e105bb03778560ca73e123d04714f3f2bc555eca253c3b84acc41edc857e15e801dc109942b4503e122fdd5a9433a82f7c87c2436b219e80d64056142fb0ad143b841b840dc0ac2a569a077044a78ad7515fe2858143fa1b840dc0071e03930ad780f848cea050f82b9d5d941a313bd4867a3b630651545d0ae841174ab92434621a390cf40cff06ab836680db006224310a305c135e295e195f06514683a1a151a1c867a067d033fc1b2e06d406cf818850b441584064d219a830a411f911fc84460224824390932091e42d802e1d0e2c8e2e436f036fc1c3406f1070b8adc50d9c8d9e46cfa33e80cfc0cff03450356c1a1c045c449b824ec08f485344232028bc24c410050b8a86224310a303c183c0ae6454d0159808420ac705d72105910b6085e02bca42ec17d68b6f191f282956590f6e42b0a1ac90cf406d60bdf0ad480f84857e142c040e55a2c287c168c4dd208fc892702480b0f82fb0acc41edc8bf703e121dc1129e057e142c0a1fd0dc20728064fa1941565605a1023f215811ace86b4467d019f80d0a0d16045d223ed09202b2a31410401457f8a1fd0dc206e056132b24450b8f3e82e2a1918175c8469031a0798948c2b02949a0ac110f7086e102cf09c7d0c722b19433d035e8562e16560d1008fa42388f3e850f82fdd3de419450a6895a922750afe15808ac28560886e103840a920e07c100510f6043e082d067a0d9517ca0ca506e1071785d3d57ec16783dc41b81295286e102dd0a39087c41148184e2baa0800847e422e222e90890044a347b28241578098f873b2a380733c1321080088fa447da21581074206a126e115208fc86224bf60366929f6103e32bf0ef74238823e94d06911d0d110ddb46ef21bc10dbc06e10372039381c6e0e5a551512ec1b35040042e2219e41b0caaf213b6a2920802a8ea0b8b04c1082d0b6f0b3508fa447da100108fc8466046792d2955f08fa8322816e02ccc100108fc8470256f12b510350400555c847e82e8a2aac40d410a840d423ed315c4b4e554a977f43462346d0cf40cfa0359036680d889d6214ce17be436b236bd0cf40cfa0683819f021321172541c11721a34243a5540a76543042484890c2a9683592359d47e4867a067d036180dac06ce469f1d25158d04004563215890a945ed249088c160328a19f14ef8a44f467d0307d2f5c2d382072a4760c448609060b23a285531022855305d18200211f91ffe04090205021fc088004410221012180e620e6a039e039f80e88074643a403a5c09d8a9be2072a49a538a2a3515352299c4f265efa54ccaa6503a0a2d3d52dca9851ccc9128421e0168550741d0554b6867802890a9104d50399a1d368e6644a7822dd1a0e8685468725fb10cf40cfa067f836181b2e06d6036a0367c0c4290a211a7a98f82e2aa28d0c0405e60ad50d074687219e819fe0d86036b0367c21440e6e44ef09db515fc06e1087c2a42d4724100510cc2a0015020a84c0e82887b021f03999082c90c843702341d0d0a8d0e4bf621b840cf40cfa067f8395c1b0c0d97036b01b501b3e1006085101885469e298f057f03a6d0a2465aa541e85a11ccd0c1614628caf88642341d0d0a8d0e4bf6219e819f40cff06c30359c1b3e95222f7c86d6433d0341c864416701ccca9f0467505ef91d3686d646d7a2d3c0b48067a067d01d051d0c86b20362181294f0aa7941d368a1f144001d05168e0e865375843212254326a169e074142a401828a05ca77c53903a6e143e27475376276c50cf40d86036b0a7480e828b4707432a0a1225443220b88a9cb11f9018850ac486ce45ed179182e22956817ae5d8e169e05a40c36074184a3829f80a780a7b0825a39991bb68dde4378222dd0dbc06e103720341d0d0a8d0e4bf621bd01c9c0e37072d019e819f40cff06c30365c0dac068a06b381b501b3e17be0851018851cdca34f14c783a6d2072299044330a6610b380b4f11d2874188242327d52300e86439d21678142e047111f529824edb05c44328a287c531005d145eb0307d4b3417110ca285c605db818510cd4325a0b8885c542ce0a5e00ba28baf02ee02eb922aa27890e830651460f832bd146e2849460b9b33833d01b58bdf4341d0d0a8d0e433d033e819fe0d86034c0367cd1dca1ec5c3c32bd197e325a0b8885d154a6818890c428c1752bb0cda0a69047e42e2219450ba28c1f02f60263d1a5e8698433d033e80dac0d5a0657a289c0a2814d208008d9a4367219e819f40679034c0263d099089763167057e142c29248305012c887f410011b0c86c6433d033fc1a5e06b2067f0263d0ac4a73231f3057e142c292e85c3216e816ec28e4123d0b6f05c321c591c5e86de037081ca80e500c9f548c065088152a1d10e2c86e1036f01ca00e540c9f548a06508370838bc1cae6db60b8a865243228191940dc17150ca48c67031902eb90c88197a08e04926129e4106129e68f2346617ce50b506c64c5f233fc19fc486208d213e60cdca90149a28db68200211f90cdc8db7436e236e919ee0cfa067f833d81a3406a106a783498121c846e049fa283d08f4a8ad4214813c5119e206a098204c24f870589447da6db86bbc11b847d46d6c329413d0278c371d2f0e2eba0b88a82404c7aa36d1a4c19185d741001131e976f5083068c545ca19e80c126d7220609404517d0400423f211c8126e9e5618ee0c7f1f370ddb46ef21b780dc206f40727038dd3af4343932e68cff060f8367c310c16d008a024fe080085c4425602568e77415f8dcb417110d188d1b433d033e81b3406c446a30400445d222dd084a1152129e11ea0a44141a0dbc393a0d2a06a604bf05048283283f933d4309c08a413960878a23e080285c54370037ac0e100e3705d7269a517fe0569455b82fa8082c8847133706e04a54a1b841bbc0e57143d10d7874f2a22d5112853150bd08f64298047c834421a291a2c867a067d019f81b0c06ce035a2758850fa87786ef038bc1cae10d745c3223f9509a194a156e105a273023fc281728290ca108fe4329237781c5e0e57086ba2e190b5c0b5e5097065147ff81655164e8cd616dd065146530305c357630fa0ab40ab605d72153820b4299c2f7c86d649a2a31e871b81ca1419423f90ca4871a471ba1b780dc2071606ef0395c21ae8b8642d802d7c21b0247a505215a6182e26da175c854e4d9b05c4425d013140ba28c5f09f504b910350651465703a3c1d8e17734be9923a8200219e4103484680258a2bf890c98dc840d225d82e8c17155052271f4328215a50ad48be702f20bae8278a6838c7805c582e2232691936863c249704004435810e440d410010d8c9901467f821ac0872644e175c86310cbd047e47ab03aec0e82243a0f3487a04234a31982002171119d40bee02fc88d704fb6280042a102a180ee087b843cc23cf918b60471063d89e5864bc10010b88a7f113f92256c1dae8f0643bd23bdd18b60471063d8325d223c9a0e4fcc17121dd48f3747cba3d1d129e0c5b0234811c418f60c974bb308f782e8a36191b0e86c6433d033dc19fe068806d30353819fc9f66167605a21dcd0400423f29f4c4f9c88be045fa704874321ce10e748c5b063d8c97820029f1d129e11af13e2a23ed32064926224a231d1db7094f08d788fa939d0bae82e2a25a812d62776175d0cff067f11af8200217110ca2854102a103d3c0f780f6e455fa8fc90d648d67435a219e819f4067e036b01b381b546d4613b62451359f0c76280b0b3b35b90f974bb9a3d1d4f1806ce463d97918200217110a840a8603dc23cf916760c7b0d3925d7c2cac117147d622de2fa41b5a1a0e22de0bc805e10ca1181f1e550e9b459d8e8687d7a2cec7cbc2abc2ccc130880dc17110ca28c4703120c9683eca16807c7c3ebd0b401f1a195e8a0f4cb00dae859d0e868cbe85c4867b8d0682e2a14a1139e85f4212f0401437101bd8082c8986099d05c445cd86ba03e342f5c2cb437ac1c6e9d8e14fe87024703a1b780dc2071a4ec927620ca30deb0394275e833e2913d19f406124bd705c5481c89a00193e84ce42fa0bae92a4062282e2219451b0c06d606db04b582e8c36990da8867a067d01a301ab49d2a1536105a2efe14d215f43e1e0c045d4a47d29bb20c42a3f2122789144d6443179180416b03324197946361caa0b620afe21af0a3a025a09f7825b04168200269101174898e422e220dc0892690608008876056321078264417151b768dc7436f01b901c9c071c4dbf05c546dda371d0dbc06e4072701c7031e0327e0e5026e242ff0c9f8d22098f823f21468202e8c5e04ff8148409f0846a121d0400423f23ffc08bc08be045f811800ea2076243b203b3c09042690075da9c05379c99b40a081d5a0a241daa169e0b4703b523af91d3c8a1f137628fa54dd61adc064d218891b4e911c4d1526e9433c01da91d3c8a1f137628b69371c994c328c18f018ec97ce4db806214367233e80d1426b81d3d094f463d05c5471b81ca0175c8c9f42f00c9e82e2219451d3ca6cc45eb019a80ba28d864362219e819f40d7606cd036bc4cac188a0ab2105a4d360622535b02bf80b888651535d81745179c0c1f05eb832bd1b5c8cf706bd816544d4e3afa1b0c867a03440253c4d128c7a0b888aff1358817454d54361a0b888bce05eb89a9c1d7c859546bd219e81aec9a2a129e22de0b8a8b6f055782e190e2c8e2f436f01b840e34070805d722a68567c17111b3486ce433d033e80d4c0d860345017454cda05ec4caf05c45344017451b0c867a03442681932a8651850b8756933c818890d9c8cfa034526818284214a8507499f074f417154680903902f28650821e0253c47b4285c28241945182e26630310a36690cf40d7a036081b581b6c0caf5332a66b82950295d18f43ffc0eac8522063f019b915ce16da0aa8063e0b2b05c44328a307c0bd80bd60657a36b919ee0d4e132c028383ab414a80a101d5a195e8662065f858892f9a329847d01712080085c4433ca33d90cf88cfe4d53a19e819ee0cfa067f8213c1b4c06b006d781b18476a17460b888651433ca19f1489e867a067d02f58183e0da606d7a3b691ad098650c200aa611f90913c0c42856246cd2366d4ada067a067b81a300d200d6b035c81b041b0c06c8036b036d81adc0d7703600363c0db494024bd4a6160d53909982002171115760aa702a9097d447e4244f0310a20691b348d9b420c019e819ee068c0348035ac0d7206c106c301b200dac0db606b7035dc0d800d8f036d016000ba2a50045db85898309097c884cc8f6d1f2c19450cf2867c5242219e819f4252206d78caf92eba18484bc8855212f029769242417112ec6856251fe23d0820022a9c0aa4081a52ed01524a05c8f394a9e050c47cb040042e228fc8489e06214563215891b348aa7033d020691b0c054a0ba305c44328a96cd0c080605061fa36690d9c8d9f433d033e819fe067903460359c1a1c96e64b6c100208009099056325dfc3590841c117524c14675094714ab8a41a12b1295b44b2084004328a42c40c2223f20310a36690cf406c10364036d8182e0caf431d0291c0cdca597055fa2f790834897208fc85c447ff817b80aa822ed424f05b68328a9635183e4bd647e4244f0310a36691b3686ce433d033dc19f40d360364034e80da8099f12baa10010b88884f05ed020691934882f020c8296826c410010ca28abf420d02069109c0bde431d12f5820022a980c2023f20310a2afd1b34841a033d08eb51ad6425a0c1405c442e8a1b1919fe0cfe213323fc12a7a54782e22194517ae0bd6060f81589195e86b4465f819f81b54192a0dac8daf433d033e80d640d9a036208e94310c17110ca2a53b02b121ac90d68a3f2433d019f81b0c0daa127885d18200217114a668aab05eb88fc8489e1352158d040042e2217451b0c86c6433d033fc1a0e06b206cd0369819fc0ac64310a15241034842a4a3d06514653076c50a188f3a35ae853008b905c45242018891b348d9b4367219e819ee0cfa034601a401ad606b90360836180d9006d606db035b81aee06c006c781b681ace06d4128002b19480044a6080085c44328a9370157e8a8f02a48152015ac081a42e8a1094084c084e1276a307c17ac0caf462b064a823f219451ffe0bde51d6818e80c780caf519e22dac18ac05300295029680cc8893f02d6090e8200211f90b88865147ff82aec109e081a4417810600832134d02e8a2f5c154c055405ed02b5c0b000c9a42b702c3d45c6052a05ad232bd11fe8266080085c45237217180a902479056322afd109e060a124202069105e0418020c892ad0dac867a034e036680c448a5e136f06514bdf018891b348d9b433d033dc0d180690069b0357c0d7206d106db034e81b1e0bbe4317032bd08fca21044dba267d0a5c0529051b03098121ca3d20337292142666978f42a90229c190c893f4503a2ed858f0580833ca19f10cf40cfa06cd247a884ca10e00cf89ac8067d067bc31141ac91ace867a067d01b580d9c17be11f50622823f2249c0920162a0b88a417522c817451b0c86c44363219e819f40cff068381ac81a360cfe1204a100121320ac642a48206908546aa2080085c45226a2f5c155623f21227820690a921099158d067951fb067c8200217110ca2a42502b121ac91acc8d6751f9219e819ee0cfa060f82f580c200679034601ae41af406c1036b035dc0d0a0caf465f819882efe045c445d290b90a928b6e0800847e47ff86905103488ff0248010a016dc8b820ca2a41b021c042653590067c4310a33e8183e0daf25eb17be46d7a33e80cf842660b88a4084bdf21b591b5e867a067d01ac81b34067c0362030fd0ba28bd7084c856282e2218891b34867a033c836180ba29099020025d8d28168aab26a505c4430401770176e0ac651dfa3f2833d033e81b340daf47d906b246b3a19e819f406d6036705ef8310c20bc40d466a02e244b0519ec174546221cd81b0d05c44328a32bd3b62867a06c3085a40ba28c9b489c103282e221b591b5e867a067d036681b4c06c40933862282da02da85574174522781aca0b88865151e1817451b0e86c4467b833e80da40daf0643a3b682e221820176e14860c950651435921ad10cf4067e036b036a8195e866a0c95122b0c9505c44328a17180c100bb70557232bd18ec192a0800862146cd219e80cf20d6f040d2109457541711158c982c0ac505d1460f8caf8447822e91a0e8685433d033e81b0c0d67020021711158c85624814010700ba288ba45eb83439281e188646ca843811c3a19e80d18177f470706b206cd076c420508cf60b88865146c308dcc158c8d67435a233e80cfc06ce06d50188519348c9b433502f590b4c10010b889398020e01745117486854687233e819fe0d6706cf8158917ae18860b8886514d6786b20193686224310a32fc176e8c46143e050c0edd0da6436a219e819f40d86036b01b38469e188612fc283e0ba28c1f0c4305c44328a18480c200caf481905d1825d05d185ad82a782c641b841bd65f960b8a865246270313c64f440e44cf415040a842afe4622188619d41abb0c450c2f09d1047e491d023ed11f488ce04872237845c487cc07cb97be8848872e83292293819bc0cdf04e722e19217a37da08e2283e4640171218ee046e064ba23dd13d6141a0bf20bee0ba3225a1d3d0c5b192f08de3cad06de037a17e5823888f782002500d11f49c76446797ba82dd030bc2bc417110ca2a3060657a1b591b5e867a067d036980d881ad8193505c44328a307c0cd405d151760c9a85ab86648328a34ec0dac0caf46130291c272411f92474053442900291809e4090e423304f88328a36180dac81fe184c49da2f8c1946223e361a08fc8651428a84f2823f23ffc16dc8936049f0534862b0589823f2126896a416580b0016221ffe093f42ca8b6b841b058a82e22345d24888cff05eb036ac64d417110ca2868843452345d0cf40cfa067f836180d9c0dab103e8c9a82002171141cca28943de0203c172e094f115f0f3e8c7c04c8914b08ac019368da6436a219e819f4069506ad0131012fc85100290088f83cc413100a200798462b88a750a4022a5064d21b5119f40d5a447d0651463b8281c195e86d6433d01a201aae84220ca2897e508301a5919348cf7063b92588328a275c13b4097e508301a590a200c9b464d233dc0f308c7706d7133482e22882c19368da646d3a1b511b56867a067b833e819fe0679034601a540d4006b9036b01a901aee0d5a03670345c44d68e8f0763817282ee6923a04eb827690834895044ac225a0279089940e74898e13ae09da41e10400512d883cd41e09b22446785c51109c206a438887620800847e422f022f847bc1d580e7448ea441e222a44bd088ec449a852e111c123a8200211f94486081a511a2106011ee8501023704cd429a41945419ca23d0657a14880a3014d2202e89fe364b0532052d888dd4044833a0800881a5118011f9280688fa4232931c820021060083408f74238816002c4c889913ae09da0299210682620887c2474210644bb8563910dc5c520800847e4328a1104088404051067225f924f005200baa232bd202e851a023c84fa830504da8200211f908bc08bf41b50400423f2194509d8215a50f4a1178117c08bf076381d59097421ef047ba295c43e4867a06d30326918ee124742e2236bd19f406c4249706a610b4a31dc28341a211a2e867a067f885a51b567a4a0800a1bb10f125dcd42ca86ce4427176e820021ce8438821d8491d2346d343c8cfa0427010e4be3c100143a6884e042b06288264410014394867a06978406508721a5a040d26690260410010cf20695040d2130108725d1a080085c445ed84bd012ec0c9a440d236a9087265ba097204ba10b28316c0800847e50cda295c0a5c04a60252086a10cf40d2f080ca10e4213884400221219f835001a9842d284f1063b832690a0c8daa423c196e834e04d885c322e1d0b7264de0800847e42e2219454302844002210862819348c770281085a50cf40d57029a24d100cc26af60b888da646d3a19e819ee0d86069d01745176e136a0800a178064d236991b54867a033f019e40d328572080086514503831dc0a042169433d01a201aae08fa429a210e40cc2081a4bea8caf82e2219451b0c06d63f510400474785dcd1b3486ce433d033e80cf20698040d210e480cc316c419c20f3506c085510a203cde0b88a14b491d21a310cf40da6064d22f6c18ee7ec2080085c45099a2f6c140e0c77109fa491812ee17464ac72106047bc10010b888651507f218a8176e0caf4954a36b9109c0cf7034b097e82e22194519348da646d3a1b511b56867a067b833e819fe0679034601a800d4c06b9036b035dc1ab406ce068b813c4422c85220290032bd420c8cbf02f60c3e8200211f90a688506446f811b808e2081a44872160009220494047da1068587c14d109ec23de08008da646d5a19e819fe0695068b883a04bf410010b888bdb0503817451b0c8d87433d033dc0d10069641e505101e5d097e442708fa8200236991b56867a067f81a541a2e097b44270215847d4100108fca0d7440b822fc1d8e20db106c21d593e602088206b1b2541b11b2241b10c5a364505101d550400423f281d508140e8f0240024180e74a0cd0288073890440832518ae051a404d05c44328a3ffc195e8c770f982148819348da646d3a1b510cf40cf7067d01a980d7206c106c3036d80d480d770360035680d9c0a0f4238816004144852e0299011d809f48c5a02e8a307c26b2866e4310a15d02db41711411420945045814d109e82098430481770999c16d833743ffc0c44857c05ad058882e223ffc0ba28c1f09aca19b90b6c85740310a296d011427a813b614d20b8886d646d7a19e819f40da603620326d3dc6326a3e9032be3f6610020cd4063a09330c3e82e221945197e062a0d6c0c3e82e2219450a201fee50050817c1e5c87980278a1a810d448d46433d033e80cfc0da606d781b1419368c9a463d031dcfd4411f94030123a1027227a809e80519064da24391b4c8dab433d033fc0d400d170279211b847bc11f9406ca03e463b880790a440c9a433d0369d0d4c0cf70507a1a9008dc090e42331ff6879f013c90d408d46433d019f81b4c06c53e9106515016013c90d4086a2433d033e81b4c0daf099a0c9b8328a80790cf406d60657a315c19368da7467b81a9008d213ea0ca4872a072f9b9783440369819368c9a44f58140047bc19450d188d1b4347219e819f40cff06d301a880db00c9b464d213c918ae6cd20b8886514302018141e8e8f374ffe87ffd0a64123a4be98c3e8ff9a1400ffdc296c13d44c7a08d208f74344a33dc0d480c5b09f51a6442dc94a9864d21b5119f406ce04ed97738fb2a14c814ac0a5b0ff426fec79bc10010b889fa70dfd83cb90f301a59463d07f3419368da646d5a19e819fe067906c301b443670993a468b8174526a006080a2ba20690834083b11f705c44fd807f190cf40d860d9c218a82e8c100108fc85c44328a1a201a3c062c02e8a361d0d889911467b833e81a9c0daf0d10832bd121c8660023281255105e23ee0b888651468da1a3919f40cff036201b6023c417460800847e4328a32983e600f3e079727e0519ac063a0fc507d211b0c8d87436221b190cf40cf7067d033fc0d100d4703488346c19fc09ee42330233c3e98243a0b888da646d3a19e819ee0d8603520174518b427be0800847e42e2232691b4c8da746d5a19e819ee0cff033c81a301b0c06c803520345c13de89ee462d01198119e05d1448722069183e08db05ef2213c47d411f90ca29f2d0f91232983e600f3e079727d0d0cf4068c06c3048e83e908da7436a233dc19f406a406ad0146013dc85344233014904874206911b608fa4212893f82e22326d19348c5a031d05d182e2219450d100d5706d30326d19348c5a066b818e80ba286c44363233e819fe0d1b067f048e83d9c14d20a440c77080f1b388bb9a3d1d1e6e8d9a46cda19e819ee1e7f43520146408cc27ba080085c44328a7c0d0cf40679034601a981b0c06d6091d032bd364a0f2e43cc079fd0a381f0602e8a31e819348a0e46d5a237c19fe081a468b81194f66c18a80c1005ac2c2b068806a38355c1b4c0c9b464d2315808fc86514657a36b91b5e86d8467b833e819fe0d4e033e01a880d88068e091d07b50121c9ee5079727b590a320466080505348abb21480f70c316818f4174608fc9ed4048727b5918f41ed9029a22818bd9c17113cc0079824971c71428c8f2e8d1083cf81e5c9ece029a246bce9a413d8235e23ee0800847e42e2219450818095602560256812b6073403a803bfc1e1e080e02e6079ed123e1eb5428803bdd0ef49e7f4d929eb18f4087141147604ec3d4d067a06d30326918ee0caf46d721b6119ee0cff06a701a38f3e411f90ca29e884329219a43d280a7f4381238190dbc0dbf039501cb80cbc85b10f48a19e83cfe3bde3a46867a3ca70c771935065146cd0369819368c9a4314819a80cd08c0f187d0caf46d721b6119ee0cff06a701a38e9bc3bdd24f4047e434601a983442243a09d806514f22a791c3cce852e0294879a90cf41e530657a1b610a200cff077ba1de90d1c79820ca286d60f2a8caf8f2901945195e9e53433d074890a443bde08fc8529028c86ce1121c867a023701a201b4c16ce11ef0519121d1e53433d1d2286d31e13823f21b591b5c86d8433d033dc19fe0d4706a701a380a2074ea364a05100ef5047e4328a78700ef097544433073b43c5e9e33429481470198c066109958326d121c8da6433d1b1b889ba369d19ee0d3a342f1b190e77248e80cf40d5706d3032693a209e24029a2148077bc19450a521d270657a36b919ee069e022c101584dd0773139da88660ef08781d3c108a2f0f090749c64d411f911fc8da64a01a19e80922068c0e9182439365229fe380877e60ca28caf436b236b90db0867a067b833fc0d100da606a701a381934923a3ad506514ef5048e83abc867a036b032bd3ac6053446ad2356d19f4067e036a03678e8d419450d18868e433d033fc1b340da6036c04aac310c1945194c1c040ed7076c50cf4068c091d0685d08fc869c469d219e819ee06aa034481ab01b4e08fa429a276c064d419453b568ca60ed98305c3b769d214517813650d388d3a433d033dc1b2e06d606cd82bdcdf2c76b80c4486ce467d01b5019368651465f9cd782bd076b8e9346d80328c2818093814960ca28cc603309395823f223f93aca8a2f0e90a15e83b42867a03460748cec6c11f911fc865146cd036980c428c9b464d219a80c5206390657a36b90db08cf7067f835380da4068e0ec3829fd0e0486de06ed8247909324cd608fc88fe429306cac39d09b4d448f23c19190e8b7a046d0376d0ddc8dde4d1081b781b7e06e1048721bf81c4c0dfb070f81464166c89e603bd21605162c27ea08fc9505047d224393442541e3aa2057e3a430651466b83368193491380c43047e4328a1a201aae0d9a06d3023e90a688621464d21270140c066a38e308fe4328a19490afc1d30091d074ed0cf406d60657a19a437f6077a428f019790e548e5a436f01b900e2c06f008288b86834e1d3583bd227b908cc090e4d108ef78e8c04d9823f2541411f4849c121d0651434621a390cf40cff06d301b6019348caf463b8ef7860b9cd7834404e0447dc28fc36703bde11fc9117048f21498221669ba12760cda35fd0c9a433506218328a355c1b4c0534464d2335c35fc85211def07784baa26d9024741d0345178735d182e1cee4ad8a19e80d38044909b11cef023f223f9222e091e424c8442c121c8b86451b01c6539ae86e4060b81c1039dc8a7f433d028fc1aae14d215fc73a639d61946381c057e39ab0d3b036b1b12821e0781847f21949147e0a6a029302938123c8ef746eda1bc10dbc06e4072d839680cbc8cbe368114040c4306224b7304d984570253c38620781421e071a0399a17540ef106514d43a726426e88a8e0e60228bc36080621431126bf90cd40cda22a30401447f272bc14fe9c804381225a80dbc0dbb06ed837bc1bec0416448f21340115404c109cd0401447f219490a4c0a4e048f2376d1bbc86f0436f01b840dc80dcf037f038581bf60e37072d027980cbc91ca4bc3089a847f217150ca48a3a025a072010a4c0a4e048f2376d1bbc86f0436f01b840dc806f4037f037ec1c6e0e5a08af027980cbc8bae463584fc82e2a29fd2be207024703a1b780dc20dfa038d037ac808411f91b4c9403433d01198caf41945195e86d646d7219e819ee0d5706ab0149429a423f90932091e4d880376d0ddc8ddf437821de10dbc0dbf06e301b900e040714038b037dc0df20e5a0e24829fd09a204d00e2786fec3bd419490a3c065e4e2522d6cbe5c710c2d441949149c065e477ba32f808dc6d360ca48a2f0535014780cbc866902dc06aec0b84862145ab030782f6484e8436b2226c0cf40d0708b90401447f22d1c1e0c9bdd0d6e06fec0c42862243bd2307838228499048f26c401bb686ee46ef2377d0ef086de06df81b841b8c1b2b0381037dc0dc01c0f437c825a83662105a36ca89ba37bf1c0b0b8b1c0503bc27024baa437ac1c6e5d8a15f40459022c06e403c0c26e8129e0afa057b81e05168e0f064d9586b7037ba6fe618b60469364508fe4defa126411bc091e46eda1b780e040a7f451786f8d0cf40d5f06bd0365c0dac05560df2a31d80b68165a0ca286142f770688034e023e908b2136208fc9bd4121d0651434621a390cf40cff06d301b601936925919350651451b0112409b09b73434e234e908e2067a067b81aa80d580da7029a2326919ae149613ac053e029b027780ef09754421e01e0537741b1036d9047e447f219450ca4857a022c8116036ee1b900dcb0247909320b76048722e19146c0716426c21b780d388d3a43950397c0cf40cf7069d81b581b4e1b1104e3a32bd19348c1e065f018e40ce4197a1bb686f0436f01b900e2c0e5a36db065145a383c1937041b110271214a409b0869c469d219e819ee06d606d395908328a34ed0d3c867a067b81a701b4c0dae08090326918ec32be0d189b19433d01a70809428d8119c04d8447ba34e919ee1a262f3a194a08fc89de03bc26d90121c8a360d789b008d7f87788328a1a313632867a06cd036980c448cbf19370d9a0c450e570bc110d7847f236ed0dc086de037081c0821ae892f14ff0622464da32690cd448ae0ca28a3f077ba6ce10a08867a06a7236681b4c0cf70310a32691b5c4aaa3670867a06cd036980c448c9b4607818a4334419450d4c06d60282a31dc657c34e92048188a08028a7f451d0134009d0885f139d0a3f0d818ef783812126487d429fd0a3c197a18ae1b1e4d900c9b864da13e51b4e8cf70d490a1b062b814684f7c34ec08a040560ca28d1a4347233dc19fe069e036c032bd184c428e148c06514228013891a76869e433d033dc1b340dae0311240c097ac28bcd78c69c918f619591b4d06224818011f90ca28c170657a1b590db0867a067f81a700d1c090e4224828d826c411f91b348d9b433d033dc0d180d3a048721124803c1945195c0e8f076385dcd0d9c9ac8467d010e00a920d67158d051809f106ce4d5da33e818ec5e4217ac17460b888651464d2326d0cd40bd6062b02edcd5ec10011b4c86d446d5219e819f4067e3523040046cd21b391b3e867a067d033fc0cf2068c06b383438d46c32bd218617460ca28d9a4367219e819f406d6036a1590836b236bd0cf40cfa0359019f0d4ac36690d9c867a067d019e41ace6a562efe11720b888679467f219e819fe06b206cd01b18157e862242ee05d18212041686c321b190cf40cff0359033f82132618a0a444bd60d0a044911750679034601a140d68081a484c85dfc0ac4842a08b9060e15cd0400423f2171112ae095b03a803be80ef48a1b062d8326d1b4c8da7433d033dc0d1806a40487211a827cc3699239e1b520a180c7b193510a6031c10d485c3229fd0e3286e40e090c7b0b2b05c54567a17c42b54114048742be8c0dc23f90ca486e04a54a1b840b700dde072b8435d2f04247a2f5a100219348da6433d01a800d4c04f10a0b047e4328a289c1ed68cea0a6908fe437021b841bbc0e570cae891e8238831ec11f4976619350400421a021bc40d4100108fc8679034605fec40d4600c20041711318004c84bf621885131e8bba02f605d18707a1c210e1286de0370837180e34072a071781ca4c7ac34ec0d4c06d104e3214150a088c260238864182370148428242be87b741a311a36867a067d034bc0d8818c009910c1709b30400433c8206912ee08df32751a044683a1a111a1c867a067b833fc320e8d3a06cf8223c31648a5e136d08ba422498178cf9067d1111e08ba4683a1a190cf4067e034601a400d4006a6036b0356cce441001326a66820cf899d8467d036bcbdf41e09180c67a60dc8071c207319630d3d040142e2a12b812bc078244cda2d3c0de88deb437b21b780dc20dc60395038bc21ae872932b10679467b219f119f6867a067b833e80cfc0d570348835381a360daf06a3014d109e266ee09e217be0cdd853482e2219450bb005da031023098184e0caf456b8331c80e411f90ca28a36051b82439195e846e02280141919ac24fe0b8885ea12fd0d074343219e80cfc06d606ad85ef829a418288a4c10011034897e467b233dc34b418500c1030fa08fc9993446f864e90cf40d070344022e908b8847a422701240328c243a0800847e440d219e519ec867c467da19e819ee0cfa033f0341c1aae0d4e06d783518117497be0278814d10a08892632290679433e233f90cf40cfa067f836681b5e06c60bdf110082e22341d2fd8867a03049149889104c882588223c2fae13220b8a8dc74caba1b900c0005fe038e0bae867b81a84278c11c4c89433dc6a7419e80d18243a0ca494a94bdf90d78473090e888e85058bce0b8686dda1b81295286de0370839381cae179c21af1351131f06de1c1f0400446f811b81034909c433ca1298c7fc34691a368cf7067d035380d4464e20cf2867c433d033e80d100d1b25af06a00353013c4282424790b705e0a12ee206a0ca28679433e219e819f40d5706cd0346c1b5e123a0bdf18ed8200220690cf28cf6433e233ed0cf40cf7067d019f81aae0d4e068d836bc1a8c123a0bdf013c40a688504451b011b884e433f840d41904282c10011b0e86c54363233dc0cfc0cff06a70351819fc641a31d41002103484f1046f850482380237c3d0c3619317c867a2a0b185c4c31211242fac359e0892243a0858206a11f697b70d3318be31bd05c545a782e1d170c979c42ff018005d7418d05d7414d1187c8a37240906790bbe081a8c72098f840d225d809641746080085c4425c042480ba2976f103518d949a2823e911f688de2f6d047e42e2219450d1806d606db02439247417be046f0291811f4868a467d035680d9c0534451b832bd0b680c260337230f90c7c060a0ba305c442fc17cf823f236190d88867a067d01a201a36629619fe06c60ba312184810180d8258881a82e2219450c0806050c41046802a497b982e2260342f7c0ac642b1218890bb8603a121c923a046f08fa834ca5edc47d4100108fc85c442a081508150c073e075b03d3c0ee08f6e43dc2253c0878056043592359d0cf40cfa0346035e80d0a090e422e22378093c2c9e13bc1e4a0d10913c301b187e040d211c01554089f2ed9040047ff811200838083605ad058a82e223ffc08e00aaa044f823e916dc053102cb2188517ac190a30c41eb21d1e0e8648642341d0d0a867a067d036181ace180d3025040045632158930248549055510218200211f90b88894f0c1fa19e81a0e0688035903668225088ba4563215890854041c040d2427119fc89370228833fc11f486c60298860480a90062145eb90a1823f217110cf2068c06c301b58121c97be0c1521a151a1c97ec467d033fc1ace0d9f0563215890c4285dc05eb85d18200211f9225088ba4227024dc1034841c041b02b19234e23da215a10b1061fa503883ec39981d3c11474bf0180d822e222e9207c089e0447909c82e222b190ac4854802aa05d182e2217e817de174608008d864363219e819fe0d07067f011711174889e22cd060c044b022e909b497d40d09044e121d047e46c321b110d8c867a067d033fc0d100d1b067f0243924741218046f08f68683a34390cf40cff036b0367cbe6c3198334410050b8a84ae04af0997833d068c86c321b110d8c867a067d033fc1a0e0d1b067f107d834c2448045d442686d7c33dc69d45010346422dd0cf4341e0b02166617ec17460dc25f222f7c188a169e1dca0b74170a1cae065e4717974f833e081a869d81b58202832be080285c54257012c04fbc16c487cc194519ce42160dbc1bd225ea30fa11b6206a158c91a711f7067e1a2d04700234109c8553881a846708f78328a32bd182e0c562c2b06e10e11043904358563925e8206a0ca48ddb437821b780dc80702038b0396814fe8b86428f016e032f444645c3419490ca08c9f43330337c32f419e819f406d60367032bd182e188a19f406d419350d9a46cda19e819ee0d6b06b702b5cbc0425ac5d741b9038e42118084427de18d60c1a0cd105b10cbd125a0d390a8f0add047e44a701294487410010b888651469d836180ba29084060704d00272417110ca2860403028c3e84b304c88264233e834c42db82cb42bf87ab4100111f488fb49a8124986d5a33fc68bc38dc5d74440c3114267922bc0602175d10251b4d0b47055782cdd0e248e26436f036fc0e2c0e5620750b5b2be7094f2e9b10be0cbd0bff175d0b8642dc891e82dd0b86836f072a8200217112e8c88070407017240b9858e20b8886514b8d85c9c2e641714430283038171c05ca061f25a751b3486ce433d033e80d1408fa447da1194b374100108fc8441022103a3c100c04050a67858e10c221139261b0400423f217110ca286040b8a211040884080602028533c261e58e2080085c442a081010101e05c805cb95a18200211f9248c08fa447da5bc908ca0466024801244299e169d430884bd010348856042b84d650c7416fc4a82a19e80ca286d625eb12d0461f219e81b3686ce467b833e80d28115b04b396ea8328a5ae52da016e50ad484cfc195e8c562ccf0d860842026dd187c90241a750400423f217110a520a37099584b2c2568090e4a56024dc08dc08de040d21348107614950a0401745187c94041b0d060a04d516cd827b0c9b823f217110ca295a90b59219e80d180d3b06c3036d8121c85d1484202918126e093a060b81395195e8bdb0cdd16924b56056a42d64867a0b3721820b4e419451aae0da6029a2326d148e48ae080085c44328a33182d38867a06d30326d176e1408023405a7525e8130d4214081a8b2e158e823f217110ca2868c036b059b9121c8caf42e3024dc93c4100108fc85c44b3d24cac121c88db049b811b811bc125f0b40219e80cf2166e440d217181076528e0ca28da609680326919368661290d06514ad484cfc195e96674315059b90cf40d570968014d1148c503608fc868c069d83618121c9084052312b8864da36991b4e86d4433d033dc19f4068c036d03568262814d2080085c44328a2038101e16494302018140ca80c3e46cd21b390cf40cfa036881a280da808fa49a80c9a8200217110ba2924606c32361d11f4867a067b8215808e008df0214036980d3c06d2080a134f8200217112c1885410b16856390958095a0787857852bd05896080085c4420483a3c0ba2924606c324e0847dc10010b88958e4256025681e1e15e14af4a291c0ca288ce0a01823ed19368688433d13158328a326d1b4c8da7433d033dc0dac06da03320caf8200211f90b8895a144ab812b012b407340787857852bd015e94523857e50cf40688034e023ed0920401e0ca286d60657a3158193688ce280705a602a61474837f237f90dbc0dbf06ed81ca81c0c104b262d15750a69047e4328a14a40922051c047da5738344411f92ba60c9b46d3236ad0cf40cff0346034ec1a2e090e447d22918126e138a0ca28c560ad8a14a42b94867a069d81b582408271a08fc8651468381a201b3408fa4add032bd1b5c86d8467b833fc0d3c068e0271224dc487411f9184c0c3e44e3226bc0d3c8cf7068d05524487419452b520caf4523830980a6889c6492d0d57823f21b590db0867a067f8355c0d1c55c6148c243a0800847e42e2219452b1e840a0220811081d1e05d1493c036190d88867a067d036981b5e1247193715840200217110ca2881a433ca48550cf4060403028366861f410010b888651454301ef02a4e9572462b054150cf406d60657a291c2aea0a360a690d5a467d01a2890cc3158ab7c2439148c14d208fc86514ab1032bd0dac86d8433d033fc0d100da60347023e92a12326a148e0c26023f255210cf40d0703440355c1b340da6047d214d1187c8c9a463b831d8135e154c467d0346c1a7c1529121d047e46878239d126e116a08fc868c034a834ec121c9537099fa30f9255286ce449b811b819f410144272225fd0d30541a08fc9529029a2356919f4068a034c01b5011f48c9a449b849d509c889a7099109aa022804e4823f2194519368da646d3a1b511b569403433d033dc19f40cff0346034ec0dac0d7706ad01b381a2e08fa446702439148c0937029a25428195e8c2609240c3e899786518487211b811bc521a09a413220d1048660a980b5b28c306514a79253ec0c449030065f85258a6dc11f90d9c8d9f467d033fc0d140d0e047da124045d411f929d2903046cd2367d0cf40cff034603438833411f90ca294db433d01a300dac090e4657a2918207c86610343214d10cfc356e1a0e0d5706cd01171117486224310a1384135e14d2080090b110350afe1edd05c442e302e38171e05c802e484ff4245408fa447da52050800847e4202811c011be14ac4248852c819368da646d3a1b510cf40cf7067d01b580db40d5a244305c4431502edc28ba133f0a430c9a82002101411b650361b7686e0436f01b840e2c0e5720750400423f248a811f488fb4232820e8281a8a46049b811b811bc060a292b12c2195f147a431505174193494864613030f91b3486ce433d033e80d2a0d3b034c0132093ac1945195e8c8746d7233dc36945078a224376d1bbc86de037081c401c3e452208008c9b4a2ba36ad10740cff2813146e08258435d0dc20e1f0388946886eda37790dbc06e103880387c0b041632184e0452057b8117115d6902b1a0f0b1a49aaa1c412046412e1b4c86d4433d033e80dac06ce24e70c9b45df2369d19ee363e0b8a854c05ad8430416fe87164717a1b780dc20712038d01c20166e8bae42f80ace8200211f90ca2894f0a1a2289c0a28053446aba35690cf40cfa033c81a281034846811f70400423f248a8242a08fa447da2069106c04650a06a24dc08b48d074342a34390cf40cfa067f81b580da80d9f09398c9b8200211f908800441022101218129e045a4683a1a150cf40cfa036b01b5024ca326e19fe367e22c6367e08fc9257121d0ac648810622868b88fb8328a3098210890c3195f067a1b350da646d5a19e819fe068c068b93f18200211f9102c045e045f012141d8e0ece25c9067a0346123a891b84910247423ee080085c444a782be80878137442a084e6027a60e6e03bc03ca81e560f1e075384a3525e812eb49ec020692698042802b124484894410011076041c047da448c45d4100108fc93c509dfa110408840486074783a58219093934342a1844229c4c36113c11284898a1a1519f406d426f505c44328a4e9419348c9b431204ea411f686884345219e819f40d86036b01b380c42862248180181421088cbf077d0caf8200211f908bc083b27070400423f21b511b568cfa067f81a141a2e08ba447d223ed083808be270705c445dd81770193691380c450400423f2102408820442024303a3c219092780683a34390cf40cff06c301b581b3e42562700867a06d3137a8200219e40d18081a477d04de40b0c326e08fc86d4467d01a14207c455a08fc865148d624555158c893703592359d0d68867a067d019f80d54068506ad01b381b5408ba4310a18891934866a04d7814d10a280a0602708525864d22f791b4c867a0d9110d7458d21b84388c152440d419e8697c237c9a74321c64d411c0643c18b05df410010b888aab042b8174511f48d86433d068886d311918200210a80858138a0852271a148e0c26061f236691b3c867a033f01a301ab6123a0a690a36121d0c57195f0fff06bb81b0016b42c3e198e2c3a0ca28dae051b8caf8328a1a310d1c867a067f836681b4c06d8061f2326d184c0661195f0494161f0c3e489c0c9b8237090e823f234680d28090e4233096788030a7f836b1247823f229180a52090e42490664830884c000b888651464d2326d17b6063a04e3a34ed0d3c867a067b84b411b5c48ae0ca28da6436a219e819f40d3b036b01b3809c88c3e45238305c657c19450cf2867c433d033e81b4c12d046d7922e833d06798200211f90b888b960971a11781d4e924608f905c4496ca2f5819348da646d5a19e819fe068c068b92d7891b84910247423ea195e863a0cdd049c0a6908ce040d2236c487417111b340da6061f22f5864d417110ca292c1061f22f58183e0c9a4657a36990cf41b5a0ca28d9a4367219e819f406d6036a032bd0c74326a126e1392103488de0232890e8328a19e50cf8867a067d036681b4c0daf061f232690cd432be0ca29299433d01a300dac123a0657a23e90d148d17467d033fc0d9c0dab061f219a864d419450d100d9a06d3023e9187c8c9a491d219a80d1c8caf467f86d88200211f90b8885d146c321b110d8c867a067d033fc0d100d1b067f048e8243008fa447da23382494243a0cf40da6226f0a470613127183050c3e8809a31dc4bfc1711240e19460b8884e4469da1a790cf40cf706cd036981b0e0c3e464da2edc2e8c17110ca28bb703150497c657c31d83374291c184c0c3e4272236690cf434ee18ec491e1b5c32be0b88865143462346d0d1c867a067d033fc1b340da6036201b60904c18b02e8c236c08d0206a1354139218ac32be245486110328a1a210d148d17433d033e819fe06d60367036ac917c11f9094c04a4121d0651434621a390cf40cff06cd036980db00c3e464d2326d0c740cbf195f05c44344244f50b888d1748f9233fc176e0dab1937047e4328a1244092405344523832bd0c5443ae119c23ee08008436021d081a82e2219450cf2867c467f219e819f40cff06cd036981b5e06c6064da1745176e062a061f23098657c23f90ca48e16470ba1b781b7e0ddb037901ca81c5c104b0803017090b600b5f048f2427432f417110ca2868843452345d0cf40cfa067f836180dac06ce06d581745187c8c9b4613018a8657c346d19f41b1208fc8651434601b58121c8caf4253028d8148e08fa429a21a2919f4356a0b8a90bb430a912c833d033e81b0c06d6036710a28200217110b8a8b5f05732303c18340ae708ce21889175c8d9a436722f380cf40cfa06af8359c0da80ac642b1232690a82085702c90aae82e2a2f188c1c100110ce086e1035094f057d010f011f48ac6468b219f835a41f081d3607d9078d83dac1f5e076a03e4a45343cb4253c15f4043c08ca062284a782be808780621447d244ac367417450c58326e0b8a865248bf214e409dc04d008c102eb922d8065e45af8306815cc85e40cd105c54617015e517d413aa0b8a8a7f48bc230b80af28bea09d3040142e2a1949175c916c032f24531147c0a9f0268010590860139a08028c2f02bca19c9086205980ab9088f103505ac062b0664867f8d0e867d01e811ab405200a6905c544cf217c84cbc10010cf806980849081a82d604958467090e857d010f022509121158d0534464d2356919f41b5215f4451e0ca48b5f06670ae686c305d182c10b178832841d020fa8d074687219e819fe0d86036b0367c851417450cf4361a0a688a47195f0c3e487d86d4862b0c9b8200219f00d14081a4238047c84a7810f02250912311f705760ae30be70ce50cfa0d1511200da905480ba3094f021e02be822e41db918f63b9a22401a2a0cfc1a661ace8cfa0d0b067a1b4d0da6433d06a6867b8d7783292186485e42e1d16be43e60ca48ddb437821b780dc80702038b0396814fe8b8745c322d7c871423f9094410e1453fa2d7c0e088b874372071982b121b3919f4359e0ba286090c4504c8431121a6119f41b3a2046247a0b74197a11fc865246ef0381c1c5e0e57086ba2479170c84a205bb829fd199e197a0c101992080285c54543815140b600b8748620570841f84168338865e847f2194916ee04a2032f229fd0e5486de0e0506e11c5f0b770cbd0e2f072b840185c3c17151c6e072805d7232790be0194208fc89260493866484bf89c682900285c2834100108fc8440022088b688488e178362233e86d7c29f8200c85c0439521b7838b41994307416e80c2a15e60ca28652460f030980af28caf42dd032f832f417110ca286794854907482e2219450d189065433d018100c0a406a0b8a8bbf02f10650852389c68818109082e221745155c902c1b0f0a4f128d04004802847e867d067c8200221a8813440e464fc2b6856b4100108120e962121096f131f0dbf1c5d05c44328a42290c0a108448190caf82e221945187e86214302019d0657c17110ca2860520ab040042e2212b012b4138a0800847e483482069113c086a022e240f8129c243a0b888651433ca19f119fc867a067d033fc1b340daf0363105a823f210e02078103e121d05c44328a1a311a36868e433d033e819fe0d9a036201b6020600caf433a040c80c4286110ba3047e47ff81eb848742dd848f42dbc5c342e19170e8b7602d8091e847f212a00952247a1bb68dde436f01b841c9c0e37081c8650844788ba823f240d8328c129408a01172129c088e11751006170d05c5430082ff85d741958487411f90ca28485195f067403040622867383098310c309c08a42bae19ee1ac20cf435be16b6057e170f043802a50ac6821c081a833d0d7a867b8d9b836f0ddb82e8a20690d8c8cff19fd067a06d30c9a83048adb85ff84ce86cd0c3f850f017f0264414680a1414d213ae138a148e0c2609cb0c17051b89b784cba26790be40bae42f00279827e414800a5404f213dd04ec09b110040ca51002103506760677865e833e233e81a36243a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19968 24063 == neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19968 24063 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scInitC), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), (sz.scStep1C 2 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 3 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 152, 169, 182, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b76 b84 b91 b96 b102 b103
