import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108525703317)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 101715094446217)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))) (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 31338833174565)) (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1450033)))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 132504104607917) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 64325524299827)) (.fork (leaf 33538661720085) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745221) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 131406606491847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (.fork (leaf 123709085573321) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353737)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 1777753) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7181492323) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 139104127590573) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 110621361578709332567834670)) (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 70926621139033) (.fork (leaf 66528440164409) (leaf 66528305946681))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 70927023824991)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210995) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4342087) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292993)))) (.fork (.fork (leaf 4325761) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38924746820) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b1d78c2b2c55e3175b1978c58ec45e33ad104664f3c610022cf186008d3c61ae224f185418e3c62bba28f185238c3c62ece20f186578fdc63dde2f718f1f8ddc61b7e277184a18edc63cfe2b71868c8cdc619b223718f088f5c616262d718b898d5c63e26257184f18e5c63bc629718bf18c5c63dc621718fc98f9c614162e7185498d9c612a626718f698e9c610122a7186748c9c611d2227197d88f1c619962c7184658d1c64342247186988e1c6126228718ba78c1c62c82207186348fec63c820a8097d8c20046f630b7113d8c59e477630c8d15d8c219467631deb11d8c216c7b63095b16d8c7c346b63088d12d8c2b2473630a7514d8c23d46363170510d8c26547d6309391758c36246d6309411358c2a0475630cd11558c59a465630aa9062648ac610023cb186b88b2c616e234b18b3c892c6151a38b185418a2c679a230b18665882c63d563f318ef58bcc612b63731851d89cc63d763b319b908acc63e1a3331844688cc63f6a3d31867a8b4c6191235318544894c63eea393185c48a4c63f1231318b82884c61b723e3186318b8c675a2363185e1898c63fba3a31851e8a8c6148e32318bb3888c6195e3c318f778b0c63c7e34318f3f890c61a323831866c8a0c63c2230318589880c63e263fd184f18bf462fc637d18f7189f463f263bd186a98af463da633d1840488f462e923dd186748b74611d235d18fe889746184239d185948a7462ce231d18540887462e563ed186548bb463e9636d184c789b4619d60d989d68c2a3455a30a831968c247445a30d1d0b6e4f34616e22cd185468d346150624d184658e3463e5628d1860d8c346123620d1846d8fd4643422f5196a08dd4612e227519e288ed4662a22b5184668cd46123a2351868e8f5463d862d5184e18d5462dba255186448e5461076295185a582aaa62a30b7110a8c2a0c7ca30ac31728c5b0c6ca309431328ca14474a30c891528c223464a30aab1128c2d2c2cb53c5186008b14610ca34518f68891462da2385184628f64250a30c011828c2dc440a308651fc8c2e245f230c891bc8c2aac4f230b4b1dc8c5e6c572308f519c8c2954472309d11ec8cca4413492d9186008d64653c2259191488e6461996299184658c6463e562191848d8fa4643422e9196a08da46174a269186d28ea4612e22a9184e08ca463e4216409148c35c479230b711648c59e469230a8d1248c2a0c71231eab1448c77ac6123095b1048c28ec7e2337211788c7c346e23088d1388c7b74762309dd1588c7ed466230cf51188c29d47a230d1d1688c7e746a231f1d1288c9f0472230c891488c291c622317671088c32bc7c231e3f1708c2a246c231f891308c2e2474230d191508c5c1464231e111108c36e478230b131608c5c4c682309e31208c778c70231f931408c354c602308f31008c5dcc7fc3080917f0c5d246fc31fd113f0cac8477c3167115f0c345467c308ab11f0c2f947bc31f6516f0c2b2c6bc30cc512f0c2e1473c30d1b0f524a786100231e186b88878616e23ee18b3c8bb86151a36e1854189b863c123ae184848ab86189232e1963088b863e1a3ce184468b386199234e18564893862fea38e190d08a386199630e18ef58838614763f618f5d8bd862e0a37618f6e89d8616463b61868e8ad867842336185e188d861a2a3d6185238b5862ece35618657895863dde39618f1f8a586122231618589885862e263e6184f18b9863bc636618f71899863f263a6184a98a9862ee632618404889867d423c61943082a0258c3095b1a30c9a8448c30ccb1c30c24c44341286184008c18616e220618b3c8fe8619922fa185648de86434227a186658ee863bd62ba184ad8ce86147623a18b828f686111a2da184ee8d686127225a1853a8e6863e3a29a186c48c6861a821f6490d0c232c7e413ea185e08ba864d4236a1905087c324d430c011d50c596c5543095b1950c2d2c45430ccb1e50c352c59431f2b1a50c246c49432d411c50c5904514309711850c2704174920a18afa8277a7e431f2b1790cb5043ce1372185b889c862cf23b21991082a0a56430b711990c59e446430a8d1e90c2a0c5a431deb1a90c256c4a430a3b1c90c7aec5243088d1890c7b74424309dd1f10c248c5c430d1d1b10c218c4c433c211d10c203c544327c11910c28e4444316390b824f08616e22c2185418d0863c12242185fa8e086173e0bc29410c7c4c604317e304394808610023fc18bff8bf06106e37c1857782a024f830b711de0c2a0c57831eab19e0c256c47830a3b1ee0c7aec5b830c891ae0c7c344b83088d1ce0c7b7453831f7518e0c218c178521c185468fb0613da2ec185f6823326d830b711360c8d0415053ac184048ab06100232c18fc988b0618a63cc184f18b3062fc634c185698930617c638c186748a30611d230c1851482a0241830b711fa0c2a345e830a831ba0c5f644e83082f1da0c24bc56830caf19a0c23344683175b1ea0cf90411b52d4186008d50610c2254186308590272830b7114a0c2a0c62830d4b10a0c232c7c830b4b1720c332c6c83165b1320c7aac74831ebb1520c7c346483088d1120c77d478830bf51620c2f0c68831f750644491061802384185468a1061b4a304185d288106104a3f8186128be066d023781866589e0611963b81846d8ae062c82338186a28233247030c011ec0ce2045b030da51ac0c2e944b030c251cc0cda0453030ccb18c0c232c43031f2b1f40c59045d0309c104b84da061506268184ad8ea0614762a818f5d8ca063e1a228184468f2063bea2c818ff28d2061786248184918337271030b711440c786c6103091b1040c346c7e030b4b1780c332c6e030acb1380c2aac7603095b1580c22ac66031f0d1180c22347a0309711680c2fd46a030b890644494061012390185408a40618a631018bf182f8a42030d711f00c5ffc5c03172f1b00c30fc101126018b3c8e8062dc62a018f6e8c806111a22018b1d8f00615960d5a9600c200468030d711200c7b8c70031f931400c2a0460031f4f1000c59bc1011) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7986b88b1e6191a34798b78891e6139238799d5c8a1e65b72307986c6881e63f5a3fb984748bee615a637b98f6989ee613c63bb98bf18aee63dc633b98f8988ee615023db98b7087c425b7308011adcc37144b7309b31cdcc2ecc537309e318dcc304c43730ad31f5cc334c5d730ce91b5cc23a44d730a290f344eae610022ab98b108cae6104222b984748f2e640b21710965cc313469731f850452492e616e238b98f558a2e678720c88985cc5ffc417308f31f9cc222c5e730c5d05f24dce6151a27398ff68ece63dda2b3986d782332667309e30fc948ce613de3d3990e082c7a5a7316fb1a9cc253c4a73308905074e4e613c617b2949cc278c627317b30652484e6191a3e3985058b8e6161636398626898e614d23a398f3e8a8e6158a086c991cc7c4444731ee104044f0e616e22c398b3c8d0e63bd6243984ad8e0e62e0a28398fc482232607309e30f71480e63da630889fecc5fd417852fd98f94833a26fb32f9906c949f662da63bd98ef187f4a57b31ed304744cf663ca20d7491ecc35c47bb31fa116ecc5ca46bb30b5912ecc33a473b30ad314ecc93643da531d985a5820ea43b31f6d1f6cc2bb418992ed98b12828526db30d11136cc2c4c75b31713156cc278c65b31de3116cc59cc79b31773166cc5e9416c934d98fc28313249b309e31c6cc5f8c51b31f93186cc7c4c41b308091facc27243e212f5985a58dd6610761edc93acc295411e93b598f2d8ad661ab633598fa588d6615963d598aed8b5662c7635598bce827724ab30a831cacc2aac52b30dab18acc2d2c42b31ecb1f2cc596c5cb3083b1b2cc26ec4cb31f0d1d2ccc7043db92a598b3c8c96616323f98912cc7a542ca93c5985418b16616463459869189166111a385991008277250b31713182cc778c2c65205997cc87b4a7f330d9d040c4be662fc61f129bccc262c4f331fe304e94ee6614762b9991cc8ce66199621a091ccc2dc47b33083b16ccc28ec6b33163b12ccc2d2c73330ccb14ccc2b2c63330d4b10ccc7cac7d33091b174cc356c6d332d41134cc25c475331f0d154cc223465330cc9142848a6616e23c9985468b2661506349999f4892661212389997f48a2664342309986658826612b63f198fed8bc66147637198f5d89c663e1a3b1984468ac6617ea33198bfa88c6617863d1985ba8b46612463519920c8946643823919866e8a4661aba31198b3688466149a3e19930c8b8661b4a36199934879c24c3308651d0ccb50454330c61190cc352c44330b4b1e0cc7fac58331e1b1a0cc23143d4924198bad8e06619b6281985a58c0663d96201985958ffa62d962f2097f4c2dc46fd33ca913f4c332477d30ccb15f4c256c3e1933e985b888fa615063de99e348b7a6795235e98665897a63d5639e984ad8a7a63bb631e9851d887a63d763ee98f868bba6111a36e98fda89ba619123ae985c48aba63eea32e985e188ba63bea3ce984fa8b3a610c634e993b4893a6438238e98bad8a3a619b630e985a5883a63d963f6985958bda62d96376996a0825c24ed30c011db4c2a3456d3086519b4c337446d3179d1eb4c29345ad3162d1ab4ce9a44ad32d411cb4c348452d30d4b18b4c5d2c42d30b4b1f34c7d2c5cd31e1b1b34c586c4cd31e250f524e9a612e22a6985d28c9a61156226985658346a78d30b711634c2a3468d30a831234c219470d321a11434c332c60d31eab1034c256c7f531ddb17d4c28ec6f531ebb13d4c7c347753088d15d4c7ed467530c8911d4c2e247b531f7516d4c59c46b530bc312d4c2cac735308ab14d4c218c63530b4b10d4c2b2c7d530d4b1754c5d6c6d530d1b1354cb504755321c11554c2e9465530cdd1154c58b42f393ca986008b2a6119634a98f95892a6123638a9846d8a2a65a8230a990e08da4241530b711f94c2a0c5e533f891b94c7c344e53088d1d94c7ed4565324291994c302446530cc91e94c2fd45a5317f51a94ce8a44a530ccb1c94c7f6c52530a3b1894c7aec42530bc31f14c248c5c5309dd1b14c5b744c5309ed06ae4e8a618022a2984658c8a62c562229848d8f0a611b62c2994248d0a65a822dc89214c300470530b711414ca724605326491014c2e247f930c7117e4c32246f930aab13e4c7aac77930b4b15e4c332c67930c2b11e4c786c7b9308db16e4c87046b930ba512e4c2954739309c10be84a72616e231c98fd88872610e23ec999648bb26199636c98f5589b2619123ac98fba8ab262f1222c89964ce324180122c986008f3264c922cc984388d3264e9224c986658e3261a5628c9848d8c32611b620c990e08fd261b4a2f498f908dd262eaa0ab093a4c2a0c7693086515a4c79ac66930b6b11a4c776c7a930a3b16a4c7aec6a9327c112a4c2f0c72930d6d14a4c2fb46293086310a4c33a47c9316dd1724c2ca46c9329090bce4992650923a4986658a9264f82324990e0889262eb63c49866d8b126169634498f6589126165638498b6588122509308cb1824c7cac40932d4105384fe26151a2f898b2d8de2612b6278986ad8ee2616962b8986658ce261596238986a58f6262eb62d89848d8d6262c76258996a08e62675a2298990e08c6263dba218984ee8fa26174a2e8986d28da262cda26898b168fbc275130b131544c7c4c651309e31144c5f8c79131ee31644c282c69131ed31244cc2247113176d1444c33b4189930898674882266e1208e89f84c2f0c5e130c630b824dc261002270986468ec2619522b0985548cc26150223098b34831327a130a691684c31a46a130c4d1284c5aa4150139098b518200a521316e90ff44c4262bea0a6e9084c59e47c130a831704c77ac6c131ebb1304c87c42e093a0985b88a8262cf232098541888265b223c0986b68b0263fda340984f68902617da380991588a0263c12300984848802618923ff186048bfc679e237f19f7889fc63e1a3bf184468afc6199233f1856488fc62fea3df190d08b7c6199635f18ef5897c6147639f18f5d8a7c62e0a31f19d68887c616460bc29f78c2a345de3165b1b78c356c4de3) (ReplayFast.packedGroup 6 0xd6298dac2004436b25451f5ac278c5d6b0ad31b5ac2dcc4d6b168b1d5ac33a4556b08e9195ac2ca4456b08691e5acbcd4596b1f111a5ac5c44496b16e11c5ac7f04516b0a81185ac578c416b1de31f9ac344c10212f3584008dcd62cf227358f648ecd61b922b3585e48ccd62bf223359ba28f4d6748a2d3586298d4d614a625358bf18e4d63fc6293585f18c4d62c16213586b98f8d666aa2e3595608d8d63f82263586888e8d615c22a3584f08c8d64e4a2235946a8f0d6606a2c358b718d0d67daa24359bea8e0d62e3e2835848f88552606b1fff101ac7cfc7fab0abf17eac58bc42a937d59f6a89f56101e3bd585468af56150633d598f288f5642aa3dd58f8a8b756123a35d58b8e8975675a239d5843b8a756183231d5861d887563e960d6a9f6ac2dc45dab16791b6ac2a0c4dab0a391d6ac78e455ab1fe7196ac7cdc45ab178f1e6ac7fa459ab1ed91a6ac35ac49ab37211c6ac7d2c2bd528d586b88c356191a20d586418fd563d6a2f5585da8dd562fbe275586268ed563b9a2b558be68799266ab080111aac32347aab0c8316aac5b846aab16a912aac2d0472ab0c4d14aac307462ab161d06b24855610023e5585e08b9563f82365586888995615c23a5584f08a9564e4a3255847b889563ffe3c5599ca8b15663ca3455978a891563e2a38558fc78a15617ce30558f278815610ae3f958fe38be562c9e37958f7d89e56758a3b95845a8ae564e8a21c099cac59e4472b0c8d1ecac2a0c5b2b1fff1acac5b8c4b2b09051ccac2d8c532b1f6318cac338c432b173f1f4ac7a1c5d2b08671b4ac2f5c4d2b176f1d4ac2f7c552b1717194ac2a7c452b0bc31e4ac5afc592b0c4d1a4ac7c54492b1ebb1c4ac2f34512b0ccb184ac780c412b16d51f8acf2a443412f159c728dc5663ca27158f8a8ec56172e2b158fff8cc562bee23158b3c8f456191a2d1585468d4564c2a2515900a8e4563c9a291586668c456189a211585c38f8562cce2e158f8b8d8563db220c4930ac2dc4742b1679150ac2a0c642b17b5110ac7ed4782b0a87160ac5e9c682b0d6f120ac2c5c702b170d140ac7b64602b08b51350480562cf23fe595928bf9658ca37e58bad89f9611b63be58f9a8af96169633e5866588f9612d63de58b2d8b7963d7635e59e528979618f239e586e38a79611f627c098f2c323443cb1fff1f72c2a7c5dcb08a71b72c5a7c4dcb1f571d72c5ebc55cb1e071972c585c45cb0c951e72c22d459cb0c4d1a72c5e9449cb3f8912b24e396191a28e58fff8c39617da20e58ff68fd9613da2f6598b28dd96153e27658b4f8ed963eae2b658bd78cd96192a236590d28f596189a2d658bd28d5967de225658ee68e5962f9a29659c928223262cb1f1510b2c2e5c7ccb0b711732c2a0c6ccb1fff1332cb19474cb17b51532c7ed464cb0d6f1132c2f7c78cb3ef10b864b1963ffe34659592891962eb63865846d8a1961696306586658819612d63fa58b2d8be963cd637a58f5d89e962bee3ba58b3c8ae96150633a590d288e963e1a3da59e528b6963bea35a585fc89696178639a5869b8a69611f631a58b748a962434b0c8d1f52c5b545d4b08b51b52c24d44d4b1e971d52c7c5c554b1e171952c780c454b0b3d06264f2962cf22ca585418d296111a24a58f868e2963bea28a585e18c296421220a584918fc9616462f258f6c8dc962c3209e69392c59e4764b0b19069b4ac967a4a3325847b88c963eee21c09e92ceb145a4b08f71a92c7c544a4b1f7714924e49614ea1e649492c59e4624b0a8d1092c2a0c7c4b1fff1712c23346c4b1e5d1312c2094744b1edd1512c20ec644b0c3b1112c28ec784b0b4b1612c7d2c684b0ccb1212c7b6c704b0abb1412c35ac604b081b1012c246c7f8b096d17e2c31f46f8b08fd13e2c2bf4778b0bc315e2cb714678b17b711e2c26e47b8b0d9d0b0c4b716538a35c58b6a89716116a39c58b0187a5a538b0c0118e2c2194438b26011f62c36945d8b1ea51b62c2dd44d8b0ac104624eb162cf22ac58fff8cb163f1e22c5969c8f31617ce2cc58f278d3163f8e24c58f7d8e316109e28c58aec8c316112a20c5845a8fd1647022f459ca08b5026e8b17ff0bfb49d162cf23b4585418ad1611b633459b6088d1619963d458bb18b51611c635458f5d82f0a4a8b1f931ca2cf914528b1f1118a2c3724428b3a4510804f9161ae22e458f708d9163dee264586bb82022748b0d711522c59e4648b1fff1122c7b24788b0bc912fc4b1163db234f89a22c2004488b0d711c22c3234508b16291822c315c408b16d71fc2c58045f0b0d011bc2c33a44f0b2ac11dc2c7b4c570b080919c2c5f8c470b0dc91ec2c7b845b0b1f130f884d6161002258586468e61644f2298593028c6166a0a218595428fa162c522e8586808da1619d2268586e28ea166c0a0ad29542c2004650b3f051142c278c790b1ee31642c7e4c690b09b31242c9fe4710b0dc51442c7c4c610b16211042c5f8c57b13f0584008bc1616263705856989c1611d23b058b108ac161b8a330586d988c163bc63d058af18b41610a627f89a82c20044a0b0d711c82c7984520b09611882c2404420b0d111f02c37145c0b0b131b02c278c1365260584008e8161ae22a0586468c8161b1a22058fd68f01611d22c0585698d0163da6240584f18e0162fc628058f718c0163f2620058f898ffe64ff22ff98f308dfe612c20d1093fcc35c477f3167915fcc7ffc67f33a7911fcc7b247bf30dc916fcc2f246bf3210112fcca3e473f3080914fcc5ad463f30c8710fcc2e9c7df309d7177cc30bc6df3096f137cc777c75f31fdf157cc78fc65f30a4f117cc227c79f30c1f167cce5e41a2d34f9845a893e6728238f99b608d9e251f31679187cc7ffc41f317d91fbcc77ec5ef30c271bbcc595c4ef308cf1dbcc20bc56f30a2f19bcc24bc46f30caf1ebcc5f9c5af316cf1abcc273c4af30b8f1cbcc5b8c52f308b518bcc325442f339411f3ccdb045cf31ed91b3ccb5044cf321c111c04e9e610022a799d5c88ee264f316e10540489e61002))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x233d8fce8f4f610c62d3d85e18d4f62f86253d8b218e4f62cfa293d8f318c4f62f720da2909ec320c7c7b0a83171ec7c746c7b0923131ec2f0c747b1f23151ec590c647b0963111ec34f4787b173905114b0f616ee339c9a1eccb247451243d8bd38e0f62bae329c941ec23ec607b36dd101ec2e5c7fbb0dc717eecf7746fbb0a8d13eec2a0c77bb0b4d15eec270c67bb0d4311eecee6475a13ddd867b8b7763eee31dc9aeec7bd414dd25dd85418e776113629dd91ae8326a63bb24f910eecdc847dbb1deb176ec332c7e2936dd8b3c89b762cb23add8f6c8ab76100a32dd8aec88b761b8e2b5c9e6ec200459bb0d711a6ec280449bb16e11c6ec344451bb1f11186ec272441bb0dc91faec20445ebb08091baec344c4ebb1de304294ed7675120c8c95aec2ddc66bb0b97172e48d7616963d5d8fa58b5762cb6355d841d895762d76395d84468a5763e1a315d8b6e885763bea3e5d849182f0a5cbb08011b2ecf6744cbb1e9f1d2ec273c54bb17af192ec5d5c44bb1f271e2ec82a458bb0ad31a2ec7b4c48bb09e31c2ec5f8c50bb1ee3182ec7e4c40bb1f131fcecae745f3b09c91bcec5c444f3b1f111dcec2f8464f12b9d9dc2835c2673b394111cec9d1463393d9d85fb8b6767282359d93a2896763eee319c9ccec278c533b1ee305404c6767f12219d96a08fa7643822e9d8f868da764882269d85fa8ea7612362a9d866589f02653b0b71114ec2a0c793b17b5164ec2a1c693b0d6f124ecfe241119389d86418a2763bf2309d86d1882762e7216429f8ec20045e3b0b131b8ec7c4c4e3b09e31d8ec5f8c563b1ee3198ec7b4c463b0a811e8ec59a411d12d1d86b88d476191a251d9a228e4767b1a291d84c68c4762d1a211d96b68f87655da2e1d98f68d8767bda261d86748e87611d22a1d8b348c876403a221d84048f0761b922c1d8f708d076569a241d8f888e0763e52281d8b898c0767c5a3c4c900ec7e4c7fdb085317f6cab046fdb09e313f6c778c77db16e115f6c2c4c67db0d1311f6c20441a213ded85698b7b65c9a35ed84f1897b63d9239ed86e48a7b63f26300c98f6c59e443db17ff1f76c7ffc5ddb0a2f1b76c5cbc4ddb17e71d76c20a451f12aed8b3c8cbb62ffe22ed8fff8f3b62d6a2ced86438d3b6174e24ed84eb8e3b6185e28ed84b78c3b63bbe20ed8fef8fdb6187e2f6d8f1f8ddb6149e276d844f8edb6183e2b6d868b8cdb62dc6236d864a8f5b610522c4496b6c20046adb0d7112b6c320c72db17ff14b6c2f2462db2e2d10b6c7ad47cdb0bb51736c33c46cdb1e831336ca6b474db0ce91536c2b4c64db16d31136c7b4c78db09d31636c278c68db1de31236c5f8c70db1fe31436c7acc60db17731036c7c2c7f5b1f1317d6c2e4c6f5b171113d6c7c44775b16e115d6c2784675b2c0111d6c5a747b5b17c116d6c79946b5b0bb112d6c7ac4735b0b950f224a6b6100231ad8bff886b66a5a3ead92668bab611d236ad856989ab62da63aad8f698aab613a632ad84f188ab63bc63cad8bf18b2b63fc634ad9600892b62ea638ad8f598a2b62ee630ad8f85882b63e263f2d85c98bcb62e22372d8f8889cb62f823b2d84f08acb63d62332d86d488cb62d3a3d2d84a88b4b63c8a1e649a96c20044a5b16e11c96c2d04525b1f111896c2594425b17131f16c778c2ee52e2d9c168d8b62dc2262d8f888e8b62e262a2d8f898c8b63bc6222d8bf18f0b62ee62c2d8f698d0b619d2242d8f948f132705b08011416c35c4605b0c831016c5ffc7f9b1fff17e6cad346f9b08f113e6c260c779b0b8315e6c9334679b08e911e6c2b4c7b9b1ed316e6c274c6b9b09e312e6c5f8c739b1fe314e6c2c2c639b088b10e6cb0047d9b1f131766c32cc6d9b1e4b1366c2e4c759b17111566cabd4659b17c11166c358c799b0a5d1666c2ec4699b0bfd043649336100238cd8b348a336150230cd9600883362bc63f4d84f18bd363bc6374d858989d361a263b4d840885c42569b080119a6c35c4469b2e4d1ea6c23a45a9b16691aa6c2a044a9b2ac11ca6c7b8c529b080918a6c278c429b1ee11f26c2c4c3e212e4d86b88d93615a6264d8f698e93613c62a4d8bf18c9363f26224d8f898c8e2789b08011626c320c689b17ff1226c5b84709b0b411426c7c44609b0b131026c5c4c7f1b09e317c6c778c6f1b167313c6c7c2c771b17a515c6c3594671b096511c6c208c2d393d8d84008b636636a358d8589896362e26398d8f898a6361126318d84f1886363bc63e8d8bf18ba363fc6368d8f7189a363f263a8d8b398aa361416328d854988a362ea63c8d8fe98b2362ee6348d86c9892363da6388d85598a2361296308d86748823611d23f0d99aa8bc3651aa370d854089c363f823b0d86108ac3656ea330d97fa88c365a1a3d0d85e488bd25a1b16791a86c5ffc4a1b1fff1c86cc034521b0dc91886c7b84421b3ef51f06c2e1c5c1b16671b06c7f5c4c1b08ef1d06c7afc541b173f1906c7c5c441b1e1f1e06c253c581b27251a06c5b8c481b0c951c06c7b64501b08b51d044c0361ae2200d90808ffd651f2080897fac35c46feb167913fac7ffc77eb1ec915fac8bd467eb39f511facfbd47beb1ee116fac20246beb0a2f12fac20a42fcd39f58b3c8a7d63ffe31f58b9f887d610521f169f7ac32345deb0c4d1b7ac5e944deb1dcd1d7ac5f341ac92af586b88cbd661ea0c82917ac35c479eb0c83167ac7ac469eb0bb1127acd9d471eb3f75147ac202461eb1fd9107ac20e43bf13f7586b88bdd63dc237758f4489dd618a23b759fda836a256eb0d7119bac323446eb0c831ebac27845aeb08a91abac31344aeb0c1d1cbac587452eb1e1d18bac310c42eb0b651f3ac2fa45ceb098904044d9d61ae2267586468e9d619062a75847c8c9d64f6a227584048f1d63dc22c758f448d1d618a224759fda8e1d6189a287586d48c1d6183a20758f0e82fa27f6b0c8d17dac7a346f6b1dcd1b6c49ed61ae23bb586418aed62ffe33b58fff88ed63c5e3db584788b6d6130635b585c1896d6611239b585688a6d62baa) (ReplayFast.packedGroup 6 0xd7719e9c77dc47a70d371ee9c579c5ba709e11ae9c2f244ba71f111ce9c2c4c53a7171318e9c278c43a71de31f69c7b8c5da71dd31b69c584c4da71fd31d69c2ba455a72f531969c7a9445a70b851e69c2b0459a730931a69c590449a709451c69c2f0451a70af71869c2a0441a71f291fa9c79442e812f5386008dd4e151a275386128ed4e104a2b539b408cd4e7dc623538b208f54e119a2d5386658d54e19ba255386608e54e1182295385758c54e3e3a215385168f94e17322e538ef48d94e2e521e769329c7a9474a73ee3066e4a94e1002325386468894e15063c5384428b14e150a345384938914e116e3853927c8a14e13c23053840b8814e17923f938f888be4e2e2637938ef189e4e2ee63b9386b28ae4e12ca33938f8e88e4e14ea3d93866e8b64e111a359384ae8964e2cb6399385e18a64e16960aba98c9c2a0c4327175b1f49c236c5d270b4b1b49c332c4d27165b1d49c7aec63c52a938efa82f0a65270a831149c7b7479271e5d1649c257469270bc31249cfe0c71270ccb0f5d4a24e11b217689849c3004412716791f89c2a345e2708651b89c9d144e2739411d89c5904562708cd1989c828c462709211e89c79745a271edd1a89ccd8c4a270b191c89c7e945227179d1889c2c6c42270b4b04ed4f84e191a2e1386418d84e183a26138b0e8e84e2cce2a13927c8c84e3e2e221385e48f04e3e222c138b898d04e3bc624138bb98e04e1aca281385c28c04e3d4a20138fe28337a7fc70a8317f1c786c6fc7091b13f1c2d2c77c70ccb15f1c2aec67c7095b18f148f8e15063de3841d8b78e2c7635e385a58978e159639e3855d8a78e1ab631e385e18878e3bea1f0c9f71c2a0c5dc7095d1b71c7f944dc70bc31d71c7c3455c72251055d4cb8e151a22e385418f38e2cb62ce386ad8d38e169624e385658e38e113628e38bad8c38e157620e38b1d8fd8e3c2a2f6390e08dd8e119a27638efa8ed8e19ba2b638f4e82f0a66c70a8311b1c58547ac7089b16b1c326c6ac70b4b12b1c7d2c72c7165b14b1c20ec62c71f5b10b1c5aec7cc7088d1731c7c346cc721c11331c77d469013a6385898a98e2e26326384f18898e3bc63c638b398b18e2ee635829a31c2d6448c717290bb44e18e16e2286385418c18e4b46206385a58fe8e2cb62fa384468de8e3e1a27a38efa8ee8e7b462ba38fa58ce8e2d5623a38b5d8b1027b470a1116d1c20ac6b470c9b18d14968e142239a38fe58a68e113631a386088585243470b711f51c25c45d471e711b51c2e244d473c511d51c223455471e5b1951c7d2c103522a385b88f28e10ca2ca386448d28e155624a385a58e28e2f3628a38b2d8c28e11ea088c9051c2a347e4721c11791c23346e471e5d066e49c8e3c163b2385408ac8e182608129991c2dc446470a831e91c5dd45a470b751a91c32244a470bc31c91c36ac52471ecb04dd4c48e3dea21238fe2828527c4709630b214b88e3d560c889b11c278c2d15262384f1824ca74473585168e4a88e15a63223999c8ae7244471df51e11c2574584725dd060a4d08e16e2242385418e08e107628238b1d8c08e1696202385658ff0e15562fc3855d8df0e1ab62a4093e1c219477870a1115e1c578467871fa90ff448f0e6b863dc38b6e8b70e10c60d5c9ae1c30044b870b711ce1c59e453870a8318e1c2194438709231f61c2f0c5d87179d1b61c318c4d8717f51d61c27d4558724b91961c322445871ed91e61c2014598715d91a61c2e24498717891c61c7fa4518726491861c7ea44187168105584fd0e151a2f4384658dd0e12362743846d8ed0e5a822b4390e08cd0e1b4a234385d28f50e3dba2d4384ee8d50e2cda25438b168233272870b7114a1c59e46287083b10a1c28ec7c870b4b1721c332c6c870d4b1321c2aac74873f151521cb50464871ed91121c5764788738431621c302468870b891221ccb244c91384385b88a10e74523043866483222408717e316c24fe0e151a2f83848d8de0e11b6278390e08ee0e119a2b8384ee8ce0e4b0623838b168f60e3e1a2d838ff287a926b0717a504b24960e150639838b2d8a60e1ab6318385a58860e15963e83855d8ba0e2c76368385e189a0e3d3a09dc9d41c300455070b711941cc80c450737031e41c8c0c590720831a41c2904490717091c41c7c24510717871841c791c45f920839d818fc0e3e0a2f0384b78a80a6e0709571381c275c54053b0391818ac0e5a06330397018ca72460709271e81c2e9c54052d0393018d40e5c06250390818e40e673a29038fb78c40e3fbe2a029081c227c7c070baf15014b80e3dde36038f1f8a80a4c070ccf1d01c30bc54070d191ffe4c80e2cf22203858c8f00e2c0a2c0386e38d00e11f6240385bb8e00e101e280385fb8c00e172e20038fbb88a627ffb080f1efe4bff6199637fd84ad89ff63e1a3bfd8f7a8277a57fb164319fec59f447fb1e6304014f7f6487a2dfd85cb8d7f617ee25fd86e38e7f65dfa29fd8b308c7f62bf621fd8bfd8fbf6673a1606977ec2dc46dfb283d137ec228475fb1f77157ecb3f465fb1709117ec781c79fb08fb19ce4b3f6100234fd85b8893f67f1238fd84468a3f63e1a30fd853a883f619ea3f7d961e8bdf62b9e377d8b4f89df61b3e3b7d84e78adf62eae337d8f9388df615423d7d84d08b5f61502357d8f71895f62bc6397d85f18a5f613c6317d8ef1885f62fc63e7d85b98b9f61096367d8b25899f618a63a7d84b98a9f62f16327d8bd2889f66b7a3c7d9f8a8b1f61996347d8f55891f65642387d85f68a1f64382307d8bad881f619b63fbd920c8bef6169637bd8f6589ef65fd23bbd85958aef63fd633bd8f0d88ef62d963dbd86448b6f678a209709adec35c44b7b0b711cdec59e4537b1ed918dec2f64437b15d91f5ec313c5d7b179f1b5ec5c3c4d7b2f3d1d5ec332c557b091b195ec236c457b21c11e5ec2e94597b0b851a5ec2594497b1ee11c5ec2024517b0c49185eccb24417b343d1f9ec2e2450912f3d86418dcf61506273d851d8ecf63d762b3d909e8ccf62dba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9713ad4dd6e14c20ba493adc371c5ab53b5b85418ad6e2cb6335b841d88d6e111a3d5b8491827725ab70c011aadc2dc44ab716791cadc2a3452b717ff18adc9d1442b739411f2dcd08c5cb722cb1b2dcadac4cb70d6d1d2dc870454b735b3192dc21fc44b709671e2dc5cbc58b70c3f1a2dc7afc48b70a7f1c2dc336450b72e9b182dcfe2c40b73c9b1fcdc31dc5f370ae11bcdc946c4f3709b91dcdc30945737082519cdc5904473708cd1ecdc5ea45b370b9d1acdc58644b37096b1ccdc35ac53370b4b18cdc7d2c43370aab1f4dc796c61952e9b84008da6e1ae2269b84e48ea6e1b922a9b95598ca6e1012229b85008807279370d71164dcfe2c69371f11124dc2c4c71371713144dc7c4c6137341b104dc278c7e371de3178dc5f8c6e371771138dc59cc76370a0b158dc5dcc66371ed3118dce88c7a3708e9168dc33a46a370a691f7a4946e151a391b8bff8a46e2dc2311b8f708846e13c23e1b95598b86e6836361b8b888986e4bd63a1b864b8a86e5a82321b84d28886e185a3c1b84668b06e18da336a9a0dc320c48370b131c0dc5c4c50370893180dced74403709e31ff5c778c5fd71fe31bf5c7e4c4fd70b8b1df5c5ccc57d70ab319f5c840447d716431ef5c2ae45bd71e631af5c7ee43bf125eb93998e7ae100229eb86b88c7ae190621eb86498fbae3d262eeb85698dbae116626eb84748ebae19d22aeb8fe08cbae404222eb95608f3ae17c62ceb90808d3ae2fc624eb85248e3ae129228eb8bc58c3ae176220eb8f588fdae2c862f6b8aea8ddae3cc6276b85688edae15321df895b5cf92c6e89336b9e998b12a46d70acd06744f5ae2ffe2d6b86148d5ae198e256b841b8e5ae4e8a296b9a118c5ae43823e4a90b5c59e47cd70c051735c58146cd70b971335c365c74d70dc71535c200464d70d711135c59e478d727451635ce50468d734231235c8b2c70d73acb1435ceecc60d72d411035cdd147f570b1917d5cb0cc6f572bab13d5cf84c775709e10fdb4aeae1ae233ab864688eae19063dab91958b6ae3d6a35ab85da896ae2c7e39ab86db8a6ae1a2e31ab84f0886ae17923eab846c8baae3e2236ab9fc589aae16263aab8b898aaae13c632ab8ef188aae14163cab8bb98b2ae12ca34ab85b2892ae170a38ab8f668a2ae3e3a30ab8f52882ae189a3f2b90518bcae6d02372b8bb689cae19963b2b869f8acae3e76332b865e8220a46570c011e95c32345a570a8d1a95c7fdc4a570d371c95c579c525709e11895c2f24425708d91f15c7c445c573f8b1b15c2c4c4c5717131d15c278c54571de31915c59cc44570a0b1e15c5dcc585717a51a15cd72c48571ea51c15c3094505708251815cda04405716411fe5c23345f970ccb1be5c33044f970ccd1de5c7a74579716db19e5c31344797172d1ee5c5db45b970cbd06074d72e151a25cb85c28e72e74c629cb86b28c72e14ea21cb8f8e8fb2e111a2ecb90518db2e3cb626cb84968c52a759717ff1565c87042fed32cb95118bf6245970b711e65c786c5997091b1a65c2d2c49970ccb1c65c2aac5197095b1865c223441971f0d1fa5c7dd462152f4b86008dd2e10ca274b8b2d8ed2e12b62b4b85a58cd2e1996234b858d8f52e11362d4b848d8d52e3f4a254b8b0a8e52e7766294b84908e18a62971f4b10a5c36ec2e453e4b85468b92e3dba364b84ee8992e3cba3a4b8f4e8233254971f7b1925c203c7c15224b85c982ec278971f130b884b12e10ca344b8f868912e2cb6384b85a58a12e1636304b844d8812e3f4a0c149fc5c27845f171f111bc5c7c4c4f1717e31dc5c7b4c57170ce919c5c22a447171f2918594f62e3dc62d8b8fc98d62e1502258b85f08202273170c0114c5cba2c63170ba510c5c37047d171ec10ff44ba2e1802368b866089a2e3e821fe89d45c31ac551716eb1945c25a414b1228b86008f22e10ca2c8b841d8d22e1476248b85a58e22e1996288b86a58c22e1636208b844d8fc2e12362f0b8fd28dc2e2c2a270b86d28ec2e3d4a2b0b84908cc2e158216409185c2f8c15013d0b8f9e8b42e12a2350b8bd88942e18aa390b84c98a42e3bc61ef29885c2fd41911210b8490859027c1723e31705cff8c6c1731931305c2e5c54153a0b9d4187b9a54170a8d1905c96cc441708a11e05cffcc581721c11a05c2e9448170da51c05c209450173ee31805c23344017162d066e4ffce191a2ff385468dfce2ffe27f384328efce10fe2bf384b38cfce1ace23f3841b8f7ce2e5e2df385778d7ce187e25f38f5f8e7ce728229f39dd98c7ce1ada21f39ad98fbce14fe2ef385d08dbce154226f384d08ebce19b22af3864b8cbce404222f38f718f3ce17c62cf384098d3ce13c624f38bf18e3ce182628f384858c3ce2d1620f38bc58fdce3c162f7396998ddce134a277385c28edce185a2b7384668cdce3e5a237386368f5ce189a2d7396398d5ce6ce6257385a58e5ce165629738bcd8c5ce2cb6217390d18f9ce12e22e7393ac822326ce70a831339c219474e70b1b1539c226c64e70abb1139c7e9478e72a93060a4b1ce2cf234738641891ce2ffe38738aec8a1ce3db230738b47881ce1a9e3fb385548bece2e7a37b38fe689ece113a2bfc9dd9c300457670a8d19d9c2e9447670da51ed9c30945b67082515c04d6ce73660a8c92d9c94cc6e8939b38af68a6ce2fda08cc98d9c200443670c831f59c5ffc5d6716e11b59c2d044d6716a91d59c7ca457192ab384e48cace1b9222b395118f2ce74462cb390808d2ce11d224b386348ab027167095b1459c332c3e5530b38646882ce16263f339f8e8bcce189a373384f18282a4e6709e31d99c7b8c56671f931999c808446670be110804f4ce3dea16de9699c5ffc6a671fc50b6f494ce2cf2393390e08a4ce65263133858c884ce180a3e338b028b8ce54a6363386e3898ce10023a3386b88a8ce72823233927c888ce48823c339be98b0ce192234338548890ce168e38338b638a0ce17923033846c880ce13c23fd38f888bf4e6fb21eb09be9c20044fa70c011de9c365c57a7) (ReplayFast.packedGroup 6 0x3b5d11cbc27847b2f0b150f884b65e12a23597988b8965e532e39978bd08da5a532f09af18cbc355c432f0b271f4bc2adc5d2f09e1110b4da5e1002269786b88ea5e162a2a978bc28ca5e13aa22978bd88f25e3d262c9784c98d25e1b26249785c98e25e13c628978ef18c25e2fc620978ff18fc5e3de62f178f898dc5e18e62717842a8ec5e18aa2b178f888cc5e2e2223178f928f45e3d222d178f3a8d45e2dc2251784f08e45e1042291784cb8b002622f0b7b108bc301c7c2f0ba1170bc5ca46c2f0d39130bc2754742f17b1150bc2664642f305904c94885e181e3c178aea8b05e174234178bd88905e3d26381786c98a05e1726301784f18805e2fc63fe78ff18bf9e3dc637e7850589f9e3e263be784e98af9e3e2233e7858a88f9e3c3e3de7858f8b79e4d8e30889af3cab9c4bcf0b9713b34e79e16e229e78b3c8c79e150621e786828fb9e2f922ee78fe48db9e13ba26e786448eb9e2c4625229573c59e465cf095d1173c77d479cf1edd1673c343469cf16051273c2c6471cf1e5b1473c256c61cf1f4b1073c332c7ecf15db17b3c7cec6ecf3ac7044149d9e16e23b678b3c8ad9e58ce336798b388d9e111a3d678f028b59e2f9235678fe48959e1106396786448a59e52a20b3a98b3c59e442cf0a831f33c596c5ccf095b1b33c2d2c4ccf0ccb1d33c2aec54cf1f3b1933c2f0c44cf08831e33c58147c952c678b3c8d19e151a246785418e19e574e286786828c19e111a20678b2d8fe9e16962fa7855d8de9e178627a78b118ee9e197a2f2295d3c2a34674f1edd11d3c27747b4f3e4b16d3c28b4780d35a78b3c8969e2cb639a784ad8a69e169631a786658869e15763ea78f9d8ba9e5cf636a78b028220a4d4f0b751d53c59e4554f0a831953ccc8c454f0bc31e53c5f24594f0bf51d714d29e44a21f0c9253c596c714f1e5b1453c2d2c614f1f4b1053c2a6c7e4f099b112c4bc9e169608ea9b93c30044e4f0a8d1d93c5a14564f1e851993c201c464f0daf1e93c35bc5a4f17af1a93cf61c3d4925278fa585cea724f0b711493c59e4624f0a8d1093caa1c7c4f39871713c23346c4f22271313c3414744f17c91513cb9ec644f392306444889e16e23c278b3c8b09e111a34278b2d8909e4b06382785a58a09e2ff2302785558809e2f563fc786448bf1e17ea16c89be3c7ce44f8f0a511de3c79d4578f17b119e3c3624478f09931ee3c778c12a52dc78418878826b8f0a8d12e3c2aec738f1ebb14e3c2d2c638f0ccb10e3c2cec7d8f08db1763c220c6d8f09bd046649b1e71120c8c9d63c2a34558f0a831963c2194458f1e431e63c2574598f0cdd1a63c28b42f3924c785d087ac2718f16791463c5ffc618f16e31063c2b8c14fd3f478fff8bd1e568e37478b8b89d1e2c3e3b47855a85afa568f3d4719a3c22d4468f1f350f4b4f51e142e2d47865a87c7a6a8f17ff12a3cc51c728f0d1f14a3c22542fdd31478bff8851e192a3e478b8a8267a5c8f08a906264d91e193a17e89323c327418993a4784008a91e13423247855082a02448f0a831e23c2194588f09230bce4d11e150624478b2d8e11e107628479dad8c11e3e1a20478f6e8fe1e10c62f8786ae8de1e178627878bed8ee1e3e9616ba95c3c798c7c453387847288e1e1a3228869ec3c2dc45b0f16791ac3c786c4b0f2c871e3d4e61e16e229879f43859e2630f0d9d10c3c2674780d3e87846d8ba1e4e8a3687866589a1e2f923a878fe48b88a550f0b711943c59e4450f083b1e43cd08c590f0b4b1a43c5f24490f1fc91c43c2aac1911288784fb8c21e16ee37069043c32741ac93f07853a82d925e0f0c110f0a4dc1e2cf22707993d8ec1e1a0a2b078be48cc1e105223078fe48f41e1b8e35fa9683c786c6a0f37fb048d4941e151a390785418a41e104a310784668841e7de23e078bad8b81e16963607841d8981e3dba3a0784ee8a81e3fca3207849183432440f092d0f524f01e151a2c0785418d01e12ba24078f2e8e01e1786280784668c01e3d76200786658236a7ff709cb17fdc572c6ff70b4b13fdc332c77f7175b15fdc2aec67f70a3b173d48fee17863dfb847a8b7ee3bea0d0c9afdc2dc44bf70c891cfdc2aac53f716ab18fdc7aac43f70dab1f7dc2d2c5df71f4b1b7dc332c4df71ecb1d7dc272c55f71e1b197dc20ec45f70b9b1e7dc236c59f709bb1a7dce3ec49f70b971dbd4e3ee180228fb85468c3ee142220fb8b428fdee3d0a2f7b86c08ddee3f02277b85308269276f73d7b1ba24adee165a337b8b2088dee184a1ea49ebdc2a345af70a831abdceb444af72e7b1cbdc20f452f70c3d18bdc277c42f71ef51f3dc7f143ea92e7b85418d9ee4382267b8f6e8e9ee7c962a7b84ae82f0a64f70bf7113dc7ddc58f53c7b91658ff8a58f70a831a3dc5ffc48f72a4b1c3dc250c50f717c3183dce4ec40f708a11fddcfaec5f770d671bddc30dc4f7727451dddce504577722cb19ddceecc477717ff1eddc86ec5b7735331addc2a344b7709a51cddcb12c53770c2d18ddc31b4119921bb8bff8f4ca7d7720bb175dcbcec6d772cbb135dcaaec757722cb12204aaee180232bb85b888aee13223cbb86c88d4ea59771f2b1a5dc22ac49770ccb1c5dc2b2c51773681185dc346c1b4920bb9b9d8fcee43822f3b85d08e82a6e770c01139dc2dc47677175b159dc9d1466770b4b119dc26447a770d91169dc2cac6a770a71129dc2e842e8d393b84008a4ee2cf2313b8646884ee2ffe3e3b8fbd8b8ee41b6363b8442898ee150a3a3b84938a8ee12ae323b8577888ee4e8a3c3b9ca08b0ee6846343b9165890ee4382383b9f258a0ee7766303b8602880ee16323fdb96a08bf6e116e37db840b89f6e13c23bdb846c8af6e179233db8f8888f6e2e263ddb8f898b76e3bc635db8bf18976e2ee639db86c98a76e1aca31db84b28876e3e3a3edb853a8bb6e414636db844689b6e3cb63adb8fa58ab6e1b7632db8b9188b6e177a3cdb865e8b36e2f7a34db8fd78936e3bde38db84878a36e2baa30db84a885ec241b7216b1fadcf5ac5eb7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa83124fcbc7c713f1f75144fc2e24613f0bc3104fc2e647e3f2f27055d4bc7e16e2371f864489c7e15563b1f85a58ac7e1856331f847588c7e17a20b989e8fc2cec5a3f173b1a8fc2d2c4a3f1f4b1c8fc2aac523f089b188fc2aec423f0adb1f0fc36ec445d2e1f85b88d87e1506261f866c8e87e16b22a1f846c8c87e3d2e221f8ef38f07e11062c1f9ae38d07e1676241f85e18e07e1696281f8fba8e21a603f0c01100fc2dc47fdf167917f7c2a346fdf0a8313f7c337477df1edd15f7c7c7467df092311f7c78647bdf17f916f7c30146bdf0b1912f7c2f0c73df22a314f7c2aec63df16bb10f7c7aec7ddf0b891777c2d2c6ddf1f4b1377c332c75df08eb1577c276c65df0b3b1177c24ac79df0a6b1677c7bac69df1f6b1277c891c71df08831477c293461df2dcf1077c58b47edf0b9917b7c7a946edf089913b7c2c8476df164115b7c22c466df096911b7c79047adf0c5916b7c85bc6adf0ce712b7c251c72df167714b7c363c62df0b591d37485be19b23e6f8f878b9be160e366f84db899be2d4e3a6f84f08a9be1a72326f8400889be191a3c6f8b948b1be2fd2346f8be9891be3fa6386f84f18a1be3bc6306f8f71881be2da63faf8bb48bebe3c5237af9dd789ebe18de0a809dd7c31a412ed2baf86008cebe16e223af8b3c8f6be151a2daf85418d6be10ca25af85088e6be2cb629af8f2d8c6be6b4e21af85a58fabe3e962eaf8fe58dabe155626af86358eabe2ed62aaf8b758cabe163622af844d8f2be12762caf855d8d2be177624af86758e2be15b628af86dd8c2be3f4a20af973d8fcbe2ff22f2f86028dcbe445e272f866e8ecbe4f1e2b2f84908ccbe1822232f8fa48f4be2c822d2f85fa8d4be1982252f84608e4be5896292f85cc8c4be3f8a212f84128f8be11322e2f84668d8be12d2262f862c8e8be3d3a2a2f8f7e8c8be14c60bc29117c3004785f0b711617c2a34685f0a831217c2574705f1e5d1417c7d74605f0bc31017c23347f9f398f17e7c7dd46f9f0c8913e7c2fd4779f2dcf15e7c5cb4679f16a511e7c35147b9f210b050a4b73e180235cf85468973e19822b7a9ce7c59e4539f0a8318e7cc33c439f165b1f67c796c5d9f0b4b1b67c7d2c4d9f0abb1d67c36ec559f2e7b1967c3014459f0b191e67ca33c599f095d1a67c7d74499f0bc31c67c9a9c2e4528cf97a783372619f088d1067c7c347e9f1df513534bd3e1802374f854689d3e10ca3b4f8b2d8ad3e3cb6334f95c788d3e16963d4f8fa58b53e16ea354f854d8953e1336394f8aed8a53e2f3a314f9b398853e2c5a3e4f85908b93e3f8a364f8b208993e3d2a3a4f846083552549f0b711927c59e4449f0a8d1e27c2a0c589f3e4b1a27c2334489f0bc31c27c960c509f09bb1827c2234409f1ecb1fc7c5f245f1f1fc91bc7c36ac1911278f8b0a8ee3e104a32e295c7cf63c671f0bf511c7cd63c58953d8f92208b63e5e96358f8fe28963e2d4a24a69cc7c2a0c531f0cdd18c7c5c8c54f5218f93638fa3e5fb230b29747c30046d1f16791347c2a34751f0a831547c2194651f0a111147c58f4791f0b971647cae9c691f1e191247c3414711f17f91447c3014611f16051047c2c647e1f088d1787c596c6e1f1e5b1387c256c761f0b4b1587c7d2c661f0ccb1187c78ac7a1f0aab1687c5dac6a1f0a1b1287c2c6c721f089b1487c24ec621f0abb1087c28ac7c1f0bab1707c576c6c1f15cb1307c7cac741f1fa51507ceb1c641f0bc31107c588c781f0cdd1607c7974681f08cd1207c3334701f17bd1407c2ef4601f092d1007c22647fef31f717fbc93e46fef244113fbc7a9477ef0c2515fbc298467ef081511fbc7f147bef1f4116fbc23046bef16fd12fbc212473ef3a8b14fbc32c4724d31f792db887de15123ef78f3b8bbde16b236f7847b89bde10023af786b88abde162a32f797bb88bde3cc23cf784b08b3de1ac234f785bd893de3f4238f78b948a3de1a7230f78688883de2bd23f779dec85c4a5eef08011bbbc35c44eef0c8d1dbbc320c56ef1fa119bbcbcdc46ef0af11ebbc7bc45aef09f11abbc27244aef2db71cbbc2c4c52ef171318bbc7c4c42ef09e31f3bc778c5cef17e31b3bc282c4cef1fd31d3bc58cc54ef1ed3193bceedc44ef09e11e3bc34e458ef17291a3bc5fa448ef34631c3bc8f6450ef1699183bc307440ef1e291fdbc5bb45f6f1f6d1bdbc5f744f6f1def06264eede116e2bb7853b8cede132e23b78fdb8f6de76ba167696dbc7c446b6f09e11392496de16e239b786448a6de189231b785fa886de4aae3eb7995b8bade3d2e36b78ef389ade142e3ab7863d8aade3eb238b6995bc3004456f24b71e5bc59c4596f1e711a5bc23042fa124b7985b82dc2716f0b15145bc7e845e6d30b78fa4882de12623f3785988bb625e6f25d71b9bcdf5c4e6f35371d9bc235c566f1faf199bc597c466f0b5f1e9bc257c5a6f2c570f5b4d4de4e4a253786b88e4de1906293784f08c4de1a7221378b948f8de3e222e3785898d8de2e2626378f898e8de13c62a378ef18c8de2fc622378fc98f0de3fa62c378b198d0de3da624378af48e0de1332283786748c0de1872203785a88ff5e2dda2fd7869f820226faf080113ebc35c477af0c9115ebc5a4467af16c711ebc27847baf0d3916ebc7c446baf28590f4c4975e1b9239d78afc8a75e5dae31d78b638875e19ce3ed793ab8329a5daf3cd71b6bc773c4daf0b5f1d6bc217c55af1eb7196bc5bb445af09e111ec4f35e1ae22cd78bc28d35e56ae24d786db8e35e2e6e28d78b3b8c35e2dda20d784048fd5e3daa2f5785528dd5e72721f9293abc5ca446ad3b5785d68313256af172919abc303c46af16ed1eabc7b545aaf0ce91aabcde643c05255785e48e55e68ae29578f478c55e178e21578bcb8f95e121e2e57859b8d95e19f6265785478e95e161e2a5786c78c95e17422257846c8f15e162a2c578b768fe2a68af1759122bcb65c70af08d7142bc329c60af1faf102bc597c7f2f090717cbc2d7c6f2f095f13cbc7adc772f1fef15cbc2e84672f) (ReplayFast.packedGroup 6 0x7821862996086102668218404920861502702184e49408617c21710b010c200480430d713fe0c3234bf831fff37e0d65049f8354013be0d0204af8309c933e0c5c448f8309493de0c2f84b7830d4935e0c292497830a8139e0c7b8ca78315e331e0c2f8c878309e33ee0c778cbb8317e336e0c7a4c9b830b533ae0c2b4cab8308b332e0c5ecc8b8309f33ce0c36ccb383164b34e0c5e2c938308e938e0c33a4a383508130e0da80483830b293f60c3134bd830da93760c7cb49d831fad3b60c29a4ad830dad3360c5eb48d83389d3d60c2294b5830ca53560c598c95830b853960c5e14a58316d53160c5f5485831eb13e60c7e44b98343813660d530499830cf73a60c2254990154c1867b99306172e44c18fbb9e306d18258c19d689a502d1830a8d2460c2a0ce183083b2860c30ecc183163b2060c2d2cfe831f4b2fa0c2b2cde83175b27a0c35acee83099b2ba0c356cce834c8123a0c23ecf68352812da0d7504d683634125a0c2474e683171d29a0c306410ed6341854690d06119a7d41a6a08aa1aba830b7136a0daa0415054d4186009d50616e255418bc89950615ce454185539e5063d7a0d54aca0c8764191969418400925061ae271418646945063ffe6141aa009050613927e41a040979062e226e4184a49390617c2764186a495906149266418540919063dc67a418af19690617c66a4184f1929063bc672418bf1949063d26624185a99090615a67c418459971062f666c4184f9931061b6674418b25951062f16644184749110619d27841b5009610616526841a84092106189a70418f96941063f5a6041853490106114a7f81865297e06170a6f818bc293e062daa77818bea95e063d6267818fc891e0687027b81b9c0833dab7031fc906445ae06133a4b818ef682772e703460129c0c2e5cc7031f7738c050e062cf27d8185469760615066d818fee93606107a7581861e956062e9e65818f3f916061abe798186aa9660613b2698184cd926064a4e1702b8c0c2dc4a3030a8330c0dcc0483033ef13f40c5d6cbd031f5b3740c2d2c9d031f4b3b40c25acad030b9b3340d32048d0308fb3d40d4a04b5035c813540c28e495031e393940c7fa43e6d528185b898a06150642818bda9f2063f6a0d0cae40dd204d9030ae71cc3532063ffe15f6ba40c3004a9030b713240ce61c89030d913c40c5e44b1031ea73440c7f1c91031ef53840c33f419a950818646982062d1a4c00a040c2004fe030b132f80c7c4cde0330b32780c278cee0317e32b80c7e14ce031ee32380c7b4cf60308732d80c2294d6030a812580c588411d17301840094c061ae26301864690c06151a7d0184a49740617c26d0186a493406150275018f71954062bc6650185f19140613c679018ef1964062fc6690185a99240615a671018459944062f66610186d9904062c967e018bc59780611d26e01867493806d4027601a30095806119a66018f969b0028c03207f3d00c2774b4031ded06075a806191a4a019b6f9c806b80252018b46988061b5a42018bd69f006713a0da8ae00c3234d8030c4d2600c7e14e80317c50452550061002640186b891006191a7801951196006101268018474920063f267001900e9400613c660018b10900062cd23fff8bd98b2e25fff178505524dffe191a27ff90ec8c7fa77ff0d7115ffc282c67ff160b11ffc278c7bff17e316ffc2c4c6bff0c5312ffc7c4473ff09c914ffc3724101131ff977f887fe13923eff86e48d3fa5dff1f111b7fc2c4c4dff17131d7fc278c55ff1de3197fc59cc45ff0a0b1e7fc5dcc59ff17a51dbf4d3fe100224ff86b88e3fe544628ff84048c3fe11d220ff8fc98fdfe403a2f7f84f18ddfe3f82277f85898344276ff0c8d15bfc7c4466ff3f8b11bfc2c4c7aff171316bfc7c4c6aff09e312bfc778c72ff17e314bfc7b8c62ff167310bfc5d4c7cff1f0b173fc7b4c6cff0ce9133fcc22474ff3ef5153fcc6cc64ff168d06d4489fe3dba3c7f84ee8b1fe12ba347f8f2e891fe3e3a387f9f838a93a50ff1eed183fc77b41199207f84ce834da7f7f0c8d17dfc2db46f7f08ed062649efe2cf23bbf9adf8aefe2c0a33bf847b88efe43823dbf9f258ca4a5b7f0d9d05e14d6fe47be25bf94df8e6fe6a7e20be94dfc59e4637f0a8d10dfc2a0c7d7f21c1175fce4fc6d7f2ba7135fcd79c757f3b3f155fc2c64657f1e23115fc7c34797f1df5165fc2f0c697f0abb125fc2d2c717f09db145fca0fc617f22471051482fe3e3e3f3f9b9f8bcfe767e3dde9b9fc2a344e7f082d1b9c4ecfe2cf22b3f85418ccfe574e233f9af38f4fe16322d3f8f11880fa6a7f15fd129fc23dc727f1679149fc2a34627f0a83109fc87047c7f2e8f171fcae9c6c7f1e23131fc2c64747f203f151fc7c34647f30cf111fc77d4787f0bc3161fc2aec687f0b4b121fc78ec707f1fbd141fc28b4607f092d1329480fe15063fdf8b2d8bf7e3cb637df85a589f7e3e963bdf855d8af7e2bb633df9d6382f0a47bf3b5f047b4f77e4dbe1f0c96efc27043e8935df86468977e190639df8f018a77e2c0631df859e8877e127a3edf86268bb7e14fa16429b6fcae1c190526df8f7a8207a75bf1ee1156fc2ce465bf1e75116fc2d441b113cdf85e48a36a59bf1ded1b9c4d37e6bce24df84418e37e2e7628df8f9d8c37e3e9620df86658fd7e12b62f5f8f868dd7e3bea275f85fa8ee7a76bf167915afc2a3466bf24f911afc87047abf244116afc22846abf39cf12afcaebc72bf088d14afc7c3462bf0a7510afc77d47cbf1ef5172fc2fd46cbf301f132fc797474bf17e5152fc7f9464bf08cd112fc7a9478bf2dcf162fc2e1468bf162d122fc351470bf09dd142fc301460bf2e1f102fcf47c7f3f088317cfcb27c6f3f15df13cfcce7c3e1d3b9f85b88ae7e67460a8299cfc579c473f0bc91ecfc7e7c5b3f15d51e854d67e1002259f86b88e67e191a299f86418c67e2fd2219f8be98fa7e18662e9f84f18da7e1826269f8b398ea7e3ee62a9f8bb28ca7e150a229f85da8f27e2c3a17a4964fc2dc4693f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d2f68cf01cdda30a2d2768c2f0ceda308832b68c2aeccda30b4b059d51b46151a7ad1841d96b4614766ad185a592b46199672d18bad94b463e7662d1846690b463d7a0882be68c2a34b9a30ba53668c369499a309453a68c2094a9a325073268c233489a33c073c68cbd642eb558d1850892942d1a30c012468c2dc4e1a30a112868c2654c1a357512068c5c24fea31e812fa8c2e04dea30a0727a8c5c1ceea37a510f0355d4618026751854191d4610ca7b51850896d46fca26b51851392d463d9e73518ba194d463f9e63518ae790d463f8a7d518f7a97546d2a26d5185a5935463f967551858d9554611366551a8a8915463f4a79519891965462e420c10b4a8c219492a3179b38a8c596cff215151854d985461b3641518b4a82352fca30c012f28c2844dca35f912728c2604eca317812b28c5c9ccca308a72328c7a9cf4a31fed2d28cb41cd4a33ffb2528c7f14e4a30a6106d254946151a6251850f90946a5027c518ff6971462cb66c5184ad931461ab6745185a595146199664518565911462eb678518f9d961462c7668518441921463e0670518f6e9414613ba605185169014614da08ccbfc8c23d41a195f91a3b09be4615564f918f559de4616965791866599e4610764791859d9ee4611b65b91966f9ae4615064b918f6e9ce46110653918f8198e46174639e6a1c8c229c8ec17d9186b8976461a326d91846c93646176275918f49956461b26659184f1916462fc679918fc9966463e2669918f88926462e2271918f70946463fc20808b0c8c2a3483230a833f48dae04bd2308cd3748cdce49d231edd3b48c2774ad23165d16df59a461a327090a348c2fbcf5230a35053756a463cfe6a91851a8277a9523171f3948c7cd43cfd5291864698a46190642918bff9f24612ca5c9186b29b2462cea4c91860e9d2463b9a169caa48c3454c9231fe1048851246d12278918f8f96246126a0b5eb448c7cd491230d350ff75c24686226710a848c5c4cc12364e12048c778cfe230953367057c4610026f1186b893c462dc277118f7089402ae230d9d050c59c46962247118f8f9ec46186a15dead88c2004d6233d8b06b852c463e6a61a0b988c5ffca6230d1f3188c7cd414fd43118bff9f446162a5d11ba889b44614fe4d11851a85b7aea2345112a88c5abcca230a350be751446e5c27911a9709644617926911b888924462f0a56e0b888d0444a2231e373088c28d415ad4111b7089f8462f7e5e11851a8337adc2308012708c35c4ec230c8d2b08dc044cc230c912308c2a44f4231e912d08c2d9cd4230ce72508c26c4e4230d352908c7a4cc42309932108c2e4cf8230ca72e08c278cd8231de32608c7f8ce8230a0b2a08c7bccc8230c732208c2154f0230aa52c08c7c94d02316cd2408c2ab418997011adf09404615c260118b70900463dc27fe184f097f8684426fe1b57093f86afc256e0bbf0d1f84100157e1bdf099f86b6c21710a3f0d1a84c2417be1846c99382b7c3080135f0c323497c31f1139f0ceffca7c30b1331f0c5c4c87c31f133ef0c278cbbc31de336f0c5f8c9bc31ee33af0c59ccabc3161332f0c5dcc8bc308733cf0c2a94b3c31f2534f0c2ab493c36ae138f0c3134a3c30acd30f0c273483c30d653f70c5e94bdc316c53770c2a049dc317413b70c7944adc37ae13370c2d7c8dc308350aef5eb861a6a5ae1851a87e7ad5c3167f2570c28d43dbd72e18bd094b863d2e62e1851a8245a85c339ff06b85f386191a5ce19e4f8320ad9c31ee12670c79d4e9c30a5106c45538662460adeb270c200489c30d713c70c2c4cb1c31f133470c278c91c317e33870c7b8ca1c31f933070c364c81c308093fb0c2ec4bec317b137b0c20c49ec31e5105405dd866c461f92abb0c29442f616761843987c928ec30b713db0dfa842cf15b6184009ad86191a4b61aca09cd8682425361866c98d8616b24361846c9f586a4c25d61b0509e582dac3167926b0c7f9ceac308291f6a555863ffe6561a0d091586112a15f6bcb0c2a04b2c31ee334b0c578c92c309e338b0c778ca2c30b5330b0c2b4c82c317b33f30c27ccbcc30db33730d69849cc356613b30c5a342f895661864699986189a466186d49e9863f5a1f68ad30c7ffcd4c308a52530c3294e4c317850bea549861ae2626185f09098654467c618404971863f266c6184f19318616a674618bd99e282a8c34d210646591861002446186469e1864d8e586186749a18611d2486198599c1867e3a5061861098186179a5ba0a030c271418997fa1860097e862cb66fa184ad93e86169677a1866595e861a9667a18f9591e862c827ba184e8859c2b7430d7135d0d94849743171139d0c2024a7430b1331d0c7c4c874309e33ed0c5f8cbb430d5336d0c2a2c9b430b8b3ad0c7a2cab4336df32d0c200c8b43097d3cd0c7ee4b3430af50ba45a6863da649a195119c6862fc651a184e48f12ac3430a35040f50686994276a0bf50c5f24b7015ea18fff9ba861b5e4ea1864a85dbaed431fff2b50c57dccd430c95047b51a861ae27aa18f7196a8617c66aa184f192a862fc672a1858994a8618a662a1840490a8613927ca18ff085c42b9431fff3650cd51c153d4ca1aca09d286824254a1857c9928616b244a1b050833daf14308012c50c2084d1431fc12450c2294e1431f692850c7e141b5160a18400902861ae27f21864697c86ca426f21840493c863fc277218b8895c86162667218b8991c863e267b2184f196c863bc66b218bf192c863dc673218ba994c863da66321843990c8615027d218b6297486114a6d218fc293486189a752186d4954862cd21f68b290c20048a431f933c90c314cb24309e33490c5f8c92430b133890c2f8ca24317113090c5f841501412184009f8861ae25e2186469b886c0424e21a0409d886e44256218b88998861392462195119e88610125a2184749a8863f264a21a8008ab02e4430d712910c5f84c4431fe11d605088610027c2186b89708614166c218b05930863c16742184f1950862fc664218609910861626) (ReplayFast.packedGroup 6 0x1f612a64c2384c9930ce12264c21ecf193097b2c64c7fecd1930b872464c591ce1931e152864cfe2cc1930b5d2064c28642ef57f49860097d2610ca6f49850893d26730e7749844895d26198e6749861391d26124e7b498b3396d263ece6b4984c092d267f167349977f94d262bc26948b1a4c5f64869315fb3ea4c209cba930a5736a4c333c9a930d2f3aa4c2abcaa930d1932a4c23648a933f8b3ca4cbbfcb2930ae134a4c5b8492931ee138a4d0884c041514985bb98526151a414985419f92610ca5e49be249b92610764e49861d9d92614765649a36899926169646498fa59e92619965a498bad9a92615764a498fcd9c9263e76524984669892611064249865e88feaf89375d1054157126151a6c498b2d9312612b6744986ad9512616966449866591126159678498bad961263e7668498b1d92126ff1270498466941263bda6049844190126145a09dcbfc4c7bb4bf131e5d0f6e5be26146a4f8986069de263ebe5789854699e26fb1247898ef69ee263dda5b8984669ae2611b64b8986659ce263d5653898f5398e262e0e43898fe791d82fb131fcf2ec4c2a34db135c8926c4c7a9ceb1317072ac4d1d84cb130aab22c4d0624f3130b4b2cc4c20ecd3130b3b24c4c7b74e313165d28c4c29b4c31339e7058150626151a7e89854197a2615566e898b5593a263d56768985a595a263e966689866591a2610767a89859d96a262fb66a89846d92a263dba728984ee94a261aba6289846690a26145a7c8985d182c0ab9130c013644c219499130a113a44d4824a91317073244dfc248913083b3c44c2d2cb1131fcb3444c2aac91130b1b3844d1d84a1131fa53044c5e0481130c1125045fc2618025f0985b89bc2615064f098f6e9dc2612ba5709a48499c267c96470995d39ec2617865b09855d9ac262d764b0984dd9cc26169653098fa598c263d964309859d9f42614d65d098f759b4261a764d0986d59d4261606550984fe994268ec2450986c89e426172259098bc09a42612d20c58a484c3004e21308652884c2844c2131f5b2084c236cfc131f4b2f04c332cdc13082b2704c586cec130c9b2b04c7aaccc13171b2304d1d84f4131fa52d04c5e04d4130c11176c5282614367209844d8bb62a4130c013104c2dc484131e5d3e04c7b74b813083b3604c2d2c98131fcb3a04c2aaca8130b1b3204c226c881368093c04c7d84b0130ce10f0a5a0261802480984329c02614225009a3b0980263f4a40098bc08bc1affe31fa90b0c57fc618026ff185b893fc6ce2277f1a92895fc6ce6267f18ff691fc6d1e27bf18b8496fc63d026bf185c092fc6a7e273f1847295cc2a7e30a8d31f8c284487e359f13ef8c2934bbe35db136f8c7b749be30a6d3af8d9ac4abe31f0332f8c22ec8be30acb3cf8c772c14c159f185469a7c6142249f1ad789c7c6167651f18f9d987c6117641f185a59fbc619965ef185659bbc62eb64ef1851d9dbc63b9656f1868d99bc6119a46f184ee9ebc62c5a375aad78c2a34d5e30a832578c220ce5e31f032978df3c4c5e31edd2178df9c413b97cf18546973c610766cf1851d933c68da274f185a5953c6199664f1850d913c62eb678f1848d963c6eae208ccb478c300491e30b713878c2a34a1e357313078c239481e356b13fb8c2644bee30d9137b8c5e449ee30d093bb8c2604aee3178133b8de1c48ee359713db8c20ecb6e30a3b35b8d1b4496e30b4b39b8c332ca6e30a1b31b8c5d6c86e3091b3eb8c7cecbae308cd36b8c220c9ae31f033ab8c24b4aae30cbd32b8c7a948ae352b13cb8c2df43c49597185469a5c6150649718f6e9c5c613ba5171a738985c6110641718f819f9c6145a5e718b119b9c617463806a738c2a34ece30a832b38c2194cce30b3b2338c5cecf4e31f3b2d38c2d2cd4e31f4b2538c332ce4e3175b2938c2f6cc4e3099b2138c7e6cf8e3095b2e38c2334d8e31e9d2638c28b4e8e3162d2a38c3574c8e30d552238c218cff2178718546961c6149a6871aed8921c63dba707184ee941c62cba60718b36901c614da7fb18f8197ec616766fb18b9d93ec63e7677b185a595ec63e9667b1866591ec61b367bb1862d96ec62eb66bb1855d92ec62bb673b184ad94ec615aa63b1b0c890ec63fea7db1912383432bb630a8d36d8c2a0c9b6308653ad8c20ecab630c3b32d8c28ec8b630b4b3cd8c7d2cb3630ccb34d8c2aec9363081b38d8c246ca3631f3b30d8c220c83631f033f58c35f4bd631e6d3758c2f0c9d631ea53b58c2af4118956b185bb97e42cd630a8d2358c59b4f5630a6d2d58c3694d5631f032558c346ce5630acb045d54ac6151a62b1843290ac610767cb1861d972c614766cb18b1d932c6169674b18fa5952c6199664b18565912c618b678b18bad962c63f3668b1848d922c63e7670b186ad942c611ea60b18441902c63e067f31868697cc63fea6f318fbe93cc616aa7731910382332ae6368d12d9859cc63d9e47318b939ecc6140e5f90ad98d1f44d66363312598c7fb4e6631ecf2998c5c9cbf21633185b890cc615067d31a818974c63c726d318513934c63d9e75318ba1954c6179e65318ae7914c692627931a368964c63cba6931841288a2a926308653898c7b74a26309dd3098c7974826372313f18c2d2cbc630bcb3718c21ac9c63096b3b18c786cac6309db3318c2cec8c6308833d18c7af4b4630dbd3518c5e749463398b13e15c8c6180252318546988c61a964231854d9f0c62eb65c3184669b0c6128a4c318f5e9d0c6110654318b9d990c6117644318fa59e0c61596583184cd9a0c61a36483185d29c0c67c9e1ea4a818c3004c0630a112018d7e44ffa309812fe8c5e04dfa3172727e8c229cefa30aa72be8cb41ccfa33ffb26e851f4618027bd185b896f4614226bd18b8492f463d0273d185c094f46140e63d1868390f463c0e7dd19683977467ff66dd18ff69374614c27cd0bae8c2774aba371d132e8cf92c8ba316233ce8c5d6cb3a366d104415a7463cba49d1841285852e3a30a8d28e8c2a0cc3a31edd20e8c2774fda3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0329acc2cecc6b30b4b21acc2aacfab30d9b2eacd1d84dab30d9126acc5e44833175598bec955662bf6655984139156614ae79598667965663d9e6959869792566155e7159a6d487cdaa2b309f730acc2ddcacb1415986009f96610ca5e5985089b96614324e59840c9d9662d8215e0ab2cc3004ccb30b71232cd5e64f4b317612d2cc2384d4b37459252cc7c0ce4b30b3b292cc5cecc4b30b4b212cc7d2cf8b30abb2e2cc2eecd8b30d6b262cdfa64143174598fbe85c1aa8b31727322cc281c8ec1445985469e166155658598b559a1661b56485985a59c1663e9650598f659816610764059859d9fe662f765f9984dd9be663e064f99bf4c9de6614da0adcabccc2a34cf330a8323ccd9664f7330b4b2dccc20ecd7330b3b25ccc7c0ce7330a6d29ccc35f4c7331f7d21ccc2b74fb330d9d2eccc2f0cdb3309bb26ccc7b2ceb330dab2accc7a9c8ec1659986009166616e279998555966661b366999a3b0926661b2271998bc894666833261998fbe87a9a83330cd50f535fa6615065e998bae9ba661b3a4e9985e19da661afa0a62ab4cc7df43ebd6699860091a6616e27a99854696a66bfe26a99849292a66162a7299b7c494a66a452629985bb90a66d2327c998470972669a326c99a84c932663e5a7499852695266a1d26499ac4c91266a5027899a44c8596ab13374e9344cc20ec91330b4b384cc59ac2dd15099860098266151a409984329fc6614225f19aad49bc669e524f19b0d49dc66d702571984ce99c66a5024719861d9ec6614765b19a3b49ac663e964b1986659cc66130253198be598c661ad643198f9d9f4662bc25d198b0c9b4661a5a0882a68cc2a34ea331ded2a8cc7bb4ca3308cd228cc236cf2330ccb2c8cc79ac2dd16919847d90fa292334da90bbd5c466151a511985419846610ca411984669f8662eb65e1985a59b86613b64e19859d9d8662f3a56198b118220acc330a8d230cc2a0cf4335fe92d0cd1064d4336b81250cc7b74e43309dd290cc2334c4330d9d210cc5d6cf83308db2e0cc2d2cd8330ccb260cc2cece8331ebb2a0cc7c0cc8330ba305e151066151a7819841d960661876681985a5920663e9670198bad940661ad660198466900663fd27fe98f1682862bfd30a8337f4dd3a49fd3083b3bf4c30ecafd30a3b33f4c2d2c8fd31f4b3df4c332cb7d30abb35f4c35ac97d31f3b39f4c2864a7d31f0331f4c367499d143e985469f7a6ff525de98f969b7a6149a4de98f769d7a6a1d255e9a8f4997a6a50245e984ad9e7a61ab659e986659a7a6159649e98f9d9c7a62c764a28a8f4c3004c3d30a8320f4c2194fdd30a112f74d1da4ddd309812774dd3a4edd3083b2b74c30eccdd30a3b2374c2d2cf5d31f4b2d74c332cd5d30abb2574c5f2ce5d30d6b2974c7cecc5d315e12174c220cf9d31f032e74c2864d9d316232674c35f4178574e98546953a6150664e98f6e913a613ba78e98b2e963a614da68e986ce923a63e0670e9ab6882f0aa1d36f693074d7da481d367693fb4c7eec8ed15f69848c834daded30a8327b4c2194eed30b432bb4ced64a5016769b9b491da68ec27b69855596da616966b69841d92da616766b90b9b4c3004a6d30b7131b4c323486d308913eb4c3644bad3179136b4c331c9ad30c273ab4c249caad3166732b4c7d9c8ad31ec73cb4c2784b2d31f1134b4ceffc92d3171338b4c3134a2d31de330b4c7e1482d30c9d3f34c5dccbcd31f653734c29d49cd36c693b34c7b74acd3083b3334c28ec8cd3163b3d34c2d2cb4d30ccb3534c2b2c94d30c5b3934c7ceca4d30d5b3134c7c0c84d30d0d3e34c35f4b8d31f7d0ffa5b1a6151a4c698b2e9d1a62cda54698536991a63e064469859d9e1a63e76586985a59a1a61996486986cd9c1a618b6506984ad981a615aa40698ffa83432ff530a8d2fd4dfca4df5355a927d4c77b4ef5308cd2bd4cfbc4cf5308db23d4d4a04f7530ccb2dd4c7aacd753476125d4c2244e7531fbb29d4c331cc7530c2721d4c249cfb5316672ed4c7d9cdb531ec726d4c3464eb5308d92714556a69e5265a98666916a6c35279a9a940966a6831269a9a3b0926a63f7671a98f63946a6123256a8b0d4c2a348353095b3f54c356cbd530ccb3754c2b2c9d531f3b3b54c58ecc09156a9860099aa616e246a986469eaa683125aa9a3b09aaa611224aa984c89caa62f2252a9866398aa6184e42a984939f2a62cce5ca98fb39b2a6114e4ca98f639d2a6b2e254a984f0992a68da244a98f889e2a677fe58a985539a2a63e2648a986269c2a613aa50a98bc2982a62fc640a9856299d82fe537d292f94d3ca4de536629349453ca61802772985b895ca6151a6729846691ca67de27b298bad96ca6a5026b2985a592ca683127329841d94ca68ec2632984c890ca62f225970be94c2a34ba531ded3694c23349a533ef13a94c236caa5352813294c332c8a531eab3c94c371c8ec15929a84887c42d25308652494c2844e2536b812894c2674c2530c3b2094c7d2cfc5317cb2f14c35acdc5315e1050c538a613c276299fc5958a677fe5940b314dae048c53099d3d14c5ea4b4530c3b3514c875410314a298f6e9c8a614da1f02a914c2a34c45308652114c2394f8535c492e14d4a04d8534bc92614c7bb4e8531e5d2a14dfe24c853083b2214c28ecf0530b4b2c14c332cd0530aab2414c2c6ce053089b2814c7cecc0531f032014c7df4ff931e6d2fe4d1f24df931fa527e4c7f3cef930c012be4d1d84cf93178112d151f2618027bc985b896f263ec26bc986708585297930c0139e4c2dc4a7930a8d31e4c2a0c879351493ee4c35b4bb931ded36e4c23349b93175b3ae4c7d6cab9308db32e4c2d2c8b931f4b3ce4c332cb3930bcb34e4c25ac93930c9b38e4c7aeca393634930e4c3464839308d93f64d8b24bd937f493764df3249d9317613b64c2384ad93087b3364c25ec8d931ffb3d64c2e1cb59316473564c77d495933f8b3964c2f0ca59357110bbd58b262cc242c98fdd8e61af9930c012e64c2dc4d9937f492664c5d84e993) (ReplayFast.packedGroup 6 0x1e9b3322c586c8c8b0b9b3d22c7aacb48b54453522c5984948b17613922c2384a48b087b3122c25ec848b1dfb3e22c7fecb88b0b873622c591c988b0a073a22c28649231544585b89911615064445b9c29e116aaf25845a0029a116970a4845a8029c1168ec25045843a98116110e404586d39fe163dae5f858f379be161a324f85bd7c9de1618be5785a3c299e16120663b8a3c2c3004f70b08652dc2c2554d70b2ddf0b2a52e16143e5458b9c2c2dc4a70b0a8331c2c5f64870b1e393ec2c57ecbb0b082736c2c295c9b0b0ccf3ac2c7b3cab0b0d2f32c2c2abc8b0b415938ac5e616cfb25985ae1c9a616c8f24985b5429c6168d0a5185bb4298616fd0a418585bb93a12fd0b16612f42c21ecdd0b097b2a4253a16850a0a8cbb42c221cad0b0da73342c7b5ca909468584489ea163f765a85866395212d50b0a8d2542c7fece50b09272942c333cc50b1e6f2142d1d84f90b1eab2e42c332cd90b08db2642c2334e90b099d3dbc552161802648585b891216151a788585419621616ee6885868c922168a0a70858bb09421611c260858f849021688327f05a98297c16119a6f058bad93c1611b6770585a595c161996670584b591c1616767b058f5d96c1614326b058f8192c161b3a7305b59c82f0aa60b0a833182c2674860b0add3e82c2864ba0b096b3682c35ac9a0b0b4b3a82c7d2caa0b0abb3282c5cecbaf1450585b89e416151a590585419a416bff2490584669c4162eb651058fad9841611b6410585a59f8163e965e0586659b81618564e058ff59d8163d365605859d99816125646058b0d9e81617365a058f559a81611064a058f819c816aaf25205a00298816a00a4205a3b09f01610ea5c0586009b01610ca4c05bd7c9d01618be540586de99016caf244058b409e0163e8a58058ee887952d00b08652402c2844e00b15e13ff85401618026005af3c82dc2800b0c273ffcc20bc8ec15ff984ce9bfe68ff24ff9adfc9dfe6184e57f9841799fe6f6f24760a3fcc327cf7f37b792abc56fe616e26bf9854192fe689f273f9843a94fe6127e63f9846c90fe6abf27df98b1e977e6137a6df98f5e937e6191e75f9a33c8317aabf30a8d32fcc21948bf30a113cfcc220cb3f30b3b34fcc5cec93f30b4b38fcc7d2ca3f30a1b30fcc366c83f317cb3f7cc35acbdf3099b377cdebe49df30c5f3b7cc5954adf30b2d337cc2d148df315e10b0c5ebe613aa5af9bec89abe63ebe4af98fe89cbe6877252f9846a98be619fa42f986629f3e6144a5cf98b279b3e6e7724cf985e09d3e6186254f98439993e6be222042a27cdede4f1f347612c7cc2364d1f31f67247cd3de4e1f30883287cc2cecc1f3173b207cc2d2cfef31f4b2fbcc59acdef316e93a3c53de62c7a777984de95de63d7a67798be391de68cf25978bdbcc2a0cb6f30aab35bcc36ac96f30b4b39bcc7b2ca6f3083b31bcc2cec86f309bb3ebcc2b74baf3088336bcc7c0c9af30ba33abcc32f417855579864f90e42caf30a2522bcc7d7cf2f30cfd24bc565e618be6979855391d8292f30b7138bcc2a0ca2f3476130bcc7cc482f308753f3cc23543ebd5e7986c89b9e62f224e798bc09d9e6144a5679846a87a9accf31759233cc2754f4f309512d3cc5ec4d4f31e93253cc264ce4f30b93293cc278cc4f31de3213cc7f8cf8f31ee32e3cc2bccd8f31ef3263cc31cce0f174798be5951e61ad64158b23cd41e488f317d93c3cc57ecb0f30827343cc295c90f30ccf34ac5c1e6cf720800a83cd36e4c0f30887203cc369cff731ed72fdcc20bcdf731e6f27dcc20fcef73093f2bdcd36a4176d67b984ea91ee62f0a7bb9b9dc96ee6152a6bb98b6292ee69ec20854b9dcc2754a77317850f9258ee63ebe43b986009f6e63eaa5db9866a9b6e63e420a24a6dcc3004eb730b712adcdc6e4cb731f0322dcc2cecf3730b4b2cdcc2aacd3730d9b24dcdc764bab171b98546946e6150661b9a15c906e6119a7eb9b88c97ae62eb66eb9846d93ae6169676b9866595ae6107666b9859d91ae63d567ab98f5d96ae615ba6ab9844192ae6174672b985e194ae6157a62b98b5e9a4e285730a833e5cd2ce4b9730b4b365cc2aac99730abb3a5cd3ce4a9730883325cc5cec89731f3b3c5cc7d2cb1730ccb345cc36ec91730a3b385cd7ce4a1731e9d305cc2f0c81730b7d3f9cdc764ab315f3985419bce62e4657d8a79cc2a0cee7309bd2b9cc7af4ce730cbd239cdd8e4f6730bc32d9cd1d84d6730b7d0b8352ce6151a7339854194ce610766339859d90ce611067d398516974e6137a6d398f5e934e6197a7539856e954e61746653985e1914e6137679398f65964e61b566939bb1c924e68ec271398b30944e610f6613984bd904e63bf67e398ffd978e62ef66e39857d938e6e4720d06bb1cc2244ac731fbb331cc331c8c730c273d1cc249cb4731ec7351cc5f1c94730aa7391cc2464a47309e1311cc5d6484730d393e1cc2754b2515c3985469b0e615064c398f679d0e6143e5439aa2c990e6155644398f559e0e61b56583985a59a0e6199648398f659c0e610765039859d980e611b6403984dd9ff6611065fd98f819bf66119a4fd985169df66197a57d9b20c82b72cfb30a8d23ecc2a0cf7b30a4d2decd4564d7b3755925ecda764e7b30a1f29ecd5164c7b30aab21ecc36acfbb30b4b2eecc7b2cdbb3083b26ecc2cecebb309bb2aecc220ccbb31f0322ecc29b4f3b30d7d2cecd6d6415b969d9a76c92766f1b271d98b309476610f661d984bd907663bf67ed98ffd97b66170e6ed98b23924629db30b713b6cc2a34adb30a83336cc21948db308753d6cc2d0cb5b35699356cc7c0c95b30b3b396cc5ceca5b31f3b316cc2d2c85b31f4b3e6cc332cb9b30d9b366cc576c99b30a3b3a6cc5e74a9b31f5f326cc2b7489b3166d0faa5e366151a58d985419a366d6b248d985369c3661afa50d98fbe983663d4e40d9a3b09fd6615565f5986d59bd6616964f598f659dd6610765759859d99d6613764759856e9ed6611065b598b1182f0ad6b30c0125acc2dc4e6b3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4855b5ca9c156eb525055b7ca981562dc240558f709fe56ee2a5f95a11096502df2b1f1127caceffcef2b0b132bcac7c4ccf2b594123cac278cf72b17e32dcac7b8c40716b95854192e561b5e7395af5094e563fda63958f5290e563c367d95848d9765616966d958665936561576759584ad956561476659593e0916563e1a799584469665613ba69958bfa8f972932b091538cac3454a32b0b1530cac36bc832b1fed1b935fa56952a5e95865b9ba5612324e95a34a9da56162a569586d799a563fda5524a34ad6a54f52b74252a9256a563fda6a95bad4836ba952b0c8d394ac7ba4a52b7b15314ac35b4852b1fed3e4ac36bcb92b0b15364ac3464992b08d93a4addc54a92b1f11324aceffc892b17133c4ac7c4cb12b4081344ac778c912b17e3384ac2114a12b1773304ac7b4c812b08733f8ac33a4be2b08e9378ac22949e2b1fad19aa5dc5615c257158b7099c563dc24715a11090482f62b0a832d8ad5494d62b0b15258ade594e62b5365298ad7454c62b17af218ac2254fa2b22231371574562cf26d15bff2934561272751585fc954563d7265158b5c914561a1e79158bac96456822a6915b08a924561696711586cd94456c44a7364b08ac2cecf5c9411586b89f85616e25e1585419b85617864e15855d9d8562d76561584dd99856169646158fa59e8563d965a158b2d9a8563f564a1586d59c856161a521586449885614ea421586249f056a82a5c1584049b0563f264c1584f19d056162655a4aa0ac7b84c82b0c51220ac3624f02b09532c0ac778cd02b1713240ac264ce02b0911280ac7ac4c02b1de1200ac7f442d917fe585b897f962cf26fe5854193f9610ca77e5ad7295f96fdca67e58b8291f96b3ca7be585a596f962f366be58b2d92f96167673e5858694f963e0663e5847a90f963f467de585e19779666466de58b5d93796119275e5863c957963e9665e585cd917961a7679e5846a827f2b3cb0b7134f2c59e493cb0a8338f2c2aaca3cb0abb30f2c322483cb0a7905e15fb9615065ee584f59bb963bd64ee585a59db96199656e5855d99b963e7646e585e19eb96c44a1f02ad72c59e4d5cb0a832572c2a24e5cb60e52972c2d2cc5cb0abb2172d1d94f9cb0bc32e72c5c14d9cb1deb2672c5face9cb0ccb2a72c7b2cc9cb1f3b2272c2d6cf1cb1f032c72c2c34d1cb177d2472c5dd4e1cb1f8f2872c2564db4960e58b2d9039616767f65858697d963e066f658bba93d96db4a776584ac95d9614de6765867e87e3a8ecb0a833db2c366cb6cb0abb35b2c2f0c96cb1fa339b2c7d5414dd53658b3c98d961372436586ce9f596caca5d658bd79b5968d4a4d65af529d596110655658fba943e2cacb089522b2caa1c13b9796585b89659615066965bf9292596e54a716586049459615126165ae32905964f827e658665979963e766e658441939963e0676658bd195996d4ca666586ce919968d4a7a6584ee96996684617aeb532c2a0c94cb0bc33932c2aeca4cb0b4b3132df19484cb35dd0bd75f19611ca3446ae32c35c4d8cb0a832632c2254e8cb080d2a32c5ebcc8cb5ea52232d6694f0cb1f032c32c5e8cd0cb0bc32432c2aece0cb16bb2832c2d2cc0cb1f4b2032c7a6cff4b0a5b2fd2c7fd4df4b0cfd27d2c7e3cef4b09592bd2db694cf4b1e5523d2c7e44f74b0d192dd2d9694d74b0b1325d2c7c4ce74b09e329d2c5f8cc74b1f9321d2c364cfb4b08092ed2c30c43d616da584379369613aa75a5b270956961a3265a58f88916962e2279a58b709df82b34b167934d2c2a0c934b0b3b38d2c7ceca34b0b4b30d2c332c834b0abb3f52c77ac7e115ea586ce9ba968d4a4ea584419da962e4656a58b9d99a963e960dbaa352c58f4f54b16bd2d52c2af4d54b0d0f2552d99e410dd72a585b894a96ea4a62a58b3c90a9615067ca58555972961b566ca585a5932963d9674a585e59529610d664a584b59129613d678a5841d96296167668a584dd922962e0a70a58441942963e0660a58631902965b7e4224bf92c2dc4be4b16793792c7ae49e4b09b93b92c5ae4ae4b6d253392c20348e4b31093d92c3224b64b0aab3592c2d2c964b0c2b3992c7a6ca64b1e3b3192c2cec864b1dd13e92c220cba4b1e55043e5b49616e24d2592ac9d49662120c88aa92c2a0cca4b0daf2292d7a84f24b1ea52c92c786cd24b091b2492c346ce24b0b4b2892c332cc24b0acb2092c2aecfc4b095b2f12c9f04dc4b08bb2712c2234ec4b1f0d2b12c220ccc4b1e231fec518962cf27a258ffc96896140a6a258f02928962f9272258fe4948963eee5424b112c2df414dd422585419f09615ba5c2585d19b09617864c258b5e9a012e84b4da9065b550961ae2642585469109619067825843296096a68a68258b5a920963d6a702584da940961b6a602585da90096190e7fc585d397f162dae6fc5861793f162cde77c58bef95f162c7e67c5a3b091f1615567bc58f5596f1613566bc585a592f16199673c5856594f163fd663c5841d90f162d367dc5846d977163e366dc58fd2937161afe75c5a162957163e6a65c5869a91716121a79c58606967162c1a69c5860f927162d2a71c5842f9471611fe61c58fbf90716162a7ec58bbf97b162f0a6ec585ff93b1616fe76c58eff95b162bfe66c584ff91b163dfe7ac58b7f96b1615fe6ac5867f92b1612fe72c58ba294b163bda62c58b1682772858b74c53e62c36dcb98b48c53662c2454998b0b152fc85d316f18a54c58f76993168ed244c5850691162f18b0a8d2c62c2334d18b1ded274252316191a70c5854694316123260c584f0903163e227f45858997d162e266f4584f193d163bc67745850595d162ee6674585b291d163e3a7b45864e96d16189a6b458f9692d16119a73458ef699fe2a68b0c0131a2c2dc4868b0a8d3ea2d9a64ba8b091536a2c22549a8b090d3aa2c2834aa8b0c9532a2c78348a8b79853ca2c2374b28b1ded34a2c7bb4928b08cd38a2c5d6ca28b1f5b30a2c236c828b0b4b3f22c7d2cbc8b0ccb3722c2f2c9c8b096b3b22c7facac8b) (ReplayFast.packedGroup 6 0x4a8d86889ca363df20910a946c3444c51b0b132146c5c4cf91b48d52e46c278cd91b1de32646c7b54e91b08f32a46c202cc91b1fd32246d33d4f11b52f52c46c3494bea9688d868c922363f42708d8452942362f66608d84399023613c67f0d8bf197c363f266f0d8f8993c3685c24954bb86c2294ae1b1665267a59c363daa35dea386c35c4f61b0c8d2d86c2794d61b15e52586c7924b869730d8bf094c363fc25f10b186c57e4861b0af93e86d0b84ba1b776104015b436114a4d0d8b729d436d46a7754aa86c2004ca1b0dc92286c7de4f21b42e12c86c7e4cd21b0c532486c294ce21b09e32886c5f8cc21b1fe32086c2c4cfc1b17d32f06c5eccdc1b0be32706c2f4cec1b4ff52b06c2ba4cc1b0d112306ddf84f41b15e92d06dfbd4d41b0b412506c2b141149720daa069483685c2620d8fc99083618a67c0d84f1970362fc66c0d85899303617c6740d9d2383442a81b0b113206cfe2c881b0b133c06cc0e4748d580d9fdf9a0363c16480d9dff9c0361826500d840993fd2c01b3bff2006c5b84ffeb1ee1211057fd62dda17eeb7fac5bb42d9d4ff584009dfd62d4257f586d082a02cfeb16ed06ab51fd62dda0b26bdfac3234b7eb0c8335fac2c4c97eb171339fac7c4ca7eb09e331fac778c87eb17e33efac282cbbeb0b8b36fac342c9beb1e8b3afac3134abeb3fbf32fac26a48beb173d3cfac7f34b3eb61f504015a7d62d4249f58b629c7d63f0a51f59fdf908d2c3eb167d20fac22742c857ef5864697bd63f266ef5862993bd614a676f584f195bd62fc666f58ff191bd62fa67af58b0596bd617a66af5b47a8313295eb1fe1397ac2bd417c952f5845c98bd6153a0be8a17ac3234f9eb3f8b2e7ac7ca4d9eb16ad0bb4533d6190674f58fff953d613ca64f58af2913d63d4616f4bc7ac3274b1eb3af50ef45a3d615d248f5864e9c3d63d521de8a87ac3254e7a960f58400903d62ffe7f75bf3a97dd611da6f75859293dd67f7e7775850595dd62c1667758f0591dd613c67b758bf196dd618266b75858992dd616e673758b8594dd612e66375840990dd615027d758b70975d612226d75b8ba935d6f9c26974babac58d4103d5575bcba995d6103e4575841a87fbaf2eb09352cbac30d43f3d6975b51a925d62d3a0d64b8bac5b949969517586d7985d6186a0a6ea0bad2ed419197e758400979d6191a6e75b61a939d6189a76758fc2959d6154a66758bd9919d63f667a758439969d618e66a75b85a929d613c672758ef1949d62fc662758ff1909d613f27c758f71971d62ee66c758f89931d6131674758f01951d6150264758ae6911d62dc278758488961d6ac6a0d64b43ac323490eb0c83383ac3074a0eb1e1d303ac7edc80eb169f3fdac2464bf6b09e137dac2fa49f6b3f772c5a5ded63c460bc2abdac2464cf6b09e123dac3274f76b1f112ddac2c4cd76b4db50b8952ed6123273b584f094ed677fe63b58f8890ed6189a7db58589976d62e266db5864e936d613c675b58ef1956d63ba665b58fe9916d615d247d4bcdac2004b36b0c8d34dac7b8c936b0a0b38dac2a04a36b16450626586d6191a41b58fc29fad61a4a5eb58b629dad2dd6b080735ca53ad62d8a6c34bb5adb0d4189956b5869a99ad63e6a46b5866b9ead62f0a0b56ad5ac7ffcd56b66910b5f52ad63ffe72b586b794ad617be62b5850f90ad6167e7cb5864a94942b96b0807365adae5417dd4cb586469d2d6189a54b58505992d613c644b585b99e2d6d46a6b34ac5ada554d16b1f11245ac5b84ca4170b58bd9942d610e660b584f1902d62fc67f358fc997cd63e266f35b4aa93cd63e2277358b8895cd679ba67358f7096c428e6b16350aef5ecd616965b3586a585902d66b17ff259ac2c4ce66b0b73299ac5c2cc66b0911219ac5a7490697d3586d18590aba6b08510f585b4d6191a4d3586419d4d63fc255358ba4994d615ea453586729e4d6d46a593586b29a4d6183a1642a49ac2d2c1b3571358400944d61ae261358fff904d610127e3586ba978d618a66e3586ca938d62fc676358ba088c2aac6b16e5331ac5e948c6b17c53d1ac79ccb46b1de306d95a8d619064a3586b29c8d610460964a91ac5b84c46b0845211ac2444f86b28210452570d61b5a1e20b61ac2004986b0a0b3a1ac782ca86b09e3321ac304c886b17b33c1ac204cb06b0aa5341ac2114150148358b7283592e06b1713281ac7c4cc06b4081201ac778cffab17e32feac2114dfab177327eac7b4cefab08a52beac33a4cfab0ac519aa51f5613c20be8bdeac2b14b7ab335535eac79a43ed14bd58b1a85f3ae7ab0b7129eac2a0cc7ab3f1521eacfe24fbab21c12eeac9064dbab0ccb26eac2234ebab1f0d2aeac3324cbab1eab22eac7aecf3ab24b92ceac318c588169d59084927562fea24b8b8eac2234a3ab1f0d30eac9f0483ab0ac93f6ac5fd442115ed595439bb56ff124ed5be249db563bda20c0ab6ac59e4cdab3987236acf61cf5ab2a872d6ad4b54d5ab0d05256ad1d84e5ab3923173d54b56728227beb16ac5a743cc942d584009f3561b265cd584399b35617624cd5851083292e9ab1f0d2a6ac2234c9ab15f5226ac27d4664578d586469635617ca68d586d68c2e291ab0b13386ac7c4ca1ab09e3306ac5f8c81ab0a0b3faac21ccf6a95f558fff9bd562ee64f558ff99dd561aea0964abaac22f43c05675584f085a728eab166504f25ed56191a5b559fdf9ad56194a4b5585529cd56158a34d8a9aac226418b1635585628313286ab1e933eaac2e4cbaab09e336aac7f8c9aab0a0b3aaac31ccaaab3fbf0552595563e2245558b889e5562dc259558bf08b002d2ab699106b8525563e2271558b88945563dc261558ff08b00282ab16e12a485f95618025e5585469b9563e0a4e558b429d9563d0a565584c2999561b0a46558bfd9e9563c4e5a5586939a9563cae4a5584679c95612de525586b79895611de425584f79f1561b025c558f269b1561a9a4c55a3489d1562cf25455bf4a991562cb244558eec9e1561a1e5855868c9a156932a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801228ec3234f23b0da32c8ec2f94d23b0bad248ec28841789711d8aea8d77aa23b0a7d0401584762cfa411d8bdc9f8763f325e1d84019b8763bf24e1d864c85c62ec3b0d712b0ec23a4cc3b0ad3230eca88cf43b4e8d2d0eda684d43b09e3250ec5dc4e43b2eff290ec5b84b621621dac5a908769d1a7c1d85899707619d26c1d84f1930763dc6581cba0ed9184a83b16891263590762baa441d8fe1822f2f03b5aed0f01560761002681d9e8483232903b0d152c5a5c0761012501d8401980761772401d8b3e9ffb6413a1df8aff6c9b1c6bbd6fed864193fb6114677ed865182f92afdb0c8d33f6c2ab48fdb1fad04745efb612ea5bed865c83622d7db09c925f6c3724e7db0af929f6d0b84c7db2a2321f6d5004fbdb1f932ef6c278cdbdb0b1326f6c5eccebdb0b732af6df8b4cbdb412122f6dc884f3db0ae10688567b6150669ed84ae927b6780e71ed85e1947b6133a61edbf7682aea83db1f150b0f5fbb663b209dcaf76cdb7c3bf16eedaa1287aba9ddb16793b76c7ffcaddb0bdf3376c2cfc8ddb08293d76d1894162d5aed86469abb619064aed8b3e9cbb63cfa52ed8b2198bb63c7a0c4ca176c785cf9db0835048b573b615c26ced8b70933b63dc2536cba76d08b4a39954ed8646993b63c2644ed85059e3b680c21e20ac76c2004d1db1ee32476c282ce1db0a812876cfefca46960ed868a903b6162a17eebfb6c2004bedb0d7137b6c2c4c9edb1f133bb6c278caedb17e333b6c7b8c8edb1f933db6c364cb6db0a8135b6d74d410114b6d86269cdb63f0a2086a9b6c2004c6db0a8121b6d7c44fadb1ee32eb6c578cdadb0be326b6c204ceadb0c492ab6c2724cadb09e322b6c778cf2db17e32cb6c304cd2db0b1324b6c7a4ce2db0b5328b6c2b4cc2db16b320b6c2dccfcdb0d332f36c25ccdcdb1e0b2736c3464ecdb0d712b36cb6dcccdb46a12336c5c44f4db7ce12d36c2524d4db0a492536df1b4e4db16d52936d6d84c4db3f472136c236417617c6d8407971b617ee6c6d847d931b616e2746d8fff951b6e0da646d8684911b61612786d8433961b6114e686dadb0921b69c5a1726b836c2e5ca0db1f773036dceb4ff59406dae2494a02ff5b1fff2fd6d5584df5b5b6127d6d2ad4ef5b15f72bd6d5ab4cf5b7bad23d6d7e44181d7bad867b96eb6550e6bad93a292eb678f652d4b9d6c59e4a75b1fff31d6c5964875b1e053ed6da6b4bb5b1eaf36d6c5afc9b5b179f3ad6c2cfcab5b089532d6caa1c8b5b27453cd6cf1ecb35b6021296a5a6b62cf249ad85ec9c6b63bb251ad84ec986b6990241adb0109fab6aac25eadbb569bab6193e4ead99c38287aed5b46ad2b56c7b3ccd5b30870ae751ab6151a7aadbe5696ab63fda6aad8ef692ab63dda72ad846694ab6c04262adaab090ab64e8a17eebe56c25dcb95b0c8d3656c2a34995b60213a56d5584a95b6b2d3256c9f04895b0ccb3c56c236cb15b672d3456c3134915b0ccd3856c2334a15b572d3056c7b74815b26013f96caa1cbe5b0a753796c5c3c9e5b1e653b96c2aa446d5572d8f2e833dace5b0c8d2396c29a4f65b08e92d96c32b410b16b2d864692cb6b25a732d862694cb63c8a632da69690cb62d5a7d2d8656974b62ed26d2d842c994b29a5b08e93a96c33a4aa5b0a693296c36a48a5b0be73c96c25443d61592d86469a4b63d9a492d8be6833a2e25b0c8d2896c2eb4c25b0cad0452504b63e5215e8bf16d6504bc5b08453bea5b8b6e06a58b4a716c2394ec5b35471b83558b61392662da170918b6be227a2d8fc9968b610a66a2d84f1928b63bc6722d8589948b61a26622d840892a32845b08013e16c35c4b85b17b33616c21cc985b0c733a16dc2d4a85b09e33216c5f8c885b1fe33c16c33e4b05b1ee33416c7c4c905b0b933816c2ec4a05b6e4d3016c2a04805b0a493fe6c5b8495195fcd8bff9bf363ffe4fcd9c639df36f79a08beabe6c2a94cf9b0ca523e6c2b14c3697bcd8b3c96f363ffe6bcd8b7192f3619c616beb9e6c7ffca79b47350b5f58f363ffe43cdb6e69f7362d7e5dcd859a82d7adb9b1fff26e6c5cd4eb9b0cb5052f557362f6665cd8fd99173613c679cd8ef196736580269cd8bb9927362dc271cd842282592a39b080130e6d6b34839b0b6d3f66cfefcbd9b1e0b3766d80349d9b0c133b66c2464ad9b08133366d83d48d9b0a813d66c21143e495acd84009ab36191a4acd85529cb36194a52cd842298b36fcea42cd85409f336175a5ccd8f719b33617c64ccd84f19d3362fc654cd8b45993362f1644cd9b6f8580af19b09e32c66c7f8cd19b0c132466c282ce19b0b8b2866c31ccc19b0d8b2066cfefcfe9b0c4d2fa6cdb7cde9b0ca527a6c2eb42c05774da3aa82292ae9b0d9333a6c5e4c8e9b17e33da6c304cb69b1f1335a6c362c969b58b539a6c27e41805534d840098d362f66434d84399f53618e65d4d84f19b5362fc64d4d8ff19d5363dc6554d8fc9995363e26454d85c99e5361762594db8a69a5361502494da0aa9b932e29b414d06b854536f6aa614da75a83292829b17e13f26c20c4bc9b223925465b93610024e4d86b89d9362f66564d86399993613c6464d8ff19e9363dc65a4d8fc99a93617264a4d85409c9361012524d842885ec2c49b08092126c214415017c4d840097136154a6c4da16a9a0d2989b17e13a26c5b14a89b770d2546591361742444d8fd08285af09b0ba1040b561361aee600cb426c278c909b1f9321705c13618d2504d865482a02c09b09e12026c5ca4ff1b15e92fc6c9f6419d16f8d864693e364272778d862695e36135a678d8f5691e361b5a7b8d84f296e3610b26b8d8bf0828c2971b080139c6c2b4ca71b0b7331c6c5c2c871b08e93ec6c33a4bb1b31b336c6c31a49b1b0a693ac6c9c8c51a9558d8400996361902458d8b3d9e6363c6e598db3fa9a6361a32498d866c8d112e31b0b7128c6c2194c31b1f0d20c6c2234fd1b0cc92f46c23d4dd1b15d10b3853a365446768d8ff09a682ad1b3f8b3346c37248d1b09e13d46dc834b51b1fe13546ccb2ce441) (ReplayFast.packedGroup 6 0x7b7d2601c596ce807095b2a01c3414c80717f92201d2074f0071e112c01c2d2cd0070ccb2401ccfa4e0070c9f2801c7784c0070d4b2001c78acfffb0c6b2ffec5dacdffb16eb27fec226ceffb175b2bfec24eccffb091b23fec7cecf7fb3bb32dfec2854d7fb69d125fecc48ce7fb08cd29fec7c0cc7fb088321fec2c84fbfb09fd2efec26f4dbfb096926fec22c4a6a975fd8b3c957f6191a65fd8b2c917f62c0a79fd8f02967f6ddfa69fd859f927f6ded271fd84ec947f63bb261fd8666907f62c9e7efd864797bf6e47a0c4cb77ec30049dfb0a8d3b7ed6bf4adfb1685337ec7a148dfb0d273d7ec2b3cb9695afdb67e9abf63e3e4afd869f9cbf615ce52fd8f5798bf61a8e42fdbdbe9f3f6903a5cfdadd685e7ad9fb1679267ec2f64e9fb09d92a7ec7764c9fb68fd227ec371cf1fb0b772c7ec23ec8af968fd86b8923f6191a70fd8641943f63d6a60fd8447903f62e527f7d9a3197df619d26f7d8b5693df6189a777d864e95df6b25a677dabda91df61a2a359ebdbec2c4cb6fb171335bec224c96fb09e339bec778ca6fb1fe331bec7b8c86fb1dd33ebec26ccbafb08f336bec2c2c9afb0b8b3abec292caafb1fd332bec2acc8979457d84009e5f6191a597dae3e9a5f62fa6497d8fe99c5f61066517d84f1985f63bc6417d8bf19f9f63dc65e7d8b899b9f63c664e7da40e9d9f6b75a567db71e999f62c2e467d8b879e9f6189e5a7d86269a9f62e524a7d98449c9f668c6527d8b66989f618d2427d84cc9f1f62ca20a80ae3ec3234d8fb729d263ec3134e8fb6e3d2a3ec3454c8fb58b5223ec2c4cf0fb08932c3ec278cd0fb1fe3243ec7b8ce0fb1dd3283ec26ccc0fb08f3203ec2c2cff7b0b8b2fdec292cdf7b0ab327dec23dcef7b67112bdedeef4cf7b0b97225e51ef61a0a4768bddec3004b77b0b7135dec2a34977b0a8339dec2194a77b174d31dec7f74877b083d3edec330cbb7b0ac336dec5b0c9b7b1e473adec239cab7b164d32dec25348b7b09433cdec7d0cb37b1e7f34dec7fb4937b0d0338dec2ceca37b173b30dec7cec837b08bb3f5ec2d2cbd7b1f4b375ec332c9d7b0acb3b5ec2aacad7b0bdb335ec206c8d7b15db3d5ec256cb57b0a3b355ec346c957b4761395ec5e74a57b088d315ec7c34857b0cdd3e5ec3574b97b0bf5365ec7f94997b0c893a5ec7a94a97b0da5325ec5dd44d8944bd85fb9e2f6fe7a58bd86939a2f6159e48bd84b79c2f617de50bda4ca982f63fda40bdb39e8dc9afe7b1ef7379e57cf6b75a089eb79ed76749e7b0d15339e5dcf616e2573d84ad9c752ce7b0801239ec3234f67b0c832d9edca74d67b0c4d259ed88f4e67b16f9299ec25e4c67b0ae9219ed4bd4fa7b15e92e9ec590cda7b1f29269ec2da4ea7b0d692a9ec2174ca7b0a81229ec5f84f27b54ed2c9ec2714d27b651d249ec2a8c10d9713d8b3c944f615ce613d8f57904f61a8e7e3d8f4b978f610522298b71ec59e49c7b1e053b1ec2764ac7b1dd9331eda8f48c7b5bad3d1ec7becb47b723d057d5a8f62e1e4a3d86279c8f614d23462a91ed1c741919623d8400908f6191a7c3d8641970f67f166c3da17a930f6afda743d8456950f615d2643d8540910f6a5ea783d8bf0960f62c86683d85f2920f6dfda703d84d1877e2a07b17ff301ec7844807b0b133feec5c4cbfbb1f1337eec224c9fbb09e33beec778cafbb17e333eec7f8c8fbb1dd33deec282cb7bb0b8b35eec7f4c97bb1ed339eec7a2ca7bb0ab331eed557487bb0d6d3eeed3574bbbb5edd36eec347c9bbb1ecf3aeec5fbcabbb091f32eec2d5c8bbb0a1f3ceec5c7cb3bb0a0734eec5c9c93bb755d38eec7c7ca3bb1ded30eecdce483bb67111cc35fb76eaea0a16af6ec5ffcddbb66dd276ec31fcedbb1fed2b6edd5743cfd66ddb06e91b763fda7add84f696b7617da6addbe6e92b7617ee72dda46e94b7617de62dd857390b76ce225cdcbe6edd574126d5cdd85469b376119a4cdd8bad9d376169654dd8b2d99376a50244dda46e9e3763d5e58dd8bcf9a3761a8e56d4a46ec2ba4e1bb0be9286ec3274973960dd8bff90376108e7f5d86b397d76186e6f5d8f9793d762dde775d851f95d76137e675d84cf91d7696ba7b5d9cc396d766b666b5db94e9ae7296bb17ff39aec5b54a6bb5b9d31aec24d486bb73113eaec25e4babb0b7936aecd77c3cbd4d5dafe69d576e53a4b9caaaed5174cabb097922aec2ba4f2bb0be92caec3274d2bb080f24aec2fdce2bb615d28aec863cbf99615db62e9057611ee7e5d8bff97976b4ba6e5d8bfb939761b8e765d85cb9597611f6665d85bb9197619ee7a5d84fb95b52b4bb16d5352ec22d494bb1f35392ec24d4a4bb7c5d312ec7a5c84bb509105af5f17617d25c5d864e8863ad8bb0d27262ec2b3ce8bb51751b93551762cf2645d8bff91176ef3a785d869396176159e685d8677921762dde705d8af7941761b5e605d8b71901766e4e7f9d845a97e763e6a6f9d860b93e76c53a0beebbced1e74af3b166333ced8674bf99479d8bff9ee76e73a17f6adcec5ffcfd396b9d853f92e7619b2218eb9cec2fdca73b0b9731cec23dc873b080f3eced9674bb3b08fb36cec27dc9b3b0dc73acec2ddcab3b56d5067b596762daa459d845a9e6763e6a599da8ce9a6763d2e499da2489c67611b25090a8cecdb7cc33b0cd90efc50676b75a17eebf4edcc44bd3b08b5374ed8a74192d4e9d85419da763e06569d844199a762f4677b4a34ec2a34f53b5c492d4edf124d53b6149254ec2934bb61729d864e94a76115217e8b14ec2b64bdd9429d8f1a8237af93b0c9d2e4ec7aa42fd16c9d8400932763ffe749d858a952763e22649db85a9127682ea789d8589962762e26689d8f899227613c6709d8ef1942762fc6609d8f71902763ba67f1d8fe997c763be66f1d857493c762bd2771d8f9495c761502671d8f629a9828e3b0c4d3d8ecfbd46c8d5b1d86b89ac76191a4b1d8fff9cc763f5a531d8bd698c76114a431d86529f4761b465d1d84229b4762f0a4d1d8f249d47615a2551d8f5885f52ca3b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb32f1c79ec8bc715fb3cf1c5fecb3c7088734f1c5a1c93c70d8738f1c291ca3c70c0730f1c251c83c70c953f71c7cd4bdc71fed3771dfd8c9dc76e633b71c31ecadc70bc93371c78448dc70b133d71c5c4cb5c708933571c278c95c71de33971c7f8ca5c708f33171c282c85c70b8b3e71c7f4cb9c70ab33671d4bd499c70be93a71c590ca9c70c9d3271c313489c758e33c71d5b542c0d58e386419a38e1a2a48e3842e9c38e3bca50e384d19838e194640e3846c877e2fec779630b3c57d8e10026f6386b893d8e2cf277638fff95d8e11226763864891d8e15227b63843d96d8e118e6b63841392d8e3c4e736386d394d8e3f4e6363853390d8e2ece7d6385939758e19ce6d63864a9358e3e6a75638ff69558e9cc66563a4b19158eb2c679638f0291ef2b2c76e6334b1dc58c168d4963ab6a87c9ae2c70d1528b1c7c44c2c71f1320b1c5f8cfcc70d932f31c23643d616e63ba61859e29cc716793b31c7b24acc70bc93331dd30c168d4663a6409e98eb8c65a6385699a98e3da64a6384f19c98e2fc652638fc99898e3e267862a131c3004f8c7732305b85718eec466c6385059318e2c16746384f19518e2fc6646385899118e18a67863ab519618e3d92686386e49218e179270639fa39418edb466063b7d19018eef467fa3865797e8e3c7e42e0b7d1c595c9f4709d721705de8ebb4657a3868a99e8ef74647a3864a92e8af7476ba32dd1d268c1b5d6ba3a9d192e8e183e73a38b679ff0aa7470d7731d1d0b8487470c2f3ed1d0b0c1a7d5da39aa39d68adb47092f26d1c7f7c85c175a3bcd19568e3d9e65a3850f9168e1b5e7302bcd1d268cb34771a334d1d8d0c167d49a3bfa182fbae3476ea328d1d0b84c34717d920d1c77ecfd470c272f51d6eb4139d6ea3864393a8e174e76a3861797cf2ad471f113351c24548d470d153d51d2a8cb547171f3551d2a44f7794aa385fb9ca8ece2252a3bf4198a8e172e42a3ba919f28e13ee5ca385b89b28e2cf24ca385419d28eee4654a3851c9928e2c7244a38f1c9e28e17f658a385139a28e2c1248a38ba19c28e3d9e50a38f579828e2b9e40a38ff39fc8e3fda5f2384149bc8e17b24f2399019da0aee4760832b91d1c8cce476a23398151c8e18027b2385b896c8e2cf26b238ff692c8ec6466e42b991c2644a6470d910b3858c8e2cf243238f029f48e1a0a5d2384149b48ea4864d238ba391da2ea4716792a91c5ac4ca477e232291c7fe4f2470a052c91c7814d2470d052491c5f24e2471fc92891d3bb4c24746252091dbbb4c1057e23aece9388abc4708fb3711c371cab394e238f679c60aec475fc32b11c2454cc470c952311cd51cf4470c1f2d11c5b3c84456a238b3c9288e3d92722386829488e10526223a3128285a84477fc33e11c7c44b8470b133611c5c4c984708933a11c278ca8471de33211c7f8c88471ee33c11c774cb04709b33411c23cc90470b0b3811c2e2ca0470a4b3011c7f4c80470ab3339e5ff0e1b9254c2afe1d510cdf871ec927e1c3724ef870bc92be1c2be4cf873f4723e1d410cf7870b972de1c2fdcd78775c325e1c7b3ce7870a1f29e1c36bcc7870a0721e1c5c9cfb870c1f2ee1c5b3cdb87419d26e1c3454a98575c38b3c9570efd8665c385f79170e15ce79c38f579670e1a8e69c3b89e9270e3d2e71c38b029470e100a61c38aec9070e3db220a8bf61c7fb4bd870d773761c59e49d875b433b61c3454ad877f433361d0b0c8d870bfb3d61c289cb5871fe73561c2f6495873f153961c332ca5871deb3161cc80c6e4142c38b3c9f30ea9865cc386439b30e174e4cc3868b9d30e17b22298aa61d0b84c9871f932261c294cf18709e32c61c7f8cd1870b132461c5f4ce1870bd32861c3444c18777e12061c2ba482597f43860097d0e151a6f438b4293d0e3d0a7743869395d0e159e674386b791d0e182e7b4399019bad2b687734335a1c349c96870acf1b935cd0ec6864542a9a1c5d1c9485634385b890d0e2cf27d4385419750e1b866d4385439350e2f4e754384849550e162e654385ec8cfa28a8716793ca1d050cb2870bfb34a1c289c928715cf38a1c7f9ca2870bd930a1cc80c63b9414386009f90e16e25e438b3c9b90ef4864e4384c89d90e1b2256438ba39990e17b24643af81859c2f48716792d21db10cd4870bd92521c29ece4875bad0b0b5490e1802624385b89090e3d027c4385049710e8d3a1e06b621c23ec98875bad3a21c8a642c2d544386bb9910ec60644438f889e10e3c225843868a9a10e3bc24843b3889c10ec0865043bdde85c7ac0870b972021c2a34ff070a832fc1d4e0cdf07091d27c1c3474ef070b1d2bc1c247ccf071fbf23c1c7a7cf7071fed2dc1c3374d707083b25c1c2d2ce707089b2a7054e0efd066383aec190e0e167e7d838f579820abb070b7136c1d160c9b0708893ac1c7b3cab071fed32c1dd7f49d0545838b3c9e60ea30659838f029a60eebfa49838ff69c60e143e7302a8c1df20cc3070a1f20c1c7fb4fc057e83869397a0e159e6e83a4ca82fba9d070b773e415da0e2cf25683843299a0e2e0a4683ae249ea0e2bd65a8385f59aa0e111a4a838fa59ca0e159652838fcd98a0e2c764283a498823d2f90716792e41dfc0cd9071ff92641c2814e9070d052a41c20a4c90717c92241c7f24f10760832c41d9cc4d10754252441c7fb4e10717472841c29ec8ed160838f8f9020e15ce58dcbf81c371ce2055f0385959bc0e3e564f0386559dc0e16965703866599c0e3d964703855d9ec0e12b65b03865d9ac0e111a4b03a74e87c32e6070a072981c5c9c83396303858990c0e2e267d0384499740e13c66d038ef19340e3fc675038f719540e3ba6650384d99140e11e6790385859640e1716690385259240e3fa66fbcb881c23ecf759510386419840e1716410385259f4d2fc070c012f01c2dc4dc0716792701c2a34ec070a832b01c5ad4cc071fb52301c31d4f4070dc32d01c2a1cd40717a72501c35bce40709092901c230cc4070a1f2101c2cfcf80752812e01d2ad4d807) (ReplayFast.packedGroup 6 0x7cf38646973ce3ffe6cf38404933ce15ea74f38ff0953ce2e9264f3b28e913ce10ba78f38626963ce15d268f3864e923ce91ea70f38ef4943ce150260f385e6903ce2f9a7f73841897dce3eca6f738ba893dce152a77738fea95dce10aa0d74b3b9c20048ee70d713db9c5ffcb6e7089135b9c324496e70a9139b9c21eca6e708c731b9c209c86e71e273eb9c369cbae70a6736b9c259c9ae717673ab9c2c9caae70ce732b9c7ac48ae70c953cb9c7fb4b2e70b4734b9dfd8cdcc5497386419c5ce3ffe5173a4d9985ce2c864173a3399f9ce10f65e7384139b9ce1b4e4e738fd39d9ce164e56738673999ce9d661f26a339d69ccf4e767112640569ce1ae26a738646929ced8e672738bd2949ce10126273afd9909ce1aca7c73864e971cee7660c4cb639c5ffc98e71fff3a39c5984a8e71fbb3239c79ec88e715fb3c39c5fecb0e708873439c5a1c90e70d873839c7e1ca0e70a473039c301c80e716073fd9cd51cada95fb386b89bece10124fb3b9d99dece191a57b38fff99ece189a47b3bcda9eece193a5bb386229aece17c24bb386ba8db62e7677db31fc554ece17f663b3944387b3a87676a2327115f6ce10025db386b89b6ce191a4db385569d6ce115a55b38b56996ce195a45b3a17a9e6ce1b4659b385409a6ceb6227352a4d9c7ffce36716b528d9c321cc3670c2f20d9c777cfd670c1f2f59c34fcdd67089f2759c7cd49c5976b38b3c95ace2ffe66b38fff91aceeca67ab3a05996ace2d6a6ab3864392ace174e72b384eb94ace185e62b384b790ace3bbe7cb38fef972ce187e6cb38f1f932ce1a7e74b3844f952ce111e64b3a689912cefb2678b3844a962ce3bb268b38f8e922ce730e70b39543942cef92660b3bfb19724a816708013f99c35c4be670c833799c5ffc9e671fff3b99c590cae671f233399db8cc8e6708913d99c3244b6670a913599c57c49667087b3999c231ca66708273199c789c86670da73e99c7e9cba670a673699c259c9a6717673a99c339caa671f273299c7ac48a6708953c99c2d1cb26743d33499c32d492670ca73899ce61ca2672a873099c5e1482677c933f19ce98cbc670a751af35b8ce10024e3386b89d8ce191a5633bee9998cea866463384049e8ce2f4a5a33ba199a8ce108a4a338fc29c8ceb62252338540988ce189a42338f629f0ce194a5c3384569b0ce2d5a4c33865692d4ae8674bd30646550ce1002643386b8910ce191a78338bff960ce3ffe68338b30920ce16c270338fdd940ce3cf660338afd900ce2ff67fd3844397f4e2d0e6fd386c393f4e3f0e77d3852395f4e128e67d38b0391f4e112a7bd3a1e996f4e120e6bd38bc292f4e1aca73d38f9294f4e154a63d3864e9204287a70d3535695f74e191a5dd38bff9b74e3ffe4dd38b6a9d74ea9a655d384229974e3f0a45d38bc29e74e2e4a59d386929a74e189a49d3b9699c74e2cc251d38fdd9874e3cf641d38afd9fb4e2ff65ed384439bb4e2d0e4ed386c39db4e3f0e56d3852399b4e128e46d38b039eb4e120e5ad3844a9ab4e730e4ad393539b94ae5a708012969c35c4c5a708092169d6c44f9a70a812e69d334cd9a72dc72d305334e191a74d386d696c72a9a708013269c35c489a70c8d3c69c7ffcb1a753533469c202491a73a633869c5e94a1a70d753069c365481a70d653fa9c3274bea709e937a9c31349ea717413ba9dc4b4aea75b1133a9c2a048ea71ec53da9c2294b6a708ad35a9c5ab496a70da339a9c79243c415353840098d4e1ae243538bff9f54e3ffe5d538b309b54e16c24d538fdd9d54e3cf655538afd9954e2ff6455384439e54e2d0e595386c39a54e3f0e495385239c54e128e51538b039854e12ca4153844a9f94e730e5e53853a9b94e550e4e53be498d79aeca708012b29c35c4cca70c8d2329c320cf4a742532d29dd84cd4a709612529c2d84e4a71ff12929c590cc4a7489325b65094e10027c5386b89714e3ffe6c5386489314e152274538f489514e17e264538f589114e80a67853b9309614e191a6853aca09214e11d2705386749414e114a60538fd68b91a80a70c8d3fc9c7ffcbf277b9337c9c31349f271f853bc9dae4caf270aa533c9c35d48f2716cd042a5ee4e158a5b93aca083292d7270c8d25c9c7c94e7271f6529c9c2b144c8d6393a3f190e4e162a4292bec9d3a4c1a7d5d9384009b64e16264d938b899d64e3e26559384f19964e3bc645938bf19e64e3dc659938b399a64e3fa649938bb99c64e10e65193a91e9864e154a419386529fa4e108a5e938f6282a02dd275941055253a4e1ae27693864195a4e3ffe66938f5a91a4e176a7a938eef96a4e1a6a6a93865a92a4e10be7293868b94a4e2f0a629385e48a4b2852709c734495f24e50fe0a8cae49c2a0cd92735e72649cd37ce9270cdd2a49c788cc92709bd1e035124e3ffe78938fd99624e2be66a60b449c7decd6254893842e9c24e158a15e4a849c5ac4c12746253f2a5024e10027f1386b897c4e19066f138f5a93c4e176a771384b295c4e108a6713869291c4e15027b138bf09444ab62775a9364e5ac4ebc264b1386bb9cc4e3e225313858998c4e13c6431385059f44eb2825d139fc59b44e11b24512a689c35c4ea270c832a89c7ad4ca270bb505b25144e3dee6c9cbc89c320cb2270ac53489d444c922716433889c2174d079511386b89844e1906411384da9f84e176a09e4af09c3724dc270af92709c35dc9425761385899584e3e26661384f19184e2fc67a1385059684e10e66a13aca09c0d294271ef73bf15c84e1002521385059884e3c16421384f19f04e18265c1385b99b04e10264c13b41a82592e82708012a09c3234c82759412209c3134f0270ac52c09c2294d02708452409c2a04e0272c012809c578cc02709e32009c778cffc70ad32ff1c33ccdfc708e927f1c36b43dc977e3b00695f8eb28267e3a3468dffa8fc737453df1c2004b7c70d7135f1c323497c70c8339f1c7ffca7c75f6331f1d198c87c716613ef1c2584bbc70d6136f1c2d849bc717f13af1c7fc4abc7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb132bb5c5c4cced71f1323b5c278cf6d71de32db5c5f8cd6d70a0b25b5c5dcce6d7087329b5dd0ccc6d7178521b5c241cfad708350583575aee6566d6ba855935ae1aee756bb8b5955ae2ef2656b856c915ae9d96796b858a965aeb01a696b8f88925aec01a5d92b8b5ddaaca2d74ecb30b5db6ac82d755753f35d1eacbcd709e33735c7e4c9cd716733b35c2bccacd70a0b3335c2e2c8cd717a53d35c2a54b4d737c73535c35c494d70c8d3935c2024a4d764e13135c784484d75b113e35c2924b8d70d493635c252498d71e513a35c2914a8d7522b3235c2ec488d716753c35c264cb0d717933435c778c90d70c133835c584ca0d717733035c7bcc80d71ff33fd5c362cbf57568b37d5c21549f5735df3bd5c3134af571dfd33d5c22b4a20547ab84009eeae1ae25bab85899aeae3d264bab8f089ceae2f6253ab85d898eae3ca243ab85289f6ae2f825dab852489402db57080126d5c35c4eb5708f92ad5cdb7ccb57503d22d5c2e2cf357178b2cd5c7e2cd35709e324d5c5f8ce3570c1328d5c7a4cc3570be320d5c594cfd5717b12f55c2ec4dd5717c12755c2924c49976ab858a95aae3e2266abac0691aaec01a7aab858996aae2e266aab8f8992aaebb2672ab84f194aae3bc662ab8bf190aae11f27cab869c972ae11726cab8ee9932ae2ce674ab85c5952ae3fa664ab8bb9912ae191678ab8f45962ae15d268ab8bd2922aece1a70aba97995d52a1570bc93055c7de481574ecb3f95c2c54be570d773795d60349e57672b3b95d8034ae575d93254659cae1002472ba1709ecaeb01a5b2bab169acae3f264b2b84108a4e2e6570d712995c320cc6571eb52195c2ed4fa570cf12e95c27c4da57722b2695c307cea570b152a95da4acca571f112295c2f24f2570d172c95c58d42ebd692b8646924ae1626712b8b89944ae3e26612b84f1904ae3bc67e2b8bf1978ae14166e2b8bb9938ae10e6762b9fdf958ae9a26662b84b2918ae194a7a2b864e968ae108a6a2b8626928ae3d8a2c00b915c30d42ebd522b8522988ae3ca2422b8bd89f0ae72161f94ae15c3454d857582b2615c2be4e8570ad92a15c7c44c85748d52765510ae183e782b845a8345ab05751cb3415c7c4490570b133815c5c4ca0571f133015d2354805709e33fe5c778cbf9717e337e5c7b8c9f9708f33be5c5dccaf970d9333e5d272c8f970d773de5d0f2cb7970c1f35e5d3b2c979717b139e5c207ca797083531e5da72c3fdd43cb86b89f72e19065dcb845a9b72e8b964dcb8f5a9d72e176a55cb868b9972eb3e60964a2e5d3b2cf39717b12ce5de5d4d3970a5132705272e180e71cb861a82c1aa39709c930e5c372483970bc93f65d9b2c9d955ecb86039bb2e116a0c7aa765dfb74ed970c352b65c22d4122d66cb840091b2e1ae27acba46a96b2e1a226acb84b092b2e2fc272cbb16594b2e1aee74cab165c35c485970c833e65c7ad4b9970bb53665d5734999772133daa5d32eb01a550caa65c2004c9970d712265c2a44f19715f12c65c77c4d1970bf12465d1d2ce1970d152865c3364c1975b4b2065c7c44fe971f132fa5d2354de9717e327a5c2c9cee970d932ba5c22d4ce970bb105a351d2e19b27b4bb9a596d2e17926b4b85a392d2e2c6a16a6b9a5c3234a6974e4b31a5c2c5486971f113ea5c2c4cba97171336a5c7c4c9a9709e33aa5c778caa9717e332a5c59cc8a970a0b3ca5c2e2cb297177334a5c21cc92971e8b38a5c5e94a297743330a5cfefc829736df3f25c7e14bc9716033725ced5c19494e4b85939d92e186a16a6ab25c35c4cc970c832325d7f34f49763932d25c7f64d49717792525c7de4e49708f92925c79e4c4971f392125c34e4f89708b92e25d3204d897488b2625c2454e8970d152a25c2c54c89767112225c5ffcf097578b2c25d012cd0970c372425c7cbce09716ef2825c26fcc097478b053f5012e17ee7f8bbf4197e2e16ee6f8b85cb93e2e13ee778bbdc59f60aaf1717ff33c5d410c18fd478b9ba29ee2e18025b8b8b3c9ae2e10ca4b8ba1d99ce2e3fda538baf1198e2e150e438b8bd39f62e193e5d8ba9409b62e191e4d8ba5459d62e2cb6558b8f2d9962e12b6458b8eec9e62e1696598b8fa59a62e1996498b86a59c62e2eb6518b840d9862e1236418b8f9d9fa2e77665e8b84419ba2e15824e8b86de9da2e137a08c4ab45c7ffccd170c9d2345c7aa4f51717652d45ccf642e816a8b841882022951716793945c2a34a5170c9f3145d4a0485170c8f3e45c596cb917095b3645c776499170b4b3a45c332ca917175b3245c246c89171f3b3c45c7a94b11708833445c20946d8d488b8f889c22e1626508b8b899822e3e26408b84f19fc2e3bc65f0b8bf19bc2e3dc64f0b8f099dc2e2d26570b8fc999c2e1aa6470b8ee99ec2e14665b0b84999ac2e13664b0b8b399cc2e11e6530b857998c2e1416430b85c59f42e14965d0b8b099b42e15264d0b8fe99d42e3d66550b8bb99942e3de6450b8ff99e42e1b26590b8f699a42e10e6490b8ef99c42eed66510ba4b99842ece22410b84009f82e1ae25e0b8b3c9b82e191a4e0b86419d82e2ffe560bb3b99982e2e32460bbf799e82e2d6a5a0b8f5a9a82e136a4a0b85da9c82e3e0e520b86439882e174e420b84eb9f02e185e5c0b84b79b02e3fbe4c0b861f9d02e3c7e540b84f89902e183e440b869f9e02e111e580ba6899a02e12ca480b864a9c02e3fda500b8eec9802e3e3a400b864e9ffcefec65ff386269bfcedcc64ff38f969dfce1a2e57f3acf999fced7e647f38f589efce172a5bf386a087912d7e70c8d25f9df7cce7e709c529f9c7eb4c7e70bad21f9c7e643c617df38400977ce3dca6df384f2937ce3f3a75f38be0957ce19ba65f38540917ce8da279f385228217ab3e7080134f9c5ec493e70bb138f9c3504a3e70a8130f9c5f0483e70a2128895fbce10025ef386b89bbce191a4ef386419dbce2c8656f3b17999bce12c246f386b09ebce16c25af3a9799abce189a4af3842e9cbceafda15e4a979de3d4191962f3840090bce1ae2) (ReplayFast.packedGroup 6 0x883233dc7c0cf4f7407b2d3dd91ecd4f71f0d253dc2234e4f74e9d293dc2aecc4f70b4b213dc20ece0a17c7b8f13971ee119e6c7b84b7931ee11de747b84f7951eef9765940b23dc2a0c88f7165b3c3dc356cb0f70b4b343dc2b2c90f70abb383dc58eca0f70bc3303dc588c13b9407b85419feee2f465fbb85d19beee3e1a4fbb910087b72ef7708e52bddc7ddc977567bb99c3836ba8f770b713dddc2a0cb7770aab35ddc2aec58814bbb85469ceee150653bb8bff98eee857643bb8aee9f6ee3fba5dbb841e9b6ee187a4dbb8bb39d6ee146e55bb8657996ee3dde45bb8f1f9e6ee1b7e59bb863f9a6ee112a49bbaf5d9c6ee2e3e51bb84ef986ee3dea41bb90bd9faee94361f0caf5dc2c54dd770d19275ddf2eced774abb2b5dc79fccd773fbf235dc7e84f5770cd92d5dd986cd57709e12fcd52aee2cf272bb85ec94aee2e0662bb97fe87cea8577543b1ba25f2ee3c165cbbb80698032d9770c8d265dc3294e97751cd2a5dc2a94c9771ec51a6c512eef03a1602bc5dc3234b1771fff345dd0cec91775a3b385dde4eca1770ad3305dc5b4c817709d33f9dc79f4be7709e3379dc778c9e771fe33b9dc3134ae770b8b339dc342c8e770bf33d9dc262cb6772c73359dc5cf4967736df399dc3114a6771f85319dc2f543c05433b84009f4ee14165d3b8f059b4ee13c64d3b86099d4ee15a6553b8409994ee11d2453bb826833a2f2770c8d2c9dc320cd2775a3b249dc2b4ce2771ed3289dc274cc27709e3209dc5f8cfc771fe32f1dc7e4cdc770a33271dc24ccec770b8b2b1dc32cccc77098b231dd0b84f47736df291d568ee191a6a3b8474928ee19d2723b85348cac2a4770803311dc5cf484770d3d3e1dc3134b8771643361dc29a4c2394c3b8bd99d0eed09a70b4aa1dc2254c8770b973c1d510eec01a4adabc1dc3464b07777db341dc2c54ffb5483b8b3c9c0eea502503b994e980ee12b6403b8b028bb72ffb70bf72fedd388cdfb7320327edcca74587977dba3ed95f6e3f4267db8bbb96f6a8fb733873dedc247c9eb55bdb84009af6e1ae24bdb8b3c9cf6e191a53dbb86d98f6e2cb243db8b029f76e17b25ddb8aec9b76e3db24ddb85fb9d76e9eb655db84929976e138e45dbab6d9e76e2c5259db8f149a76e1a5249db862b9c76e2dae51dbaac69876e3f2e41db8bb49fb6ed3425edb85249bb6e12924edb85699db6e4c461798ab6dc7bdccdb71df7236dd6b6cf5b708af3e6d56b6ec01a6adb8ffb92b6e6ffe72db857094b6e2dc262db8f7090b6e13c26020be6dc35c4b9b70c83366dc7f6499b70c393a6dc23c4a9b716af326dc583c89b76ff53c6ddf56cb1b7604d346dc2b8491b716e129ad5c36e17ee50dba7ad9836e1b2e40dbb0cd9fd6e3bee5f5b84e39bd6e3fee775aa7adcce1c9c45775bb6ad95d6e19b2675b8b7691d6efab67b5b857096d6e2dc26b5b8f7092d6e13c2735b8f7b94d6eb09a635b939290d6e1aee4120beadc7bdcffd55d5b8f6a8bffadab7167926add456ceab716b52aadc34fccab736c122adcd08cf2b77c932caddf124d2b70b1924adc36dce2b709e12b255456ee8b6615b86bb9056ec01a7e5baca09796e9cb66e5b8f749592a9cb731ff3b2dc2be4acb71f11332dc2c4c8cb717133d2dc278cb4b71de3352dc59cc94b71773392dc5e94a4b72725312ddf16c84b7406d059f5f16e6d825c5b9a119b16e44fe4c5bbe498303ae8b716792a2dc5b84c8b71ee1222dc2784f0b7505b2c2dc20bcd0b716af242dc5cdce0b70b192f6a5416ec01a605bae769016eb2827f9bb7cd97e6e4e4a7714b7cdc20049f370d713bcdc2be4af37097933cdc2d648f3752613dcdc5c44b73769a135cdc2c4c9737171339cdc7c4ca73709e331cdc778c873717e33ecdc7e4cbb370d5336cdc5d4c9b3708733acdc2024ab37272532cdd51848b371f853ccdc2294b3370a2134cdc5d2493370cf538cdc7c34a3375c4906075866e1802419b85b89fa6e2cf25e9b85419ba6e2fb24e9b851c9da6e3c72569b841399a6e185e469b86979ea6e155e5a9b8b049aa6ea7664a9bb0069ca6eb282529bb28d98a6e3d5e429bba8d9f26e15f25c9b8bbc9b26e3cb24c9b85ac9d26e3c1e549bbf8d9926e15c2449b84f09e26eb9da589b8f9b9a26e1782489b858c9c26e6e42509bb6b09826e13d6409b85d49ecd2fe3716792f8dc7c44de375b13278dc2c4cee3717132b8dc7cdcce3709e3238dc778cf6370b192d8dc59ccd6371773258dcdc84e6375c49298dc5e94c63715eb218dc2234fa371f4b2e8dc29d4da377479268dc7c7416c9751b98ff9546eb2361678b28dc59e48a370cd93c8dd986cb2370ae1348dc5b8492371ee1388dc2784a2371f37308dc2c648241411b8bff9f86e1ace5e1b844a8229adc3717ff2ff55386e2ece761b86579586e3c7e600cb30dc336463fd461b866c9ffaaf43774d52d0dc5744d4371731260d5286e926a165ab90dc341ca4371707310dc7bec84370afb3e0dc7bd4b8371731360dc5744c0354c1b9c59859c2e8370c012a0dc2dc4c8371679220dc2644f0370d912c0dc229cd0371747240dc7a9ce0371ef5280dc20a4c0371671200dce2cc3e197feb86bb8c7fabfd71f8737f5c22542c0d4feb8b6a9dfaef5d657eb848a99fae9dd647ebbf759efaea3d65bebb4f59afae8bd64beba6f59cfaeb01a53ebb00698faedbd643eb8f889f7aeed565deb8bbc9764adbd71f793795537ae100275eb86b8957ae12c265eb85b09bdaa8bd717ff3cf5c5cbcb3d7089504e75a7ae2ffe49eb861f9c7ae112a089ea8f5c5ffcc3d7096720f5c22543e4d7eebae1597bae91aa6eebada587c429dd717ff3b75cd51cadd75c2b3375c259c8dd70c9505935ebae10025aeb86b89abaea9964aebae159cbaebad652eb84b098bae16c242eb8bf89f3ae3fe25cebb7b59b3ae180e4ceb849a9d3ae116a54eb8483993ae18f644eb85e49e3ae15b258eb8f089a3ae162648eb8f899c3ae13c650eb8bf1983ae141640eb85c59fdae3d165f6b9b6f97fb2ded70b1527b5c3444eed7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65552033cc224ff4f581d2fd3c57e4df4f088f27d3c293cef4f7a072bd3c7b54cf4f175f23d3de86c10bd7ba78ffb96e9e2cf26ba78bff92e9eab4e73a784e794e9e3eae63a78bd790e9e133e7da78b4f9769ef5766da78bcf9369e844e75a785ec9389aab4f0d7732d3df2ec8b4f4c3b3cd3d3a34b34f7f2734d3c33a4934f08e938d3dca9ca34f568d30d3db8b4834f0dc93f53d0b84bd4f46a13753c7e4c9d4f08533b53cdc24ad4f581d3353c278c8d4f1de33d53c2d4cb54f0b733553c234c954f412724935ca9e100252a7864698a9e190642a7850e9f29e2c3a5ca784c69b29ea30e4ca7ac5a9d29e1b9254a7a1709929e8d4244a78fc99e29e10a658a784f19a29e3bc648a785b99c29e19e650a799aa9829e150240a7b9109ea1afe4f16792f93c5ffcde4f16592793c2be4ee4f17792b93c3364ce4f0b592393c7964f64f0b972d93d2074d64f0b132593c5c4ce64f09e32993c778cc64f1ee32193c7d4cfa4f17532e93c5dccda4f79272693c23bcea4f1ebf2a93c5efcca4f68752293c2c649c4d7927a4939649e824e692784f09ac4a924f08013893c2a04a24f08453093def541149412784009f89e14025e278b629b89e69725460a713c2dc4ec4f0a832b13c77b4cc4f1eed2313df24cf44f3ef12d13c236cd44f1f0d2513c2234e44f0ccb2913c7aacc44f1ebb2ffd5089e2cf27c27858c9ffeab84f08013613c3234984f50273a13c2214a84f0c853213c2134884f16273c13c7d3cb04f166f3413c7804904f0b013813da234175d50278b3c9809e948e40278b2c9ff1e2c0a5fc785ec9bf1e2bb24fc78f6c9df1ebc8e57c78fd099f1e138e47c7868c9ef1e10025bc786469af1e19064bc7b8e39cf1e3bba53c785ee98f1e2f0643c78fc19f71e1b3e5dc78b3f9b71e169e4dc78f479d71ec61a55c7a7469971eb16a45c786749e71e11d259c785899a71e195249c786348e672e38f0d7128e3c320cc38f774720e3c26d4fd8f0bb52f63c5f7cdd8f0cf12763c27c4ed8f089f2b63c34fccd8f088f2363c293cf58f76132d63d0cecd58f4b8d2563d68ece58f09e32963c5b4cc58f15d32163c7b8cf98f16932e63c24ccd98f08f32663d9554e98f1de32a63c304cc98f0d792263c7de4f18f0a932c63c58ccd18f17732463c29cce18f5d5b2863d5f34c18f6f8d2063d024cfe8f0aa92fa3c5cf4de8f16e127a3c7d44133177478bff95d1eb68e674784e791d1e133e7b478b4f910eab68f0d7735a3c3234968f0c8339a3d30eca68f600d31a3d3a34868f0ce93ea3c23a4ba8f714736a3c28749a8f161d3aa3c2634aa8f094f32a3c2a3c8a8f51873ca3c31a4b28f0ca934a3d62d4928f2ac121705c51e2ffe5147a5439851e14fe41478b479f91ef1760d4eaf23c2004dc8f0c8d2723c78a4ec8f1f472b23c315ccc8f16d72323c5d5cf48f0d192d23c7e84d48f4e8d04745291e1002724786469491e172e6247868c9091e3f427c47bc239711e2c526c478f149311e3e8e7447862b9511e2dae64478bab9111e9d1a1f68bc23c7ddcb08f37453423c2004908f0c8d3823c320ca08f6c073023d2bec808f09c73fc3c7fdcbf0f5a8737c3c28749f0f161d3bc3c210caf0f0c4333c3c26348f0f169f3dc3c5efcb70f4c3b35c3d8034970f4e8d39c3c3364a70f0ce931c3d461c870f58b53ec3c2724bb0f0dc936c3d0b849b0f46a13ac3c7e4cab0f085332c3c278c8b0f1de33cc3c2dccb30f0cf334c3c302c930f335538c3d31341501518784009861e162641878b899fa1e13c65e878ef19ba1e3dc64e8784799da1e2ee6568799aa99a1e150246878bf09ea1e2d8a15e4ad43d4a1c181d6a87b8ad859da950f568d3943dafb4dc595287866c98a1ed90e428784e79f21e113e5c87a18392b6ad90f76132643c35dce90f43072a43c7bdcc90f58b52243d5a34d7d9788785699621e2da668878ae99221e13c670878ef19421e182660878f719021e11e67f07b2aa97c1e2ee66f07853993c1eaf9a7707a04995c1e2dc267078b0891c1e58027b078b629dd32b60f0c8d3583c5ecc960f0b733983ca354a60f168d3183c59a4e825430784009f41e1ae25d0786419b41e14164d078f059d41ef976550784f19941e1826450785da9e41e15a659078bd99a41e16e649078b859c41e971a510784099841e19d24107aead9f81e149e5e0798d99b81e10be4e078baf9d81e2e62560785409981ee9aa460785e09fe82f40f0c8d2d03d4534d40f0c732503c7f8ce40f098b2903c780cc40f16032103c2f34f80f17ad06265701e2e621670b603c59e4980f0b193a03c271ca80f0d773203c7bdc880f1df73c03d001cb00f0cd93403c7fdc900f60073803c5adca00f09e1230d5801ead1a2724a003c7fdcfff7715b139257feed3aa6ffb8564967529ff708013bfdc35b4aff7177733fdd9bec8ff70b973dfdc2fdcb7f773fb35fdc220497f70d19217d5cfee100253fb8b3c98fee191a43fb8bff9f7ee1a325dfb8fd09b7eef5f64dfba17d9d7ee2c5255fb8f14997ee125245fb862b9e7ee3cae59fb8b6b9a7ee106e49fb8bab9c7ee9d1a51fba57d987ee2ed241fb858c9fbee15f25efb8bbc9bbee132e4efb84f09dbee2bd256fb9fbb87c42cdf71679237dc2f64f5f70d192d7dc5bb4d5f71e37217d52beeee7a72fb866594bee11b662fb8f9d959ea85f717ff3e7ddf1ecb9f7557b367dde3ec99f7087f3a7dc259ca9f7172f327dc30fc89f71ebf2a3d5e3ee2cf258fba7bd9a3ee18ce48fb85339c3ee16ce50fba2bd983ee163240fb8b639fdee8fea5f7b84f09bdee3f42564aa7bddedeceef7081d2bbdc24bccef71fdf23bdc2efca8f57b7b8b3c96dee8af66b7b858c92dee2dda737b8efb94dee3f42637baebd90dee9af67d7b8b1f9256abaf708af36bddc56c2e6d4d7bbe5d9d5ee3fee5940aabdc59e4caf70bd928bd515ee172e797bbb9e965ee1996697b846d925ee3e76717bab3d945eefcf6617baf3d905ee2dda17bebf3dd1fd419cd5e7b8b769b9ee2cfe4e7b869f9d9ee2d5e547aab3dc2a34ccf7) (ReplayFast.packedGroup 6 0x63b7842790ede89767db785ea976de3e7a6db79d6f9c0729b6f4e8d3adbc82a4ab6f600d32dbc2c3c8b6f5a3b04275e6de7f1259b78f869a6de111a49b79ca19c6de7e8651b78665986de3d5641b78f359fade16d65eb78eed9bade3fb64eb78f5d9dade856e56b784f699ade17da46b790e09eade2eb65ab78fad9aade16964ab78fa59cade10d652b7849598ade2dd223c2a15bc2a0cf96f599513e0572de2ffe6cb78492932de162a74b7a05b952de9c6e64b78b5a912de1b4e78b78f6b962de105e68b78f37922de107e70b7851f942de127e60b7ad9b8327a816f17ff3f9bc5f64be6f0827379bc295c9e6f0ccf3b9bc30bcae6f0d2f339bc7cbc8e6f0aaf3d9bc573cb66f7e37359bc3464966f7cbb399bd6504a66f1fa1319bd3a34866f4c3b3e9bd089cba6f57cd369bd4b5c9a6f4a873a9bd2074aa6f1779329bc2d648a6f1e593c9bc2c4cb26f1713349bc278c926f1de3389bc7b8ca26f1f53309bc5d4c826f17733c935f8de2dda5e37868c9b8de3f426356a71bc2a34ec6f0a832b1bd675ccc6f15dd231bc7f74f46f083d2d1bc5d9cd46f0a37251bc32bce46f1eef291bc78fcc46f0dbf211bc250cf86f1f432e1bc2e7cd86f0b71261bc59e4e86f0d192a1bc7e84c86f4e1b221bd30ecf06f59412c1bd5f34d06f6357241bc79fce06f52d7281bc2f64c06f6e2d201bc5c0cffaf0b592febc7964dfaf0b3b27ebc5cecefaf1f3b2bebc32eccfaf098f23ebc5d3cf7af0b4b2debc7d2cd7af0ccb25ebc7b2ce7af0aab29ebc316cc7af1f9b21ebc256cfbaf0cab2eebc7c34dbaf088d26ebd175cebaf0c892aebc7fd4cbaf0b892e035175e16e279d786049c632b3af080134ebc323493af4ffb38ebc2fdca3af5c2730ebd1b5c83af16293f6bc78a4bdaf1f47376bc315c9daf16d73b6bc5d5cadaf0d19336bc7e84888d46d784e39eb5e10025ad786469ab5eface4ad784429cb5e190a7826a96bc2004c5af0c8d216bc7ffcf9af09c92e6bc3724d9af1f79266bd0b84e9af46a12a6bc7e4cc9af0853226bc278cf1af1de32c6bc284cd1af0b13246bc5f4ce1af0b73286bc27ccc1af17f3206bc5c2cfeaf44932fabc5b14deaf0d2527abc2b14eeaf0a812babd7c44ceaf0c4d23abc5f54f6af0d112dabdf274d6af16e525abc2594e6af6a3529abd4a44e2696357840090d5e191a7d5786419755ef9766d57a61d9355eaf9a7557aead9555ea1ce655784f19155e3dc679578f099655e2d2669578fc99255e1aa6715785199455e11e6615784059055e15167e5785c59795e14966e57a1709395e6dbe7657a40e9595e2e2666578f899195e11267a578ef19695e2fc66a578ff19295e2c26725785499495e12a662578b199095e2ee67c578ff99715e1a166c5786459315e189674578f459515e15666457a94b9115e12f278578bbc9615e3eb2685786ac9215e2ffa70578ffe9415efb2e605785009015e2fc27f978b6297e5e19a26f97845293e5e3f0a7797862695e5e972e6797a38691e5ea5ce7b97863296e5e14ca6b9785118590a972f0d7139cbc2024a72f4cf531cbc7b84872f0c6506c45f65e10025d9786b89b65e191a4d9786419d65e150255978b189965e2dc2459784229e65e114a599785629a65eda6a499786269c65e10125197a74b9865e2e8241978fe69fa5e3d125e97844e9ba5ed52e0964a74bc2004ed2f0c8d2b4bc320ccd2f0941234bc7734f52f7bed2d4bc3594d52f1643254bc3394e52f0ae506d154a5e1002629786b890a5e191a7c9786419725e3ffe6c97a3f39325ea22e749784049525e11a264978ff09125ef62e789785409625eb1da68978b709225e108a70978ba09425e158a609786269025e3b9a7f1785e697c5e3eca6f17840193c5e1aea7717861195c5e2d0667178efc91c5e1772097cbd8bc35c4b62f0c8d358bc320c962f16c5398bc2294a62f1f85318bc3134862f52e73e8bc590cba2f7917368bc200c9a2f1fc33a8bc77e4aa2f1649328bc2d248a2f78d52a765e45e1ae2591786469a45e3d5a49178bd69c45ee6a60be4a88bc2004c22f0c8d208bc320cfc2f1ee12f0bda85cdc2f0a81270bc3344ec2f17e12b0bda7d4cc2f7bed230bc3134f42f08bd2d0bd44742c856a1786b89285e191a721786419485e108a621784529085e158a7c1786269705ed02e6c178ba09305e3d1274178b449505e3eca64178efc9105e113a78178ae69605e72121642b40bc2004902f0d71380bc3234a02f0c83300bc2504802f1dcd3ff3c2f34bfcf7bed37f3c7d949fcf08033bf3c590cafcf098933f3c5a8c3bf147e784009ef9e1ae25be786469af9efdce4be784049cf9e3dc253e7859c98f9eabce43e785409f79e108a5de786a89b79e2e824de784529d79e13526354aaf3c3234cbcf17e122f3c5b14f3cf69f52cf3d33d4d3cf08a524f3c3134e3cf0c6528f3c2994c3cf791320f3c34f414457ee7864697b9e19066ee78ff093b9ec5ce76e78b6295b9e114a66e78fc291b9e189a7ae7a38696b9e18ca6ae7853292b9ea5ce72e7911e8590aa5cf085d257a58b9e100242e786469f39e15025ce7ac769b39e2dc24ce784229d39e158a54e7bdfa9939e189a44e78f8c9e39e2c6258e784d49a39e2e7a48e7b69a9c39e3cf21698a873c2004c1cf1fff2073c2c4cfecf0b732fb3c5fccdecf58b527b3c2724eecf0dc92bb3d0b84cecf46a123b3c214cf6cf1de32db3c33ccd6cf0c0b25b3d3134e6cf0a8129b3d7c44c6cf084521b3db4341a217d6786b89759e2cf26d6786419359e2ffe7567868c9559e3f426567bdd39159e136a796785da9659e1486696784eb9259e12de71678bef9459e187e61678b1f9059e19e27e6784f89799e113e6e67b3339399e1a7e766785ec9599ed2b64e26b333c59e48ccf0cd93d33dd84cb4cf78873533c33a494cf08e93933db19ca4cf0a0b3133d0c1c84cf09e33e33c7b64b8cf4b8d05275b19e2cf24c67ac339d19eb60e54678aec9919e13c6446784479e19e3dc63088ac33c33a4d0cf08e92433d6c1ce0cf09e32833c7b8cc0cf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78af8b46962be2f5a68af8401922bec83a1602b857c2004a15f0d713057c79a4815f33553f97c3084e8395f2f99c385c7ade5f0c012797c35c4ee5f08652b97c23d4ce5f0a892397c2024f65f1fe12d97c2f94d65f0cc52597c7a94e65f26c506d254cbe2baa632fabb099382865f1dd530e75f4be151a5d2f8fa69b4be100e4d2f85679d4be19de552f8af794f3aca5f1ff72297c23dcf25f08012c97c7754d25f74ed2497de73ce25f0a2105d8544be8ec21f0cb097c35c4825f1f253f17c5eccbc5f08733717c31cc9c5f09e33b17c5f8cac5f1fe33317c244c8c5f1f933d17c7c4cb45f0b933517da554945f17113917c2ec4a45f0a490408588be3c6e422f865a85b9af85f17bf2e17c32d43e2d6c2f84149deea985f7f63257d5d0be2d2e542f8ff3990be112e442f860b9e0be162e582f8f7394d0ad05f0d7b2417c2b1ce05f77bb0fab540beef76602fa667972da805f77bb25475ff3e2c8e5fcfbfa785deadf9f0b7127e7c3424ef9f0b092be7c799ccf9f172723e7c2b9cf79f42632de7c3254d79f1fed2f8152f3ea5c273cf865a9cf32a79f509305f758f3ead6a0936a1e7c58d42dbd7dcf86009773eab9e3122b6e7c5f849b9f1fe13ae7c78c4fed955cf8fe28ec2acb9f17ff22e7ddeec192d79cf8f499673e172669cf84f19273e3fc671cf85059473e18e661cf9fdf9b2ea839f08013f67c35c4bd9f1e793767d6b3c9d9f17713b67c5924ad9f7d913367c7ac48d9f15d53d67c250415a15acf86b89ab3e191a4acf86419cb3e101252cf843c98b3ed9c242cf8b419f33e2d465ccf84019b33e179a08bca667c3254be9d74cf86bb9533e3dee64cf86cb9133e3fee78cf8efb9633e2eee68cfa8679233edb1e70cfaec785fbaa19f6d8f3067c5fbc819f5ff530275fd3e3dd2715aafa7c365cde9f0d773ba753d3e13c2528cbba7c3234ae9f0c8333a7dce3c8e9f0b8d3da7c3074b69f0a1d35a7c5874969f084339a7c319ca69f0d8331a7c5a7c869f1e1f3ea7c7e84ba9f0d1936a7c20049a9f544f3aa7d993caa9f09e332a7c7b8c8a9f1f933ca7d0b84b29f481d34a7c5c4c929f1de338a7c5dcca29f6e4f30a7c5794829f16c53f27c2a04bc9f16e136275b93e10024e4f8bf09d93ee61a564fb62782a02cc9f0b132327c2dccf49f58b52d27c2724d49f0dc92527d0b84e49f08532927c778cc49f0c0b2127d313cf89f730d2e27ddf84d89f084506b25313e3ffe744f8b7a87792a89f08f33227c33cc889f09e33c27c778cb09f0b133427c214c909f42e12c5a5c13ef976418ea827c5bb4ef1d604f8fd09fe3a809f1edf31ab5fe3e113e5f8f86cf9be3e1a327abaa7c7c7e8411ed778f840095e3e191a678f844291e3e190a7b8f8b3796e3e3c026b8f858092e3ee04e09aeb9c7c271ca71f177731c7c7bdc871f1ff73ec7db63c19ed5d8fafbd85adadb1f5b37047b5363e2ffe758f86149563e118e658f8b2b9163e12ae798f84eb9663e3fae698f861b9263e2c6e718f8fab9463e192a618fad9b82d5a831f3fbf31ab5fa3eb96e5e8f85cb9ba3e2ffe4e8fa5479da3e14ae568f8f2b99a3e3dae468f8beb9ea3e106e5a8f851b9aa3e97ee0d56a547c203ce51f17ff2947d523cc51f0d152147d83b4f91f1e9f2e47c5ebcd91f0c9f2647c573ce91f4bf704cf5523e16e2648f8b3c9123e1506788f8bff9623e3ffe688f84329223e801e708f84449423e2fb2608f851c9023e2c727f0f841397c3e199e6f0f856793c3e185e770f869795c3e165e670f8f9791c3e155e7b0f8b0496c3e3c126b0f8ba192c3e2b9e730f8f6794c3e1a32630fae3b90c3ef81e7d0fb9079743e2cb26d0f8b029343e17b2750f8aec9543e3db2650fbc079143e7f12790f8f579643e2f1e690f9d239243e3e1a710f84469443e4d8e610f8f719043e17c67e0f9a1e9783e13c66e0f8bf19383e1996760f84f99583e2d16660f8bc59183e10b67a0f9b6f9683e11ea6a0fa25d9283e132a0bd4b907c59e4a41f3f153107c332c841f1deb22075f03e2cf25c0f84509b03e5a824c0f86a59d03e1696540f84f59903ef01e440f990185c12f01f16792c07c5964d01f0bd92407c5764e01f1eaf2807c783cc01f26c727bb5003e8bee7ff7a6fb97fded5ee6ff7b1fb93fdeb7ee77f7aabb95fde97ee67f784d791fde2d9e7bf78f0f9dddab7ef081d35fbc24bcfded4bf78b3c9cfde86ee53f78b029f7dac7ef08cf21fbc23bc83ed7df79fc4977de3e1a6df7b2fb822329bef17ff3afbc5cbcabef1ebf20fb597de936e0a82a2fbc59e4f3ef0a832cfbc5ffcd3ef1e2724fbc369ce3ef0a6728fbc259cc3ef7af70593507de6e8a7ef78b3c97bde15066ef7b57b93bdedeee76f78f8295bde3cde66f78fb791bde135e7af7a1bb96bde2c0a79b6b57bc59e495ef0a83397bc27bca5ef093f317bc2efc85ef0b1f3e7bd0ddcb9ef1605367bcfe2499ef1f0d3a7bc2234a9ef3943327bcfd0c89ef0ccb3c7bc7aacb1ef1e6b347bc2dac91ef1ddb387bc7f6ca1ef1ebb307bd0adc81ef23393fbbc27b4beef0bed3d5b5bdde3eee7776a7bbd3a3496ed7777b2bb95dde17ee6777aabb91dde86ee08f6bdbbd6074b6ef621d35bbc37248d414b7798449cdde76ba5377a35098dde1b9258b4a1bbc59e4faef3f152ebbc332cdaef757726bbc2c6445317577a87a9dcf2aaef483b050f595de2cf245778b2c9e5de2c0a597784029a5de17b249778aec9c5de3db2517785fb985de1a324177af3b9f9de653a0a1eaf3bc2a0cdcef7677273bde6dc183d7677ae3b959de8cee6677aa3b8303a8cef0d6d3d3bc9b1cb4ef1f1f353bcfe2494ef1f0d393bc2234a4ef3943313bcfd0c84ef0ccb3e3bc7aec856d5c778f059b1dec01a4c7786099d1de10263a46aa3bde1dcc8ef4db7223bc840c2fdd78778541961de748e68778f71921de17c670778409941de13c660778bf1901de18267fb78f2997ede11666fb784f993ede2d1677b7862995ede2f1667b78f0591ede85c27bb79b6f96edef36e6bb786b892ede190673b78fff94ede161e) (ReplayFast.packedGroup 6 0x793f8fff964fe6a8e693fae50924fe83da08beb89fc2aaca27f1eab309fc36ac827f0b4b3f1fc332cbc7f1ecb371fc20ec9c7f08db3b1fc26ec5cf5563f840b998fe116a09aea31fda8fcf47f08172d1fc58d418dd6a3f8400928fe1ae2723fa765948feffbe623f8b80908fe3cc27c3f84b0970fe130e6c3f8623930fe18f6743fa546950fe196a643f859a910fe1626783f8f89960fe128e683f8483920fe13c6703f8bf1940fe1416603f8439900fe7f7e5d5abfefd3f7cbfbf16e737efc58d415ad4fdfb5a59df7ec9be57dfb5ef9237acfbf0a9723efc2cd412bd7bdf868b96f7e166a085eb5efc35c497bf0c8339efc5e14a7bf6adf31efc7ad487bf0db53eefc2ed4bbbf163f36efc7a0c9bbf0d173aefc32d4abbf0d3f32efde77c8bbf0919346f5e77e2ffe59dfa76f9a77ebab649df8fd99c77e3bc651df8bb99877e3de641df8f859fb7e3cca5edf8bca9bb7e167a169ca76fc5ffcedbf3fbf2b6fc23b4cdbf0a0b236fc278cf5bf0b732d6fc5c2cc5a96adf86bb92b7ef9be72df854b94b7e1a3262dfa61d90b7ec01a6e92be6fc32d4b9bf0d19366fd30ec99bf5e7b05525d37e987654dfb00695552c9bf1f17226fc58d419bd78df85939637e116a0b46b46fc27849fd548dfa1769c37e166a50df8b1a87e7ac1bf0801206fc35c4febf0a0b2fafc582cdebf1e0b27afc278ceebf17e32bafc304ccebf557523afc7a4cf6bf1e532dafc314cd6bf081325afdb38481c1735fb7b082022a6bf6a5f31afc7b2486bf0bc93eafc2be4babf1ef936afd80349abf4c813aafd957caabf682f0f735957e9cbe455fb4af9e57e1a4e595fb54f85ebad2bf0b7124afd057ce2bf0b0928afc7d9cc2bf671f04535057e9fde7e5fbbdd9797e9eb66e5f854b92b6a9cbf0c013b2fc2dc4acbf0841332fc29048cbf1f093d2fc591cb4bf4adb21cf5a97e18024a5f85b89c97e963e525f86b69897e9902425fb4cf9f17e10825c5f86209b17e14824c5f8bb09d17e3ec2545f84709917e19c2445f8f849e17e2c8e585f8f039a17eaf3e485f868c9c17e11b2505fb0069817e95b6405f85039fe7e43825f9f8b839be7e3eb64f9f98919de7e3e960c9aabcfc59e4cf3f0a7b23cfc20a4f73f0d192dcfd30ecd73f600d25cfdf67ce73f439f29cfd2b6cc73f1659320f50e7eec3e7302becfc59e4bb3f7fcf36cfc351c9b3f7c933acfc5d6cab3f319332cfc2d2c8b3f09b93ccfc3674b33f096b050c5a67e2cf2499fb74f9c67e2c6e519fbf4f9867e3dce419f84149a0bafd3f0d192f4fc23649ddd6e9fb94f93a7e1a4e769f84f795a7e2f5e669fb3dd91a7ed53e7a9f846c96a7e1a32443ab54fc59e4953f6c2f060b5ca7ec93e529f849f98a7ea502429f8b2d9f27e16965c9f8bad9b27ef9264c9f90e09d27e167e549fb7c78287ac93f771f224fc5964f13f0cf92c4fc2364d13f6b1f244fdd06ce13f1679284fce61cc13f7c93204fc3364fe3f5aef2f8fc59fcde3f1e97278fc20a4a2b5771f868c95c7e3fee76eeb38fd2b6c90d9471f9d5c9ec7e2d165b1f84228e672d63f08a727f752c7e3fee731fa64094c7e13ee631f868c90c7e98767d1fb0069747e3eee6d1f86009347e16e2751fb40f9547e1082651f86209147e2ec2791f84709647e3d02691f85c09247e3c0e711fa30f9447e95b6611f85039047e7ff67e1f96839787eec3e6e1f8b589387eb1a21706bb0fc59e4ac3f0a7b330fc20a45df9461f8b3c9e87e2cb25a1f846c9a87e14f64a1f84149c87ec43e521f977e9388ac43f1679210fc20a4f83f641f2e0fdff3cd83f0d47260fdf124e83f66192a0fcf16447c5641f9fdf9107e1ab2781f8fac9607ebab6721ab40fdffbc903f08a7380fd21b4a03f4adb300fc5964803f08d93a0d5ffbe172e5fefb5f79bfbe8fde6eeea7f7c59e4efdf16172bf7c20a4cfdf5cb7201751fbe2cb27befa61796fbe19b2179eb5f7c2a0c97df2a8739f7ce61ca7df1edd31f7cf92c87df3c073ef7c2574bbdf59ed36f7c2f0c9bdf25833af7c26ecabdf1ecb32f7c36ac8bdf47613cf7d6eb4b3df1f0d34f7c7bd493df4adb38f7c5964a3df4afb30f7daa1c83df0ad93f77de0ec122d5eefa56d94ecadddf4adb237753bbe1ada76ef977f95bbe7f1666efafcd91bbe19ee7aef99c3823dab5df60833577c7fb487654aefa9d98573ae5df08e52977d3a34c5df481d2177d513cf9df0b132e77c5c4cd9df1f132677c224ce9df09e32a77c778cc9df17e32277c7f8cf1df1ee32c77c5a4cd1df1f932477c7d4ce1df1f332877c2e2cc1df0a932077c254cfedf17732fb7c322cdedf0d9327b7c7a2ceedf0ab32bb7c2ddccedf5faf23b7c7fdcf6df76132db7c2e5cd6df7d6f25b7ced74e6df26c729b7c23a4c6df0ce921b7deddcb95d7d6fbfa7975be9ade6d6fa3128303a9adf08f73ab7c5bdcaadf0d3732b7d05bc8adf165b3cb7c356cb2df0b4b34b7c2b2c92df0abb38b7c58eca2df1edd30b7d51bc13b9416f85469f9be111a5e6f8f869b9bee9aa4e6f867a9d9be13ea566f8afa999be4f82466f9dcf9e9be8f765a6f86659a9be3e964a6f85a59c9be1836526f848d989be1876426f8bcd9f1be76b65c6f9a239b1be3dba4c6f85269d1be3f3a6f2eaa37c2a0cc8df0d9d2237c2674f0df0bc32c37c5974d0df0a8d2437c2334e0df3ef12837c236cc0df1f0d2037c332cff5f15f513e057ebe191a6faf864193ebe1ada77afb75795ebe3bba67af85ee91ebe2c6e7bafbcd796ebe163e6baf919c92ebe3fda73af84f694ebe17da63af846d90ebe2cfe7daf9f78976be19966daf8501936be2baa75af8f55956be3dbe65af84af916be8ec274d4bcd7df134b35f1edf34d7c7754935f09d538d7c59fca35f095f30d7c7bb4835f1ded3f57d1894bd5f3ef13a6a5babeec264eaf85cb9dabe611256afbb0e99abe19d246afb10e9eabeb95e5aafa5579aabe3fda0c0ea557c59e4e55f0b0f2957c213cc55f1f1f2157c5b64f95f46252713572be191a6caf8641932be6dbe74afb6e7952be839e64af8efc912bee15e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa041bb09b0106162680418b89bfe063e26bf818449b7e0611ee9f8184f1bbe063bc6af818bf1b3e063fc68f818f71bde062d26b7818fc9b5e063ea697818f99b9e061716a7818549b1e0612a687818bb9bee061916bb8186c9b6e063d169b818559bae06f396ab81a5b7b2e06844e676ec5c0e8405e70315e759c0c59e5a703082931df64e062c6a1edef1c0c23954703f68161c0c26550703a5817ec0e90057b03d5816ec0c205d3b03169776c0c225d5b031fe766c0d0bb51b03535f7ac0c7e856b032887050b756062cf295818414b9606166a63bed2c0c2f258b03177742c0c2e85f30316795cc0d8035b3034c3b4cc0c7fddd303c18154c0c341593030b1944c0d089de3030ad958c0d0cbda303e18148c0d7cbd0601e181849aa8606d1be0ab6e0c0c203d03030bf77f40fba057d0308d96f40d5b853d035eef29af7ba0615b2ae81a197b3a06aaea8e81a9d994d7bed0316795b40e3205ad030d054b40e9005cd0316b15340c2f258d038a814340c2e85f5031ff75d40c2bddb50342274d40c203dd50385015540e0c05950368df139262a061002f2818646aca063e0ad2818442a4a06190ae28184aba8a06199ec2818f37a0a063edefc818f77af2061602dc81bc26a720611b2ec81b097ab206135ecc81fa4096eb3190317775a407d206186a0c6eda40c7fdd2901d481861a87b7b29030b717240c59e54903cb016240c7b25090308297c40c5f2571031fc96c40e8205310316977440c225d51031ee76440c305d11030b177840c7f9d61030c896840dc4fd21030a177040e84052201a081fd80b02078e0280818492bfc06f976bf018bd0b7c0698769f01cb80bbc0617eeaf01c680b3c06b2828f018552bdc062f0ab701b1e7b5c068c4a0b5ecb80c357dce0385012d4869c06186a09dee380d9c450e0370bf46807ec06101ebb0185fbb6c077a029b019443bac063d9eab01b22694d7b960316f74580ee405e60316b15980c2f25a603080f4980fb405c603bd01418068c069876c301856c9873b060328877e80c2d5dc201bd01be5db74062f429d01846c92b6bda030a355680c30d59a035ab54680c2b65ea03c5015a80c7fbdaa037cbb4a80c5e85ca033fbf5280d30ecd975c501847ba14062f0af9018bd09d37b7203e9016c80c5a5d3203163531df7a40617eea901f880b2406c77e8901d8809d0bbe20316350af36c406c77ed1018ff3a44063f42535ef080d9eec8fb5a101ff00b04073c028101df00958fbfc035ecb5f00c2c55bc031fa1231f67806ed96ee01fb00ab8063c3ece01858aa38063f424fdefb00f30056c0357bf6b00c2cd52c0386017300c2d9d4c030b1f6300fb004cfbd8601f500be80610f6ba018efdb6806190e9a01b83f8281bd403f2015500c269d94030c1f4500fb004f7bdf2018400ac8061ae2d201de00a48061122e2018648a88061522c2018ef8a0806f1befc018fd0982fb7803487f6e00c5b3d38031dcf7600c2c5558031fa135ef730067e8e8c01858abd0063f42b401a970b5006196a9401b1e6b900619ce6bded200c59e588031fff4200c7865f0030d055c00c5815b0030b194c00c5dddd0035fff5400c221d90030a874400c5e9de00315d75800c2f7da003083f4800c24fdc0030b175000d8efd800316d54000c22d4ffff6c7f3e7f57ffe11f667feb7ffc5c1c9fff31233bffc7bd4afff34a7044d59ffe3ffe47ff85cb9effeabfe5bff8aee9affe148e4bff8bb39cffe11ce53ff865798ffe3c7e43ff86df9f7fe157e5dff8b4b9b7fec77e4dff845a9d7fe90fe7cfeaaffc7ffccbff577f22ffd03fcf3ff66ff2cffc7eecd3ff15fb24ffc5fece3ff168728ffc361cc3ff0c4720ffc31ecfdff09472f7fc2decddff0cb5277fc8a64edff7f4f2b7fc7e84180d66ff8fff91bfe2bee7affbe7f96bfe124a6aff9fa392bfea5fe72ffb7e785d1aa5ff63bf0af358bfe3ece42ffb1df82a5af9ff64ff2e7fcfd1cd9ff70ff267fc7e84e9ff0cb52a7fc59fcd50d64ffb87f913fec77e78ff8fb3963fe2e4e68ff8f63923fe3f427f4eb87fc2a5ca1ff09e7307fd9134fe9d40ff8fff9fdfe130e5f7f8b339bdfe2e7e4f7f8f8b9ddfef85e63beabbfc320cceff1fff23bfc57f4f6ff497f2dbfc210cd6ff0c4325bfc261ce6ff0c6729bfc599cc6ff173f21bfc7c5cfaff63bf2ebfc2cd4daff16d526bfc22d4eaff165f2abfc787ccaff178522bfc2c54f2ff16ed2cbfc7e84d2ff4c3b0552525fe1002717f86b8945fe877e617f86e3905fe99027e7fa7df979fe2daa6e7fbd3f939fe3cc2767f8623959fe180e667f85bd919fe3f424deabd3fc320cb4ff6c7f353fc5e0c94ff1f83393fc2d9ca4ff0b1f313fd9f7c84ff0b153e3fc5e14b8ff1fa12e6f5b1fe80fe4c7fa23f9d1fe90fe547f8b67991feb0fe1736a23fc307cf0ff0db72c3fc7e84d0ff09e13d75521fe9d96707f858a941fe2dda607f8fd094efa80ff16c73fdfd0cfcbf7f09e137dfc7e84a9954fbf8fbd9defec77e57bf854b99efe1a2e47bf8bf39eefe168e5bbf850b9aefec89a4bbf858a9cefe2dda53bfb8279eaeac77f77bb3f4750efe124a7dbfaadf976fe1b8e6dbf8fff936fe2bee75bfa8df8579aab7f1fff32dfc7eec8b7f15fb3cdfc5fecb37f168734dfc361c937f0c7b38dfd7b2c86ed51bf8b3c986fe105241bf845a900bafd7f76bf2f5fd5674dd7f0c35275fda37c136d76bf868a95afe9d1a66bfa40e91afec01a7abf858996afe2e266abf8f8992afe112672bf84f194afe3bc662bf8bf190afe3fc67cbf8b49972fe3f266cbf8fa9932fe3e6674bf85c5952fe152664bf84a9912fe2ee678bf8645962fe1b2668bf8f45922fe15664b6eb85fc30d42ded50bf98c387b72c17f1679205fc2c54fe7f16a72f9fddcfcde7f0b47279fc58d4a67d773f864695cfe1792673f856c91cfe13627b3fa69f96cfe3d266b3f85c992cfe2f26733f8fc29e332a67f0829319fddeecb96d433f8b3c9f4fe168e5d3fbc6f9b4fe1052402ea69fc2f24ea7f0ad92a9fc5e84ca7f435506d8514fe2ffe) (ReplayFast.packedGroup 6 0x83a186abbf686162abda18bd0b7687db42d9a0ced0d42fc13b9eda186b8ab68613a6cda19726a3686d342f5a18ff1ad6861492224aead0c24952b43f9a172d0c5d5d4b430d1562d0c2e850b434e8d6cd07e686adaab9a1861a82b5bb3430ba11449666863ef6e9a184e3aa686151ac9a18541a26862ffef1a1d810ac6862d62d1a185e4a46879542e1a1841ea8686187ac1a18561a06862d86fea18f23afa8611cedea1863fa7a871d42eea1848aaba86192acea1db50a4b031d43e6a17b50e9c056d43171f6b50c2c552d43fb412d4879a872582a6a1868ab1a86162a86a185cfbea862e3ebaa1a8ddb6a868ec29aa18b55baa863e96aaa185cd8c5eb9543ed214550e4b05e54309155950c3455a5430b154950c2fddc54337455150c300585430b714150c2e5df943a4a15e50c2905b9431f614e50c3385d94317095650c7c2599431e814650c2e05e9430a075a50c781da9433ffb4a50cb41dc9437f9f270f692874142c4a18693a1286159ef8a186b7ae2861b5ed8a18bd7a62867b0ee8a19c7daa2861396c8a18ae5a228614def0a185a5ac2861996d0a18f7aa42861556e0a184ad944bb41430c016050c2dc50143bb217f90c36457e4317916f90c34253e430b097790c229d5e4317276790f5c851e431ea77b90c7bd56e431fc5046a75c861b36972185cdb9c861696a7218fa5b1c86107687218fadbec862d762e7add90c2dc5b6430a834d90e7485d6430c755590c287d96430c9f4590d4a05e643165b5990c256da6430b4b4990c332dc6430d4b5190c226d8643175b4190c246dfa4321c15e90ceecdba437dcf0faf67486eb3a08f6f690c5b555a4366916690c2b651a43f9217a90fed056a4355756a90c2e852a435c777290c9b1d4a4368df6290fd0850a4336df43107e486162ab921e090b6487ea8299218f71ba48617c6a9218409b248613c689218bf1bc4861826b1218b45b44862f1691218f05b8486aaeaa1219363bc083824368df4090d55d5fc43f4215f10cdb7dbc4386214f10c9b1ddc430a0b5710c582d9c431e0b4710c278dec4317e35b10c304dac431e934b10c314dcc4308135310c20058c43d22106b8618861002fa2186b8ae8874442da2184f1a68863dc6ea218fc9aa8861416ca21f810a28861b16f2218609ac8862f26d22185d8a48862f62e22185289cd7b44430c836110c7a4d04430b337e10c5a2d784347ab6e10cf37d3843f0217610c780d58431ee16610d837d18431fc3055c7d0861002b42186b8b5086171694218bc5b90863f16a42184f1b10862fc684218609be0863d26b821a3d5b608617c698218b29ba0861762a8218b70b20863dc28821b54582a03e04336df388e6c0862cf2d0218bffa40879f82e0218423a80861acec021864ba00861052ffc1a1e7aff062ffedfc1b2e7a7f077882efc184cfabf06122adec0e7e0e0f051f8397c17be0f4f056f8309156be0c22549b1d97c1e5e0b9f07db82a7c1848ab1f061a2a87c1858abef0617eebbc1cde0b6f06100e795ecde0e4f05d78308fb55e0c371d6701cbc18f23a2f0611cef3c1c0e0acf061a2adec0e9e0c35edbb8193c18ba3b8f06162ea3c18ff3b0f0614f6fdc0c1e0d21fc979dfdc1850baf706adaa1616eee0c2b1d3b83b3810f737b70611f6adc1ef60b370699028dc19ba2bd70616e2b5c18b3cb57062dc695c1f4e0b97061a12a5c18584b17063cce85c18473be706114eb9c1a08db670690da99c1d200a4403d38381c154e0e47059383089744e0c7f9de383161758e0c2255a383a40146c0647062cf2e1c18414a87076702c1c1a817914fb038316977f60c2e7d7d83089559c077b0611ca9ec18b3cbbb071d82aec19ba2b3b062dc64c80c760e6b05ed8337455b60d3205ad8316794b60e9b05cd8308290af369b06999ec6c1b17fa1b07e702fac1ed60aeb06124af2c0ed60d6cdc2e4d9ac18fffbab06158eaac185ebb2b063dce8ac1a6c7ace03e5830c955960c371da583402f0af364b062cf2e2c18bffa8b063ffec2c18b58a0b061792fcc1e0a0af3062bfadcc1856ca7307f182ecc18f43ab3062f0eccc18423a33062c8ef4c18f23ad3062dc6d4c1fda0a53061742e4c1ae3ba93064d8ec4c19fc5a13064e4ab340fc60d3205718316796c60fa305318316e31ba27a3061506a8c1d060b23062bba88c18561bc3062d86b0c1fda0b43062e3e90c1a716b8307d2820b9ed060c2a0d8183cf414060c7b0dfe8309c35fa0c2efdbe83fb414fa0c247dde834e2d57a0fa5043d3dcf418bffa3d070e82f741851fadd06127ed741fda0a5d06143ee741864aa9d06670ec741f4a08327b0e83bb411ba27ed063baa8240dda0c2dddb6830dc74da0e5505d6830ba155a0d803596834c3b45a0f8d05e683432f59a0fa905a683481d49a0d3a34f57de3418646a8d061906c3418eeea0d0617bafd4184f7af507fc82dd418400a75063baaed418b76ab506b9becd418501a35068e3e0ca4faa0c20056a831ea16aa0c3284150195418b3cb95061a0aa541f8a0b1506172e85418ffbbe507d282b941a29fb650752829941b3dd85ebbd2830ba13b5f6a5068a7ec941b981a2506670e0cf6f8a0c2495628317a168a0c775522835e7b70a0d30ed4283652f065270506bf9a81418ffba7903fc830b1f5f20fa905bc830c953977679066e8aee41a640ab906101ece41e520a39061742f641b006ad9069876d641bfa7a59064e4ae641be97a990617eec641f520a190611b2fa41b350ae90613eeda41847da69061b8e72eef520d14fd54834aef352f72906f9768a418bd0bc906fe9eb2419392b49073a029241a40eb890611b27612d120c5ffd8483ec410bfb609061792fc41be5da7103788317ff6e20ece04192d9c418bd0a8c03d883e3815620e2e05988316b14620c2f25e88317775a20c33dda8831ff75c2065107a9020b1ef220d20754883574d6220c7b7d0883532f7c20c20d412bdb84185fbb6106101e98418fbbba10616eea84184fbb210617428841ae3bbc10611b2b041a746b4106a69a9041a40eb8106a89e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe5e18400a97861ae2c5e1d200a1786122af9e1844aae786192ad9e184e3a678703c2e9e184b0aa7861ac2c9e185b0a2786130ef1e18623ac7863ee2d1e18b78a4786180ee1e1b70da878616f6c1e18fd093d3b03c308f77f70c5bb57dc31df76f70fb7053dc3487f7770c2a5d5dc30d9f6770c58d51dc31fa120277db8613f6b6e18efdb5b86184e96e1862bb9b863c5ea6e18457b1b862fce86e18b9bbeb8758c2bae1b46fb6b86116a4f8ecd70c59e5d5c3a9615570c27ed95c31dfb4570c309de5c317e75970c20a5a5c34bd5563064b862d62e2e185e4a8b861742fce0e170c311505c30b3d0bca7f3866e8abce18fbdb73863bee9ce1a640bb3862cf2ace18b71b33863dee8ce186cbbd3862eeeb4e184e3b53862cf294e186bbb938752c2a4e18682b1386163284e185fbbe386172eb8e18407b6387a1c298e1bfe7ba386844ea8e18fb3b2386155e88e184f7bc386127eb0e1b570a8983a1c30c8d4870c320dc1c315fd5070c2b6581c3c7614070c7775fec30bdd5fb0c591dbec31f674fb0c2abddec309ef57b0c24fd9ec3a26147b0c5b55eec3e7615bb0c2455aec308954bb0f91041b3de761d120a9d86162a9440e3b0c7ddd0ec3f3617db0e4b0576c3f1416db0fa50536c316d575b0da37d56c3453f65b0c371d16c3177b51207cd86122ab361868ab4d86162a936185bbb8d8613eea361e6b0b0d8611ee83618f03bf5862ef6bd61b46fb758618029d6185b8bb5863ec2ad6186709bffb9ac3a56146b0c5b55eac31dd55ab0e8305aac376bf4ab0c2455cac36e232711695861b8ec561ecb0a1587f882f961f4a0ae5868a7ea240ecb0c245532c30b1574b0dfafc11eda9618efbb25862cf289618646bc5862ffeb161ce30b45862f1a91618fc6b85862bbaa1618623b05862c8e816185b3bf9863ecebe618b1bb7986155e9e6184f7bb986127eae6185dfb398610fe8e61cb30bd9862daab661d130b5987d8c20a96cb30c59e5ccc3fa615330c2a5d8cc308294330e4e0558c1fa618b58ae98744c2da61b348a69861742ea618f6faa986186aca61841aa2986163ef26184afac986162ad2618bc2a49869876e2618b7682a9344c392c16130c245504c30d157e30c2c5578c30d9f6e30d5b54163d9c618bbbbd183d8c308295630ece0598c377bb4630c2454999df4618400ad186191ad4618bffa51873342e4618614a91862c52c4618f14a11861252f8618b3dae18612f6d8618fa3a6186198ee861852baa1863caec8618f6ba21862faef061841bac186146ed061ffd0a4186122ae061844aa8186192ac0618baba01878b425f4effd0ebe857f43d3a16fd0c23653f430cd977d0d88bd6741afa18b6ab3e8767428fa1ecd0bde862da6b7a18ef1b5e863fa697a1d2d0b9e862eaea7a19cc3b1e86550e87a1d5d0bee873b42bba1b2b2b6e86132e9ba18f8ebae8613c21de8d5d0df24d974321c145d0c78dde7431dd506ab6ce87670216e6e9d0e8e85274316e771d0dbf7d6701a3a185e4b0e87ab42) (ReplayFast.packedGroup 4 0xb9118fffb64462d629911868cba4479422a9118482b2446160a8911afe6bc4462dc6b11185b1b44463ec691118b9fb84463e7ea111865fb0446157e81118b43bf8463d0ebe118fd3b784610ce9e118eebbb84617aeae118517b38462c5e8e1185b7bd8462edeb6118eefb584617be961185e1b9846e0fea6118f5db18462c3e86118665be8463ffeba11f508b6846122a9a11a14e8fc53d4231fff5508d0a75db81ca11a640a28461ae2f2118b3cac8461906d2118bffa48470022e211cd70a88463d6ac21186daa0846176afc118f83af046190edc1184d3a7046174eec118b6bab0462cdecc118befa304619e2f41184f8ad0463d06d411868ba50461052e411d630a90462daac411bdefa1046196af811a215ae0462f0ad811869fa6046162ae811b5efaa0462d42c81186d0a20465802f01184f1ac04616e6d0118b79a40462e16e01184b2a80463ccac011e17099d53002308017ff0c59e57fc30d056ff0c2c653fc3f3e177f0f6f855fc387e167f0edf851fc30c817bf0c5b5dabc1b7e1d200b5f86122a97e1844ab9f86192aa7e184e3b1f87f7c208f6c3f0c7d3dedc1fbe1a827aef863dee81e0edf0c200537c30d7175f0c5c0557c31f0165f0c5fc517c31ff172f07cf861002b3e1d6f0b4f87480293e1848ab8f86112aa3e1864ab0f86138e83e1ba67bf7863e02bde184c3b7786188e9de18603bb786bef60b7ad6f0c59ed9bc3097b46f0c331debc316e75af0d88bd58c1d5e1fb70a57861b2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x92e0ee88c59e53a231fff7688c7c5d5a230d176688c5b9d1a2317e77a88c2d1d6a230c7b6a88c2a5d2a2317177288c205d4a2316e36288c3465604185118b3cbe4461506) (ReplayFast.packedGroup 0 0xc3119ba2a0c470a22fd11ee88af4461a32))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 87 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 87) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 87)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 65, 77, 86, 168, 174] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 87).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 174).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h46, h65, h77, h86, h168, h174]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b32 b38 b43 b84 b87
