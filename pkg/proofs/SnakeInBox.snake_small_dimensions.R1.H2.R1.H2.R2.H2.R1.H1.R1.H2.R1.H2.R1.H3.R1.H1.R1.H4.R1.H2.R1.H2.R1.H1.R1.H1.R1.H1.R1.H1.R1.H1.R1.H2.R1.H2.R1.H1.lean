import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 1105927)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 120294539230241169366663302))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801122309) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550660251) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (leaf 127005338427527)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59927477723179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115288719541) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 118211393151111) (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 48933166964745) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360257160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 51132727140421) (leaf 59929625501773)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 132506252353743)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 134704470319253) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364353055)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 70926621024345) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243728959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358772929) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4325697) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 12080734260)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 113261777895476) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 113261912113206) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))))) (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 942171)))))) (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 38119047188) (.fork (leaf 38387613732) (leaf 38521847846)))) (.fork (.fork (leaf 38790381618) (leaf 38924746820)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 42954826297) (leaf 5309055))) (.fork (leaf 5325441) (.fork (leaf 44297167421) (leaf 44431401533)))))) (.fork (.fork (.fork (.fork (leaf 5489301) (leaf 45102572095)) (.fork (leaf 5505687) (.fork (leaf 5571231) (leaf 5587617)))) (.fork (.fork (leaf 46444913219) (leaf 5669547)) (.fork (leaf 5702213) (.fork (leaf 5751477) (leaf 5784249))))) (.fork (.fork (.fork (leaf 5833407) (leaf 48189956681)) (.fork (leaf 48592659017) (.fork (leaf 48995361355) (leaf 5939787)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa371678c7adc69e309291278c5be471e309fd1478c786461e317d91078c21cc7ee316530bb94bdc614e237718bc289dc613863b71850a8adc611b23371856288dc63b7a3d7192388b5c62e1a35718671895c61a1a39718f048a5c62c7231718bb5885c611d63e718ae88b9c6146e36718615899c63c563a7184388a9c63d5632718b1d889c618763c718f908b1c62bca3471860a8ea4248e30a711c38c285450e31fe11838c333440e317bb1fd8c7eec5f63082b1bd8c30ac4f630b6b1dd8c22ac576316eb19d8c2e1c47631e091ed8c7d845b6315e31ad8c26244b6317511cd8c7d441a0529b185388c6c62f0a21b1850a8fac63fc22eb19b188dac6199a26b18bdd8eac63f762ab184158cac6185622b185b58f2c611562cb18b758d2c6123624b185c38e2c63c1228b18b028c2c65c6220b1861b8fcc63ec22f3184c48dcc6132227318ba88ecc63ea22b31851b8ccc63d6e233186818f4c612522d318b7c8d4c613fa25318af18e4c62fb22931866e8c4c62ee621318f0c8f8c62ca608729718c2f74163136318538898c62f0a3a318f618a8c613863231850a888c63fc23c318b868b0c619c634318686890c613c638318b718a0c63c1230318b1c880c63d6e3fd185b58bf462ba237d1851b89f4613fa3bd184158af4610e233d18f9588f463c363dd186ad8b74617f635d18f90897462ec239d199508a7463b8a31d1863e88746186e3ed184828bb463fba36d1849489b462df23ad18f748ab46196632d1855988b463f263cd186298b3463ce634d18565893462b9638d185b98a3462e4630d18aec8834611263f51866c8bd463e060a129ba8c31c44ea30a711da8c5e1456a309c319a8c285446a32f111ea8c22345aa338911aa8c598c4aa30c871ca8c2a1c52a31e8718a8c261c42a3082b1f28c30ac5ca31e2b1b28c34ac4ca31e1b1d28c356c54a317bb1928c7aac44a3163b1e28c30ec58a30ceb1a28c333448a30c151c28c782450a30a891828c7a2440a316891fc8c24245f2308711bc8c28e44f231f211dc8c579457230a3719c8cea4447230d191ec8c77145b230c371ac8c24144b2309291cc8c7ba453230cb318c8c7e4c43230a331f48c5ccc5d231df11b48c7d244d231ee104244ea462f0a2a918ff08ca463eb22291846c8f246137a2c918ef08d246186e249186aa8fe82712309c31448c5c4c6123098d1048c784c7e2309b904584bc4614e237118bc289c4613863b11850a8ac463fc23311846688c462f763d118fdd8b44618f63511853d894461056391186158a4463c5631118695884462d563e1185b58b8463fb63611851d89846190e3a118fc38a846115632118b758884612363c118b7d8b046100e3411846d890463c123811860a8a0462cc6301190b08804663c23fe185d88bf863ea237e1844489f8619123be184d28af867b4233e18bf288f863eb23de18fa28b786137a35e18ef0897863e2639e185aa8a7863d6a096498f0c5e1443c309c31f70c28545dc308711b70c77944dc315e51d70cfd8455c30ac51970c5d1445c31ff91e70c301459c309031a70c5f7449c31f351c70c31f451c31ed51870c584c41c309b918b04fd862f0a2f6184e18dd86142a27618ff08ed8614722b6184c48cd86120623618fb08f5863e6a2d61846c8d5863daa25618ee28e5862d0a296184898c586136a08b090b0c29c47cc317851730c7f846cc30a891330c7a2474c316891530c21c464c30a391130c7c8478c30a371630cf68468c31f591230c236470c309bd1430c778460c30c371030c2d547f43092917d0c2adc6f431ee913d0c7d54774315e115d0c5acc67430a1111d0c594c2da53da18bc28b686138635a1850a896863b8a39a1868c8a686162631a18bee831f24343093106db4fa862f0a2ea184e18da8610b226a18ee28ea86197a2aa18f71831f2654317851150c236479430bdd0b8c4b28614e234a18ee8892862c9228a09c50c269417c928a186388c28614e220a18fb58fc8610f62f218f048dc86119a272184848ec86111a2b218ef88cc863e0a08489190c334c7a4316d31690c7e4c6a4316531290c5e4c72430b8b1490c5acc62432e211090c5a747c430d9d05164b8863dd236219e1085ba24c4316631d10c5c4c3b892a218bc28c8863b8a22219810828e2784308011610c2b34684317291210c7ca470431e811410c59a414593021855c85b6240430a691fe0c31a45f830a2d1be0c22a43d0127c18ff18790a7783178515e0c270c6783175b11e0c5a1c7b831dc516e0c278c2cc535c18b66897062f7639c1863d8a706105631c18f15887062cf63ec184038bb064d820cac9b60c7ca4145926c18b668eb0613862ac18bae8cb063eba0c7c9160c2fec7983082b05b54b30616d634c1841585eea49830cd31c60c7e4c51830db31860c29cc418309e906cc4fd0614e22f4184e18dd062fe227418bc68ed0613de166295a0c5b4c6683165305f948d0614e23d418bc28b506138635418fb5895062eb639418b438a5063c1231418b3188506180a3e4184c2877125c831ec31b20c7d544c8317151d20c7c54548317951920c2d8c44830c8d0b914f10614e22c4184e18d1063ed62441843d8e1063ff628418b438c1063c12204184668fe06199a2f81853e8de062e1a278186898598a77030a7115c0cb204138533818ef888e0610023d8185198b6063c6635818fc9896062ca6398186598a60614a631818f74886062dd23e818ae487a025d030a711b40c5b344d0309c31d40c79e455031ecf1940c5f3c45030a2f1e40c32b45903167b1a40c820412f5248185388e206138628818fe58c2061456208184158fc062c562f018bdd8dc063ed627018b438ec06119a2b0186668cc06171a23018bc68f4062cc62d018b86878226a0308011280c7ffc72030c771480c26bc3d01310185448782242031df11f00c7a045c031e331b00c594c14a526018bc28e80617262a01853e8c806199a220184038f0063c560c7a9600c200468030c711200c5e4c70030a331400c7a0460031e4f1000c32bc3be1) (ReplayFast.packedGroup 6 0x33798bd888de63f623d798ae88b5e63bca35798af2895e6126a397984ea8a5e61b1a1fb498bcc29c442f317851f3cc270c5cf330791b3cc23344cf30ccd1d3cc5e3454f30949193cc352444f316e31e3cc216458f31dc51a3cc32f448f31f5b1c3cc31f450f31e2b04034c1e614e220798bc28fee610f62fb9853d8dee62c5627b986958eee63cd62bb9846d8cee63f6223b98ee28f6e63e422db98af28d6e61a9225b98f248e6e6150a29b984aa8c6e63c6e21b9855b8fae62f522eb98faa8dae62bc226b995d085ba275731785155cc7d6465731f45115cc26f479732d29165cc36341b6d34b984e1892e61b5638b985358a2e6133630b98bdd882e62f623f3986668bce619c63739868689ce62c7215d09d9cc29c456731785199cc88e4467308d91e9cc2b145a731dbd1a9cc98e44a73170d1c9cc782452730b6b189cc20ac42730dab1f1cc29ac5c73099b1b1cc301c5ee1263986668e8e648e22a398fdd8c8e618560a06911cc29c478731785161ccf3646873088d121cc2334707317bb141cc7eec6073087b101cc20ac7fb30c2b17ecc58ac6fb30b6b13ecc246c77b31e6b15ecc782467b317b111ecc7ec47bb3160516ecc26446bb3175112ecc7d4473b31f2114eccb8c463b30a3710ecc7adc7db30c37176cc27f46db30929136cc5be475b317d9156cc7ba465b30b73116cc314c15653cd985388b36646b234d984158936616d638d98f048a3662e1a30d98666883663f763f59843d8bd66185637598b1589d6617563b5986cd8ad66140e33598f358a6c246b30dab1eacc29ac5ab3099b1aacc301c5361255985388e5662f0a295984e18c566142a215994648f96668322e5985628d9662e8a265986448e9664b322a598f048c96616d622598bb58f16619d62c5984158d1661856245986958e16614d62859862d8c1662d7620598bdd8fe663f362f9984c38de663f62279984668ee66199a2b998f5c8ce662cc623998f908f6663e1a2d998f1b8d666171a3f1892ccc270c73330a1514ccca4646333166310ccc321c7d330a87174cc20ac6d330c2b134cc29ac75330c5b154cc5aec653317bb114cc7e6c79331fb1164cc233469330ccd124cc7ae471331f21144cc5e3461331f0d104cc78dc7e330ab7178cc2b446e331e05138cc5784763317a9158cc341466330be9118cc5ba47a330cb3168cc7e4c6a330db3128cc29cc723309e90b4c4a4663fc231198fc688466119a3e198bdd8b866105636198b558986613d63a198b8d8a86616923219960c888663e7a3c198b9e85f8258330c5916944d06614e224198bc28e06613862819850a8c06666d2201986668ffa62f762fe98fdd8dfa610f627e9863d8efa614f62be984158cfa6185623e98b158f7a63c562de986958d7a62d5625e985b58e7a63fb629e9851d8c7a6190e21e9848d8fba62df62ee98f358dba6100e26e9846d8eba6182a2ae98b318cba63f6222e98f908f3a62bca2ce99fb48d3a617e224e98fc68e3a61b0a28e99a348c3a63eb220e984de8b4a27ed30a7117b4c78246ed3175113b4c222476d30a3715b4cea447b413369853888da613863d69850a8b5a63fc235698544895a6655239699a348a5a6119a316994d4885a63c123e6985b58b9a619d636698415899a61a563a698f958a9a63c36326986ad889a615f63c6985fd8b1a6130e25a89a34c270c48d30a151c34c7f8450d317bb1834c7eec40d30c7b1fd4c29ec5f53082b1bd4c30ac4f531e2b1dd4c34ac57530c8719d4c22ac4753091b1ed4c5bec5b5308071ad4c236c4b5316631cd4c5d847b4129a985388c6a62f0a21a984e18faa63f1a2ea986a48daa62cc626a98ee28eaa6190e2aa984158356a655317851154c270c79530a151654c7d64695308d91254c7d14715309bd1454c30dc61533dc91054cb4a47e531f8d1794cd0a46e5316631394c24a476530c871594c28dc6653082b1194c2b447a5316bb0f864b4a6142a35298ff0894a6119a39298bdd8a4a610f631298415884a62c563e298b558b8a613d636298fed898a614763a298f358a8a616923229860a888a63f623c298bf08b0a62bca1e549a14c270c4853178d1c14c7e3450530ab71814c598c40531f551fe4c57845f930c871be4c20ac4f930a6b1de4c7ec457931f2119e4cae843dd123c991d085aca7b930a7116e4c28546b931e0912e4c2dac7393176b14e4c23ac6393082b10e4c30ac7d931e2b1764c29ac6d9316bb1364c7aac7593163b1564c30ec65931fb11164c7c3479930c151664c7c84699315e51264c2b4471933a91051b4a32614e230c984e188326142a3f498bd88bd2614d637498b3589d263cd63b4984b58ad2610563349861588d262c563d498f158b5262d56354985b5895263db639498fed8a5261476314986438852612363e4986cd8b92615b636498b7d899262eb63a49843d8a9263ff632498bed88926182a3c498b318b126119a34498666891263f1a384985c68a126131a30498f048812612ca3f898f448be26161a37898b4489e2614723b899ed08ae26134a3389851b88e2675223d898f9085f925b130a711ac4c270c4b131dd11cc4ca4245313162b18c4c7dac4313087b1f44c5a1c5d1308cd1b44c33344d1316491d44c78245513170d1944c598c4513098d06db4f22610022c8984948d2262c7e24898bdf8e2263f7e2889843f8c22618fe208985df8fc262cfe2f098f1f8dc262b7e270984bf8ec262f522b098fd48cc26147e2309849f8f4262ca22d09866c8d4263d02250984b98e42612a61e529484c29c4621317851084c28547c131fe11704c5eac6c130c6b1304c79ac74130b9b1504c216c641316db1104c576c78130bdb1604c24ec68131f3b1204c2aec701316071404c8684601337511004c798c7fe32f7117f8ca6c46fe3088d13f8c233477e317bb15f8c7eec67e3082b11f8c30ac7be30b6b16f8c22ac6be316eb12f8c246c73e31e0914f8c5c3463e3160510f8cb8c47de30c371778c7d846de324711378c262475e30cdd1578c264465e317511178c7d4479e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f211d3ac284454eb0cd3193ac7e4c44eb0a331e3ac5ccc58eb1df11a3ac7d2466412475850a8e1d62cd628758f358c1d6185620758b158fed62df62fb58ffd8ded62fba1fbc93dac31c4776b09c315dac2854676b17bb11dac7eec7b6b0c7b16dac20ac6b6b0c2b12dac78ac736b179b14dac321c636b16fb10dac201c7d6b1663175ac5f746d6b1fbd135ac7f74756b173d155ac584c656b0ab7115ac26e4796b1f55165ac5784696b1e37125ac5ea4716b0d05145ac2e64616b0a73105ac59cc7e6b1f93179ac314c6e6b0cd3139ac58cc766b1611159ac7d243be13335853888cd62f0a3d3584e18b4d66d2a3535936a894d6788239358f048a4d62c5631358635884d63cd63e35842d8b8d62db636358aed898d617b63a3597ea8a8d62f763235863d888d614f63c3584158b0d63c5634358695890d6190e383584038a0d611b630358b31880d614fa3fd58589877125fab0a711beac270c4fab0a151deac233457ab0ccd19eac2c3447ab0a891eeac26945bab17b11aeac2f944bab38911ceac2ad453ab166318eac259443ab0c871f6ac29545dab082b1b6ac2fec14f926d585388eb5617e22ad594d48cb5668d208cc916ac29c479ab1785166ac270c69ab0a15126ac2b1471ab1745146acda5461ab2b95106ac78247eab3a5517aac23346eab0ccd13aac592476ab1f8d15aac5e3466ab0d8d11aacef047aab166316aac58ac6aab0c8712aac79ac72ab15db14aac2f6c62ab082b10aac5ec47cab0965172ac5aec6cab0be5132ac58d43e193a5584e18a9563fc232558bdd8895618f63c5584158b1563c5634558b558915613d6385586438a156100e30558b318815614fa3f958fc68be563e7a37958b9e89e562fc23b9590d082d22572b0a7119cac5e14472b0a151ecac7a245b2b0c051acac33344b2b1fbb1ccac31ec532b0c2b18cac78ac432b16fb1f4ac201c5d2b17dd0b3e4da561386269585b58ea5619d62a9584158ca561a5622958bdd8f25617f62c9584c38d256119a249593c0829f2712b1785144ac270c612b1f23104acd1947e2b3715178ac2b14740937158bc289c56142a3b158ff08ac564eca33158b8688c56199a3d158bdd8b4563f763515843d8945618f6391584158a456185631158b15884563c563e158bcd8b8563df636158f038985611563a158b758a85612363215856d8885617b63c158f838b056100e3415947289056186e38158fb08a05616b2301584c48805613223fe58ba88bf963ea237e5907289f96146e3be58f5b8af96134a33e58b7c88f9617ca3de584948b7964dca35e58fde897962cfa39e5931c8a7963eb231e58fa28879615863ee5865e8bb963d7236e586328310a4dcb09c31d72c337455cb08e31972c786445cb16c31e72c21cc59cb0af71a72c594c49cb09fd1c72c5dcc2fb128e58bc28c39611b22e309072c28547ecb0bb117b2c7d446ecb09a50ff249d9614e23b6584e18ad96142a33658f0488d9616d63d658bb58b5961056356586158959619b639658eed8a5962f76316585fd8859669723e658edd8b996119a36658666899961a1a3a658b718a996134a32658fde8899617ca3c65852a8b196156a084c9a32c29c448cb17851c32c285450cb0d891832c2fc440cb38451fd2c25645f4b1f591bd2c23644f4b1f451dd2c2b14574b0c3719d2cbb14474b0ccd1ed2c5eec5b4b1fbb1ad2c21ec4b4b0c7b1cd2c20ac534b0c2b18d2c58ac434b1e2b1f52c5aac5d4b09eb1b52c5e6c4d4b1edb1d52c7bec554b0bab1952c366c454b0adb1e52c79ac594b0bdb1a52c201c494b21a11c52c7ae4514b17b11852c7ec4414b1e371f92c7c845e4b17a91b92c88944e4b0b491d92c5e34564b0d8d1992c2adc464b09651e92c32f45a4b1f551a92c57844a4b0be51c92c7ef4524b0a111892c2694424b0cdd1f12c2b4c5c4b0ad11b12c314c4c4b0a371d12c7ecc544b16f91912c24a43c31222586388f0963fc22c2584708d0962fc224259ee28e09615a22825851b8c0961252202584748ff1619662fc58b598df163f2627c58b298ef1614662bc58b698cf163be223c58464820427b8b09c316e2c28546b8b09a512e2c5744738b0be514e2c58e4638b165510e2c238c3f793ec5844982d125d8b09c31b62c28544d8b0d0d1d62c5b8c558b35451962c2334458b17bb1e62c7eec598b087b1a62c31ec498b082b1c62c30ac518b162b1862c78ac418b1efb1fa2c2b6c5e8b0bdb1ba2c201c4e8b09a51da2c7ef4568b0be519a2c32f4468b0c6506db4f5163ee62d458fc9832ca6a8b0a7112a2c2854728b164914a2c5e34628b0d8d10a2cd2e47c8b082b1722c7b6c6c8b1efb1322c2594748b0cbd1522c7ef4648b17fb1122c7fec788b0c2b1622c58ac688b0adb1222c2f6c7141384585388a1162f0a304584e188116740a3f8596c28be162dc637858b3e89e16100e3b858f158ae163eb63385863d88e163b8a3d8586a4823325b0b0a711ac2c5e144b0b09c31cc2c2854530b0ccd18c2c9804430b17bb1f42c7eec5d0b087b1b42c31ec4d0b0a7b1d42c20ac550b0c2b1942c58ac450b1e2b1e42c34ac590b1fdb1a42c28ec490b1e3b1c42c7bec510b0bab1842c366c410b173b1f82c79ac5e0b08071b82c236c4e0b0c151d82c59f4560b1dc51982c238c460b0a491e82c35245a0b1e491a82c7a144a0b16391c82c5ec4520b1fb11882c32f4420b15d11f02c25545c0b09e51b02c31944c0b09d5049a4e81613862a0584f18c8163dc6220586668f0164402167c9602c29c4680b09c31202c3274700b0c5d1402c2bdc600b17591002cb6247ff3255917fcc7c8c6ff31e6313fccece477f30bf115fcceae467f325f911fcc20ac7bf317bb16fccd2e46bf309e30666497e62f0a39f984e18a7e6142a31f98b8d887e62f363ef98fed8bbe6147636f98f1d89be611763af98f7d8abe63c0e32f9860a88be662f23cf98ba28b3e613c634f98402893e615c638f98f5c8a3e6199a30f98421883e63f763f79843d8bde6185637798b1589de617563b798b9d8ade63cd6) (ReplayFast.packedGroup 6 0x1fe111dec25647b7b1f4516dec2b146b7b0da112dec8af4737b082b14dec2dac637b1e0910decbcf47d7b08cd175ec21ec6d7b162b135ec5cac757b1e6b155ec5e84657b21a10fd848af613863cbd8ff08b2f6165634bd86d5892f614d638bd84cd8a2f62f7630bd8bd0882f6199a3f3d979c821c25e7b0a711b9ec2b344e7b0d891d9ec5924567b178d199ecd2e4467b0ab71e9ec20ac5a7b15e11a9ec5e6c4a7b0a111c9ec7ae4527b0cd3189ec78dc427b1f931f1ecb8745c7b0b8b1b1ec7a744c7b0b9d05164e8f614e22a3d864e8c8f64aba223d95ee8f0f610562c3d85b58d0f62f36243d8f048e0f61b12283d8b248c0f62f1a203d86a48ff766dba2fdd855b8df763d7227dd84ac8ef76513a1e3695eec270c67bb1fe111eec2cac7bbb0dab16eec29ac6bbb099b12eec5eec73bb0ccd14eec278c63bb0ce310eec34347dbb1639176ec5744795936dd853889b7612923add8bc68ab761a9232dd93ae88b7661ba3cdd8f158b376193634dd8efd89376100e38dd842c8a376197a0c7c986ec5e1441bb09c31faec7d6c5ebb0c7b1baecd7e43b89275d8bc28ed7613862b5d8f718cd762dc6235d8ee28f576199a2d5d846d8d5761a560a7a92aec29c472bb0a1514aec7f8462bb08cd10aec5eec7cbb1fbb172ec21ec6cbb0c7b132ec29ec74bb082b152ec30ac64bb162b112ec78ac78bb0d2b162ec2dac68bb171b122ec7b6c70bb1fdb142ec28ec60bb1efb102ec22ac7f3b091b17cec5cac6f3b1e6b13cec201c773b08db15cec7824673b0c1511cec5d847b3b0d8916cecca846b3b0c3712cec2d64733b329d14cec8674633b0a49180e486763fc23e9d980e8ba7614e2369d862489a7612623a9d9f508aa763cca0954994ec29c4453b1fe11e4ec26f4593b17a11a4ec7ec4493b0c491c4ec78c47239289d8af08b872613b0a71104ecbcb47e3b3dad178ec8fb46e3b2289138ec2334763b17bb158ec21ec663b082b118ec58ac7a3b0b6b168ec5cac6a3b1e6b128ecf8743c11391d8f1b8a47616aa311d970e884762bc20ab69f0ec868450392e1d86388d8761b42261d8bd48e8762dd22a1d86598c8762d66221d8fc98f0762ca62c1d85198d0762da6241d8ef88e07611921e10940ec7f84603b17a10fd84807614223fed86698bfb615a637ed8fc989fb618a63bed84058afb63c1633ed840a8225247db0a711ef6c5e145bdb0bf11af6cfdb44bdb1f451cf6c26f453db228910f64c7b6164a0a2c90f6c7f847ddb08cd1776c5eec6ddb087b1376c20ac75db162b1576c7eac65db1f871176c5cac79db1e6b1676c33ec69db1f131276c5e8471db0a5d1476c7ec461db16831076c7a0c11613f6d85388bdb63fc2376d913689db63f763b6d843d8adb618f6336d853d88db618563d6d8b158b5b63c56356d8695895b61236396d8b7d8a5b62e56316d8f35885b6100e3e6d846d8b9b674da366d9ed0899b611123cac9d36c29c454db1fe11936c32247959226d85388f1b62f0a2c6d84e18d1b6119a246d86668e1b62e26286d85448c1b63d12206d8ee28feb61ab62fad8bad8deb6105627ad8b158eeb63f562bad8bcd8ceb63cd623ad9c4885ec27b5b0a7116d6c270c6b5b1fe112d6c598c735b0c8714d6c261c635b082b10d6c34ac7d5b0b2b1756c29ac6d5b17bb1356c33ac755b08cd1556c3334655b20ad1156c2a24795b17a104384b2b63f2634ad8b29892b6146638ad8b698a2b63be230ad8fa482442415b0a711f96cb2e43c112f2d85388dcb61386272d8ff08ecb6745a2b2d8b318ccb6190e232d84c38f4b610562d2d86958d4b61656252d85358e4b62f76292d86758c4b6119a212d86668f8b62f422e2d8fd88d8b610e2262d8b248c402745b17851516c8b34645b09091116ccf34785b0c7b1616c29ec685b1e2b1216c34ac705b08071416c236c605b37cd1016c25647f9b08d917e6c7d144f6937cd8bc289f3613863bcd853e8af36572a3fd499e6c29c4479b17851ee6c270c5b9b08cd1ae6c33344b9b088d1ce6c5c4c539b0d1318e6c2a24439b1e891f66ceb345d9b1dc51b66c29f44d9b28790fad4eb362f0a2acd84ac8cb3611b23d749166c29c4799b17851666c8334699b08cd1266c7e34719b290d1466c7824619b08d91b4a4833614e23f4d8bc28bd36142a374d8ff089d362f763b4d8fdd8ad3610f6334d863d88d3610563d4d86158b5362c56354d8f158953616d6394d8b7d8a5362e56314d8f3588536100e3e4d8f048b9361b0a364d9d2a8993612b23a4d846c8a9362fba324d8bd0889363f7a3c4d86d08b1363f62344d93da891363fba384d8b9e8a1363c62304d846488136156e3f8d8f1b8be361222378d8af08f4324f1b17851dc6c270c571b0a1519c6cb014471b38951ec6c8b545b1b33351ac6c25644b1b1f591cc6c2364531b1f4518c6c97d4431b220d1f46ca4345d1b08cd1b46c5eec4d1b1fbb1d46c31ec551b27b51946c20ac451b0c2b1e46c78ac591b08c91a46c5e6c491b16fb1c46c201c511b17dd1846c7ef4411b1fdd1f86c5cf45e1b16131b86c2adc4e1b09b91d86c7d54561b15e11986c78dc461b16111e86c5ea45a1b0d051a86c334c4a1b0b991c86c7e4c14e5290d85388c4361386210d850a8f8363f1a2e0d86898d8363c12260d85b58e83610562a0d857d8c83617f637b49106c29c4781b09c31606c2854681b16631206c321c701b0a871406c261c601b082b1006c30ac7feb0d2b17fac5eec6feb0afb13fac2fec77eb09fb15fac33ac67eb08cd11fac5f747beb1e0916fac7ef46beb178d065e497d614e239f584e18a7d6142a31f58484887d64f6a3ef584668bbd6199a36f5844689bd6161a3af585448abd67aea32f58b3188bd6190e3cf585438b3d6105634f58615893d614d638f5866d8a3d63bb630f5857d883d617f63f7584ed8bdd62f62377584d289dd62fba3b7585f28add63f7a3375855a88dd614aa09649ebac31c45aeb09c31abac344c4aeb0b8d1cbac2adc52eb1f5518bac578442eb24751f3ac5ec45ceb08711b3ac77444ceb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b395198eace3f262ab38bc98cace146622b385398f2ce3be22cb393198d2ce648624b3855b8e2ce5a6628b38ef08c2ce3dc220b385aa8fcce10222f338fee8dcce2da6273385cc8ecce2ca62b338fd48ccce2d6623338f408f4ce1a521ee89699c5e146a670c851299c22f472671e371499c2d54626717d11099c23847c670ab11719c20446c6723a10fe9498ce54863a33992182ada54670cd311814c8ce14e2223384668f0ce199a2c339b6e8d0ce2e1a24339ea98e0ce3c12283385ac8c0ce16d62033861b8ff4e10562fd38f0d8b8c26fa70a7113e9cad4c77a71ec315e9c270c67a70b9b11e9c7c1c7ba7175916e9cf54c6ba7170d12e9c333473a71fbb14e9c31ec63a70c2b10e9c78ac7da7091b1769c201c6da728e51369c59f475a70c371569c337465a708e31169c5b0c79a716391669c2bdc69a70a371269c5be471a709291469c786461a717b31069c7ecc7ea71f9317a9c314c6ea70acb13a9c2bcc76a73ec50b914ad4e2c563353843d88d4e7b0a3c409ea9c29c45aa709c31aa9cee4c4aa708cd1ca9c333452a736dd18a9c338c42a716e31f29c78245ca70b6b1b29c20ac4ca71e1b1d29c266c54a70bfb1929ca39444a716391e29c59f458a70c371a29c28dc48a70c9d1c29c5be450a709291829cb58c40a71ee91fc9c5acc5f2716531bc9c5b4c4f271ee104084ee4e14e22b938bc28ce4e13862393850a8f64e2f762d938fdd8d64e18f6259384158e64e185629938f158c64e16d621938fed8fa4e14762e93848d8da4e1b36269384038ea4e3c122a93860a8ca4e51ca229386c48f24e1a922c9385428d24e3c922493861b8e24e3c6e28939a898c24e2cfa2093866e8fc4e11c62f138bd48dc4e2c722713851b8ec4e2df22b1384948cc4e11d223138f0c8f44e15662d13862987eca6a2708011289c31c472270c9d1489c5ea4622732431089c5ba47c270ab71709c32cc6c270ab31309c5acc74270b551509c7e4c64270c531109c594c78271fdd1609c5e4c68270a331209c29cc70271f531409c2ccc602716d31009c2e647fc71df117f1c24446fc70ae113f1c57e477c71e8115f1c34a467c70d9111f1c2d047bc709150f844b78e14e235e38bc28978e142a39e38ff08a78e4eba31e3986e8878e3c563ee385558bb8e163636e3840389b8e2cfa3ae3864e8ab8e40c632e38bb088b8e65423ce3861b8b38e16b234e392318938e105638e385b58a38e3c1230e386c48838e6dba3f6384668bd8e14f63763869589d8e11b63b638ee28ad8e15f23363840288d8e146e3d638f508b58e18e2356384948958e3dd2396386598a58e156631638b598858e3f263e6386298b98e2ca6366385198998e16663a638fd98a98e2da632638ef88898e3c323c6384888b18e17223463868a87c2248c717851c31c270c50c70d5b1831c5eec6eb920638bc28fe8e2c0a2fa38b8688d726f470a7113d1c5e1477470a1515d1c7f846747095911d1c7d647b4708d916d1c7d146b470ac512d1c30dc73471ea114d1cc90c63470ab710d1ce88c7d470c9d1751c26f46d4730a31351c2fc47547170d1551c3334654717bb1151c20ac794716ab1651c7f6c69470a3b1251c778471470c151451ca90c16a930a395218828e14e23f23850a8bc8e119a37238bdd89c8e10563b2385b58ac8e2f3633238fed88c8e14763d238f048b48e182a352385aa8948e11c2392386248a48e102231238f5c8848e2da63e238f1b8b88e2ca636238bd48988e2d6616e89d11c31c454470a711911c7b0c44470a151e11c7f84584722831a11c23544847173f1c11c244450471eff1811c334c40471ed31fe1c7e4c5f8709531be1c28cc4f87080b1de1c2b2c578716f319e1c2054478717231ee1c22145b872a431ae1c23344b8717bb1ce1c7eec5387087b18e1c20ac43870c2b1f61c58ac5d870b6b1b61c7f6c4d8708ab1d61c2eac5587172b1961c7c1c45871e091e61c305459871f611a61c2e8449870d891c61c2cfc51870c3f1861c20fc41871df11fa1c2bfc5e870abf1ba1c57e44e8708ff1da1c5afc56870b4519a1c5dfc46871ebf1ea1c224c5a870d7f1aa1c26fc4a870af71ca1c79fc52871dbf18a1c5b0c42870a7f1f21c2ff45c8717fd1b21c7adc4c8709d11d21cf224146d2a438f46836da648708011121c2b3478871ec31621c7ffc68871f551221c5784708709111421c334c60870ad31021c7e4c7f070c5317c1c5e4c6f070a7313c1c2e2c77070acb15c1c7d4c67071e0b11c1c7a2c7b07172316c1c22146b07163d12c1c2e6473071fa914c1c21a463071e8110c1c28b47d070d291741c5b746d070ca51341c2d0475070a951541c364465070851048648a0e142a3c838ff08b20e121234838b868920e199a38838bdd8a20e3f76308384158820e18563f038bcd8bc0e115637038b7589c0e3ec23b0384c48ac0e132233039e8188c0e11aa09109e81c31c45a070cd31a81c5b4c4a071f931c81c594c52070a331881c7f4c42071df11f01c2ac45c071dd11b01c5f444c071eb90f1b4e80e2f0a2a0385668c80e13862203850a8f00e3fc22c0393c68d00e11aa2403984e8e00e3e4628039ebe8c00e121220038b028fff62e1a2ffd86668dff63f7627fd843d8eff618562bfd8b158cff6115623fd8b758f7f612362dfd85c38d7f63e0e25fd94728e7f6186e29fd8fb08c7f616b221fd84c48fbf613222efd8fa88dbf62ea226fd8f5b8ebf6146e2afd8b7c8cbf6125222fd9bbe8f3f6193a2cfd8f4e8d3f6173a24fd93728e3f6145a28fd8af18c3f6171620fd847e8fdf63f262f7d86b985f626efb0c7113bec368476fb092915bec7ba466fb0cb311becb2b42d653d7d85388b5f61386357d9d1e895f6777a397d9d028a5f654fa317d8466885f6199a3e7d9b6e8b9f62dc6367d8f04899f64582167c9d3ec20ac17f52a7d85388c9f62f0a227d8ff08f1f62f762c7d843d8d1f614f6247d84158e1f62c56287d86958c1f616d6207d8b958fef63cd62fbd846d8def63c1227bd98ce87712777b0a7115dec5e14677b) (ReplayFast.packedGroup 6 0x1ec3119dc25e47a770d7905a24b4ee14e2353b8b3d894ee12f6393b84158a4ee2c56313b8575884ee3ed63e3b84c4878225c77082b0bcd4d8ee1856091a931dc31c474770acd151dc7b0c647709f5111dc2fd47877099f161dc28b4687717ad121dc21b41629383b84008a0ee159a303b8f61880ee11523fdb86a08bf6e145a37db8f2e89f6e1aba1f149dedc5e1457b709c319edc25ec47b73b811eedc58ac5bb716931aedc7a4c4bb716870b314e76e100229db86388c76e159a21db8ee48fb6e126e2edb85db8db6e3c0226db85808eb6e3dd22adb91c08cb6e2d6622db8ef88f36e2ca62cdb84648d36e2da60910926dc7b843c2138db84008a36e2f8230db8ae08836e2dd23f5b91e4878425eb70cd305084dd6e14e2275b8bc28ed6e17f62b5b84038cd6e1056235b8f158f56e16d62d5b8fad8d56e18f62fca92adc29c472b71f6b14adc996c3c11315b8ef88856e3f260a329f2dca274149d2e5b8f748d96e65b209d8932dc29c474b71785152dc5d6c64b7087b112dc771478b71e8906664b16e123215e89a2dc334c48b71f930bc94e16e1802285b8b668c16e2ffe205b8fff8fe6e18822f9b84e48de6e1052279b86148ee6e14522b9b8b148ce6e1a8e239b8ba38f66e12ce2d9b85b38d66e166e259b8b9b8e66e116e299b8fdb8c66e10ee219b853b8fa6e3cee2e9b84bb8da6e16ee269b8fbb8ea6e11ee2a9b85c08ca6e1082229b86968f26e2e5a2c9b9d018d26e12ae249b86648e26e52e6289b8f508c26e2f0a209b84e18fc6e142a2f1b9d858dc6e7356271b84ac8ec6e3eb22b1b846c8cc6e158a231b861b8f46e59d62d1b84668d46e2f76251b8fdd8e46e10f6291b863d8c46e1056211b86158f86e2c562e1b8f158d86e2d56261b8bcd8e86e3fb62a1b851d8c86e190e221b8b7d8f06e3e0e2c1b84038d06e182a241b8b318e06e2fba281b9f758c06e3f7a201b93da8ffae2e7a2feb8b098dfae2bf227eb855b8efae13722beb85618cfae3eaa23eb99218f7ae3c6e2deb857b8d7ae122225eb86498e7ae1a0a29eb8f698c7ae168a21eb84a985bca7dd70a711775c7f846dd70c9d1375c26f475d73fcb1575c2adc65d720a31175c2d5479d70bf10ef04b3ae14e234eb84e1893ae78d638eb864e8a3ae7f9630eb855b883ae171a3f6b8bc68bdae2cc6376b864389dae150e3b6b84c38adae1056336b861588dae1a563d6b84cd8b5ae2f76356b8fcd895ae19d6396b86668a5ae3c12316b8586885ae15123e6b84848b9ae3d6e366b851c899ae146e3a6b8b7c8a9ae18a2326b96b1889ae7a0627929e35c8a2458d70a711a35c270c48d716631c35c883450d70c871835c2a1c40d709091fd5c20ac5f570c2b1bd5c9ed44f57099b1dd5c7e6c57570ccd19d5c2c3447570a891ed5c7adc5b570a391ad5c28dc4b570c5119814e6ae14e229ab8bc28c6ae138621ab8bac8faae75962eab9c958daae6d2a26ab97958eaae2cc62aab86438caae150e22ab84158f2ae18562cab86ad8d2ae17f624ab84fd8e2ae3b8a28ab853e8c2ae572a20ab8f048fcae711635f49795c29c46e5717851395c270c76571f8d1595c344c66571e091195c29f47a572b951695c201c6a571dc51295c78ac3eb5392b864e8a4ae14e2312b8bc2884ae13863e2b98158b8ae2cc6362b8643898ae130e3a2b84158a8ae1a56322b86ad888ae2f763c2b86758b0ae3b8a342b8666890ae3d12382b8f048a0ae2f1a202a9815c2e3440570ab71fe5c7d5477952fcb8ee28df2e199a27cb8f44878227797080115e5c2b34679715e111e5c78447b970cd316e5c5b4c6b971f9312e5c594c7397179314e5c2e2c639716b310e5c7ba47d9716e91765c7ea46d97086917e049b2e11520a2c9d65c5e14559709c31965c2334459717bb1e65c7eec59970c7b1a65c29ec4997082b1c65c30ac51971e2b1865c34ac4197179b1fa5c321c5e9708ab1ba5c246c4e9716fb1da5c201c569708db19a5c598c46971dc51ea5c2be45a972e8b1aa5c32744a973e4b1ca5c301452971ff918a5c30dc42972853051b4f92e142a2e4b8ff08d92e2ec2324a9325c7e4c74971fa91525c32cc2dd1324b84e18892e142a3c4b97c58b12e2fba344b863e8912e3fba384b8b9e8a12e2c26304b855b8812e13723f8b8faa8fe325f1717851bc5c5fe44f1717191dc5c28dc57170abd19c5c828c47170ab71ec5c7d545b1709111ac5c334c4b1716d31cc5c7e4c5317165318c5c5e4c43170b8b1f45c5acc5c412e8b84e18da2e14fa268b8fee8ea2e2e7a2a8b8b098ca2e156e228b84dc8f22e2bc22c8b8faa8d22e3c6e248b9e868784271170a711445c270c61171f8d1045c25247e1716631785c21646e170a871385c30ac3e353b0b8bc28ac2e2e8a330b8fa288c2e4daa3d0b8bac8b42e14e2350b84e18942e142a390b9cf98a42e2e26310b8b318842e190e3e0b84c38b82e1056360b86958982e3c363a0b84cd8a82e2f76320b857d8882e17f63c0b86758b02e199a340b8f048902e1512380b8b448a02e1472300b868c8802e146e3ff3861b8bfce2fba37f38b7c89fce2cfa3bf3864e8afce125233f38f7488fce15663df393198b7ce18a635f38f6e897ce3f661e189cf9c5e1453e709c318f9c285443e71fe11f79c23345de717bb1b79c31ec4de70a7b1d79cd1a455e7082b1979c78ac45e70d2b1e79c5aac59e71fdb1a79c28ec49e70c871c79c201c51e708db1879c305441e716631fb9c2c4c5ee709851bb9c5a144ee737cd1db9c778456e71e3719b9c327446e70b551eb9c2adc5ae717a91ab9c7d544ae716e91cb9c8f241221297384008c5ce18e2217385388f9ce2f0a2e7384e18d9ce142a26738ff08e9ce3e462a738f318c9ce6f46227396f18f1ce120a2c738ba28d1ce3d4224739be98e1ce193a287399198c1ce2f7620738fdd8fece10562fb386158dece2d5627b38fed8eece14762bb384558cece2dd623b3848d8f6ce182a2db394728d6ce186e25b38fb08e6ce16b229b39ea98c6ce17e221b384848face2e1a2eb384c48dace1322)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacd106bc7b0c7eaf086117abc31846eaf0a6113abc7bc476af09f115abc329c66af161111abc334c7aaf0ad316abc7e4c6aaf0c5312abc29cc72af0b8b14abc2b2c62af1fb310abc782c7caf34a7172bc7b746caf16dd132bc5c8c74af0a2d152bc221464af0aed112bc21a417313c5785668b15e152e345786d08915e173a38578f4e8a15e122230579313828b240af0da11dcb4fe5e2f0a2f978bff8de5e1726279786c982f7a772f080115cbc2b34672f1ec311cbc24447b2f0cd316cbc2b4c6b2f16d312cbc7e4c732f0c5314cbc594c632f179310cbc29cc7d2f0b8b174bc7ecc6d2f16b3134bce25c752f0ae1154bc7a04652f0d29114bc23a4792f0869164bc2a64692f0a19124bc7974642d38979d8b8a25e159a30978f618825e3cba3f1784ae8bc5e16ba371786cc89c5e3f0a16189d8bc2b34562f2317198bc21a44c79231785668f45e11d22d1786d68d45e3d3a0a2c928bc2b34722f0869148bc7da4742d311784008845e2dd23e178f748b85e3f523617869487a024c2f0b2905164e85e145a2a178b6e87862642f16dd05164885e159a3c178f618b05e2d32341786cc8905e3bda38178b1e8a05e145a30178b918805e135a3fe78b568bf9e152a37e784b189f9e2ec60b449df3c578414212be784008cf9e154223e7845087a027bcf0a7116f3c28546bcf1fe112f3c5a242ec139e78ff08a79e3d5631e78f8d8f39a43cf0a7d1f73c31645dcf0bfb1b73c20ac2e3526e784498dc1a75cf17851573c7f8465cf08c51173c2b2479cf0be1042c4b39e14e234e7947385e1249cf0bdd1c73c777472cd28e784bd8c39e77b620e78b158fd9e15922f678b648ec1a6ecf0a7113b3c5e1476cf0bfb15b3cd41c66cf082b11b3c2b247acf16c916b3c2dac3c1135678b6e87c524acf0c0d044a4e59e2d9a296784e18c59e2e7a2167869e8f99e2cc62e6786568d99e2d0e26678b15825ea74cf16631533c7c3464cf0b8d05a64899e76f61e109e33c7a342e3d2c6786438598a68cf16751233c31441b61386786388a19e1222306795838819e14223fa784648be9e148a37a78ef889e9e704e3ba785198ae9e1a5233a78fc988e9e11d23da78bd98d69a5b4f363304884d69e15320c1892d3c5ab413b939a79e838f4ca534f16cd18d3c29f4434f167d1f53c34f45d4f15dd06564da9e2f0a26a7846c8ea9e3e8e2aa79a538ca9e110a22a7866e8f29e1b322ca78fee87ef2694f0acd1253c7c54714f0a191453c5864614f086d1053c7e147e4f0a2d1793c21a42d3137278b69878424e4f17851d93c32142b712b27850a8cc9e119a23278bdd8f49e10562d278fed8d49e14762527860a87952724f09111493c5b4c624f16531093c5acc7c4f1ee91713c2ca46c4f0d2910e34989e4d8e0cd29d13c5e3411992a278bc98c89e146622278f408f09e19c21df09613c294c3d0134279dbd82442484f0c530f854e09e1002282786388c09e560e20278570884027f8f09c317e3c28546f8f1fdb13e3c28ec778f0c8715e3c3054678f3ac70f2a48f1e10023dc78f618b71e2ffe35c786a08971e115239c786948f2ea538f087b18e3c58ac3cd521c785668fb1e19a62ec7993d8db1e145a26c78fc982e2a758f0b8d0b314ab1e4c8e08e89963c270c458f173d1e63c2954598f16631a63c2334498f34c106434e31e2ca61e329463c31c4618f2d471063cac1c7e8f091117a3c23246e8f1df113a3c28cc768f093315a3c7e4c668f095311a3c582c7a8f0a0b1afd4b51e19a6354785698951e3f26394786298a51e101631478f058d7ea428f390d06694f91e125208e89723c28b46c8f169d103d4991e2d663a479e838a91e2ca632478b698ac1a448f340704004f11e14e22c4784e18d11e470e244784158e11e2f76284786668c11e119a204785c68fe1e770e2f8786158de1e2ed6278785438f402770f1fe115c3c7aac670f163b1ac348e1e3fc23d878b558b61e147635878ef0835524b0f0c2b0fdd4e61e14e22987850a8c61e3c12218785b58fa1e10562e878b5d8da1e2f7626878f8683332750f0cad1543c34f43f793287842588a1e3d023c8785a98354a590f0a711a43c270c490f0b0d1c43c3434510f1e091843c598c410f0ceb1f83c34ac130d2f07862985e2a6e0f0c930b9149c1e19a20a409d83c7dac3c112b078fa48936a660f1f930ba548c1e3f261f729e83c32cc5a0f215b10bd4d41e14e2250784e18e41e17f6290784038c41e105621078f158f81e16d62e0786438d81e18f63b009303c5c342cc53a078f4685b3a540f0a151903c7f84440f17611e03c36a41a312c0798bd83332680f0b8b1203c212c700f3bfb1403c7e4c600f0b531003c22947ff70cd317fdc354c6ff71e8113fdc2b8414213bfb85c58afee3f1633fb8fc988fee2ca63dfb8b058b7ee181635fb840a85c524bf709c31cfdc5eec53f70c7b18fdc20ac43f71e2b1f7dc321c5df708071b7dc598c4df715dd0b3e4ebee142a2afb84668cbee2f7622fb84158f3ee3fb62cfb851d8d3ee182a0b54927dc58ac71f7087b147dc233461f71e8d064f483ee15fa3f7b84fc87d8a5ef709c31bbdc28ec4ef72b7b0b1d4edee46420acc95bdc20ac66f70c2b11bdc5eec7af70bfb16bdc2a1c6af70ccd12bdc233472f70c7d14bdc2e3462f716e30b31485ee65b60c709f3dcc56c19a52e7b85198d9ee3f262f5a933dc7e4c74f717930f404a9ee13f21722993dc200444f70cd31e3dc5b4c58f71f931a3dc594c48f717931c3dc5acc50f71e81183dc59a42dd1207b843485ba27f77091117ddc34a46f770ad313ddc8eec73753bbb84888aeee2e2a33bb856988eee18a61e0a9eddc5e4c5b771f931addc334c122125bb8b298d36a7377080114ddc7b0c637717ff10ddc35047d770911175dc334c6d770ad3135dc7e4c75770c53155dc202c65771e4b115dc205479771f15165dc5c5469770b6304ee492ee3f521e809c5dc5e1451771fff185dc797c41771ec904eb4fcee159a2f3b85168dcee102a273b8bd68ecee10da1f14959dc31c46677) (ReplayFast.packedGroup 6 0x285f840a8c17e7f9e205f85a28fe7e475e2f9f8ff48de7e2dba279f8b4c8ee7e1b322b9f8ef6828b2673f0acd11cfc7b0c7b3f1fff16cfc28cc6b3f1e3312cfc24cc733f1f9314cfc594c633f095310cfc334c7d3f15f3174fc582c6d3f168b134fc7e2c753f0a0b154fc2844653f0815114fce09c793f1725164fca31c693f1f15124fc2d8c713f090d144fc5b74613f0c75104fc28b47e3f0a9d0f724bc7e18e2371f8f6189c7e3ffe3b1f940f8ac7e3e92331f846488c7e3be23d1f85198b47e1266351f8fc98947e12a6391f86698a47e2be6311f8b058847e2d163e1f85058b87e102a361f85088987e704e3a1f8b928a87e518e321f8f8a8887e16c63c1f84868b07e19ba341f863a8907e2cfa381f864e87b92503f0801180fc31c4403f0acd1ff7c95bc5fdf16711bf7c24444fdf0cd31df7c2b4c57df16d319f7c7b4c47df1f931ef7c314c5bdf16531af7c254c4bdf17931cf7c234c53df15d318f7c202c43df0b8b1f77c292c5ddf0acb1b77c782c4ddf0bf31d77c5bcc55df08151977cff3c45df292f1e77c225459df28c71a77c337449df17251c77c2c9451df0c7d1877c59f441df1e811fb7c28b45edf1fdd1bb7c32744edf0ae11db7c7e9456df096919b7c5b9446df081d1eb7c7f045adf1e751ab7c220c1061256f86388e5be1222296f86698c5be15a6216f8f698f9be3f262e6f86298d9be12a6266f85198e9be1b662a6f85398c9be1016226f85658f1be3c162c6f8f458d1be2de6246f8ef88e1be102a286f9fe78c1be3dc2206f8f828febe168a2faf91d78debe19ba27af863e8eebe3fba2baf86cc8cebe3fd209e891d7c7b0c7b5f1fff16d7c80746b5f1f1512d7c5d8c735f0d2504864a6be17ba166298d7c29c4435f29a71f57c29f45d5f36951b57c5cf44d5f1e091d57ce2dc744d2aaf9c73829f2655f1fa90b7448abe2f0a3caf84e18b2be4c6e34af95fb892be11b238af86718acba515f1f8b1857ce31c545d20af84e18fcbe199a2f2f84668dcbe631e272f86718ecbe2f1a39869597c270c665f17bb1197c7eec7a5f082b1697c30ac6a5f0c871297c5bec725f21d70b314a4be18e2312f8f61884be3c1a3e2f8b848b8be2e46362f844282d124c5f26cf04004e8be2d821ea49517c31c4645f1df11117c7d24459d3c2f85668b0be3d86342f8ba1890be1686382f8b7e8a0be19fa302f8516880be2e0617229fe7c9b9c3d852fcf98eb8df3e5b9e27cf8fc98ef3e19a62bcf86598cf3e669e23cf9e878f73e11521ee896e7c20046b9f0c7112e7c5e4c739f0a3314e7c77c4639f1ee110e7c20447d9f16d31767c594c6d9f16b31367cf43c759f1ee91567c5ba4659f08a9125d48b3e18e23ccf85c58b33e3f1634cf8fc98933e2ca638cf86698a33e3c6627d69867c26443e1120cf84e18fd3e3fb62f4f861d8dd3e1056274f8f158ed3e2f762b4f8f438b01a669f0c7111a7c20447a9f208f16a7c7b843be1354f86648d19a4a9f0bd31ca7c20cc529f1f9318a7c254c429f17931f27c2e2c5c9f1eb31dfb4d93e57ee264f8b618e93e2e0e2a4f8f838c93e1856224f8b158f13e10f62c4f84668d13e171a244f8bc68e13e14e2284f9bc38270a609f08011027c31c47f1f0acd17c7c7b0c6f1f1e1913c7c5ecc771f0c7315c7c7e4c671f0b5311c7c202c7b1f090b16c7c32546b1f082512c7c2fd4731f0d5d040a4a63e10562d6698c7c3334431f08cd1f47c2e34786d2e8f85388da3e2f0a268f8b668ea3e13862a8f94d38ca3e195a228f8b318f23e4bf62c8f84c38d23e199a248f86958e23e1592288f8b648c23e19d61e089047c20047e1f0a331787c78cc6e1f1f931387c594c761f0cd31587c294c661f08111187c2b843d013d0f972382b325a1f207b05164d43e1002250f85298e43e3f16290f8f408c43e63ae3d329087c31c47c1f3b7b1707ce83c6c1f1df11307c7d244f253a0f85198a83e3c66320f8fc98883e2ca63c0f86598b03e2f66340f8fc58903e7c8e380f928b87ba2501f26471c334c03e17da0a2c9007cf41c7fef0a3317fbce19c6fef1f93066949fde76f623029dfbcc75c5c412bf786008cfde2f0a23f78b668f7de13862df793db8d7de5d6e25f784148e7de145229f7907b8c7de65ee21f79c2d8fbde199a2ef78f628dbde2f7626f78b3e8ebde10562af784718b19a65ef0a71117bc5e1479ef09c3167bc571469ef0ac9127bc5b2471ef167d147bc782461ef08e31843483de14e23f778bc28bdde556e37778bc289dde13863b778bdd8adde3f763377843d88dde10563d7786158b5de2c5635778643895de123639778f838a5de2cc631778b61885de3d8a3e7786628b9de2cf23677843c899de14f23a778b3e8a9de5c62327784ab889de3c6e3c77851b8b1de19ba3477861b891de2df2387784948a1de2eb230778f50881de3c323fb78bd48bede3f6637b7916c8f91a4f6f17851ddbc5cf4576f0b8d19dbc29f4476f0b4d1edbc7b145b6f08d91adbc7eec4b6f087b1cdbc30ac536f162b18dbc5bec436f1f071f5bc875c2d852eb785388dade2f0a26b7919b8eade716e2ab786668cade138a22b785648f2de2d922cb78b618d2de3c1224b79e6082c1a716f1785145bc270c616f17bb105bc21ec7e6f082b179bc58ac6e6f0c87139bc7c1c766f1663159bc5b0c666f1ec514d348cde2f0a3d378b668b4de13863537931b894de2b8a393786668a4de2f7631378415884de190e3e378b318b8de11c636378efe8ea1a4c6f16cd1d1bc29f4546f167d191bca69c446f096d1cb34f0de1a1a2c378bc28d0de1386243796438e0de2cc6283785648c0de2f1a34c6901bc7e4c7faf165317ebc28cc6faf16d313ebc9e4c3be13bd785e887f0257af16cd19ebc321c47af16871eebc20ac5baf162b1aebc2c1c4baf097b1cebc5b0c53af080306564c75e42420acc90ebc5b347daf09c3176bc28546daf1f23136bc5cf475af1fbd156bc25b42fb932d784e188b5e2e7a3cd78f0982d5259af17fd0b314d35e71ae24d79e2b8815a71af0801146bc31c461af)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e13890c7844a2430cd33090c5b4c82431f933f10c594cbc430a333710c7f4c9c431df13b10c5e441b61562186d0998862eb24621b5109e8862bae5a218bba85c7ad44317852510c3324e4436c212910c313cc44317b92110c21e4f843168f2e10c9fdc13bd6c2186389308614e27421a1e0950863c126421848491086af827821aca0960863e9a682184d8920861b6270218be8940863be260218b8f900861aea7fc18f4697f06103e6fc1857793f0610a277c1846a8cefaaf83080133e0c31c48f830b0d3de0c207cb783594135e0c26c497830db139e0c5f44a7831fd131e0c2144420143c185389f706142a5dc185f89b70680024dc18fa69d7063e1a55c186ba85c7acb8309a10aeb517062f0a79c1866696706119a69c1860692706111a71c1bf4094706189e61c1b8a090706198a7ec1bc6097b0680026ec1853893b063c1276c18b4495b063e3266c1850791b0616b27ac1bd4096b062f0a6ac18b3c92b0618f272c184ef94b062d1e62c1849490b0657ce7cc18bd4973062f266cc186a9933063f2674c185a995306196664c184259130663ae0ce8bc60c29c4b18317853460d4d04918315d73860c59e4a1830c793060c277c8183168f3fa0c5d64be833b7b37a0dad049e831e093ba0c2424ae83168933a0c7c648e830a0f3da0c5be4b683092910875ad062f1a4b4185779cd063eaa3be6a9a0c3324c683400121a0c29c4fa831e092ea0c2424da83168926a0c2c34ea831f192aa0c207cca830a0f22a0c2d64f2830d0529205650618e2694185e992506406e1fd2b8a0c29c4a283718130a0d0104828315d73f20c3324bc8340013720c78249c83375b3b20c2424ac8316893320c7a248c830b0d3d20c2414b4831f193520c207c94830a0f3920c2d64a48342413120c7d547ffd424186389f10612225c4186699b1062da64c418fc99d1062ca654418519991062e6644418fe99e1063be258418be89a1061092484184d89c1061562504184f09810617aa2d46a020c29c4ff0317852fc0c2854df03638127c0c2fc4ef030d492bc0c5924cf031f0d23c0c7714f70317b12dc0c2b44d7030cd125c0c7814e7033de729c0c36a42e316381860090e0614e27d818ff0976063c126d819bad936061512758185c29560610e265818bd891606184279818458966063d1a69818bb49260617c20a58b8c0c29c4a3031f2130c0c7a8483032e2d0aeb5fa062f0a5e8186ac9ba06a6024e8184ef9da0610f25681ad4099a063e424681a3009ea063d4215d6ad40c29c4d50340012540c7824e503375b2940c2424c5030b0d2140c2414f903081f2e40dd204d90315d72640c2354a20174818664952064606648184009120618e2788186699620615a668818fc99220618a670818bc994206146660818b99902062e167f018f8597c063be26f018f7093c061092770185e895c063d0267018b8f91c062daa7b01845296c0610a26b0185c192c06186a7301847e8330aa6030a713180c5e1486030a433e80d2804ba0315d73680c7ee49a0308d53a80d1804aa031f213280d44048a030d493c80c5924b2033dff3480c7714920317b13880c7f6415b151018538984063c12410185869f80615125e01840f9b8062f624e0186929d806166256019463998062d2a084ca300c29c4f4031fb12d00c21c4d4031e311880528061992720194ff948063d4262018538908066ffe7c018b4797006a8026c018f04930061212740194578bf3aa8030a713200c5e1488030d493c00c5e34b0031dc53400c2bbc900317f93800c7d54a0033fcb3000cd35c141d400186c685c7a7fff3c6705774bffe17e60ce49bffc29c44fff1ed91dffc2b6457ff3dff19ffc782447ff0b0d1c7f4f7fe14e22dff86a48d7fe2c9225ff86c68e7fe3f0615b894ffc29c463ff178510ffc5ee47dff168f177fc7a846dff3b7b137fc953c75ff354f157fc207c65ff0b0d117fc782479ff178d167fc2bbc69ff1f55127fc57843c2138ff840f8a3fe4a9e354e987fc29c441ff3a7f0bc24fdfe2f0a2f7f84ab8ddfe3d92385a93bfc7ffc76ff0ae515bfc5b9466ff0d2504ba48dfe18023d7f8bdd8b5fe10f6357f8415895fe2c56397f8fe58a5fe3cd6317f8520885fe19a217b09f3fc5acc5cff3d071b3fc594c4cff1f491b934e9fe15922abe953fc270c64ff0ac3113fc5b0c78ff1e83163fc360c68ff2bd7166b491fe18e2387f8bc98a1fe14a6307f8fc9881fe2ca63fbf86698befe3c6637bf8ef889efe3e923bbf84f087842577f1f3d0f894cefe100223bf85198f6fe3c662dbf8fc98d6fe2ca625bf86698e6fe14a629bf8f088c6fe2dc21e8090dfc31c47d7f16e1175fc2784670136bf853889afe797e09c29d5fcd8f415992abf8b6487822657f1ddd115fc21742cf93cbf8fbc8b2fe19f234bf868c87bda497f0a711c5fc270c517f17f5185fc7fd4169920bf8b158216a7e7f0801179fc334c6e7f16d3139fc871c767f1f93159fc594c667f0b25119fc5e4c7a7f16b3169fc2fcc6a7f0ae5129fc7a04727f17c10b744a4fe159a313f8516884fe164a3e3f843282b925c7f0d250f724d8fe18e2263f85c58e8fe3f162a3f8fc98c8fe2ca6223f86698f0fe3c662c3f84888d0fe3e92243f8464877c2707f0911141fc334c607f0ad3101fc7e4c7fbf0c5317efc202c6fbf0b8b13efc782c77bf081515efc2b3467bf091111efce49c7bbf0cd316efc2b4c6bbf16d312efc7e4c73bf0c5314efc594c63bf179310efc202c7dbf08b3176fc792c6dbf16b3136fc7ba475bf2e21156fcfcec65bf23c7116fc7b342d513cdf9b278b37e455e20ae9a6fc29f449bf167d1c6fc5cf451bf0d3d186fc337441bf256717474fd7e183e2f5f86928a31a6ebf3827050849d7e3f3a3b5f842e832b256bf0acd19afc2a7446bf099d05164f57e18e22d5f85668d57e673e255f8ef88e57e3e92295f8f708c57e560e215f8f828f97e19a62e5f85698d97e3da6265f8fc98e97e18a62a5f84a98c97e14e6225f84058f17e17162c5f85658d17e3c16245f8f458e17e2de6) (ReplayFast.packedGroup 6 0x64318b66910c68ba27831848b960c63c4e6831987f920c616d67031bbe8940c61056603185fd900c6160e7fd1853e97f46127a6fd18f0e93f4665ee08c2bbe8c5b34afa309c333e8c2dac8fa3176b3de8c7dacb7a35d1135e8c20ac97a30c2b39e8c58aca7a30bfb31e8c2c1c87a309fb3ee8c25ecbba30a7d36e8c59f49ba30cbd3ae8c32b4aba3096d32e8c584c118545d186009e746142a59d18ff09a746b2a249d18f139c74695a251d185fd98746105641d18b559fb4616d65ed18f6d9bb463fb64ed1851d9db4661fe56d1860a99b463f0246d1a2a89eb463cca5ad18ef09ab46117a1e54a568c3004e5a30a712968c270cc5a30a7d2168c22f4f9a3173d2e68d1d44d9a329a72668c98dce9a316632a68c321cc9a30a872268c261cf1a3082b2c68c30acd1a30d2b2468c2c1ce1a3081b2868c7e6cc1a309072068c33acfea308c32fa8c310cdea330ff27a8c2a44eea316912ba8c7e04cea30b690f5c51d4618027b51850a96d463fc26b518f3d92d4612f67351861594d462c5663518f5590d4613b67d518b1d975463ed66d51841d9354661fe7551860a955463f0265518ef08aa728aa31edb3ca8c28ec5539595186009a54614e249518b669c5462c5a5151869e9854614fa415185fd9f9462ff65e518ffd9b94610564e5186159d9462c5656518b559994616d64651860d9e9462e365a518fed9a94614764a5186439c9463f0e52518455989462fd64251848d9f1463e0e5c51ba289b1463cc24c5186b082d52e8a30c012a28c5b34c8a309c32228c2854f0a31fe12c28cc3fcd0a30c152428c3604e0a31f812828c7954c0a30b552028c5d84ff230b1d2fc8c7c74df231de127c8c7c4cef2308c32bc8c3164cf23166323c8c5ff4f72315e92dc8c238cd7230da9044c52e462d9a739184e194e4614fa63918b3e90e46ab227d918b619764615866d9184b69364611c675918b098f99aab2316cd32c8c270c8b230a153cc8c2c1cb323170734c8c7c1c9323082b38c8c30aca323162b30c8c59ec83231efb3f48c321cbd23173b3748c7aec9d23087b3b48c32b4ad2361113348c57748d23096d3d48c35b4b5230cbd3548c5cd495230d1335885ca462cfa5291b64898a46534e429184719f2462cf65c91b84885b0ad92316cd2648c270ce9230a7d2a48c59f4c923173d2248ce59cf123096d2c48c598cd12316c32448c321ce123082b0583542462d9a609185fd902463ff67f11841597c462c566f118b3d93c463e0e7711865695c463ffa16c2b388c29f48e23167d3d88c25b4b6231e1d06565ac463e1a0b4ca588c270ce6230a7d2988c5b0cc6230ac32188c584c65ed7d11860b8c3faba230b6b3688c7dac9a230ceb3a88c20acaa23162b3288c34ac8a230bfb3c88c25ecb22309873488c29f4922361110b3e5c4462eb2511196d3826c2c22316cd2088c270cfc231f3d2f08c2cf4dc232ea70b3153846167a0a7cbb08c5d649021561186b79984616ea08aea308c5ffce0217a118566968463d866a118bff928462e2a72118f8a94846141a62118f2e908462f5a09dcbe08c7d54b82309e106085b04615a64c11ae509d04618a65411859994e82c8230bdd0f8c510463f967811841582caab02308013408ca89c18e14811846a98042e0230bdf2808c2dd43e3d6011b3f0900463c5e7fe185ba82b3abfc317ff37f0c7ffc9fc30cf33bf0c2f2cafc30a93159d59f86fac247e1aeb09ef8619925be1a5f09af861a4a5b60a5f0d8f84e7c30cf729f0c2dd4136d63e1aef090f863dbe7de185ba82c7abbc3080136f0c31c49bc30acd3af0d4b84abc30b1132f0c5c448bc308913cf0c5e5cb3c30a5734f0c5ac493c308f538f0c2f4ca3c317d330f0c20cc83c30a173f70c7e4cbdc30c533770c254c9dc30b8b3b70c7c2cadc317f33370c20d48dc31ee53d70c3394b5c31ead3570c7bb414594ae184009cb8648fe31bea970c2004c5c30acd2170c2444f9c3363f2e70c334cd9c30ad32670c5b4ce9c31f932a70c314cc9c316532270c5e4cf1c3080b2c70c7d4cd1c31e0b2470c2fcce1c31ee52870c3394c1c31eed2070d8d84fec30a2d2fb0c5ab4dec30dad27b0c7c54eec308152bb0c5e94cec31e8123b0c2d04f6c308512db0dcd84d6c3161f25b0c35d4153d7361847a94d8616ea1deeb1b0c5f7c86c30b75044f5f58613425d618feb9b58616ea0ad6a6b0cd0fc18e175618b6695586138665618f9691586115a79618b2e965862eba69618fae9258611ba716184319458618c661618553905863d4e7e618b4b97986132e6e618b3b939862f9e76618bd7959861b3e66618b6f919863c5a7a6185969698619466a6184d1929864d8272619ae09498617f662618bfd909863ff67c6184039718610566c618615931862c5674618f15951862d5664618fd59118616d678618ff5961862e366861854d921862f3670618b2d941862b7660618f039018611567fa18bf597e8612366fa1852d93e863d7677a18f3595e863e0e67a18fad91e8661fe7ba1a2e096e8610ea6ba1ab1092e86fd4273a1a1d099702a743160d31d0c5e443e1143a184009f6862dea5da1867a9b68613be4da1840f9d686194255a18b50996863d0245a18bc99e68614a659a186a99a6863f2649a18b299c68616a651a18ba5986862d9641a184259bc82fd4317592f50d0284dd435a212750c575ced430cc92b50d5704cd43081f2350d4a84f5430a712d50c2854d5430bf12550c3524e5431f0d0fa654a8614e262a18f0490a8612127ca191819728610026ca186389328619a674a18b69952863f2664a18b29912862f2678a18519962863fa668a18ef892286136270a186d89428617a260a1842887a02814317853f90c7714be4357213d105bc8656be4f219fe78f0baee433307051955c8614e267218bc291c8619927b21aae096c86103e6b21ae9092c863c127321848494c863ff263218b4790c8618a27d21aca0836c2ba430c713690c29c49a430a153a90c3624aa430bf13290c7c348a431f4d3c90c5e34b2430aef3490c7d549243)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47c9987f9ef261a225bc986489af263d224bc986b39cf2613ce53c98bf398f263d2e43c9842b9f726182e5dc9a5c89b726a1224dc984889d7266c7e55c98b0b997262da645c985169e72614ea59c986929a7262ca649c985d28bffae39372c928e4d0724c3937c892fc45072618027ec9853897b262d9a6ec9865693b266b8276c98b3d95b26497e66c9841591b26efa27ac985fd96b2661fe6ac9864892b263d224b90b964c5b34a5930c9d3164c217485930cad3e64cd704b993097b3664c92fc9993162b3a64c7daca99330ff3264c344489930a473c64c359cb19317e73464c7a5c919308573864df524182d50c9853898326138640c98b049fd263cf25f49847c9bd2619f24f498b639dd26138e57498f7399d262bce4749869b9ed261a9e5b498fe79ad262c5e4b498b519cd261b4653498fa798d26ba924349864e9f5262eb23fcaaea4c5b34da935c0926a4dc924ea930a7d2aa4c2fecca9317fb22a4c7fecf29350912ca4c20acd2930c2b24a4c58ace2930ccf28a4c59ecc293091b20a4c7c1cfc930a752f24c32b4dc9316c32724c25b4ec9308032b24c5db4cc930d0f2324c2c64f4931ef72d24c2d64d49316f92524db044122172498600949262d9a62498fee90926a9127c498415971263f966c498b55931262e3674498f6d95126117664498b3d911263df67849865696126197a68498556921269f1270499d739412613026049afc4901263dee7f8985ac93622bf130a1537c4c7f84e7114f8986009de26142a57898ff099e2617524789bac49ee2613025b898bac9ae269b124b898f7b9ce26657e53898eee98e262ff6438986159f62611565d89848d9b6262ec21f18a6c4d7ac4724d758984009562618026589856691626148279898b32966262c826989be44926263dee718985ac94626122261899b1f9062619a67e89851697a263f266e8985d293a262f267689846995a261a1666898f4091a262dc27a898fe096a2618aa6a898ee892a263fa27289844694a262d9e628986c790a2617061fb4be44ccafcb9131ddd3644c26a4991317fb3a44cd8ec163154898b6699226142a44898f959e22617d658898f0d9a22615f6488985fd9c226160e50898b3e982262d86408985619fc2612da5f0986569bc262fba4f098f3d9dc2618565709840d99c263e36470984fd9ec26197a5b09a5849ac26170616cea584c3004e6130a152984c7f84c6130d8f2184d8424fa1308592e84ce79cda1308e12684c2604ea1317612a84c3464ca1317592284c78a4f2131e112c84cf9fcd2130cd32484c7ba4e2131f932884c2e2c757d6109860090426142a7e098ff09782617526e098bb49382613027609a104958262ec266098601918261a327a098bac96826199e6a098f149282614ea7209847494826e22262098be88f41a84130c013e04c2604540d5c098b669b0262c5a4c09ac049d0261056540985fd99026160e4409853e9e0263c3a0ac2ac04c5b34d0130a152404c5e6ce01315bb2804db7c4c01309832004c2b0cffe317072ff8c7c1cdfe30c2b27f8c58acefe316fb2bf8c7feccfe30a7d23f8c59f4f7e31fdd2df8c3474d7e317dd25f8c26e4e7e30be929f8c3564c7e315e121f8c363cfbe31e112ef8c341449816df18426950c29be316cd3af8c2854abe3169532f8d94c48be324bf3cf8dedc4b3e3162d34f8c7e7493e30d3d38f8d58c4a3e30bfb30f8c5fec83e31ffb3f78c20acbde30c2b3778c58ac9de30b6b3b78c306cade31fdb3378c28ec8de30c873d78c22acb5e317eb3578c246c95e31f073978c5b0ca5e30ac33178c2a0c85e309833e78c5c74b9e30b1d3678dddc499e30c153a78c5b3ca9e30c013278c270c89e30a153c78c7f84b1e316633478cc3fc91e308e33878c5ff4a1e30d813078c7e0481e317613fb8c8e1cbee321e737b8c36a49ee308990af45ddc618025771853899dc63cc2477186b083552f6e30c012db8c29c4d6e316cd25b8c270ce6e37bb129b8c3274c6e3085d21b8c32b4fae3167b2eb8c79ecdae3097b26b8c20aceae30c2b2ab8c58accae31e1b22b8c58ecf2e316872cb8d7ec4d2e3175924b8d69c4e2e3487128b8d29c4c2e3166120b8c2584fce316472f38c2d1cdce30bc72738c5a9cece31fa72b38c2e34cce339272338c598cf4e364110463569c63f426a7185238b39a94e30c013938c29c4a4e348713138c598484e31e613e38c2584b8e30d613638c591c98e30b473a38c2f1ca8e316a73238c7e9c88e30b553c38ce49cb0e30abd3438c7c64118d487196739c1c61a22507186b3981c62fce40718f4b9fec610ae383eafd8c5b1cdf631ee727d8c34dcef630d4f2bd8c7f3ccf63162f23d8c5d64707d7bb184e196ec69e626bb18f3c92ec62d8e73b18f7394ec62bce63b1869b90ec61a9e7db18fe7976c62c5e6db18b51936c6e16275b18b3e956c619ba65b186ac916c64c8e79b1b758966c6105669b18583926c6158671b18b67946c6170661b186c7906c62f527eb18b7497ac66c7e3abeb758c5b349d631e3b3b58c59ecad630cad3358c35b48d63096d3d58c5b0cb56317073558c244495630c2b3958c334ca5630ad33158c5cec85631f933e58c314cb963080b3658c782c996308153a58c7c54a96308953258c349489630c0d3c58c333cb1630b4d3458c24d491631e8d04ea5c2c6142a50b18bfd982c6a12240b186159fcc63d765f318f869bcc6740e0b4ca798c5b34ee6309c32b98c2854ce6355312398c2fecf66317fb2d98c7fecd66350912598c20ace6630c2b2998c58acc663167b2198c321cfa631ebb2e98c7c1cda630cad2698c5b0cea631dfd1d33554c6e52209c2b298c5b348a6317bb3c98c21ecb2630c7b3498c20ac9263162b3898c78aca263167b3098c7c1c826308073f18d58c4bc630cad3718c21749c6316c33b18c25b42cf956318fce998c61a7a0a7ca318c2dd4f4630a4d2d18c247cd46316cd2518d50c4e463085d2918c7e74c4630cad2118c25ecf863162b2e18c7dacd86309172618c789ce86316cf187f550c62d9e) (ReplayFast.packedGroup 6 0xcd32cecc5b4cd3b31f9324ecc594ce3b3179328ecc2e2cc3b30bf320ecc7a04fdb30a2d2f6cc5e94ddb30b25354c53b66180276d9850a95b663fc266d98f8c91b6616327ad9856085d82b5b30c01356cc29c495b34759396cc5984a5b30961316cde36485b30ac33e6cc2c1cb9b31707366cc20ac99b30c2b3a6cc321ca9b31f87326cc246c89b36e590f8c5e36613061e26ac6cc5b34d1b30b6b246cc5dace1b30ceb286cc20acc1b30c2b206cc34acfeb30bfb2facc2c1cdeb3084727acc261ceeb30ac32bacdb964ceb31e1d043e51d662d9a7b5984e196d66f2b26b59841592d6617f67359858394d66158663598f0e90d6615067d5984c19756610fa6d5985ee935662cc6755984c3955661a566559867591566122e30febcacc3004b2b30a7134acc2dac92b308bb38accc3fca2b30a9130acc7a4482b35e593f2cc260c122d5e5985da8245adcb309c3272cc5af4ecb30bdd2b2cc598cccb30a830f895196610027a5986009696614e26a5985669296613867259850a949663fc2625984069096614c67c598693971662e4e6c59858b931663e2e74598bdb95166155e645985cf9116618be78598fb79616689326859856192166160e70598b8394166105660598615901663f967f998b5597e6618366f998b8d93e66117677998fbd95e6611566799848d91e6615b67b998b9d96e6695326b998ef492e661ab273998af094e663c226399866990e6615a67d998b69976663f266d998629936662ca675998bc995666171665998fa99166617e67999851696666164a6999b34c92666148271998bb0946663d4a61998f60906661a327e998f4097a663c526e9985a093a6613227699842895a661a6a17eeb34cc20048d3316413d4cc7a04b53317a5354cceafc15c94a998b669ca663fc25299859e98a669932429985f09f2663cb25c998f8e9b266136a091ea64cc3004e9330d692a4cc7964c9330d21044e512661306091ebc4cc3004b1330a71344cc5b3491330d65384cc2354a1334631304cd37c4813350c93f8cd8ba4be330961378cd60649e334e193b8cc33b4ae33162d338cd06a48e337d193d8cc92fcb63317bb358cc31ec9633082b398cc78aca6330c1b318cc201c86334e110ef45f46618025d198b669b4663fc24d19bd549d466cb5255198fc09946617f645198ffd9e466105659198b159a4662d564919860d9c4662e3651198f839846617c241198ef49f86615865e19859e9b8662e3a1e58a70cc3004ec3316cd2b0cc2854cc331fe1230cd30a4f43341c92d0cdc0a4d43332bf250cc7774e43324bf290cc5fecc4331ffb210cdeaa4f8330c2b2e0cc58acd8330d81260cc22ace833091b2a0cc7c1cc8331761220cc2264f033176d0b6156066180268198538920662d9a701984e194066142a60198ff09006610ba7fe98fce97fa6195a6fe99ae093fa62cf677e98f3d95fa612f667e9925f91fa610567be9861596fa62c566be98f9592fa617d673e98f0d94fa6133663e985fd90fa63d567de9840d977a63e366de98fcd937a63ed675e9850d957a62d0e65e9987f917a62bd279e98ef4967a6192269e98548927a62d2271e986c0947a63f0261e98bb0907a617c27ee9a37497ba618fa6ee9844c93ba63e7a76e986d495ba62cc666e98bfe878e28dd309c33d74c2af4b5d30bdd3574c796495d316633974c5da4a5d31e83139358ba6180242e985389f3a6b8d25ce98fd09b3a62cc24ce985049d3a62c8e54e985a3993a63d8e44e985e39e3a62d4e58e98fd39a3a6104e48e9a1a49c3a6f6d250e9bfc48231ac1d316cd2074c270cfed30a152fb4c32b4ded3167b27b4c20aceed30afb2bb4c2c1cced317dd23b4c238c2d857b698b6696da613866b69a73492da6b2d27369995f94da614fa63698b3e90da6195a7d6985ee975a62cf66d6984bd935a6105675698b15955a6160e65698b43915a6158679698b098598ab2d316cd34b4c2fec92d317fb38b4c20aca2d30c2b30b4c59ec82d3091b3f34c32b4bcd30d193734c2db43e314e6984e19d9a6cb52566985fd999a62ff646698ffd9e9a610565a6986159a9a62c564a6986439c9a6123652698f83989a63e32426985619f1a617ba55a8ae34c5b34d8d37e292634c33b4e8d3162d2a34c7e74c8d341a92234d01a4f0d324bf2c34c21ecd0d30c7b2434c58ace0d31e2b2834c7c1cc0d308072204501a618027fa984e197ea6142a6fa98ff093ea6f55277a986c095ea6cb5267a985fd91ea62ff67ba98ffd96ea610566ba9861592ea62c5673a9864394ea6115663a9848d90ea63e0e7da98bb0976a62d866da98561936a63e3275a98471956a615061662b2d4c5b348b5309c33cd4c29f4b353167d34d4c24f493531e1d38d4c2f74a3530ac330d4d22442cc541a9a7549faa61ab25ea9a3549baa6148e7aa8a754c270ced530a152b54c2a8ccd532595125f51aa6a5527aa9987f96aa616d66aa9841592aa617f672a9858392c42a5530c013154c29c485530acd3e54c3444b9530a913654c7a4499530d673a54c279ca95317e73254c7a5c895308573c54c7d9cb15309113454cd8fc91530ad33854c28b4a1530c533054c2c94815316dd3f94c782cbe530a953794c30349e536d293b94c29f4ae530bfb3394c7fec8e5308073d94c20acb653162b3594c78ac965315bb3994c7c1ca6530c7b3194c2b0c86530b4d3e94c2a0cba53098304265b4a62d9a4d29849e9d4a6123a55298f0e994a61586452985839e4a63e0e592984159a4a62c564929845d9c4a62b765129843d984a62f6a4129842682d32fc5316cd2f14dc724dc534c292714c2174ec530cad2b14cd704cc53097b2314c92fcf453162b2d14c7dacd45330ff2514c3444e4530a472914c359cc45309e72114c5f9cf8531e972e14c215cd8537f890fb3530a6839274298556950a6e0526429925f910a6efa27829987f960a6148e68298fb3920a616b24fc8b814c5b34a053087b3014c31ec8053162b3fe4c78acbf931f0737e4c201c9c614fc986009df2614e257c9856699f26efa2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42c585619f31617ba5cc5a93c8598ad98b09c32662c7774e98b087d2a62c7c64c98b1e1b2262c246cf18b082b2c62c30acd18b0c872462c5c1ca50970c58538943162d9a60c584e190316dc8a7f45865697d162cf66f458f3d93d1612f67745841595d16185667458b1591d161b567b45866d96d1616766b45858392d1610d6734584ed94d16197663458fb590d162d867d45856197516fc8a6d45987f93516101a7545860095516142a6545bbc2915162fde7945860196516d90a694584c0925163d4a71458f68834d2a28b0a1530a2c7f84828b176135c85f91618025e45a042829c2dc8b1ddd2722d1914ac897645bb428c3faac8b1f6f3322dda14b909464585389e91613865a45b9c29a916101a4a45862f9c916d88a5245847e98916100642458ffe9f116111e5c45a1fc85fbad88b16cd2622c2854e88b1fe12a22c5b0cc88b0b072222c5c1cf08b082b2c22c30acd08b08bb2422c22ace08b091b2822c5cecc08b77852022c5fbcff0b09352fc2c7db4df0b0aa527c2c5d8411317785853a95e16e2226785848f91e163ba27b8586da96e161b4a6b85a17c92e164b760bf2b9c2c270ca70b768531c2cc3fc870b08573ec2d0614bb0b16c336c2c2c1c9b0b17073ac2c7c1cab0b082b32c2c30ac8b0b162b3cc2c306cb30b0c8734c2c2e1c930b71f938c2c7feca30b15e330c2d52143bd14185847e9fa1610065e858ffe9ba1619ce4e85a1fc91212ed0b09c32b42c2daccd0b0ceb2342c20acf50b0d2b2d42c2fecd50b0b072542c261ce50b087d2942c5b0cc50b0ac32142c584cf90b1dfd0b31572163ede7d10b642c5994990b091f3a42c2e0cb1095485843e992163e7a1662a242c5fbcf10b1617187f5621614e2688584e19221661fe70858f9894216101a608586da8247a810b0a913f82c7a44be0b1f813782c59949e0b0db5048b5dc1614e257058b6699c16138647058f3c9ec1619f25b0584e39ac163f9e4b058b179cc163e9e5305abfc98c16195a43058b3d9f41610565d058f959b4163c364d0585839d4169db255058b619941615864505866e9e41611fa59058bac9a416e00a490586679c416180651058687984167b764105b5849f81610025e0585669b8163d864e0586c79d8162bc256058682998163c22460586699e81615a65a058fc99a81618a64a0586d99c81614e6520585c5988161596420585b99f01613d25c0586cc9b0162d324c058b1e9d016147a54058f34990162e46440585169e0163d02580584fc9a016155248058fc885f62e00b0a752802c3494c00b15e12002c7844fff30ad32ffcd7284dff30c5327fcc5834eff31e0b054a55fe63bba67f9b8fc91fe618567bf98b8396fe62d866bf9847e92fe6100673f98ffe94fe61a1e63f9866790fe614ea7df98628977e61b626df985e9937e62fa675f98419957e63f2665f98629917e612a679f98bc9967e62e1669f98f85927e62fe641f8b8fcc22aca3f3091b276c587e6da727ef8a0fcd6be410017ef9b27c97be61a4e6ef9858b93be62f6e76f98f6795be6155e66f985cf91be618be7af9bfc487fdab5f30a75357cc349495f342f9397cc5b54a5f317a5317cd8284106942f9853a9f3e61a4a0ce4ae7cc247cd9f30c01267cc26d4e9f30bb52a7cc2c842cc964f98600913e614e278f9a07c963e6158668f98583923e6105670f985b5943e6117660f9b4dc90ce281f316cd3fbcc270cbef36d7937bcc32b49ef360e93bbcc59ecaef3097b33bcc20ac8ef3162b3dbcc2fecb6f30b0735bcc7dac96f3168739bcc21f4a6f316c331bcc584c86f316633ebcc2ff4baf317fd283c5b5e613864d79b13c9d5e61056557985b5995e6190e4579b33c9e5e62d8659798b839a5e63e0e497986159c5e62c56517985c3985e63ff64179bb3c9f9e62bba5e798b319b9e62d064e79b4dc91562ecf309c32b3cc578cdb71667984e1919e610067a798ffe969e63bfa6a79a3dc929e62cc67279987f949e62d061e26b13cc5b3484f309c33e3cc2fecb8f30b07363cc5b0c98f3096d3a3cc200ca8f31ffd323cc77f488f3087d3c3cc584cb0f31663343cc261c90f30d2b383cc33aca0f347b9303ccc3fc80f31fa13fdcc591cbf730b4737dcc7b1c9f730bc73bdcc231caf730cc733dcd0ee4144d47b986889eee6148e5bb986b39aee613ce4bb98bf39cee63ece53b9867398ee62c2e43b985ac9f6e62df25db9853a92922db737969043e536e62d9a75b98676956e62c5a65b9ac9c916e6da7279b9af5c966e6c97269b98fd0926e62c8e71b985a3946e63d8e61b985e3906e62d4e7eb98fd3943a2bd730a71375cc5b349d7309c33b5cc2854ad73080d335cc2a8c8d7344993d5cc2b0cb5730b07355cc5c1c95731f07395cc20aca5730c2b315cc58ac857308bb3e5cc5becb9731ffb365cc5f749973091f3a5cc21f4a973091d04da592e62d9a44b984e19e2e6f67258b98f0e9a2e6150648b984c19c2e6122e50b9987f982e616d640b986759fce610565f3986959bce617f64f3985839dce6130e5739843e99ce62d86473984718598af6730c012d9cc29c4d6730ac3259cc2c1ce673082b299cc2dacc67308bb219ccc3fcfa730a912e9cc7a44bcb16d398f3c934e62d8e75398f73954e61a6e653986a7914e63f9e79398b1790122b2730be9349cd196492735ad9389cc79e4a27316c7309cc271c82731ee73f1cc579cbc730d37371cc353c9c731fcf3b1cc58bcac731f4f331cde8e48c7309830b675e8e610025a3986009a8e6159a4a39850a9c8e63fc252398561988e6160e42398b839f0e610565c3986159b0e63f964c3984559d0e612365439856d990e62e764439b6ec9e0e62ec2583985209a0e63d4a48399b5f9c0e63d8250398f14980e61ab240398af09ff663c225fd99b1f9bf6619a64fd985699df66145a57d98fc999f6618a647d985929ef662f265bd98fa99af663d024bd985a09cf66132253d9842898f663f2243d986679f7661a1e5dd9860187cd2dbb3080126ecc2b34ebb316412aecc3564cbb315e122ecc7844f3b3) (ReplayFast.packedGroup 6 0x4b558fe99cd5617e6535584d898d56178216e4a1aac2fb410c97d558bac975562f3a383eb6aac5e149aab09593aaac2364aaab16f732aacee5c724d45558faa9e556a4aa59558bac98552d2ab08cd24aac3334e2ab0d8d28aac2634590d6155ab2a9055612227e558f699795612a66e558b7993956168a76558b218ff2aacab17ff332ac7ffc8cab09113d2ac7b4cb4ab0953352ac5bcc94ab17cb392ac2a4c16895255bd0a98956d72a4255bfca9f1562e4a5c55a22a9b1563f264c5585c59d1562eb254559d5f99156970a1ee4a22ac7ffcf0ab0cd32c2ac57ccd0ab160b242ac5a2ce0ab0c11282ac3394c0ab090d202ac36542e297f95b88897e56ef2a6f958fc993e562eb25fe0bbcac2004af2b0a7333cacb0048f2b16e13dcac7704b72b0d590b4c5ae56ec2a4b9584d89ce56ab2a0db0a9cac270cc72b17bb21cac2fecfb2b08cd2ecac3334db2b0a7d26cac344ceb2b0d8d164355656ee2a65958f6c946528b2b0cd33ccac5b4cb32b1f9334cac594c932b0b8b38cac2fcce22951958af098656ed2a419586a89fa5613a65e9586299ba5615a64e9586ac87842ed2b08012b4ac2b34cd2b17ff234ac7ffcf52b0a012d4ac2504d52b6895254ac3044e52b0ad3294ac314cc52b1e0b214ac7a2cf92b1e4b2e4ac3564d92b090d264ac2a54e92b09dd2a4ac5ab47f9564958fff912563c1678958f4596256121a1714b44ac2004912b0b59384ac2444a12b0cd3304ac2b4c812b1f933f8ac314cbe2b2c01378ac7ecc9e2b1e41060c5dc5610025715856699c56121e47158fc89ec56bc2a5b158fc99ac561ae64b15a70a9cc562dc253158f4098c5610a6431586a99f45618a65d1585a99b4563ba64d1584799d45610965515a28a99456b22a0a2ca28ac7bf4f22b1f290aec564561462691584419245614d21738b88ac2b34a22b2b5f308ac5b94822b1ee53f0ac2e9463d95e1596009b8562dc24e158bac8899aec2b1fd32b0ac594ccc2b16d3230ac5d6412217a158bac97052b42b0ba505165a85617a64a1584199c8563f26521584a998856171642158bf99f05656be1ee4ae0ac2444d82b0cd3260ac5b4ce82b1f932a0ac594cc82b0a73220ac7f4cf02b08012c0ac26c4d02b0db1240ac2144e02b2c01280ac5b84c02b1dc10b4c50056b6c27fe5869294b82bfcb091137f2cd8fc9fcb0cd33bf2c5b4cafcb3abf33f2c7e4c8fcb16533df2c5e4c7d155be585389af962f0a4be584e19cf9616d653e5864398f963c1243e586c28598afbcb0cd52ef2cdd9c2cf96de58bc293796138675e58583957963e0e65e58415917962c5679e58643967962eb62620b4f2c300493cb178538f2c5b34a3cb08c530f2c5b1483cb09c53f72c2b24bdcb16c93772d59949dcb0bc53b72c2894adcb16253372c771c8dcb17c73d72c2f9cb5cb1fe73572c7cdc95cb094f3972c2d3ca5cb16af3172c7abc85cb1faf3e72c79bcb9cb17813672c24b499cb30ff3a72c2daca9cb176b3272c23ac89cb0ceb3c72c20acb1cb0c2b3472c78ac91cb0d2b3872c7caca1cb0beb3072c786c81cb0bfb3fb2c2c1cbecb163b37b2c586c9ecb09873bb2d5844aecb09c333b2c23548ecb45653db2c3274b6cb175935b2d362496cb15f739b2d7594a6cb0bdd31b2d359486cb16633eb2c2634115d5d65a76c9b59619321de8a6b2c2af4eacb15bd2ab2c7954cacb3fcb069751596138679658b619659615866965bb329259682ca716585ee945962cc661658b41822ba82cb09c33f32c21f4bccb16133732c598c9ccb17fd28a25d996ff1215f6ab32c31c4cccb16cd2332c7b0cf4cb0a152d32d6294d4cb1ef52532c27d4e4cb15f52932c77d4c4cb0bf52132c2c9cf8cb17172e32c2edcd8cb09cf2632c32bce8cb099f2a32c7e7cc8cb30ff2232c2dacf0cb1f6b2c32c23acd0cb082b2432c58ace0cb1e2b2832c336cc0cb0bfb2032c24ecff4b097b2fd2c30ecdf4b0c1527d2c2cfcef4b61a52bd2c2bd4cf4b08f523d2c3534f74b0a4d2dd2c7934d74b1ed525d2c2fbce74b0cbf29d2c22fcc74b08d521d2c7cfcfb4b0d252ed2c2ffcdb4b173f26d2c77fceb4b15ff2ad2c27fccb4b16ff22d2c33fcf34b1f7f2cd2c2dfcd34b0d3f24d2c5a94e34b085d28d2c35b42cf961a5af52906962fee7ea5846a9ea92bd4b56a53752c7e749d4b7aa93b52c5934b1b156a58b6699a96195a46a5842e9ef12f54b0acd2d52c5b34d54b0b592552c2444e54b0cd32952c2b4cc54b1f932152c314cf94b0b8b2e52c782cd94b08952652c3374e94b16dd2a52c28b4c94b0ced2252c32b4f14b085d3b2256296180268a58538922962d9a70a5bc4c942962eaa60a5866a902961a9a7f258b2697c9615aa6f2584a693c96d04a77258ade95c9610ba67258fce91c96195a7b258b3d96c963cf66b2584bd92c9610567325861594c962c5663258f9590c963c367d25866d9749616766d2584ed93496197675258fb595496fc4a65258fd0914962cc2792584b0964962c8e692585a3924963d8e712585e3944962d4e61258fd3904963e3250e8bf12c29c4bc4b09c33712d08949c4b7e453b12cc3fcac4b080d3312c5d648c4b77853d12c5fbcb44b4a253512c7d0cb9f14a2586009c896142a5225859a98896745e0934a112c29c4f84b09c32e12c79e4d84b0cf92612c5b1ce84b1ee72a12c34dcc84b0d4f2212c7f3cf04b162f2c12d3b6480916825a6dc92096c3f2702585f494096878a6025b9e290096b78a7fc5abe297f16f78a6fc58b6393f163dce77c5869b9dc12af8b1fa133e2c591c8f8b0b4734e25ef16eb8a16ccade2c349cd78b0b1725e2c5edcd38973c5868894f16148e63c586b39a712878b16cd3ee2c2f1cbb8b17e736e2c353c9b8b0aaf3ae2cc3fcab8b1f6b32e2c58ac8b8b097b3ce2c32b4b38b1ddd3b425a716180249c585389c7162d9a51c584e198716ee0a41c58bac9fb16e18a5ec58b309bb1612c24ec585049db16b2d256c5b66299b16195a46c58b3d9eb1612f65ac584159ab162c564ac58f0d9cb16160e52c58b4398b163e32)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda12226c2844f09b0cd32c26c2b4cd09b45952426c7e4ce09b0c532826c31d4c09b6f8d2026c782cff1b0b652fc6dd6d4c9296f8d868593e36131646f4bbc6c2844af1b0cd333c6c2b4c8f1b45953dc6c7e4cb71b0c5335c6c31d4971b0d0b39c6c262ca71b1fb331c6d1bd4871b76f53ec6c2d94c9295d8d8bac9b6361b424d8d85729d6362be6558d85f9996363f26458d8b299e6361466598d8b699a6369ac20910a4c6c31d4785d718d8f9e94636130a1658b0c6c31c4831b0acd3f46c5e54bd1b1f953746c5e24c1694e8d86a29da369ac2568dbb908790acd1b0ae52346c3654f51b75b52c4a56a362f266a8d852992a363f26728d8b2994a3619a6628d8f1990a369ac21610be46d6234b91b4d613646c28cc991b1e333a46c7e4ca91b16533246c334c891b0a533c46caf9c1421588d8b089a236724e488d86699c23648b62be6a846c57e41831608d95af9023610967f0d9b1f97c3616a66f0d86a995c329e1b1fb13b86c7d042f61570d840099c361942470d8b5087a02f61b0b8b2d86c7e2cd61b084b2586c7e4ce61b16532986c2d4cc61b0cd32186c78ccfa1b0d532e86d3584da1b2be704885343619a6750d8bd9954362c22650d8522858628a1b08013c86c2b34b21b17c53486c7f14921b08252dfa5c4361002510d8566984362f8a410d8fe29f836104a5e0d84fb9b83616b24e0da9fa9d8363e92560da6b0998362c66460d86299e83616165a0d86c591bd2d41b16cd2506c32b4e41b0a5d2906c59ecc41b082b047d50836159a7c0d8f619703619a66c0d8569930362da6740d8fc99503618a6640d8b29910361716780d8565960361896680d8fa592036145a700d95af940361552600d8f7e9003618da7ff5a3fa8790abfeb0ca137fac5e949feb0b253bfacad7ce16957f58af18598acfeb0b25054a51fd63e067bf5856e85c8ab7eb171535fac7c5497eb0c0d39fac3374f9e953f58b0898fd619a643f585699f7d63f265df586299b7d61a164df584c59d7d6159655f58f05997d685ea46f4a2fac29c4f3eb17852cfac270cd3eb1f6b24fac21ece3eb168728fac5d34c3eb166320fac5c34fdeb3bc12f7ac7a143c116ef584f093bd6191a0c54bb7ac77e4adeb1edd0b0c59bd6174a46f58f619ebd63ffe5af58bca9abd63f2a4af5840985a32e5eb16dd297acecec143162f584c68598a85eb09e117205f3d610f65cf58ffd9b3d62e9a4cf5843e9d3d6111a54f58fee82e52c9eb16cd227ac270cf1eb0ac32c7ac5b0cd1eb0983247ac5a0ce1eb7c850656543d64c0e174cb07ac24c481eb0d8d06da5fdd618e25f758bc99bdd614a64f758fc99ddd62ca6577585e999dd63c66477586d89edd617221df0adbac2c64d6eb1799043e52dd6159a73758fff94dd63cbe637585af828b286eb16333ebac314c11e55d7586718598adaeb16cd26bac25eceaeb1f072abac32b4caeb09830561515d6100279758566965d62f26697585c5925d63d0271758652828b2a2eb0acd30bac2c9482eb0b653f3ac5e94dce95e758bd2902d2dceb40b50516539d615ba76758f0682a52aceb1775054f599d63ffe4675868f9e9d63eea1ed6ad3ac2b34d4eb1ec3253ac2784e4eb0849293ac3234c4eb1e95213add6d4f8eb1f152e3ac79742e456c758656931d619aa2ce6ba3ac7ffca8eb0a77323ace16c88eb0cd5055b5e1d62f0a5875868d9a1d62eb648758ffd9c1d64682507585ee981d6140a40758f8c9fed610fa5fb58bcc87712df6b16cd27dac2c1cef6b1f072bdac20accf6b162b23dac59ecf76b1ffb2ddac32b4d76b0b3d043e52ed6100273b5863894ed63ffe63b58ef890ed6121a7db58f19976d63baa6db58b29936d616822c26badac7b0cab6b1f1532dac2d8c2e2945b586389e6d62f0a59b58f619a6d62ffe49b58fff9c6d63cf251b584bc986d61af241b585bc9fad62ef25eb58f639bad613ce4eb5849b9dad6166e56b58f2799ad6129e46b58f679ead62b9e5ab585e79aad62f9e4ab584179cad6185e52b5851798ad61ae242b58fb89f2d63f865cb585119b2d617264cb5a56a9d2d616ae54b58f64992d6e26a44b58baa9e2d619aa58b58ba79a2d62eb27b34a45ac5c94e16b0c11285acad0415c960b58ef687f02816b08013f9ac2e2cbe6b084b379ac7e4c9e6b0b533b9ac57ccae6b0d53339ac7b948e6b17250f405ecd6acaa5b35bdaa9acd656be3fcaa59ac2b4ce66b16d3299acfcfcc66b0c53219ac594cfa6b17252e9ac782cda6b16b3269ac2b94ea6b1ee92a9ac2e947075653584b485a628a6b0acd3c9aded54b26b3abf349add154926b7e150b725c4d6c26a5135846a9b552c26b79d5209ad78d4fc6b17750567578d62f0a6e35a31a938d618f276358487958d62eb227f6b31ac7d54122146358bac9e8d6986a5a35846a9a8d62f3a4a359c939c8d62dee5235ac1a988d62e9e423596739f0d66ece5c35bef29b0d6534e2aaea61ac3274a86974358b898f402a86b08d5321ace49c886b16f73c1ace0fcb06b4b85341adc0d4906b7b55388a5c0d618ea50358567980d6119e4035b4aa9ff562f765fd58fdd9bf5610f64fd5853d9df56105657d5861599f562c5647d586959ef563f965bd5854d9af561b364bd58f359cf5611b653d5a1ea98f56684e090ea1eac3004fbab17852eeac5fe4dbab0ad126eac5ec4ebab08712aeaca884cbab0c2122eac7aa4148179d58bc2967563c5e69d58b3c927562dea71d5a36a947562e9e61d58faa907562eb25654bf6acef04bdab1f8d12ad5bb56199a4ed584669db56788256d586a499b563f1a3bc0a36acdd9cf5ab56312d6ad54c4d5ab085d174052b56196272d5a2aa94b562e9e62d5866a90b5611aa5cd4be6acc75c4c5d5cd5b6aa9b356faaa4cd58f179d356d3ca54d5a86a99356ec2244d59bb39e356ac6258d597409a356657e48d58b7b9c35616b26554a86ac21d4c1ab2ce7206acdd9cfeab56312faacba04deab0a7527aac2174eeab08cf2baacafdcceab0a7d23aac5cf4786d7b5596dd82e2ab6ab09dd058a5ad561002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164b3b4ec59ccad3b0bb3334ec282c8d3b09e93d4ec2054b53b4c1d354ec2004953b0acd394ec5ffca53b1fff314ec7c54853b75b53e4ecdd7cb93b1715364ec2434993b09dd3a4ec2804a93b7a11324ec5ab4893b4bb50f725e276159a589d84889a27619a6489d85699c2762da6509d8fc99827618a6409d8b299fc761b665f1d85399bc7610164f1d8fa99dc763c16571d8f4599c763c96471d85f99ec7613d25b1d840a9ac769a3a4b1d8b929cc76164a531dbff698c76145a431d85709f47612d25d1d84cc9b47615da32aea68ec3004ea3b0acd2a8ec5ffcca3b1fff228ed6074f23b0cdd2c8ec21f4d23b0bfb248ec5fece23b082b288ec30acc23b1fcb208ec306cfc3b08ab2f0ec246cdc3b1de9270ec2c64ec3b1f192b0ed3b64cc3b1e29230ec2b04f43b09092d0ec2904d43b75b5250ec5c54e43b1ec1290ec2434c43b09dd210edffb4f83b16ad2e0ec2d04d83b1dd50f7253076159a741d8b9295076164a641dbff691076145a781d8570994d2b03b0cd3340ec2b4c903b1f93380ec314ca03b080b300ec782c803b08150f8a5ffb6cd5a3500aff6c34f4dfdb67ed27f6c2b34efdb0aad2bf6df3b4145967ed8b6691fb6195a7bed9cb396fb62cf66bed84bd92fb617ba73ed841594fb62c5663ed8f0d90fb614367ded9d5f977b63bd26ded858c937b63c521ee8baf6c31c4abdb0acd32f6c7b0c8bdb15e13cf6c2444b3db0cd334f6c2b4c93db1f9338f6c314ca3db0a3330f6c36cc83db0a733f76c2b2cbddb1e0b3776c27a49ddb0d993b76c2664addb1f053376c22148ddb08693d76c7ea4b5db3bcb3576c77c495db17233976c28b4a5db45753176c783485db16ad054a5f3b610d25ced9d5f85ba2d9db0a712676c270ce9db0d492a76c5c4c170964ed8f08913b6197278ed91838334ab1db0cd73476c35d415ad48ed8f819c3b615fa1722a876de5b48ed960ed8638903b63ffe7f6d85e997db62c166f6d8b4593db61b62776d844a95db61612090cb3b6c35d4113d476d84009edb618e25b6d843083042d6db0a5725b6c2dd43c2d736d863394db616ea1626b1b6c297c86db0b750f0f5f5b610025d6d8bc99b5b617164d6d8f409d5b656be48b4aab6ce9f410f9656d866482b5a8adb0bfd0af15e5b619a6596d85699a5b62da6496d8fc99c5b618a6516d8b29985b61a16416d84c59f9b63c165e6d85f99b9b6ecda4e6db37a9c0b2ecdb0acd2b36c2c94ccdb1f152336dd6d4f4db16ad2d36d9254d4db0a750f72529b61b62726d858485c52a4db0a2d3136c2c946acd426d8bc29f1b6180a5c6d85869b1b613124c6d8ba69d1b64b0e16eaaa36c5e14c8db0c472236d17d4f0db09852c36c5a0c577d686d84e1921b614d6706d8f35941b61ad6606d8415901b62c567fad869597eb62cf66fad864393eb610f677ad8ffd95eb6be9a67ad844391eb6c9ea574cbdd6c221cc9e95bad85d4823a2d75b0acd25d6c26b4e75b086d0f7454eb62ffe63ad8aef90eb6134e7dad86cb976b6105e6dad8437936b62f3e75ad846f986b2ab5b66ad0f40596b6cd5a45ada95687a02f35b16cd2cd6db5d4d35b162d3e26526b6159a71ad85f6946b62dda0ae4b0d6c2004835b0d593f56c991cbd5b363f3756d9ab49d5b72ad0f405dab62e261662ab56c2a34142566ad8bc991ab614a67aad8fc996ab62ca66aad866992ab63c66698cb956cec5ca55b0acd3156c5ba4855b1ee93e56c21a44d955cada59a82442d95b09c32656c2ff4e95b55a93e26552b62ffe64ad8fff912b67f2e78adb8568357ab15b1ee53456c5b94915b0ba528ba5c2b62f0a50ad8fff982b6172640ad84c987d7afe5b1fff2f96d59d43ebd6f2d8af993cb63be6772d8fc995cb618a6672d960091cb63c167b2d8b9285c52b65b1f933596c254c965b0b533996c2e2ca65b0acb3196c5fcc865b0ccb3e96cad7cba5b0a2d3696cff3c9a5b16e53a96c2fb41685552d8fe9994b61866452d8b299e4b616a6592d8b699a4b61996492d84889c4b6128a0942a896c2fccc25b16532096c5b4cfc5b442d2f16df044ec596e2db88a938b6bcea16e4bb16c2004ac5b0c713316c57cc8c5b17f33d16c7e4cb45b09533516c5e4c945b0a333916c20cca45b1e813116c77c4845b0d9106d85f0b610025c2d8f729b0b6d6aa4734a616c31c4e85b15f12a16c2d5cc85b0cc922da510b62dc26c4cbc16c7a843ead582d8f949a0b63dfa482d956c82f62e05b08012816c31c4c05b0acd2016c2184ff9b0ba72fe6cc15cd8996fcd8fc993f3614664d60bbe6c31a4af9b17290f4059f363bee47cd9bbe85c3af79b09292de6c3064d79b3d130f7452f3645b21e0ab9e6c2004a79b0cb331e6c582c879b164b3ee6c5ba4bb9b1ee936e6c8f1c9b9b0c693ae6c29a4ab9b3287131d59736100245cd8b409e736128e59cd867b9a7362f3a49cd8bac8e76ae39b0c0128e6c7f84c39b1fb120e6d2b34fd9b0a210bd057b3618026ecd853893b363fc276cdbd6695b3617c266cd852091b3618924accbd66c3004b59b08213566c78843f614acda78683002e59b16cd2966c2854c59b096d2166c7ff4f99b087d2e66c5fecd99b08072666c30ace99b1e2b2a66c7aecc99b0c7b2266c7c342e9978cd850a9633614d668cd8b5d923362f7670cd8583943362f6260cd8ba6903362d867f4d8f1a87c32be9b0a1b37a6c226c9e9b175b3ba6c7fecac99574d8b3199d362d86474d8b669ed3613865b4d8efe9ad3619c64b4d84719cd362e9a534d843e98d36109a434d859e9f5363b765d4d86569b53618561e7aa6a6cf41cea9b09e11f3f55536724e654d8464925328a9b0c013ca6c5ec4b29b087134a6c30841161494dbe469c53613c2514d9cd3886fac29b0a7120a6c5e14fc9b09c32f26c278cdc9b16052726c5d34ec9b2cc10f04559362f0a664d8f9e91936130a7a4da9269693610fa6a4d962d87712949b16c33926c2b8c3b89524db8c685e12c49b1e092126c2a242f617c4d8b669713612f64f10b626c2844989b1e4506085d1362c0a1dc4aa26c5d64c89b) (ReplayFast.packedGroup 6 0x179f3381c5dbc8e07085d3d81c7e74d8e95b038bff9ac0e3ffe4b038f639cc0e13ce53038ae798c0e105e43038ba79f40e10ba5d038fce9b40e19aa2e80a681d140cea071ec72a81c2c9cc40565039007935828a070c013c81c29c4b20717ff3481c7ffc92074a033881c3244a2070a913081c7fc4820709e73f01c5c5cbc070c973701c2e5c9c0716573b01d080cac070c173301c33548c074d893d01c5e14b40717493501c3324de794a03a8019c80e14be52038f179880e6c7e5402a101c5784f8076c4d2e01c334cd8071f932601c28cce8074d6126c45500e4c8e6403a6c49100e108a7803a6b09600e9f7a68039d5f9200e15c27003a95688e02a00752bd3001db7f4800709113ffec334cbffb1f9337fec2e2c9ffb3abf1c935dff618e257fd8f6199ff613ea47fd85fa82252f7fb0b910eec56ff63d866bfd85d292ff6c7fa73fd8b9194ff6107a793cb1fec31c487fb1ec33efec57d4bbfb0bf50bca5b7f618e24dfd8bc29d7f63d8655fd8fff997f62e9245fd8fa49e7f6119259fd86649a7f61a8a49fd84229c7f68efa51fd8af8987f63cf241fd8bbc9fbf62b9e5efda6169bbf62cf24efd85389dbf69f7a56fd8af099bf62e9e46fd866a9ebf6ae7a5afd9a839abf659ce4afd9b279cbf657ee52fd9e6f98bf6455e42fd86069f3f617e25cfd85869b3f615124cfd84669d3f6119e54fd85c6993f63d1a44fd91239e3f6709e58fd9d5f9a3f6185648fdbde69c3f610d650fd8b83983f6121e40fd953f91532fefb0cd32fbec5b4cdefb1f9327bec594ceefb0b8b2bbec2fcccefb3abf259a51df618e27b7d8bc296df63d866b7d8fff92df6877a737d84fa94df617ea637d84e790df62d3e7d7d8b6b975f62cf26a7cb6bec20049afb0b8b3abec212caafb1f9332bec2d4c8afb160b3cbec354cb2fb47350b8a5a5f61002497d85669c5f6757e517d8516985f6174a417d85729f9f62e4a5e7d8f409b9f658024e7d84299d9f63f26567d8629999f61966467d85859e9f62dd25a7d8ef682e52d4fb0c01253ec29c4e4fb4fbd293ec5784c4fb0ae1213ec5dbcf8fb0cd52e3ed5cf4d8fb3507263ecb39ce8fb24812a3ecafdcc8fb3cdf223ec2c34f0fb0a892c3ec2fbcd0fb0871243ec5ec4e0fb0d25283ec3084c0fb1715203ec2904ff7b160b2fdec5904df7b1f93160053ef6159a77bdb62695ef619a667bd856991ef62da67bbd8fc996ef618a66bbd8b2992ef614e673bd85c594ef63f6663bd8b59924f2877b1ec33edec7ffcbb7b4d6136decd8fc9b7b0a333adec58ccab7b093332dec34cc8b7b1f933cdec314cb37b095334dec2d4c937b0cd338dec5ecca37b15f330dec582c837b0d8b3f5ec772cbd7b0a0b375ec7b2c9d7b0a113b5ec5784ad7b3827335ed54f48d7b08153d5ec5c94b57b49ad355edd6d4957b1723395ec30f4ad5952bd840098af62ffe42bd84179f2f62f3e5cbda9d69b2f614024cbda6c49d2f6119254bda6b0992f6146644bd8fc99e2f619a6375eac5ec5e14d17b09c5369e522f6166e70bd8fdb93582a17b09290f74582f62cf20956a05ec28ccfe7b1f932f9ec334c77cd6f3d8b3393cf62cf2773d8bd895cf614d6673d8f3591cf61ad67b3d841596cf62c566b3d869592cf6190e733d843d94cf6110e633d866690cf68c7a08ccbe9ec31c4ba7b15f122da5b4f62b8a7aa8a69ec29c4ea7b087b376a554f6bfba0accb29ec57848a7b08692c1e5e4f618aa593dbfae9a4f618260b44a49edc8f4e27b0a2d289ec2b34c27b6e3d209ec21a4fc7b327b2f1ec2bb417316e3d8566938f610d2763d8694958f61732663d857682ba28c7b09c33d1ec2b0cb47b16c3351ec784cbae94a3d85169c8f62dba523d859487862c47b17ff211ec7ffcf87b095f2e1ec357cd87b175f261ec229ce87b0c972a1ec29dcc87b1dcf221ec36bcf07b1e9f381e560f6147a0b98b41ec5b74907b0ca90f0c5c0f6c07a503d846a8d8fac07b6ddd201ed3f74ffbb08d51dcb57f76145a6fdd9f9d8a85a9fbb08d51c935df76159a57dd843499f76145a47dd85949ef762dba5bdd8f749af7615664bdd8b599cf7618a653dd8b2998f763f6643dd8b699f77614325ddd854c82042dbbb178526eec7ffcebbb080f2aeec2364cbbb79dd24ee517763cea7c2cbceec3274b3bb7b5d34eecc75ce15949dd846a98b72e3bb0c7128eec2b34c3bb1fff20eec7fb4fdbb17ed2f6ec2b94ddbb16e5276ec284cedbb17252b6ec3494cdbb1789236ec3544f5bb0ab104ba56b762e061e42b56ec5ba495bb4d4d1c1f5cb763ffe52ddbdae8203ac5bb2647216ed4ab4f9bb3f3f0488573769ac26cdd8519933763c6674dd8fc9953762ca664dd86599137614a678dd8fc5963762dd268dda956923763f523500b86ec2004a1bb20210566583763e0640dd953d82d12febb1ec32faec2f8cdebb17e3062a53d76159a775d8f7695d763fda16e8b3aec78348ebb0bf90f845ed763ffe5b5d864c9ad76cf3a4b5d84779cd763eaa535d8af098d766c7e435db7ce9f5763d865d5d84889b57619a64d5d85699d5762da6555d8f69995763f26455d86299e5762ca6595d84a99a5761466495d86d99c57614e6515d8565985761666415d8f059f97617e65e5d8b799b97613d24e5da7ce9d97618e2565da82e999763f0a465d8f829e9763be25a5d8f069a9763e124a5dbe2e9c9761332525d851e9897696ea425d856e99fd2f8bb0acd2e2ed1174d8bb0a95262ec2b74e8bb0a2d2a2ec7fb4c8bb09ed0572511761002785d856696176164a685d84a092176145a705d84b49ffb2a0bb0d99302ed307480bb22173fcedd6d4bf3b099505725be765cf64d60a7cec5c8cef3b08852bcec58f41b31679d8bc291e763ffe7b9d8b4a96e76873a6b9d8bfc92e76191e739d846a94e766c7e639dbace97f92873b08d53ecec991cbb3b363f36ced7fb49b3b789d3acec7d24ab3b08c932cec21148b3b4d613ccec28ccb33b163334cec24cc933b1f9338cec314ca33b095330cec5d4c833b0cd33f4ec57ccbd3b160b374ec5a2c9d3b)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17253889c2c94a22758113089c7a0482270a2d3f09c7e94bc2716e53709c2bb49c2709ed3b09c5bb4e1c55613b80982b32cc2708012309c31c4f4270acd2d09c5ffcd4271fff2509c7e84e4270a612909c291cc4270d472109c5b1cf8271dc72e09c349cd8271f272609c2a9ce82709a72a09c5e9cc8270c672209c7f1cf0270cd52c09dff8cd0270c272409c3494e0271f152809c3394c0271ee52009c5b74d5c17fe3847a9278abfc70acd37f1c5ffc9fc71fff3bf1c21d4afc766e333f1c5c948fc70b253df1c3494b7c71f6535f1c2d9497c70a2d39f1d478ca7c71fa131f1c291c87c70d473ef1c5b1cbbc71dc736f1c349c9bc71f273af1c2a9cabc709a732f1c5e9c8bc70c673cf1c7f1cb3c70c2734f1c335493c72ce738f1cf0dc9ac551e384009878e18e241e38ef89fb8eb0225ee38f409bb8eedc64ee39deb89dfaedc70acd2b71c77b4e3b966e3840091b8e18e27ae3856696b8e3ffe6ae3b07192b8e3be272e396a394b8e102a62e3848690b8e3baa7ce38f8a9738e2dba6ce3840c9338e145a74e385a09538e935a64e3ac089138e3d0278e38fd29638e15ca68e385769238e13da70e385099438e2f121fc0b071c200481c70c713fb1c5ffcbec71fff37b1c7e849ec70a613bb1c291caec70d4733b1c5b1c8ec71dc73db1c349cb6c71f2735b1c2a9c96c709a739b1c5e9ca6c70c6731b1c7f1c86c717153eb1c3354bac72ce736b1c30349ac737673ab1da88c57ed556384009958e18e2456385669e58e3d865963bf319a58efefa496384309c58e14c2516384f89858e2e464163a3c1949b2fcc708012f31c31c4dcc71fff2731c2c44ecc717112b31c2244ccc716f12331c2ac4f4c77c632d31ccdfcd4c70acd2531ceafce4c716e92931c7ba4c4c70ae52131c7fb44c2d7c6385669718e3ffe6c63ac319318e145a746385929518e90c664638f729118e121a78638f56820d2b0c70ba53431ceafc2dc9486385669c18e19ca5063854a9818e174a3216a031c2354ff477f232fd1c21d4df4775a327d1d9e8cef477ba32bd1dd28c14bd67a38fff91e8ee6da1f26bdd1d4e8cb7471e2f35d1d362497470cc939d1dfcb43fad53a38fff98e8eab4643a385ba9f68e2dea5da3a6169b68ecada4da3a00a82b5aeb475aa3052b5568e2b9e65a3b11e9168e19926674bcd1c2004b3470cd334d1c2b4c934716d338d1c7e4ca3470c5330d1c594c834717933f51c202cbd471fb33751c782c9d470bf33b51d54f4ad471ee53351c5b948d4717253d51c7e943d015aa384009aa8e18e24aa38fff9ca8e162252a38b8898a8e112e42a38b7a9f28e14ce5ca386649b28e5b4e16b0a651ceafc3dc974a386389528e3d8664a38fff9128e13ea78a385fa9628e2d3e68a3847a9228e2dea70a385f79428e2dae60a386929028e19923bbabf91c31c4be4717853791c5ffc9e471fff3b91d0f0cae470d113391c33c48e4716473d91c259cb6471ee73591c2f9c96470b173991c225ca64716973191c365c86471f973e91c295cba475c233691c205c9a470cd53a91cb39caa4737673291da88c8a472bf73c91d62f4b2470c0d3491d988c92471ec53891c29e4a24726373091df794824731af3f11c239cbc470cdd3711c2c349c4709293b11c285cac470d2518275988e6c9e462391579e88e119a5a238f468785ad447275f0b665288e1386722395fb9488e6c9e62238fde9088e19c67c2384018e59ab84740233611c244498470cd33a11c2b4ca84716d33211c7e4c88470c533c11c594cb0470b8b3411c7ecc904716b33811c2b34a0473abf3011dc8f45a1d402384229ff0eaf865fc3bf9e82e2adf871fff27e1c77ccef870c8b1dbf55f0e159a67c38af091f0ed89a7bc3866996f0e15a66bc38fc992f0e18a673c3853994f0e3f6663c3b29e928f2878716cd3ee1c270cbb8717ff36e1c7ffc9b8757433ae1c5df4ab871f7d32e1c2e8c8b8717a33ce1c7e8cb38717a734e1c219c93870c5738e1c28bca387085f30e1c228c83871ea33f61c777cbd87175f3761c7f7c9d8742033b61c27bcad870cd53361d36248d870a713d61c5e14b58717493561c332495874d613961c5f5ca5870a333161c24cc858716793e61c7e4cb98709533661c330c9987160b3a61c282ca9870b073261c7c1c898708153c61c20acb187162b3461c2dac91870c873861c21eca18708cd3061c333481873f413fa1c3034be871e0937a1c5c549e870b0d3ba1c3494143d5743ada199d0e154e47438be79ed0e1b3e6202ada1c5ffcd687794325a1c351ce6870b3729a1c7edcc6870b7721a1c2bdcfa874d432ea1d3624da8740bd245e5350e2f0a7543a6c49550e2e92654386649150ec17a7474bca1c2004b2870c7134a1c2b34928716cd38a1c7b0ca28717ff30a1c7ffc82875b833f21c7e84bc8708613721c31849c870a613b21c7bc4ac8709f13321c291c8c8716c73d21c771cb4870d273521c7c9c948709a73921c319ca4876c4d3121c334c84870ad33e21c7e4cb8870c533621c29cc98870d0b3a21c2e2ca8870acb3221c7ecc88871e0b3c21ddbd4b08716193421c5c8c90870cdd3821c5b74a0870a2d3021c33b4808747833fc1c7f1cbf070cd537c1d69c49f0737673bc1c32b4af07085d33c1cda9cfbc94783841e9ee0e174a1f94adc1dce0cd707094f25c1c5abcc4057383a1c194e0e3dea63838f679880a87074d033ec1c3274bb07548336c1df4f49b0709113ac1c334cab070ad332c1c5b4c8b071f933cc1c314cb307165334c1c5e4c93070d0b38c1c782ca3070bf330c1d2a0c830758ad3f41d3624bd0708013741c31c49d071ec33b41c27d4ad070bf53341c5c548d0717253d41c2d94b5071e813541c5b84c7f94a838b669ca0e2ffe52838fff98a0e9b12428385939f20e2e2e5c8384e79b20e2d3e4c838bcf9d20ece060a5eaa41c5d24c9071f492241da20cf1070a5f2c41c78bcca056883b8419220efefa3be6b841c5b34a10717ff3041c7ffc81075b033f81d940cbe070b273781c5c5c9e0709cf3b81c5a7cae07) (ReplayFast.packedGroup 6 0x420b86389f02e2f0a5c0b8b669b02e3d864c0b8bff9d02e142a540bad799902e3dea440b84fa9e02e17ea580b85939a02e2e2e480b8fdb9c02e139e500b8b579802e1b3e400b8bcf9ffce10be5ff385b89bfce11e24ff38bb79dfce17de57f38f0f99fce2dae47f396739efce3d1a5bf38f649afce49024bf3b4aa9cfce2f7653f38fdd98fce724e43f384159f7ce18565df384229b7ce148a4df38fed9d7ce147655f38b9d997ce9f7a45f3860a9e7ce11c259f385709a7ce75f649f384aa9c7cede5a51f38b9e987ce1a7a41f386d29fbce14ca5ef399639bbce786e4ef386569dbce15ca56f3852099bce140646f384929ebce19a21f34ad79c5ffcd5e75cf32579c20bce9e572f39383821c2a5e769553179c2b4485e70b313e79ca71c2f615cf3a6799b3ce13ce74f2a679d53cce9e7743326c4553ce18e264f38bc2913ce3d8678f3850a963ce3cf268f384bc923ce1af270f38bbc943ce3d8e60f3859b903ce129e7f738f6797dce2f9e6f73851793dce985a77738ba795dce119e6773856791dce3d927b7398c796dce3d1a6b73924092dce2f7673738fdd94dce10f66373bde690dce10567d738615975ce2c566d73a7de935ce121e75738fed955ce147665738fc3915ce2e7679738f35965ce11c26973863c925ce15a27173860a945ce12aa61738bd8905ce196a5ab2bf39c31c4bce71ec33739d28cc9ce75d333b39d51ccace775b33339c25e48ce717793d39c5b9cb4e70d713539c7dc494e7179d3939d6f34a4e70b293139c34a484e73f3f3e39db134b8e70ae13639d02d498e72c013a39cb5147a1d54738638991ce3d8644738f7a9e1ce13ea587385fa9a1ce164e4873868b9c1ce2d5e507386cf981ce16e2407384789fece2ede5fb3b1699bece12224fb3b6269dece2e9257b3847099ece2f3a47b38f0f9eece142a5bb38f469aece119a4bb38bdd9cece15c253b3841598ecede5a43b38fed9f6ce14765db38b729b6ce182a4db386d282552eb6717ff2ad9d30cccb670d1122d9c591cf36709672cd9c7b9cd3670be724d9c2c5ce367169728d9c365cc3671f9720d9c205cfd672ce72f59df4ccdd6709112759db134ed6717492b59c2384cd67179d2359da2cc3c2d7ab384948b96ab5670c013559c2b44956717b13959c21c4a5670c213159c290485670cc13e59c5cd4b9670d353659c580c99671e033a59cf0dca9670b0d3259d6f94896739673c59c2e34b16732d70f895a2ce2d9a48b3850a9c2ce3d1a50b39d7d982ce119a40b3869e9fcce2f765f3386569bcce10564f3385569dcce3fb65733851d99cce182a473384aa9ecce1b4a5b338b729acce2be64b338ff99ccce3f26533385a998cce1716433384d98f43afa676d530566574ce10026d338638934ce159a75338430954ce18c265338530914ce3de2793384f8964ce142269338669924ce15a671338b69944ce3f2661338629904ce2ca67e3385c5978ce15966e338fd9938ce3c16763385f9958ce3e96663395af918ce7f9e7a33bac9968ce2dca6a33ba969c0b2946717ff3919d40cca46768333119d10cc84674c333e19c269cb8670cd50fe35b0ce10ea7fd2a619d674ce86708c91eaf550ce10026433abe9831c2886717ff3c19c20bcb0670cd50ba75a0ce2ffe48338bcf9c0ce19aa176ea819c5ffcc0670d972019c3354102d7fd3840097f4e18e26fd3a7a993f4efea677d3b2e995f4e10c267d3853091f4e11aa7bd3850896f4e19a66bd3856992f4e2da673d38fc994f4e18a663d38b2990f4e17167dd38f059774e17e66dd3ab099374e1a4a75d386139574e1aea1626b2e9dbb4c8ba741d33ce9df4f4b3a708d534e9c244493a7608d38e9cd8fca3a779a330e9c57e47abd41d384649fb4e11aa5ed3b7a98f57adda70c712769c7b0ceda709f52b69c2fd4cda70b712369c23c4f5a708d52d69d8b4cd5a709112569c3324e5a716d72969c5dd43c3d62d3856690b4e19a67cd385699734e2da66cd38fc99334e18a674d38b299534e171664d38f059134e17e678d395af9634eeffa68d38b8a9234e2dca70d38b6e9434e2e4a60d385169034e3f4a2c00bfa9c7d54bea745951df35bd4efc6a4c2ca7a9c31c4eea70cf12ba9c2bc4cea716f123a9d2d4cf6a71f552da9dcd4cd6a74595048852d4e86a67353866494d4e14ce63538bba8785a86a70acd3ea9c2354baa7091136a9c334c9aa70ad33aa9c5b4caaa71f9332a9c314c8aa716533ca9c202cb2a70b8b34a9c2b2c92a71e0b38a9c2fcca2a71f4b30a9c205482a756133f29cad7cbca73fcf3729c2c949ca70b433b29cc03c2dc9565386389994e3d864653aa569e94e80c65a5384bc9a94e148a4a538b229c94e3f0a52538afc9894e2df242538efc9f14e11aa4852ae29c2c1cd8a717072629c7c1ce8a7082b2a29c30acc8a7162b2229c2dacf0a7384f2c29c21ecd0a730ff06665214e1222705386699414e15a660538b699014e3f267f93862997e4e2ca66f938bc993e4e11a67793851995e4e10166793868591e4e17167b93856596e4e2b966b938fa992e4e13a673938f0594e4e3e1663938f4590e4e3fa67d938b599764e17e66d9385459564a9b27169f311e5d64ee5ea0accaac9c5e14cb2717ff22c9c7ffcf32755632cc9df24cd3271ef524c9c2c9ce327171728c9c7edcc32709cf20c9c5abcfd27169f2f49c367cdd27179f2749c217ced270a5f2b49c5dbccd271f0f2349ddff4f52757a32d49c3354d5270a792549c3374e5272ce72949cdd9cc5276a232149d62f494457c9384009724e18e26c938f619324e2ffe74938fff9524e2e4664938ef19124e9a26789386889624e162268938b889224e19e270938b239424e12ce60938f739024e17ce7f13858b97c4e112e6f138b4b93c4e1b2e77138fcb95c4e14ae6713840b91c4e15627b13866a96c4e14ce6b13bff192c4e2dea7313850b94c4e59ce63139bb390c4e1a4a7d13b5119744e5a8e6d1386068afda9a2708013a89c31c4aa270acd3289d7f8c8a2766133c89c77c4b22708153489d584c9227)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67eb84bb91fae3eee7beb9fbf96fae6a0e6beb8f6292fae2cf273eb8fdc94fae2eb263eb846a90fae1b42466abef5c5d64bbd708d536f5c20049bd70acd3af5c3684abd74aeb32f5c5f148bd71fc53cf5c779cb3d71e4f34f5c353c93d70caf38f5c2abca3d717af30f5cee0483d735073f75dd634bdd717853775c2b949dd70c9d3b75c5e74add7096f3375c59e48dd7364f3d75c8abcb5d708cd3575c7a343e5d4aeb84009cbae18e252eb8bc298bae159a42eba9359f3ae2cf25ceb8fdc9b3aebed64cebb9b59d3ae3b9254eb85e4993ae3f9244eb849b9e3ae176e58ebb2e69a3ae2c6e48eb84749c3ae7cfe50eb85c4983ae3f1240eb86599fdae460e0b38afb5c2004ded70c7127b5c5c44eed71f112bb5c295cced7179d23b5c2b9cf6d70d052db5c5ea4d6d70b3925b5cf5142dd1736bbeb594dae133e636b8fcf90daeb5960a5ebeb5de5acbad71ec336b5c348c9ad71edf3ab5c213caad7264732b5c5e748ad717a90b745e5ae159a596b8f619a5aebcd6496b84be9c5ae1afa516b8f11985ae139a416b8bef9f9ae2f3a51caaf35d99acf7156e6b9d5f939ae2dd2766ba956959ae3f5242aab335d6b2c3c5d466b9b1f9e9ae4c8e5a6b978f9a9ae757e4a6b8b749c9ae2f52164ea935c5e14c4d7646b2135c5974f8d716772e35c5b7cd8d775612635c2364e8d70a0f2a35d212caca5646b8400911ae159a786bb035961ae3b92686b85e4921ae3cce706b849b941ae176e2ac6b035de62c80d751ab3fd5c3274bf57179d37d5d1eac9f570b173bd5c295caf573b8133d5cd41cd79547abb5d59eeae133e5bab8fcf9eb2ad7571ec325d5db6ace7577acb29d5c788cc7570c5f21d5c5f7cfb573b812ed5cd41cb3956dab8566936ae3d8675ab8f2e956ae1aba65ab8691916ae173e79ab8f6f966aef95669ab9dc0926ae6a0e71ab92b38afdaa3570acd30d5c7b0c835764ab3f55c7974bd57095d3755c35749d570b5d3b55c248cad570d233355c2a5c8d577cab3d55c7c54b55717253555d0aac95571fa93955c2b84a5570a113155c851c133142abaad682002f957160b2e55c782cd9571f932655c314ce9570a332a55c2b4cd31964ab8400912ae18e278aba5e5962ae162268ab8f88922ae15e270ab8b78942ae162e60ab8bcb902ae2c027f2b8f3897cae77026f2b9a8393cae2f0a772bb5e595cae14ae672ba42591cae2ece7b2b846c96cae2d9a6b2b8bff92cae3ffe732b864c94caef056632b865690cae155a7d2b8eee974ae18fa6d2b8fee934aed456752b85c5954ae3f16652b8fc9914ae2ca6792b8669964ae3e66692b8659924ae1ae6712b8b05944ae2d16612b8b25904ae18167e2b8488978ae3dd26e2b840a938ae148a762b8b54958ae3bb2662b84fe918ae15fa7a2b8486968ae13ba0894b515c2b3494570a2d3915cf43ca45708693115c32cc845716b33e15c7e4cb85716533615c36cc98570a733a15c5b4ca85709e93215c2444885708450f4c5e0ae2d9a582b850a9a0ae1a7a482b863e9c0ae14fa502b97bd980ae17ba402b850e9ff2e564e5fcb9fe39bf2e171a4fcb8bc69df2e105657cb906799f2e14d647cb860a9ef2e1aaa5bcbbd668f11ad7976a23331152f2e159a73cb8f6194f2ef59663cb84be90f2e1afa7dcb8b119772e3c466dcb862f9372e139a75cb9dc09572e6a0e65cba8e59172e2fbe79cbb5119672e57ee69cb9e6f9272e181a71cb85868fd7aa397080130e5d3a34839709113f65c334cbd9726473765c7e4c9d9716e93b65c7ba4ad9717933365c7ea48d973fbb0f405eb2ea0965acb8bce9ab2e3d864acba0a59cb2e707e52cb8fa498b2e119242cbb0a59f32e3f865ccba5a59b32e3ffe4ccbafa59d32e196654cb85599932e136644cb8fc99e32e18a658cb85a99a32e101648cb8f459c32e3fe650cb840a9832ef49640cb84869fd2e18ea2e3eafa5c5ba4de97262f27a5c7ea4ee9708692ba5c5e4cce97085323a5c7e4cf6970c532da5c57ccd69709f3149f52d2e1002734b85c594d2e3f16634b842590d2e3f267d4b8b299752e16a66d4b86699352e1966754b8b059552e2c96654b86059152e1aa6794bb6269652e2dd2694b8f749252e102a714b84e09452e478e1e80b0a5cd8fcd715414b86389f92e3d865e4b84fa9b92e17ea4e4b85b89d92e11e2564bbd259992e1716464b93259b5f2f497724b2d25c5c94d49752ad2525d2f342e29724b84009492e159a624b9f9f9092ed89a7c4b85709712e3d026c4bb7969312e5802744b84299512e3f26644b86299112e1966784b84f99612e7a1e684b8f668a4fa90977e733825c31d4b115504b8bc29812e8f16404b8f7a9fe2e14be5f8b9dc09be2e6a0e4f8bb5119de2eaa62578b846c99e2eaca617f6a3c5d4e2cf717363f2dc5ceafcd717080125c5c991ce71732af32d654e2e18e2638b8bc290e2e3d867d8b84bc9762e3d9e6d8b8f179362efa7a758bad819562e8daa658bb6fe9162e11b216f6bcc5c79e4b3171ee734c5c273c93171fcf38c5c58bca317363f30c5ceafc8317383f3f45c991cbd174d613745ccabce0054e8b8bff9da2e172e568b866a8305acd1717ff3e1951a2e10027a8b863896a2eb1166a8b843092a2e18c2728b853094a2e1422628b866990a2e15a67c8b8b699722e3f266c8b86299322e2ca6748b85c59522e3f66648b8f059122e2d66788bbac98f43ab117179d28455a22e3f2e488b85179c22e10be363ea845c2004c1170c712045c5e14fe17620b2f85c3444de170b112785c7c44ee1716472b85c259cce171ee72385c2f9cf6170b172d85c5a5cd6171f972585c205ce6170a672985c285cc6171e172185c7b24fa1724812e85da554da1717bb2685c7eecea17087b2a85c20acca170c2b2285c58acf2170b6b2c85c2a6cd2170d9b2485c79ace217410b2885c239cc2170c793f055042e2df27ab2bf05c3004bc170a713705c5e149c170ad13b05c5ec4ac1708713305c34c48c170b313d05c24c4b4170a413505c5b6494171e093905c2304a4171ff9051c5882e1802) (ReplayFast.packedGroup 6 0x1ee9237ddfd2cf5f71f8f2d7dc8f1cd5f70bef257dc787ce5f70b31297dc7a04c5f76955217dc7b0446fd7cfb8566973eedc5a6cfb8bf9933ee12a674fb8465953ee2e8664fb85a1913ee3f5a78fb8bf6828b2b1f7363f347dcf41cdd3548fb84009c3ee18e250fb8b88983ee3e2240fb854b9fdee2f2e5f7b840b9bdee14ae4f7b8af09ddeef6d6577b857399deed89a477b86699edee2da65b7ba2ca9adee3f264b7b8b299cdee18ea537b85c598dee2d66437b8f0b9f5ee142e5d7b9e879b5ee3dd24d7b85989d5ee3e52557b8bd8995ee15a208e6a2bdc2634ad35797b8af09b9eab2f7178534bdc236492f74a7b38bdc2a5ca2f7179730bdc205c82f717673f3dc5784bcf75653373dc28449cf70cd33b3dc5b4cacf71f93333dc594c8cf70b8b3d3dc5accb4f73d0f353dc2ca43dd14a7bba3d9c9eed0f6527b84cf989ee3f3e427b8bb79f1ee2fee5c7bab299b1ee2bc24c7bba0d82842e8f70bcf2a3dc30bcc8f7174f223dd3b6cf0f7741b2c3dc5784d899687b9b1f921eeeb1a707bb5dd941eeb776607bbfa5901ee8f767fbb8f7797eee2c1e6fbba6a693eee2dd277bb8f7495eee3f5267bb869490aaa8f7771bb3dddd73cc3bed5bbbaadd9a6ead7770cef25ddc303ce7774d4d29ddce19cc77715e121ddc334cfb770ad32eddc7e4cdb770c5326ddc29cceb771fb3144b556ee3dde65bb8bef916ee2c1e79bba6a6966eeae7a6adab4ddd594c93771df738ddd3534dd3551bb8600986ee2f0a41bb8b669faee2ffe5ebb86129baee144a4ebb8f129daee17ce56bb84a799aee2d5e46bb8fd79eaee18de5abb8f379aaee2f024abbbe5d9caee11b252bb8afb98aee501e42bbba0d9594af9774d3d2e5dc58acd97717ab265dc79ace9771f3b2a5dc2aecc9771f07225dd22ecf1770d6f2c5ddd634d1777f4b259d522ee14e270bb84e1942ee158660bb8b61902eefb367f3ba3cd97cee119a6f3b866693ceebeb6773b867195cee17e2673b8b2491cee53527b3b8bd896cee18726b3b8f1a857429677172f399dd74eca67708af319dc29c4867760f53e9dca63ca7295d3b85869b4ee3ea20d34a69ddfb54ea770d493a1a554ee1002653b864e914eecc76793ba49d964ee1902693b86ac900ea92770801389dc2b34a2771759309dc36848277403b3f1dc7724bc770bc9371dc24dc9c770bb73b1dc32dcac774d4d0474598ee2f0a463b8bff9e8ee178a5a3b8ef39a8ee116e4a3b8f279c8ee195e523b85d7988ee2f5e423b84379f0ee14de5c3b84979b0eea8764c3b8b3c9d0ee2f3a096eaa1dc5e14c877179d221dc25bcf077483b2c1dc2364d07715e13886520ee9a7a703b8b15940ee12f6603b8f839916a807717ff3fedd7e6cbfb7665b37edcfdfc9fb75bdb3bedc577cafb70d9733edc20bc8fb7179f3dedc237ccf355bdb8bc29af6e9bb64bdb854b9cf6e2d2e53db8bcb98f6ef4b643db846c9f76e2ece5ddb8bce9b76e1b425652a6edde76cebb7165d2aedc5f3ccbb70d9f22edc5b7ccf3579db8bc29676ef4b669db846c9276e2f3a71dbb4ad9476ed8b661dbab9e9076e1b427edba76d97b6eadb66edb8fcf99e2a9db70c2f3b6dd594c2ded56dba04699b6e757e46db8f779eb6e2c1e5adba6a69ab6e70ce4adb86699cb6e15a652db8fc998b6e18a642db85199f36e16665cdba6b09b36e91b64cdb8bdd9d36e10f654db84159936e2c5644db8b3d9e36e190e58db8f839a36ec9ea089ea46dc2334e1b70ccd286dc3034c1b74d5b206dd7d6cfeb7098d044f57d6e14e26f5b84e193d6e142a775bae2995d6e590e675bab4d91d6e709e7b5b8b6196d6e15866b5b841592d6e1856735b867194d6e2d76635b8edd90d6e3e1a7d5b84269756e15126d5b8b5a85ec29ab70c713aadc29c4aab70d8932adc59248ab71df13cadc5ec4b2b715f918675a56e159a495b8f619c56e179a515b8f2e9856e16ba415b84919f96e1a465e5b86779b96e181e4e5b8af09d96e69ae565bb7e693432ccb71785232dc59e4c4b57a5b9fbf9696e9a7a6a5b8b159296e12f6725b8f839496ec8b6625bae2d9096ed8b67c5b8bce87b7ab8b7179d052b5b16e2f3a4c5b8bef9d16e14be545b8f1799e6ac8b716cd222dc5b0cf0b70ac32c2ddf66cd0b7479b242dc2334e0b70ccd282dd18f4c0b70c87202dc20acff370bfb338857e6e17ce6f9b84a793e6e2d5e779b8fd795e6e3cde679ba0468eafa8f3709c33dcdc5eecb7370c7b35cdc20ac97371e2b39cdc321ca737080731cdc598c873708e30b3e5f66e13865d9b8f099b66e2c264d9b84669d66e44020a7caacdc5a54cb375a9b22cdc2f14f3370be72ccdc7cdcd337094f24cdc5abce3371faf28cdc79bcc33708d52d8d5066e811a7e9b86d097a6e4c8e6e9b840093a6e843665acbb4dc3564d635569b853899a6e1386469b85b59ea6e190e3d00ad4dc5b34d53709c3254dc5ffce5377f1b294dc79f4c537177d214dc7df4f9371f972e4dc5ddcd9370a2f264dc59bce937085f2a4dc2b7cc9371ddf224dc3354b135789b95f39f352b1371759344ddc26c91376b1b0fef5c26e2f0a509b8b3c9826e1986409b927d87c1afe3717ff2f8dd206cde3715df278dc365cee370d772b8dc20bcce37086f238dc5e7cf63708df2d0d56c6e2eb24b1ab58dc3684f8354b1b86d09ee2ae6370c01298dc7ff4c63716c3218dc2c1cfa3708872e8dc20acda370d2b268dc7f2cea370d6b39795546e14d6651b971d82ee28a371ee53c8dc7e9463d9591b84009a46e1716491b84259c46e3f26511b85a99846e1966411b86a99f86e2dd25e1bbbe687ba2dc370acd270dc5ba4ec371ee92b0dc29a46d81661b84009186e3c227a1b84e09ab72b4370d59350dc3684943708d5390dc991ca437363f310dd4eb484373abf19575f06e11aa5c1b8bce9b06e4c8e4c1b9b1f97d2ae8370cd32a0dc5b4cc8371f93220dc594cf03717932c0dc2e2cd03716b33e6a5206e2f0a701b866a9406efbd6601b84e49006e12ce7feb859b97fae2e6e6feb845b93fae3f6e77eb843b95fae3cee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68e785729239e15525a14b873c2b34a1cf16e13073c5e9481cf5ff53fb3d1bd4becf0ae537b3c28b49ecf16153bb3c7854aecf5bfd33b3c2bf43ec5476785669ed9e3d865b6784f09ad9eaace4b678bd29cd9e15ca5367859298d9e145a4367b0c69f59e2c2a5d678f0a9b59eeace4d67907d85c8aeacf083d377a5559e1002656785669159e3d027967beb69659e2e4a696785d29259e841a716785169459e19b2616786189059e15527e678f7e9799eb4ea6e678fc2857629ccf08013b33c7ffcaccf0cd33333c582c8ccf168b3d33c2444b4cf08c93533c91fc94cf442d3933c7a04a4cf17253133d9a341421426786389f19e2f0a5c678f619b19e2ffe4c678bac9d19e1b425467b3539919e2bea446785fa9e19e164658678fdb9a19e2d5e486784cf9c19e2f3e50678fcf9819e16e2406784789fe9e2ede5fa7abd39be9e14be4fa78b3c9de9eaf1666c6abd3c5e14cf4f7f7d23d3d9fecf74f1ee92dd3c5ba4d74f7da725d3c2e2ce74f45fb29d3c7e4cc74f1fb921d3dcf343f1d7da78bc29769e8b4e6da7aefd9369e18f275a78fc99569e3e1e65a78bc98b8828b4f1ee93cd3c5ba4b34f5dfb34d3c7e4c934f179338d3c2444a34f2e2130d3dc374834f0d453f53c7c3cbd4f1f8f3753df3ec9d4f0c753b53c787cad4f52f305f759a9e2f0a46a785669ea9e3d865aa78bff9aa9ee44e4aa784be9ca9e1afa52a78f1198a9e3eee42a78f379f29e2bbe5ca78f779b29eeb1a4ca7a6a69d29e864e54a78bef9929efe9644a7a7469e29e3dd258a78b749a29e183e48a7b31a9c29e19a650a78fc99829e2f2640a7844f9fc9ed2aa5f278bdd9bc9e3f764f27843d9dc9e10565727861599c9e2c5647278fe59ec9e16d65b27854d9ac9e1b364b278f359cc9ec64e5327b08587a3ac64f5807040050c9e14e27d278bc29749e2cf26d27b5119349ecd8e75278b3d9549e12f66527846c9149e105679278b159649e2c1e692785359249e2f7671278fb59449e501e61278af09049e119a7e2786669789e19a66e2785699389e181a76278fc99589e18a6662785199189e2e667a2785999689e9ac26a27a6ad9289e5942624cb913c5e14a44f17ff3113d609c844f174f3e13c2adcb84f0d2f3613c5bbc984f0cef3a13d0234a84f7c1b3213c57bc884f6cc73c13c59e4cd8d5827a02398f1ad04f08012413c7ffce04f0cb32813c2accc04f09b32013c7e4cff8f0c532fe3c2d4cdf8f179327e3c782cef8f1e8b2be3c7fcccf8f7f4b23e3d10b4f78f090d2de3c7a04d78f172525e3c2844e78f171529e3c365415c963c7a04690f1e9a9a7dc78f749771edd366dc784009371e159a75c78f619571e12ba65c786ae9171e2b9a79c7a6839671e122269c784649271e9ac271c7923f9471e146661c78b199071e3f267ec7862997b1e2c166ec7858593b1e707676c78f4095b1e437e6106b363c29c48d8f09c33d63c2174b58f1f9d3563da88c958f35c13963c25eca58f08cd3163c3334858f162b3e63c7dacb98f1687269d5b31e2f0a4cc7846c9a6eae98f17852a63c5ffcc98f165d2263c5a5cf18f16772c63c5f3cd18f17af2463c367ce18f0cdf2863c5b7cc18f0aef2063dd584fe8f0d592fa3c2364de8f0a0f27a3c3684aa997747840095d1e159a6747b9a391d1e2f8a7b478fe296d1e3bce6b478f2792d1e195e5d8cb9a3c5e14a68f498731a3c59e4868f0c793ea3c7ee4ba8f5d8736a3c36849a8f08013aa3c31c4aa8f694732a3c5c448a8f1f113ca3c2b9cb28f17593db55a51e2eb2494784009c51e159a51478f619851e848e414784be9f91e1afa5e478b119b91e3c464e478f779d91e2fbe564785279991e3d1e4647a7469e91e9a9a5a4784889a91e3dd24a478b749c91e19a652478b949891e18d2267aa123c31c4f88f1ec32e23da11cd88f0bf52623c267ce88f176f2a23c7c3cc88f1f8f2223d646cf08f73cd2c23d1fecdc356847b0239211e2e9e704786779411ef83615eeb023dfe1c808f0bcf24415fe1e159a5f878f619be1e6c7e4f87a6a69de1e3dd257878b7499e1edd36478784ae9ee1e1aba5b878ae69ae1e109e4b8785479ce1e9a0e5387863498e1e2e52438784889f61e47024d60aec3c2004db0f0acd26c3c2f24eb0f1e672ac3c24dccb0f0bb722c3c32dcf30f17592cc3c3684d30f4d4d0b745261e1002718785669461e7efe61878bac9061e1b427e87bd4397a1e3b926e8785e493a1e3cce7687849b95a1e176e6687865b91a1e9a9a0ae8bd43c5ffcb50f51bb3543db21c950f15df3943c365ca50f082f3143c5e7c850f08df3e43d801c2ddd5c87983d828b2d90f08012643c2b34e90f1ec32a43d65ecc90f4d3d2243d20ecf10f162b2c43c28acd10f1e6b2443c5a6ce10f0b9b2843d23ecc10f41072043da01cfe0f095d2f83c3574de0f09232783c348cee0f15cd2b83c33bcce0f363f2383d3534f60f1ee92d83d341cd60f09112583c2324e60f4d612983c91fcc60f0a332183c7e4cfa0f160b2e83ce0ecda0f442d0f405341e1002750786699541e15a665078fc99141e18a679078bc99641e1a1669078f059241e707671078f409441e2dc261078bd287e52820f08013f03c2b34bc0f1ec33703c25f49c0f0d7d3b03c588cac0f1e233303c7bbc8c0f17df3d03d3a34b40f758d3503d3534940f7f4b3903c2444a40f16e93103c7ba4840f0c1f3e03c334cb80f1f933603c5e4c980f089f3a03d4e54a80f082b3203c2dac880f7e0b3c03c7a3cb00f1729125d5a01ebff648078af79c01e3c5e5007852f9801e9a9a40079b1f9ba6afff756530f0757fee91066ffb8ba793fee2ede77fbba0d95fee560e58fab3fdc32cc8ff70ab33dfdc26ccb7f71f9335fdc314c97f70b5339fdc5e4ca7f70d0b31fdc782c87f71ff33efdd7a0cb1595dfb85669b7ee2be64dfb8b059d7ee4c7655fb8f66997ee2cd2697ca2fdc2004f3f70c712cfdc7b0cd3f70b8b24fdc212ce3f7408d28fdc7e4cc3f70b5320fdc2fd4fdf70cb32f7dc57ccddf7160b277dc592cedf773cd2b7dc354ccdf7) (ReplayFast.packedGroup 6 0x7d778efe975deb622087cb6bbc29c49aef17853abbd19dcaaef174d32bbc5eec8aef087b3cbbc29ecb2ef082b34bbc58ac92ef0d2b38bbc7eaca2ef167b30bbc321c82ef1e6b3f3bc7c1cbcef08db373bc2b0c9cef64f53b3bc7714acef1e83333bc32248a99467785389e9de2f0a5a7785449a9de3d124a778ee29c9de1ab652778bad989de105642778b159f1de3f565c778b3d9b1de190e4c778f359d1de3e0e54778561991dec9ea44778f4191532f0ef0a712c3bc5e14d0ef09c3243bc598ce0ef0c87283bc2a1cc0ef082b203bc30acff6f0a6b2fdbc356cdf6f17bb27dbc2c1cef6f1e5b2bdbc5d34cf6f0ac323dbc2a24f76f1e892ddbc5ec4d76f1dc525dbc5ae4e76f0c9905c254ede138663b78f0982132876f0c013edbc270cbb6f0a1536dbd7cdc9b6f0b493adbc7c8cab6f1f1332dbc58c48b6f09313cdbc7c34b36f1f4334dbc2904936f09d538dbc3344a36f087130dbc33042e6941b785389fade2f0a5eb784e19bade189a4eb786c69dade3f1a56b786a499ade2c9246b784ea9eade2cc65ab78ee29aade2f624ab7a5669cade15c652b7840298ade944a15d0a15bd6f94f96f082b3c66572de2f766cb78fdd932de10f674b78415952de185664b78b15912de190e78b785d5962de3cd668b78f83922de2f6270b7a566942de158660b78b61902ded95a7f378bfe85742be6f087b379bcef042e994f378bc29dcde13865737853599cde3cd6473786b59ecde10565b378b159acde1a564b3786439ccde2eb65337844398cde949a1662a19bc2114fa6f4d612e9bd0dd419716d378fc9934de18a675378669954de2c666537a6b0998d28a6f16cd3c9bc34741979593786009a4de2c624937849082d22e26f0ce30f86544de1392613784b3904de166e7e37845b978de3f6e6e378f3b938de3eee7637bfeb82adaac6f0ae30b31598de56be5896a31bc2e2cf46f4a8d0fc5568decd8e483ab51bc232448fd4a3795f39c8de2bc25a8ca91bc2354c46f7837211bd9f5cf86f1ef52e1bc2c5cd86f17b7261bc7b3ce86f0aaf2a1bc2e7cc86f0c5f221bdff5c3edd78378f3c960de3dce6837869b920de1a9e703784e7940de3f9e60378b17900de3e9e7fd78bac97f5e811a6fd79d5f93f5e1b4271babbebc5d64afaf0da12c4b59f5e8bae47d78f3e9ef5e3f2e5bd78bbb9af5e145e4bd78b379cf5e10be53d7856f98f5e13de43d78bac9f75e1b425dd7b4459b75eeb1a4dd79d5f9d75eb15a55d7ac4b9975eb32e5caca2ebc2004f3af0acd2cebd54ecd3af74c724ebddd1ce3af56d728ebc7724c3af0bc920ebc799cfdaf09372f6bc2edcddaf0cb7276bc5d64edaf0da1234355b5e100266d7863891b5e2f0a7ad78bff96b5eeb2e6ad7854092b5e162272d78b8894b5e3e2262d7857890b5e2de27cd784b39735e17ce6cd7854b9335e1b2e74d78bcb9535e102e64d7a7ab9135e3f7278d785739635e2eb268d786d09edaa91af0acd386bdb86ca1af0a2d306bc32cc81af0a693fabc220cbeaf1f9337abc7dcc11714f578bac9dd5e1b425757a3ab99d5ee6ae1e16a3abc5e14f6af0a572dabd9b1cd6af08d925abd594c2ecd73578bc294d5efaae6357846c90d5ef2f61766beabd495cbaaf0acb36abc5b2c9aaf1f933aabc594caaaf15f332abc7e2c8aaf7f4b3cabc285cb2af695534abc5eec92af1fbb38abc21eca2af0c7b30abc20ac82af0c2b3f2bc58acbcaf1e2b372bc7f2c9caf0b6b3b2bc2a6cacaf167b332bc366c8caf1e6b3d2bc201cb4af7e0b352bc239c94af410b392bd60b4e72d52579fe79895e88ae4257850b9f15efe965c578af99b15e2fe64c578fc99d15e12a6545785c59915e1196498ca22bda554f0af17bb2c2bc7eecd0af087b242bc31ece0af082b282bc30acc0af162b202bc78acff2f1fcb2fcbc2dacdf2f0a9b27cbc59ecef2f0d9b2bcbc79accf2f080723cbdf82cf72f08e72dcbd042cd72f582d25cbd7f0ce72f0acd29cbc5b34c72f0a2d21cbc33b4fb2f0cad2ecbc29b4db2f0c7d26cbc7f74d455759784009565e159a6597a1339165e2f8a79978fe29ad1ab32f080134cbc2b34932f1fff38cbc7d24a32f08c930cbc2914832f4d613f4bc91fcbd2f0a33374bc58cc9d2f1f933b4bc314cad2f1753334bc334c8d2f17b33d4bc582cb52f088b354bc5a2c952f164b394bdbf0ca52f17a5314bc2d94852f0ba53e4bc7a04b92f0a2d364bc25d4992f0a113a4bda0f4a92f0d95324bc5c54892f75b53c4bde84497695897a0469a25eeb1a4897bfa59c25e9cce50978fc99825e2f26409784699fc5e2ba65f1785199bc5e2e664f178f399dc5e1a16571784c599c5e1696471785659ec5e9ac25b179fe79ac5ecc6a4b1785699cc5e2da653178f6998c5e18a643178b299f45e12a65d178fa99b45e13a64d1785999d45e16e655178f059945e3d16451786a59e45e139659178fa59a45e2de6491784009c45e18e2511785669845e3d8641178fff9f85e85ce5e17b3f39b85e3be24e178f289d85e13c25617aa0b9985e3d024617beb69e85e2e4a5a1785a09a85e174a4a1785169c85e2f5a52178fd69885e152a42178f219f05e121a5c178bb19b05e2b864c1785a29d05e160a0c82aa0bc2b34c82f1ec3220bc5e94f02f0ae52c0bc2c94d02f0a2d240bdd59ce02f1723280bd7f9cc02f1e43200bc358cffcf1f0505a257f9e18e26fe7856693f9e2bda77e78bf695f9ea1c60c54b3f3c20048fcf0acd3df3c7b0cb7cf6de735f3c7a0497cf095139f3c5b84a7cf5ff531f3d9d7487cf0a2d3ef3c57f4bbcf5add0b915b79e18e24de785669d79e3d8655e78b929979e15ca45e785d29e79e145a59e7b7739a79e168249e785849c79e1a1251e7854a9879e168a41e7856e9fb9e175a5ee793e085c8addcf08012773c31c4edcf0acd2b73c7b0ccdcf1e412373c5eb4f5cf1fad2d73d9d74d5cf0a952573c790ce5cf17232973c5c24c5cf1fe305a250b9e10027ce786389739e159a6ce7a3b39339e3be274e78f7c9539ee1ce64e78f409139e2e4a78e785289639e1682)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x766f8f5d959be3e0e666f853d919be15867a6f8b61969be2e9a6a6fb6569c4da94df17853937c2414a4df646f3137c2a1484df0a4f3e37c5d64b8df0da13637c5ea498df17393a37c7dcca8df6d370479591be14e2446f84e19e1beba9e586f8f049a1be3e46486f8fb59c1be2c565f4ea837c29c4c0df17852037c5b34ff5f09c32fd7c2854df5f0bf127d7d873cef5f7f772bd7c5d14cf5f787723d7c2c4cf75f09852dd7c244cd75f168525d7c2b0ce75f0a4f29d7c3564c75f0b0721d7c5c1cfb5f1f072ed7c221cdb5f082b26d7c30aceb5f162b2ad7c34accb5f1fab22d7c306cf35f1edb2cd7c78ecd35f08bb24d7c246ce35f16fb28d7c21ecc35f1ffb20d7c35acfd5f0da12f57c5ea4dd5f6a8f2757c77a4ed5f174d2b57c21f4cd5f26472357c23a4f55f162d2d57c5a24d55f17dd2557c78a41a3172af853894abe2f0a62af864e90abe3d7a7caf8ade972bed4466caf842e932be3f3a74af8b3d952be3cf664af84bd912be1af678af85bd962be105668af8615922be2c5670af8f15942be1a5660af8bac902be1b427f2f86d597cbe14d66f2f86ad93cbe19b6772f859d95cbe2d76672f8bdd91cbe1b0e7b2f8f5596cbe10d66b2f8af592cbe13b6732f865d94cbe108e632f8fb590cbe2d0e7d2f869d974be12566d2fa6a6934beeb1a752faf66954bebc5e652f8ba6914be925e792f85f8964be3d12692fb54787712925f0a713897c5e14a25f1e093097c3624825f43b73f17c2a147cb55e2f85389b8be189a4e2fab179d8be836e1e08ab17c5e14cc5f09092317c91fcf45f622f2d17c7714d45f0c052517c7fe4e45f160f2917cddf43d1d622f8400908be2f0a7c2f84e1970be2e8a6c2f8b89930be2cc6742f8af1950be17fa642f8bfe910be183e782f8f47960be1a4a682f8572920be3dd2702f8bd295f32a05f17592017580beffae0d2ea017c29c4ff9f17852fe7c270cdf9f0a1527e7dff5cef9f0d2f2be7c57bccf9f408d23e7df13cf79f6b4f2de7d0d3cd79f41cf25e7d873ce79f1e0929e7c2dacc79f1f6b21e7c33acfb9f082b2ee7c58acdb9f0d2b26e7c356ceb9f16bb2ae7c5eeccb9f0b0722e7c261cf39f1dc52ce7c5d34d39f0ac324e7c5b0ce39f6cad28e7c2b8c3e1961cfb6bb9393a839f0a713f67c5e14bd9f09c33767d333c9d9f1e093b67c2424ad9f52cf3367c7c8c8d9f1e133d67c2b0cb59f6de53567c3014959f1ff93967ceafccf9952cfa79b98b3ee21e42cf85619f33e2d865ccfb6879b33eb61e53b6a667c2dace99f176b2a67c7dacc99f0ceb2267c20acf19f0c2b2c67c58acd19f0d2b2467c2c1ce19f1dbb2867c25ecc19f09872067c2b0cfe9f64f529db57d3e2d9a6f4f84e193d3e12f6774f8f8395d3e1586674f8b6191d3e2c267b4f854196d3ee59a0cacb5a7c5e14969f174539a7dd93ca69f7e4f31a7d753c869f0da13ea7ceafca91d5d4f85389b53e13864d4f8f049d53e16d6554f8fb59953e19d6454f84159e53e2c56594f86959a53e2f76494f85839c53ed41e514f84c39853e2e9a414faeba85b0afc9f0a712f27c2fc4dc9f4a4f2727dfddcf0ed764f8bc29593e2d0a664f8bc79193e1b427a4f9d5f9693e2f526a4f932385ba2949f09c33927c3134a49f17133127d203c849f6ddb0efb5f13e14e25c4f8bc29b13e13864c4f864e9d13e3d7a544f8ade9913ed446444f842e9e13e3f3a584f8b3d9a13e3cf6484f84bd9c13e1af6504f85bd9813e1b42404f84159fe3e18565f8f8b159be3e3c564f8f86959de3e1656578f86d599e3e14d6478f86ad9ee3e19b65b8f859d9ae3e2d764b8f8bdd9ce3e1b0e538f8f5598e3e10d6438f8af59f63e3f365d8f8f2d9b63e13b64d8f865d9d63e3b76558f84239963e3ed6458f8b439e63e3d36598f869d9a63e1256498faf669c63ec91e518f8ba29863ea91e418f8f049fa3ed51e5e8f86269ba3e2e264e8f8b319da3e109a568f8af199a3e3e86468f8bfe9ea3e15b25a8fa3879a03ad51f0a712547c5e14e51f09c32947c5d34c51f50f72147c2a24f91f0b0d2e47c244cd91f16852647c7b54e91f6cf922a65523e1b1258fab247c29c4891f17853c47c7714b11f508f3447c7824911f41b73847d0edc2e99508f8bc29823e1212408f86029fc3e3ff267ccaf87c3004de1f1fe12787c7ec4ee1f4acd2b87c5ed4ce1f16210bd051c3e16627b0fb8e6876e2b61f17853587c270c961f15bb3987c76eca61f082b3187c30ac861f0d5b3e87c2a1cba1f56370ee25b43e14e24d0f8bc29d43e2d6a550f8bd89943e1912450f8ee29e43e1ab6590f84159a43e2cf6490f8643993d2e21f17852887c270cc21f0b072087c7c1cfc1f082b2f07c58acdc1f0c872707c5d6cec1f744d0b315583e14d6660f86b59183e10567a0f86959683e2cf67bacb507c5b34941f09c33907c25eca41f1f073107c2b0c841f16c33e07db03cb81f08e334fb5b03e13864c0f8b319d03e150e540f86159903e3cb6440f8edd9e03e109a580f85c19a03e19326ceca407c5b34e01f09c32807db7dcc01f16632007db794ffef0c872ffbc2a1cdfef168727fbc2b0cefef16c32bfbc20accfef0c2b23fbc58acf7ef1e1b2dfbc2fecd7ef1e5b25fbc76ece7ef084d29fbdb5d4c7ef0b8321fbc7774fbef176d2efbd6dd4d9d96df78b66937de17ba75f7bf7b957de2c5665f784bd917de3e0e79f78561967de2d8669f78efe927dedaea71f78656947de109a61f78f0e907deaada15babf7bc256cbdef0bbb377bc57ec9def1ffb3b7bc5e1cadef084d337bc21f48def15e33d7bc5ff4b5ef1dfd357bd53dc95ef0ac3397bc2c1ca5ef6fb5317bc20ac85ef6ced3e7bd14dcb9ef0a9b367bc5e6c99ef0b313a7bc2b643b7154f78538993de130644f78b5a9e3de197a58f78fcc9a3ded0da48f7bc3a9c3de111217b0a87bc270cc1ef087b207bc5a1ca1e97f778b6697dde13866f778b8693dde2e9a77778bdd95dde10f66777863d91dde10567b778b1596dde3c566b778b3d92dde3e0e7377840394dde158663778b6190dde11c6) (ReplayFast.packedGroup 6 0x15eb3c3fc276cb0ff0cbb343fc76ec90ff0847383fc7daca0ff1687303fc34ec80ff092b3fdfd52fcbf7f5ecd37dfd9efc9f7f1e093bdfd427caf7f6e9f0ba659efe180247bf85389eefe2f0a5bbf84e19aefe17e24bbf86029cefe3b8a53bfb54798efe189a43bf8b899f6fe2cc65dbf84269b6fe2bc64dbf8fa19d6fe17fa55bf8f6a996febe1e45bf86989e6fe148259bf85a89a6fe16c22d3aa4dfc29c4e37f178528dfc270cc37f44bf20dfc2fc4fd7f5abf2f5fd873cdd7f52cf275fc7c8ced7f1e132b5fc2b0ccd7f6de5235fc3014f57f0da12a5f56afe2f0a6abf848292afe2e8a72bf86d094afe2f0a62bfaa5f90afe997e7cbf8b42972fe15ce6cbf86ac9c4fa997f4e4f3a5fc3134901d54bf8bb3992fe16b24b56a25fc5e14f17f50df2c5fdfcfcd17f0905245fc2a14e17f0ae7285fc3564c17f17a9205fc3684a27d7f3f8bc297cfeb87e6f3facb793cfe3b8a773f857c95cfe2eb2673f86d091cfe96ae7b3f8bfc96cfe140a6b3f847392cfe947e733fafa794cfe2c56633f84d590cfe3bd67d3faf1f974fe160e6d3f8443934fe1056753f8695954fe3f96653f86b5914febd9a793f85a4964fe3c62693f8573924fe1a0a713f8bd4944fef6d6613f859c904fe757e7e3f9783823cabc7f0ac3371fc5b0c9c7f0b033b1fc7a0cac7f08fd331fc2b9c8c7f1dd93d1fc3414b47f1f39351fc8c1c1ae54a3f84e19c8fe2cc6523f8643988fe1056423fbc669f0fe12621e16ae1fc36343c2d6c3f8400930fe14e2743f8566950fe833e643f85e2910fe2f8a783f8fe2960fe104a683f8657920fe14de703f8480940fe2e02603f8497900fe12de7fdfb7af97f7e81be6fdfa86f93f7eabbe77df844695f7e2c9267df8fc691f7e1a927bdfa79b96f7e3f626bdf8f9092f7e2eb273df8af094f7e2f2a63df868590f7e16167ddf8fc99777e18a66ddf86699377e2c6675dfa6b087842abbf0a7132efd65bc8bbf17593cefc3684b3bf61df34efc292493bf15e138efd0adca3bf5cb7346f5877e2f0a41df84e19fb7e3b8a5edfba6f9bb7ebe6e4edf8b159db7e3e0e56df856199b7e2d8646df85819eb7e15c65adf8b319ab7e190e4adf84159cb7ef19a52df8ee898b7e3c6242df85c79f37e1a0a5cdf8bd49b37e866e4cdf8af0993b2e9bf09c32a6fc7c8cc9bf5f4f226fc58acf1bf15e12c6fc21ecd1bf174d246fc3034e1bf2bbb05085437e9bde60dfacb791a7a81bf0a713fafc2fc4bebf090927af5bd7e193a5d8ca7afc3004eebf0a712bafc5e14cebf09c323afd917cf6bf0c4d2dafd597cd6bf52cf25afc7c8ce6bf1e1329afc2b0cc6bf0b0721afc221cfabf6de52eafc20acdabf0d2b26afc3014eabf0c892aafc7fe4cabf1fab22afc2a6cf2bf179b2cafc35acd2bf09f724afc21c4e2bf17b128afc2b64c2bf0b0f20afc5d64fcbf0da12f2fc3084dcbf3891272fc24a4ecbf4d4d2dd65597e18e2665f8bc29197e13867a5f8ba29697e2e266a5fb5079297e901e725f8b159497ee21a625f84f09097e3be27c5f96009717e2c666c5f8fc99317e18a6745f8b059517e1616450cb22fc29c488bf17853c2fc5b34b0bf09c3342fc285490bf61cf382fdfddca0bf1745302fde1dc80bf0b133fcfc2614bf3f168537cfc244c9f3f0b8f3bcfc2b0caf3f0d5933cfc2c1c8f3f17073dcfc7c1cb73f088735cfc20ac973f0c2b39cfc58aca73f0d2b31cfc7eac873f0c1b3ecfc7b6cbb3f1e3b36cfc22ec9b3f091b3acfc5becab3f087b32cfc7fec8b3f0d6b3ccfc3684b33f17a934cfdaa3c933f1de938cfc5d34a33f087d30cfd35348d5d419fae8f9fa7e3f3e5e9fb34f85dbadd3f43b7274fc5d14ed3f1e852b4fc3614a93d669f86d09b27a8d3f0a713d4fc5e14b53f09c3354fc7824953f646f394fc7daca53f0ceb314fc7714853f162b3e4fc34acb93f614d27775b27e2eb24c9f8af09d27efefa6c4caa4fc270cc93f0cab224fc286cf13f0d1b2c4fc5a1cd13f1de9244fc598ce13f0bdd276c5427e14e2609fb5119027e10ba7f1f8b3d97c7e12f66f1f86bd93c7e1056771f8b1595c7e3c56671f86d591c7e14d67b1f86ad96c7e19b66b1f859d92c7e3ed6731f8b4394c7e1a76762eb18fc7e3c863f67fb3e8fd646cdc355d1f86009b47e14e24d1f8bc29d47e159a551f8f619947e142a451f8ff09e47ea05e591f84be9a47e1afa491f85be9c47e3cde511f8f779847e2fbe411fb9579f87eabde5e1f86269b87e97de4e1f85f89d87ee03e561fa9679987ed41e461f8ba29e87e901e5a1f8b159a87e2c1e4a1f86559c87e3dd6521f85dd9887e2d0e421f8bac9f07e1b425c1f84269b07ea7de4c1fab079d07ef03e541f84389907e1312441f8ba087d82f03f09912c0fc5d44d03f1e8f240fc24a417b1701f8bc29407e1386601f8f919007e3c267fef856197fbedbca6fef857c93fbe180a77ef8ffc95fbe2c1e67ef8f4791fbe2eb27bef86d096fbe12526befa9f78576297df4def39f7c3634113d53ef86b998fbe16e643ef8fc99f7be18a65def85199b7be15a66536a6f7c29c4ebdf4ccf0f04557be14e265ef8bc2917be138679efa837967be94de69efacb7927be3b8a71efab77947be3c1261efb0a6907be3ed67eef867597bbe2c566eef869593bbebe9e76ef84c38598aaddf09c33377d73bc8ddf5f373d77c58acb5df1f073577c5b0c95df0ae33977c598ca5df0c873177c20ac85df78cd3e77c24c4113d5cef86009b3be2d9a4cef84e19d3be142a54ef8f91993bebe9e44ef8b159e3be135658ef8ef59a3be137648ef843d9c3be188e50ef8ba6983be3e1a40efa2b79fdbe2d7a5f6f849e9bdbe2c264f6f85619ddbe160e576f8b8399dbe110e476f84159edbe18565b6f86959adbe3f964b6f8b3d9cdbe2ef6536f86b598dbe195a436faf669f5be3ffa5d6f85a49b5be2c624d6f85209d5bee636556f8660995be118208eca2b7c7c4cf2df1683044f565be1386696f850a925be1ab6716f85ad945be2eb6616f846d905be10567e6f8615979be2c566e6f8695939be190e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc74185c3a1d063bd2fb418b31aed061312db418af1a6d0611faeb418b36aad06f2f6cb41e8a0a2d062ecef341850bacd0616c2d3419472a4d062c060da8f1a0c7d454683175161a0c285d068308e77ea0c27f5a281bd418bc2b750613869d418642bb50615cead41c0a0b35062c568d418b43bd5062f0eb541a2fab55062cc695418626b95062bc6a541847eb1507a2828541850bbe5062c06b9418473b6506b05a9941a46bba5061716a9418fc9b250619a6894186b9bc5061222b141852287763a2830c7548a0dfd2dc2830d2550a0c77cd82832427041a605062d9afe418b95af9063cd6de41849da79061576ee418683ab9062f62ce418fa8a39063daaf641af87ad906183a0842eb20c2d452c830b6104c4799069efea641e120b1906fd3e864186d0be907b482ba418f77bfe03b4837fd74d20c2b35d4831ec35520c25f594830d7d4520c2df5e4834e8d5920c5d65a48309114920c227dc4830cd35120c8c1d3501c241a7bfa0906fd3efc4184e1af1078082dc418f77a71062eb2ec4186d0ab106eb1acc41923fa31069a9af441bfa5ad1062dd2d4418f74a5106183ee4418f14a9106161ac4418fa8a11062f62f8418535ae1062cd6d8418f35a6106c64ee8418415aa1061856c8418b15a21063d1ef0418643ac1061b36d041843da41061a72e0418ba6a81062c0676ace020c368500837fd77fc0c5d64f835bf81e7c0b7e06178a9f8185f3bbe062d5eaf818f37980bb9f0309c347c0f4a05ef031f235bc0ece05af038b814bc0c785dcf03098d53c0f2e058f03637f43c0e8e05f70317835dc0c7c4db7031f874dc0c20add7030b2b55c0c29ace399cb81859898dfb1703178579c0c5a14c6fdb381a7bfb4e062eb2938186d0b8e06adfe9d80d1c0c263587030b3141c0c5e0dfb031f135ec0c2ee5bb0320bf062367606f61aed81bac6ab606fe96cd81b57fa3606159af5818b66ad6063d86d581a6a6a5606dd36e5818b74a96063dd2c58184bea16061afaf98185beae606183ed981844fa66063c52e981a746aa606131ac981b31aa26069ccef1818b69ac6063f26d1818b29a46062f26e1818fb9a86063e96c1818f21a0606188afe81b193afa063d1ede818568a7a073502ee818bd8aba0614d6ce818b35a3a061056f6818615ada061536d6818fc3a5a06b7cae68186cda9a063e26c6818bc1a1a06183afa818b6caea06d41ada818b36824e335031dd17540c2cc555031f39052772a0618028a818ff0bca061482b281a20885e83a503ae014940fac05c5034f7f5140c368585030a714140c5e15f90309c35e40c5d65b90388814e40c7825d9030b6b5640c33ad9903082b4640c34ade9030d5b5a40c261da9031dc54a40c598dc9030a055240c20158903f8814240c5dbcd5fdf881e440ae2069a9ad881bfeba62063dd2e8818b07aa20612521e8ee440c7e7df601888186c4bc2078e02b081c840b42063f3e4882c840dd635c1033d075040dff5d81037f4b4040c5ba5fe031ee95f80c227dbe030c1f4f80c24c5de030d8d5780d399d9e035f374780c7e4dee03162b5b80c5e4dae031e6b4b80c5ec5ce030ad15380d8c9c3d1dc7018bb7a1c063dde58fafd80dff5d760317f76d80c7c3d360367fb285e7ac061002ab018638b2c0616228b018f88bcc061122b30186d0b4c0614e2930184e1b8c062eb2a301e480b0c07720283018b31bf406190ebd018543b74062d0e9d0184c3bb4061056ad018615b34062c568d018695bd40614d6b5018f55b54062bd695018515b940619d6a501af66b14063c128501ae1fbe406f87e0b48dc80c5e15b2030a054c80c2015d20317675480d042c11cdc9018538a24062f0af10184e1ac4063b8ad10186ada440611b6e1018415a84061a56c10185b5a0406190efe01853daf8063c12de018b31a7806fffeee01ae1f85d335c0308016700c31c51c030a717b00c5e156c0316cd6b00c270d2c0317457300d43fd4c031e096300c2dad0c03176b7d00c7dad740308eb6d00c33ad3403082b7500c30ad5403162b6500c78ad14030d2b7900c2cad64030a6b6900c266d24030b3b7100c5eed44030c076100c361d04031eab7e00c7c6d78031f9b6e00c796d38030cbb7600c76ed58030a2b6600c5a6d1803093b7a00c586d680309876a00d7b35280316637200d07fd48030b116200c224508030da17c00dfffd7003174d6c00c578d3003084d7400c59b550036a0d6400c30751003a0017800c2e1560030b316800d1c3d200317b17000c20e415b1a0018bc2b0006190a80018b6c9effaffff0c0d2fffc3434dfff0a1727ffdfd2cefff0d252bffc31d4cfff1df323ffc909c3fa97bff8b6696ffe189a6bff8af192ffe2cda73ffb50694ffe183a63ff8b0e90ffe143a7dff852c977fe2bd26dffb2ff937fe2f6275ff8bda957fe146a1ed4b2ffc30048bff08b53cffc34c4b3ff0a4134ffd47fc93ff0d0338ffc3344bdfd51ff8f54987fe11a20a38a0ffd3dfcfdff0da1277f57bfe10e26eff8660834d29dff17593b7fd9bfcadff1f9f29bf59bfef61a46ffbac69ebfefe965affa57f9abfe3dde7c1aa57fc2b34e5ff1ec3297fd3534c5ff6637217fc5ba4f9ff1ee92e7fc25f4d9ff0d7d267fc307ce9ff4e8d2a7fcb21cc9ff6635227fc578cf1ff0cd32c7fc580cd1ff1f93247fc7a3ce1ff17933193543fe2f0a60ff86c4903fe150a7f7fb1bf97dfe9efe6f7f86d091dfa9eff08013bbfc2b34aeff17c533bfc7f14968d477f8bac9edfe3d865b7fb9bf9adfe2c464b7f9f2d87bbae6ff548f29bfd220c2edd637f840090dfe18e27d7f8b88975fe3e2278d6b6bfc20049aff0c713abfc29c4aaff178532bfdb0fc8aff0a813cbfc2c44b2ff171134bfc7c4492ff0be738bfc5e5ca2ff0a5730bfd26fc82ff1ebd3f3fc56f4bcff6a23373fc7e749cff167b3b3fc79ecacff097b333fc35ec8cff0b7b3d3fc20acb4ff0c2b353fc58ac94ff1e2b393fc34aca4ff0da1313fc2cac84ff0a6b3e3fc356cb8ff0b3b363fc5aec98ff17bb3a3fc361ca8ff1eab323fc21ac88ff) (ReplayFast.packedGroup 6 0xd9f76b0c5b7d5ac30aef66b0c283d1ac3408d7ab0c36856ac33abf6ab0d625caca59561f4b0b95862cbaa5618b4bb15862cee85618be7be5862f5eb96186cfb65862dbe9961bfeb82bbbd2c3080154b0c2b3592c3ae6144b0c7725e2c30bc958b0c799da2c3093748b0c2eddc2c30cb750b0c368582c317592b1d6058614e6fe61f030859cb7cc30c716f30c21153cc31f057730cf9ec3c21ae61e330b39862dce8e618f27bd986179eb6618617b59862e9e966186d0b9986fa7aa6618f229327b8cc30acd4330c7b0df4c3ffa15d30c5f35b4c31e5d4d30c2575d4c30d5d5530c248d94c30a974530c308de4c30cef5930c3685a4c317594930c2005c4c3d0615130f918584c31f934130c5e4df8c30a335e30d3585b8c366354e30c2b4dd8c30c535630c782d98c3b4614630c7e55e8c317a54a306d1861002d4618b70a518710c21e80f230c334d48c3160b6230c244508c31f497c30c232570c34d616c30c58cd30c30c537430c362d50c3f0616430d2b8510c317250f8a7c1863ffeb0618b4682153a0c30d0b4830c2c2dc0c31f935030c314d80c30cd34030c58ccd319ffa1b6bfafe861486dfa1cde0a7e871942efa1efc0b3e835f43408d331b73e8610028fa18538bde862f0ab7a18ff0b5e87634297a18540b9e862f2ea7a1840bb1e861b4287a1ae2dbee862eb2bba18f0bb6e8619329ba1b1bfbae862bc2aba18598b2e8793428ba18f04bce861b1ab3a18542b4e87db4293a18b15b8e861356a3a18ef5b0e86be6e83a185a4bf6862f06bda18bf0b7686b26e9da1aa8d9eb33db430c0156d0c28ad9b43172b46d0c79adeb43169b5ad0c2e6dab43085b4ad0c24edcb430abb52d0d2b358b431fb142d0dc735f3430a415cd0c7ae5b34316214cd0c2b65d3430db554d0df82c3da9c9a185b5a26861056f1a1853599deb634391a168d0c5e749efd91a1bf4fb86862eb2a1a1c0d0b06861b42d1c0c0d0c2b35fd431ec35f50c5785bd437fd74f50c25f5dd430d7d5750c5e759d430da14750d3a35ed43758d5b50cf9fdad437cab4b50d98d5cd437f4b5350c5ba58d431ee94350d399df5430ad35d50c5b4db5431fa94d50c7e4dd5430c535550c594d954342ab4550c36cde5430a735950c792da5431f4b4950d22d5c5430d295150c8f1d85431e434150c27a5f94309955e50c31141b31dca1ad46a72868c6eeca195f3a7703594317856650d5a7c3b898ca18484bd2862f3ab4a18400b528618e294a18bc2b92872442a4a18540b1286162284a18b88be2863e22b8a18448b628617ce98a18bcbba286102ea8a1e850b2286180a88a18bb3bc28616b2b0a186d0ad303a14317854850ef885c1431dc55050e2e05814317594050c3685fe43e3415f90c785dbe4343574f90c270dde438d215790c58ad9e431eeb4790c286dee430d1b5b90c7fedae4316874b90c5e1dce4350f75390c598d8e430c4d4390c2f75f643d6415d90c21f5b64315e34d90c23f5d643d1415590c285d964316034590c280de643e3215990c21c5a64317b14990c34c59501e3218b66a8c8614d6c3218b35a0c861056fd218615af4862cf6dd218bf5a7486195aed2186d4ab486167acd218ef48b8c31a430c017a90c28ad6a431e6b6a90c5a6d2a430b9b7290c7ced4a4308716290c5ec50a430c217c90cc08572430b316c90c290532430ae77490c3305524317416490d47fd124308e77890d60b5624348d76890c2e2d22431f937090c57cd42437f4b6090c285d0243426d7f10c22d4ba75be218600b78861ab69e2185adbb8862eb6ae218415b388618568e218b15bd8863f96b621854db58862dd6962186cdb98863cd6a62186d0b1887c68286218438be8862f62ba218f0bb688618429a218598ba8861482aa218b6cb28862e828a218460bc8861312b221851cb4886161ac340c910c36854441e221844f9625b444317856110d3dfd0443d1c17e10fb08578430c056e10c7fe5384317597c407b0879842ac218fcf9b27b98430acd4610c7b0de84309c35a10c5d65a84358974a10c91fdc8434d4d5210dd6358843097d4210c35f5f0430b7d5c10c227db0437f4b4c10d3a35d0431ee95410c5ba590434e674410c307de04309115810c78a5a0431f934810c2c35c0431f515010c5b4d80431f734010c594dff831f4b5fe0c790dbf830c454fe0e6a05df83632757e0c5ec59f831e8f47e0c29adef83166b5be0c79adaf83082b4be0c30adcf83162b53e0c321d8f830d9b43e0c21edf7830d395de0c5d35b7831603317a66f0614e2ebc1864eaaf063d7acbc18adea2f077f02f3c185f8acf061212d3c1f260a4f077b82e3c185e2a8f0617cec3c18b57a0f063cdefdc1bbeb834bb7b83b2c16ee0c3685db819dc1a6a69f353db83178556e0d3dfd9b83175946e0f4705eb8395c15ae0c3015ab831ff97c40657062f0ae5c18ee2a97061ab6c5c185ada17062eb6f9c18415ae7061856d9c18b15a67063f96e9c18fc3aa7062dd6c9c18bf5a27061236f1c186cdac7063cd691c0e8e0c5dbd748191c18538b87062d9aa1c1f760b070616a281c18444bfb062ea2bec1fc40b7b0611329ec18f36836a3dd830c015760c5b359d8308714760c5ec5ed830c215b60c2905ad8317414b60c2305cd8309895360c22658d830c4d4360d5a6df5831f135d60c3075b5836a0d4d60c59b5d5830d397c406ab06eb1a7f4ae560c21c5158317b17960c30841481b2c18400b4b0618e292c18588b8b063e22a2c18448b0b061b4282c1f1a0bf3062f0abcc18bacb73063c2e9cc1da60bb3063b8aacc18badb33062c568cc18f35bd307970217b0da60c5e15a9830c054a60c7fe5d201e4c18400a930618e2c4c18bc2a13062d9af8c184e1ae306120ad8c18ba2a6307cc82e8c18540aa3061622c8c18b88a23063e22f0c18448ac30617ced0c18bcba4306102ee0c1c5c0a83062eb2c0c186d0a03063c2eff41e5c0afd077a82df41f1a0a7d062f62ef418535abd062cd6cf418415a3d061856f741860dadd06190ed741ab4da5d062dd6e7418bf5a9d061236)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf490db28c2b35aca31ec34b28c35f5cca30b7d5328c7ddd8ca31dc34328c208df4a3089f5d28e6945b4a3179d22ee669462f0aea518bffaa9463ffeca518befa29461526f251b4f2ac9469076d251853ca494610f2e2518f47a8946149ec251dbc8a094614eafc51860faf146d2aadc51a9caa714618f6ec518415ab1463c56cc518643a3146100ef451853ead1462cfad451f228a51473922160ef228c270d48a30bdd6228c777508a316637c28c24f570a316cd6c28c32b530a335c17428c25ed50a308cd6428c58ad10a30d8d1e207c146193ab051b16eb41463eee9051be16b8146113ea0518f3ab014614ea80518befbfe46183ebf918fceb7e4610ba9f91b4f2bbe466b826954d7c8c3274c5b9cf91bfbe998d31f2316757bc8dd884b941b7918400b5e461362979186d8b9e463fa2a7918be8b1e463f228791bfba87a03f7230b0d04c46ee463f26db918b05a6e462d167a8cf5c8c200557230acd65c8c2f15172317c579c8c7f156723082569c8c2f1d272317e771c8c22dd47230d4f61c8c2abd07230baf7ec8c5ebd7b230a6f6ec8c59bd3b23919176c8c5d65f321ad918638b364619a68d918b69bd6477322b5918fc9b56462ca6959184f0b96461a16a5918fe9b16462f2a85918bc4826c3f3231e7553486e64618e2d9918669a664615a6e9918b69aa6463f26c9918629a26462ca6f1919600ac6463c16d1918fe9929b32323096f70c8c5d654323a69160c8c29d503230b2f7f48e7a457d23092f6f48c5784a7e99e91866abba46ffc6ae919bb3b3a4659ce8e918b9ebda46d4460a7cdb48c33ddad2316f50f2b65a463dbee6918b7a8275b4d23758d067271a4614e2869184e1bea463ed6ba91843db6a462d0e9a918bc3baa463c12aa918586b2a462e9a8a9184c6bca46535eb2918bc2b4a461386929184c6b8a46189aa2918b31b0a46140a456cc148c2e45f9231ef90f846f2463ffedc9185af988f339230c717648c341559231f396648c2d15192317d163087d2463d86b491df30b5246110a9491a73a85c8bc92317ff5248c577d892308df4248c5d65f12308d55c48c2005b12353ad4c48c2805d123363f7b086a2462d5a581ce448c5d2511231f497848c332561231e456848d358521230a337048c78cd41231f936048c594d01230cd37f88c32cd7e231f8b6f88e94453e23f5117788c23555e23f7116788c2f5d1e2309d737357dc47da22b711e388b5c47762297118433b9c4618aea711aacd827bb8e2317474388c2d9df623559b055b6ec47e622db11f588a6c463f4e6e6af588d566d562352376588c7dbd16231f4f43087cc461802b3118538b4c46192293118548b8c463fe2a3118404b0c46132e8311842bbf4462caebd11a745b7446f4069d11864e963ebda2316a75688c7a5d9a231faf4688d6a6c19ddf5118faa961eb6a23098d6a88c3634ad3595118fd3b9446aca608c6d288c5ffd8a2315df4288c20bdf223086f5c88c5e7db22308df708866446eb1ae91195afac44352231dd76488c5dd43e3d891185299f353e22331d7316e6c447ac22d1118f72a44462e4a42aaf088c35651c21a111843db04462d0e81118466bf846199abe1185c6b78462f1a9e11ae29918f3dc2308d55708d02359c233abf316e6384611aa7b8afb08ceafd6c233f3f330d75846159a9611a28d85b93cc2317ff5308d566c3badc6118afc877c30c2308017d08c31c5742317856d08c7b0d34230ad57508f6785542316796508c31e514231fb97908f7f856423bfe16908c2a0524230b117108c5c4544231f116108c2bc5042316f17e08c2a5d782317976e08c295d38235c5b7608c239d58230ae76608c5d6518230da17a08d60b5682348d76a08c2e2d2823178b7208c7e2d48231f936208c314d082316537c08c35cd70230cf36c08c23cd302316cb7408cff3d5023e0116408f404510231f857808c5c15602370ed0eec740463d869011b06e87ce3c0231ec35008c211580230a454008c7ce5ffc348ed0eec6ff862eb2efe0eff0c33dd3fc3179d2ec37bf877bc2afe186d0b3f874fc28fe1b32dbdf8707c2b7e1e3f0b5f86133e97e18fcfb9f86c63e1f0ed3f0f468412ddc7e18400a1f86eb1afbe1b32daef8707c2dbe1a6a6a6f86ff0eebe18b74aaf863dd2cbe18befa2f863d1ef3e18527acf8618d2d3e18b94a4f86fe96e3e18f40a8f862f26c3e18fc99399b07c30cef7ef0f47042bddbde18638b77863d869de18af8bb7863c9eade185e7b3786185e8de186b8bd7863f86b5e18ba7b57863c5e95e18487b9786131ea5e1b62db17861b4285e19dbdbe786b236b9e1b4139b86bb3c317854cf0e5585d3c3095954f0c5ef593c308d944f0f0d85e3c3dee158f0e0785a3c30da148f0efb85c3c3e6e150f0c32bd83c3099f2b7f60786126efee185dbb9b837dc31e4f3a3d77b8610029ee18640bbb861502aee1854bb3b862f2e8ee1840bbdb862eceb6e186d0b5b86aca696e18bce9e5ebcdc308015370c2b358dc39ae14370c7725f5c30bc95d70c32ddb5c30da12b1d66b86159aeae1f970aab8766c2cae18be6a2b861b426bbaf970c2b3565c31ec36970c20b525c3097d7170c2df545c31e6f6170c770d05c308237e70c7bbd79c3160f6e70c578539c30da17670db13559c34d4d6670e058519c353ef7a70c334d69c30ad36a70c7b4d29c31f937270c314d49c309536270c234d09c315d37c70c28cd71c31f536c70c5bcd31c317cb7470d358551c388e16470c5e749f7588e18bffbc3863ffeb0e18befb4386152690e1fdb0b83868556a0e18b20b03862e4a80e18694bfd861682bf6184c8b7d876ec29f618474bbd862f52af618527b3d8654fe8f618f47bdd862df215d8dbb0c3005aec30b074bb0c221dcec3082b53b0c34ad8ec31fcb43b0c35ad9581fb618bd2aed863f52db618fe0a6d8611d2eb61c5b0aad863e0acb618682820c316c30b4579b0c5fa42d31b361c9b0b4d86d076092ec9b0e8d85c6c37fd7212768d86ffaec1a0e1b0c597506c316977eb0c59dd7ac317cf6eb0c5ebd3ac3) (ReplayFast.packedGroup 6 0x84718bc2be1c7e0e2b8718ba4b61c63d929871c838ba1c62faea8718aebb21c62eae8871cad8bb6c3e0e3abb15838ffec5a0e30cc94838c2685dc21e071a046a81c613429910e038c349500e309a17ae87fec73f62bfb18bebb7ec62eeafa30cfd8fa8c5df63ddb157d8e1b459f630b7547d8c5dd5ef63408d5bd8c3495af631fd74bd8f4f45cf632b5f53d8d5c358f63179343d8c294df7631f935dd8c594db763174b4dd8c5b2dd7633fcf24c66aec6193ecbb1f518a2ec75b62f3b1a046acec78762d3b18667a4ec7b5a2e3b184d0a8ec7f4620cd6e1d8c34950763ddb17ed8c26857b63758d2651776c7f4629db18babbb6c61b42dad0d6d8e56c59b637b0d46d8c7a85eb630cb15ad8c3325ab63f1112408656c611aae5b186d0bc8c34b63178562d8c25650b6315c57cd8c236573639eb16cd8c200533630acd74d8c7ffd536317c564d8c7f15136315c778d8c2f1d63631de768d8c5f9d23631e4f70d8c32bd436309af60d8c7d5d0363fa317f58c21d57d6308d56f58c36854d219eb1f358bbac63f42aeb18b23b3ac63d8e8eb18593bdac62d4eb6b18fd3b5ac7aa6296b186d0a5443cd63f4b15358f72c58d63bab14358c2e9df5636ddb0fa36eac63ffedab1c558a6ac616beeab1b6ed8203b556308576558fe8c417ad8ab1f158bcac7f962b2b186d0b4ac62dea92b18bef9ffebc563fcb15158fe8c5856308574158db76c3ecdfcb185ebaf2c6dbb60d56ee58c7ffd39630ca77658c7a5d59631e5f6658c275d196396917d187d2c63d86b4b18fffb52c6148694b1f058b92c61246a4b18691b12c6194e84b1854bbe2c63d2eb8b18f2fb62c613ae98b1fd18ba2c619eaa8b1843ab22c63fde88b18692bc2c611aab0b18bceb42c61b4290b1bac687b93c163a5315058eacc58163e3314058c21d5fe63ef315f98c2e9dbe631f474f98c3684a865ef318f61abcc74e62cf318b11a3cc63c46f7318bcbadcc75062d731846aa5cc61a4ae73186d0ab7434e639b316398eecc50e63d5317d98f6cc42dedbb318bfbb6cc61b427fd2cd98c5d9dd6630da127a96acc63ffecb3185afa2cc63e4ef331844baccc62b9ed3318b4fa4cc61b42e930f198eb4c546630ba76198c7d1d0663179d7e98c23557a630da16e98de5ed3a635d337698c31d48d15ad31fd18b34c617ae8d318b6bbd4c616aeb5318533b54c61b429531846ab94c75f427c1ad298c34458a630a474298c279df26317175c98c215db26308d54c98c5e748335e931de48aa4c61192c931a6b0a24c6515ef1318519ac4c63c66d1318fc9a44c62ca6e1318659a2443426324e7053e704c63eaa8131a896bf8c66c7ecd50df18c5e15bc6308d54f18c785ddc638e315718c299d9c6317754318638c6159af6318664ad8c62d62d631dd18a58c617a6e6318419a98c61866c631859296cb30c631ec97d18d566ca46dba318664b68c613429a31b50a87ac3d46317855518c5ffd94630cdf4518c2e4ceac1f231c918ac8c63eaed2318bba87cbb246308017118c31c5446384316118c7c05046308617e18c329d78630ba76e18c791d38636c4d7618c5bd558630cf56618c334d186316d37a18c319d68630c276a18c7e4d286316537218c2e2d48630bf36218cad7cfe958431ec18be0c63caeb8318bba826dbb06353534c18f5745d063b03143686a0c617aec831867a8307b106316d77818c33d417ddb0318638b40c63d8690318692b80c767a2a03184fab00c63bea803185fabff463f3ebfd18be1b7f462dae9fd18b7abbf4614beafd1c7e8b3f4616b26c32c7e8c5ffdefa3dbd15be8dfd2dafa31df34be8c314dcfa31e0b53e8c7c2d8fa31e4b43e8c2c55f7a317d55de8c5bf413b9dbd18bffa6f4656beebd184ceaaf461716cbd18fc9a2f462c16f3d18b2596d5367a36f5369e8e0f4527a30bd771e8c5d6547a3758d61e8cd8fc994583d18b7aab743fba317ff5ee8c2b4dbba3581d4ee8c314ddba31e4b04ee6b7462eb2cdd1bac6a3746d8b61ee4fae8dd6356ba3363f3e0a7574613ae95d18bba82c7bcba30acd52e8c24458ba30cd342e8c2b4df3a31f935ce8c314db3a317934ce8c36cdd3a30a7354e8c202d93a3094b44e8c792de3a309e958e8c2055a3a3fed148e8c2b85c3a38ed150e8c27b583a30a2d40e8c7c955121fed18400afb46159aded18bffa7b463d02eed18452abb463e2aced1bada8969b1da30acd7b68c5ffd6da309996b68c5a652da30aed7368c22143c79a6d1846bb1b462eea0b6ec368d63b5f5a30cf55d68c5dd43bdddad18fffa6b4759a2ead18ba4aab463e92cad18664a2b463c8af2d19e83acb466c7ed2d1f168a4b4616be6e6af168f224545a39cd16168ff34505a3085737357f347cea2bcd1aacdb734617ae6e6ace68c7e9dd9a32b5f374d6b3471ea2ccd1864ea3347eea2f4d1ea68ad3463f4eb750ea68f134529a31f777268c5d6549a3363f57c871347f1a284d18f37add43f1a3f0d15c68c317db1a324bf4c68c5eedd1a3082b5468c59ed91a36a234468ffe042cbdf0d18566ac3463d86d0d18baca43466c7ee0d1e7a8a83475ea2c0d19673a0346d446ff51b16eafd4612fadf5186bea7d46139aef51a8e585f7b5ea30857770873d463ddeee10c7a8e1d456ea1f7518bacaf2436ea31759770875d462ca697518fe9a3e43cea3178553a8c235d8ea31ec9291b61d463ffefb518fd3aed4610aedb518fbba6d463cdeeb51862faad4616becb518f77a2d46fbcaf3519bb3acd4659ced351866ea4d4614fae35186aca8d461222c351be55a0d461a7afd518b9eaf54619a6dd519747a75463f26ed518606ab546101633ece6a8d35351aa381617aa8d98d56aa30cd36aa8c2b4d2aa316d372a8c7b4d4aa31f9362a8c314d0aa316537ca8c254d72a317936ca8c28cd32a30db374a8c7dcd52a30acb64a8c782d12a31fd378a8c5bcd62a317cb68a8f854522a3162f3fbe78547e0a2a151db28b0546f9aa8151ab29bf94613d2be518566b79462bc29e519de5bb946ebdaae518576b3946442e8e518516bd946135a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf8984e1a3e262ffef7898fffade26a95ad789d404a5e263cfae78984bea9e261afac78985bea1e263f4efb89842baee263eeedb898b17a6e263cdeeb89862faae262dbecb8984e6a2e263b86f3898411ace262bbed38985afa4e262fbee389c944a8e262b8ac3898562a0e263d8afd898facaf62611b2dd898b07a76263d42ed899407ab6264c8ecd898669a36263da6f5898fc9ad62612a6d5898bc9a56261466e5898fb9a96262de6c5898be5a16261526f989ce48ae626149ed989988ba6626193ae989844faa6261706c9898561a2626160ef1898b83ac6263e0ed1898415a46261856e1898b15a86262d56c18985b5a062613d6fe898bcdafa261176de898643a7a26170eee89843daba271512ce89866aa3a26177af6898f77ada279c12d6898af0a5a263c12e6898484a9a273012c689df30a1a26183efa8985a2aea26161ada898b7ca6a262e9aea898f47aaa26131aca89860195fd31513a1117944c233565130ccd6944f38248af592898538b8a262ffea2898fffb0a263d428289bd86bf226eb1abc89b4f2b7227d0129c89866abb2263ddeac89b31ab32269a9a8c89a9f7bd22619a6b4898569b52262da694898f69b92263f26a4898629b12262ca6848984a9be226113eb8898bc9b6226146698898fb9ba2261666a8898f25b22262de688898be5bc2261526b089e604b422706129089864eb8226d446a0898adeb0226f85a80898f74bfc262dd2bf098b3db7c263cf69f0984bdbbc2614eaaf098415b3c2618568f098b15bdc26183eb70986adb5c261b0e97098f55b9c262bd6a7098fcdb1c26197687098fb5bec262d0ebb09e584b6c26a8da9b098626bac261b1aab09ab1787823961308014584c7ea5e61317a95984c7a05a6130a4f4984c34a5c6130b835184f38258613c6910b0760c261802fd098538af426142add098ff0a74261932ed098af0ab427f412cd0985f4a34273922f5098527ad4261706d5098561a5426160ee5098b83a94261056c5098615a14262d56f90985b5ae42613d6d9098bcda64261176e9098455aa4262dd6c90986cda24279c12f1098f04ac4261212d109cc04a44277cc2e109860fa8426168ac109857ca04262df2fe098f47af8261806de098b68a7827f722ee09869cab82615821f60e704c30051c1317857b04c7f856c130d8d6b04c2a152c1317317304c7ed54c130bb96304c2d250c1317210bf07e82618e2ba098538b68262ffe9a0984eeba8262c1eaa09dc04b2826183e8a09bcd6bc8262c56b2098badb48278d22920986c4b882617e2a20986c6b08263be282098bc2bf02610f6bc09d650b70262e9a9c098bfcbb026181aac09c14887a3b98130c714604c5e15e81308795a04c29e5a8130a4f4a04c7a3dc81384095204c77c588131ef93dfe61026160af8098be887ce370130a756c04c3494fff19809853a97283d013cd5156686a026811ac80984d096e2b101317ff7804e7fc5601315df6804c21bd2013c0097004d18454013e0715488700277fe280098664bffc61342e490dff8c5ffdbfe3bf710eeb67fc62f0aeff1f7b8abfc7d9e2cff18658a3fc61992f7f1e978adfc757e2d7f184f7a5fc63ddee7f18fa7a9fc615dec7f1f5f8a1fc737e2fbf1846caefc63beedbf18f509362337e31ea16d687afc7c0e27610d5f8c2b3597e31ec345f8f6bc5e7e31e7d59f8c25f5a7e30d7d49f8c2df5c7e3162f51f8c79bd87e30c5f41f8c5b7dfbe31dc35ef8c208d1be1ddf1b31aa77c6aa5aedf1844fab7c71f22cdf186ba8307b1be31ea17af8d35356be366356af8c334d2be316d372f8c7b4d4be31f9362f8c594d0be309537cf8c5e4d73e30a336cf8c7dcd33e31f4b74f8c5bcd53e317cb64f8c227d13e3d1f178f8c290d63e36c5b06a1747c62f0a91f18bffb87c63ffea1f18befb07c6c6c281f18549bfbc78262bef18ae2b7bc63d8a9ef1846cbbbc62c1eaef1988bb3bc739228ef1864ebdbc6149eb6f185c1b5bc6158696f18583b9bc63e0ea6f18415b1bc62c5686f1843dbebc6119abaf1da8883333b5e3b2f14d78c7a85d5e3363f5578e058595e334ff4578df2ade5e3565374786cbc63d4290f0e978c200525e30acd7178c5f1545e31fc56178c209505e309017e78c5c0579e3092f6e78de0b539e3ad911a7f7b3c73ee2acf1fa78b33c63eae8cf1d918afdc3e9e395b15a78efdc5a9e30bd74a78c5785c9e3dca15278dec3589e3ff714278e0585f1e37cab5c78d594db1e3c8914c78c2445d1e30cd35478c7b4d91e31f934478c254de1e30db35878c2b2da1e316f37f28643c66c7ee0f1a6a6a83c663aec0f19de5a03c6d46e7cd4ffb8d6a3457cdbf71c31885e13bee31775044f67dc74da2e750f7b8c5a555ee3c97167b8c57551ee3db717bb8e96c56ee387716bb8c7d5d2ee317d773b8c575d4ee3175763b8d63b5db6187718bc2bedc63d92bb71867abe8c3b6e308014db8c2b35d6e30cc955b8ecdc596e317c545b8c7f15e6e31ea153486cdc63d42d3719b1fa4dc6eb1ae371adc5a8dc63cfac3718fbba0dc62c5efd718f37af5c618bedd718b6fa75c61222ed718669ab5c62da6cd718fc9a35c62ca6f5718bc9ad5c72ae2d571b3b6b6b432ae3178572b8c57154ae31ec562b8c227d0ae30d757cb8da55572e3087b6cb8df0b532e3162b74b8c327552e379ad362d725c62f0a8971dd38bc5c611b2b171d2d8b45c6196291718664b85c7cce2a1718f50b05c7dce28171860fbf9c62c1ebe718488b79c6b9429e718afc9b043dce3363f5738fd9c59ce30bf74738fc444aca5f671e038ad9c6aca6d671b16ea59c6f956e5d0f338c20054ce30acd6338c5f150ce31fc57d38de0b54d21ba718400b69c62f0a9a718566ba9c744e2aa718fe2b29c6165e8a71c938bc9c63eaeb2718f64b49c76462fa30c938c2685c4e3758d217c689c6159ac2718f61a09c708e2fc7184e6af1c63b86dc71860fa71c728e2ec718664ab1c61a4acc7184d0a31c61222f471b608ad1c7fba2d4718afc9728328e317857238c2f5d48e31ec96238e56c5f461) (ReplayFast.packedGroup 6 0x8da98bffbd6a7ed52b5a98416b56a6185a95a98f3eb96a6174ea5a98fd3b16a62f2e85a9842bbe6a63eeeb9a98b17b66a618be99a98aefba6a7e352a9a9843ab26a71d9289a9d65482f5be353178558d4e86a5a3530bd748d4c7b25c353df716654686a61962c1a9c764a06a6ec22fea98f50afaa6113edea986baa7aa6183eeea9846aabaa61a4acea9bac6a3aa62f3a1ee4fb54c20056d530acd6b54c5ffd2d53b4a97354c5f154d531fc56354c571d0d530bc77d54c779d755317e76d54c22dd35530d4f7554c2abd5553086f6554c59bd1553a2a97954e4aa5655308d56954c26854d2192a9d918a72a3c55316f54e5468aa610eac2a9ce54a0aa61962fca98664af2a6f05adca9846abae43395317857654c7d5d59531ec96654efdc51953559b7a54c5d550c21b4a98400b52a6159a94a98bffb92a76e52a4a98ee4b12a6179284a984a3be2a6168eb8a98f33b62a61ace98a986bbba2a71152a8a98baab22a619aabae0c454e42a5e1531e575854ee0c57ee1d0a9a846877c321530cc97054c2355415309a16054ce5cd3e5180a9d098859f3fe531f555f94c7a85be534d4d4f94c7a8411d1ef298bffabca614e6cf2984a5a3ca62d32f729f368826636e5308016b94c31c52e5317ff7394e3f254e531fa16394c21850e530a617d94c291d76530d476d94c5b1d36531dc77594c349d56530aa76594c269d165317a77994c3405665309716994c5dc52653ca297194c2355465399296194c319d0653ed297e94c21d57a5316f56e94f80a53a5309a10f237b4a62f0aad2986d0b34a6d89a8d298569bd4a618a6b5298f05b54a7f25295298fe3b94a75f92a5298f23b14a63d9285298b3c968dbf2532ce75c94cdd9db2536a231a6f664a7bc52e929e914aa4a61b42c929b626a24a619a6f1298b69ac4a63f26d1298b29a44a62f3ae1298f79a84a61716c1298b59a04a617e6fe298b74af8a610d2293eef14c36853c536c4d7714c334d5c531f936714c2e2d1c532b5f7b14c2b356c536c4d6b14c334d2c5316d37314d16554c531f936314c594d0c531ef37d14c2b2d74530bf36d14c7d2d34533fcf7514c5b955453435505a1728a62eaa8a29b345bc8a75f92b229aa26ab0a3a4531fff4914c31d5c453bc295114db135845317654114c2395f853bb9137c66f0a619a6dc298569a70a63f26ec2986299813358530da16614db135185356537a14f80a568530cd36a14c2b4d285316d37214c7e4d48530c536214c594d08530d0b7c14c262d70530b8b6c14c782d30531e4b7414c5acd50530a8b6414ceafd10531ee97814c7ffd605346f56814c25d520530b653d08780a6d89aa0298669b00a62da680298fc9bff262ca6bfc985c5b7f262d669fc985f9bbf26757e83c8d7e4c33259f9309a1287663f261002f7c98638adf262ffed7c9f764a5f261a22e7c98588a9f262e22c7c98b23a1f2612cefbc98f73aef2617cedbc9858ba6f262d2eebc986cbaaf263f2ecbc9c0e4a2f271b92f3c98baaacf2619aad3c9a819a4f27db92e3c98664a8f261342c3c9e0e482ac307930acd7ee4c5b957b931ee56ee4d3d753b936bad05167b7262f0aadc98533b37263d928610c6e4e8725eb930cb15ae4c3325ab9309a14ae4c2ac5cb930bd352e4c20cd8b931f9342e4c254df3930b8b5ce4c7acdb393e1c94ce4c295dd39369e554e4ceafd93935a3744e4c5e15e393087958e4c29e5a3930ae748e4db86c11cde1c98f3aaf8c34393bf710533707266c6634fec0e4c21d5fd9308d55f64d4d4dbd9309a14f64e38c4d6d9eec9cb64abb261962cec9fb64a3b2611aaa848fb64c21d56d9376116b64c2355609196c9d364b9b2610ea95b0d364c2355b191c6c98bffa1b263ffefac98f2faeb2612bedac986afa6b2616beeac98bafaab263e4ecac98453a2b26112ef2c9864bacb2618eed2c9853ba4b262b9ee2c98ee7a8b26135ec2c986d7a0b262d3efcc98f4faf3261b42dcc98566a7326c47aecc98522ab3269ac2ccc9cd24a33261466f4c98f19ad326aca6d4c98fc9a53262ca6e4c98659a93262f66c4c98fc5a13266a1ef8c9b91eae32663ae5c86ec64c7ffd3193aa497464e8d255193e0c96464c2d7d11937b0d7864ceafd61930da16864d88f521931f492c7d783262f0aa0c98bffb03279e9280c98aefbfd26172ebf498eebb7d262dde9f498f64bbd27cc22af49bb4d952b39e930a7147a4c5e15ee930b935ba4f1d25ae931ff14ba4c265dce930c5753a4d3a2d1691c7498bc2a1d27a692fb49cda4aed263d92db49e388bcd23369315d775a4c5d5d569308d765a4c33551693a5b176d87cd262f0ab3498f64bac43a69317d749a4c27bdc6930cd55fb868d262d2ac349fea4a0d263cfa5fd6fea4c5e157a931fff6ea4fe5253a9354ad76a4e65255a930b9366a4c2d7d1a937b0d7aa4ea5256a934d616aa4c28cd2a931e3372a4c7e4d4a93165362a4c32cd0a930a533c4d7e5273c92b949a89bb6527d2929949a51ba9443d293c94954a4d28dd7921c949f8a4a25262c5e7fd6f8a4c5e156293914968a4c7b25bc919149e0a4b85275562a149bd86be1238293de4940a4dff5dfc9308575f24c317d0c21de4985eb9ff5b3c9317497724d35855c931e336724c594d1c930a537b24f59256c9351374b247592657cea510cb24c7ffdcc937fd75324c215d8c93162f4324c317df4930b5f5d24c2f5db4938611555866926e5baea49864e9737354930a716524c5e15149317ff7924c7ffd64930c096924c229d24931ea77124c369d44931fa76124c219d04930b937e24dec35789394496e24d358538930a337624c78cd58931f936624c594d18930cb37a24c294d68932be76a24df35591219449fc24b9126104ea449866ab11274b62844986d0ab343f093d8495c24d28dd55e1d84998eba61262bc2e849ffb898b7350930cb16424c33251093df897824c290da091b0498f3ab81c3a09309a14824c79d5c0936c5b5024dd635809316e54024c7b95ff1317255fc4ce36c8555df898538a7e262f0aef898566abe263d86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa199844bb066618ee81998ae7bfa66135ebe998b4fb54c3bd33c6c94f4cc31c5dd331785574cc7b0d9d33ec99474cf1065ed331ef55b4cc27d5ad330bf54b4cc249dcd330b27534cc345d8d331717434cc2eddf5331fb75d4cc273db5330caf4d4cc267dd533085f554cc2dc5953308f1454cc5b5de5331ec9594cf32a5a5330875494ce20c5c5330d25514cc23558533b031414cc3285f93316a15e4ccb005b9331f934e4cc582c2e29ec998400ab2662f0acc998ae2a32663d8af499846cad267fe32d499e84ca52673132e499c24ca92662d02c49985dbb24630933a5b17c4cc5d5571330cd56c4cf7b85d13198998f27bf063d133d1a1544cfc8659133099f444cc7e7de133176f584cc36849105d0998400a426618e2e0998f80a82661102c0998f78a026613e28e18ff8cc20057e33a5196f8ce96c53e331755778cc33555e3317bd678cf7b851e33d7197b8cc22056e330ca7435875c6786c29719dd8cb9c67da32a719e98cb1c66195e87198fcfbec661b42678add8cc79e5b6331ec74d8cc279dd6330b37558cc7b3d96330a2f458cc2d5de6331e2f598cc5bd59951d319f68ca4c67ca32e31985e3a8c662fcec319845ba0c661a9efd198557af4662cdedd198faba7467c552a7e0f68cc5a9d5a331e97668cc79dd1a331fcf7a8cc2e7d6a330adf6a8cc275d2a33969168f079467e562d8c8d28cc27258a330947428cc2d1df2330d675c8cc34ddb23317b74c8cc5dddd2331e57548ceda459951c919fe0ca24671c32f11984e4ac466128ed11985a3a44663ccee11986b3a84661a6ec1198bdba04662eeefe198f2baf8679952de19867aa78662f3aee19846aab8661b42ce19d56085adb1c3308017b0cc31c56c33a5b16b0cc5d552c330cd5730cf7b854c33f219630cc21850c330c617d0cc298574330ca76d0cc2e9d34330971750cc5dc55433668b650cc7d1d14330da13bc67c8662f3ab219c570b4867b1929219ea98b886617aea2198f77b08662eea821986d0b8883f8331e795e0cc2b1db8331ec74e0cc279dd8330937560cc2cdd98331ecf460cc2f3de8330c2f5a0cc28bda8330b574a0cc5bddc833cca9520cc3684d865c4198bc2a1067c4d2f8198f3cae066158ed8198f63a606613cee819859baa0663d9ec8198517a206616aef0198f64ac066fc6acca8e80cc32c520330cc9700cc7a85403317ff600cf7fa5003309a77ff4c365d7fd30d77528877fa610029fe98638bbfa62f0aafe98fffb3fa727d28fe98f80bdfa61102b7e98430b5fa63de297e984f8b9fa63e4ea7e98653b1fa6174e87e98408befa61726bbe9da54b6fa619a69be98b69bafa611b2abe98fc9b2fa62ca68be98fa3bcfa6aca6b3e985c5b4fa62d66e768c9f4c5e15c7d30acd51f4c7b0d87d31fff41f4fe7a5fbd30bcd5ef4c5f35bbd31fcd4ef4c248ddbd30d2356f4c2a5d9bd31e5f46f4c2e4debd3e2695af4c2365abd30c0f4af4c2355cbd3264752f4c24458bd33b9742f4cd16c622df9e98fffae7a713d2d9e985afa67a6112ee9e9863baa7a62b9ec9e984d79364b13d3080178f4c31c563d3178568f4c2b3523d30b9370f4ff5a543d3bae960f4c772503d30bc97f74c5f257dd31e676f74c24dd3dd31dcd7774f89a55dd308d96774c20dd1dd3ff297b74c23a56dd30cb36b74c2acd2dd31f937374c314d4dd30a336374fbca50dd31fb37d74c7b85a151bae98400b6ba62f0a9ae98566baba761d2aae985e2b2ba62f8a8ae98fe2bcba6178eb2e98ef3b4ba62fce92e9845bb8ba63c9ea2e986a7b0ba6155e82e98bd7bf3a614debce98b37b73a7c4d29ce98ae2bb3a63d8aace9846cb33a7e1d28ce984b7bd3a729d2b4e98497b53a619aae4e8ca74c7d54d075e4e9846aa93a74d22c4e9bac6a13a610eaf8e9853aae3a615cad8e99673a63a66ecee8e98597aa3a6193ac8e99e6fa23a6161a2bf6f874c2355f321b0e98400b43a618e290e98bc2b83a78ed2a0e98588b03a62e2280e98578bfda62f2ebf69f134b7da611b29f69a5abbbda62eceaf698558b3da617a68f698419bdda63f26b76984a9b5da6171697698f59b9da663aea769bbee85ba38ed34c2d43b4f6da5f6d3ee115db4d8d851d91db698566a6da63d86eb69eb64aada612facb6986bea2da63f4ef369842bacda71d92d369843aa4da706d2e3698baaa8da619aac369eef887bbb06d308d544047f5a618e2bd698bc2b75a63d869d698f7abb5a613eaad698efab35a617ea8d698593bd5a61a2eb5698b8bb55a6176e95698fdbb95a6139ea5698657b15a62d5e856986cfbe5a63f3eb969842fb65a62f869969c4b4ba5a611b2a969b76db25a6e8362302c4b4ff9a5e2d3087558b4c2355a2d3636d48b4db0cdc2d3816950b4c2fbd82d30d750f0f605a61a4a8fd0ff34ea9a57cd308d56f34fa9a53cd368337734c5dbd5cd32ce76734cdd9d1cd396697b34c297d6cd3678b6b34da88d015196698488b99a619a6a6698b69b19a63f2686698b29be9a62f26ba6985c5b69a617e69a6995af9f0b3d4d34b85229a6a9a611aaca698f3aa29a614eaf269852fac9a617ded269cf48a49a79f22176ef134c2b3544d31ec36134c5ffd04d3ada97e34c5f3578d31fcd6e34c597538d31e5d7634c257558d30d5d6634c329d18d316a77a34c2a5d68d31e976a34c79dd28d31fcf7234c7ebd48d30b9f6234c237d08d30adf7c34c2f0d70d30c236c34f76a530d30cb17434c332550d380696434c21d510d31ea17834c235560d31e756834e498520d30a757034c7b7d40d30cef6034e7a443fdd8069dbd4bfea63dbebfa98f50b7ea611aa9fa9bb08bbea724c2afa98677b3ea73d228fa98ff7bdea770120910dbd4c2355af530b1f4bd4c7a85cf53758d53d4ff6a58f531fef43d4c35d5f75360ed5dd4c7e4db75317934dd4e4985d7530cef55d4c335597532ce745d4cdd9de753091159d4c2b4da75316d349d4c314dc753165351d4c782d87537c2d41d4c327469bdfda98488af6a7aea216d2eed4c275d3b5338bb76d4e57459951ada98bc2b36a6159a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf998f93b7e66112e9f99863bbbe66135eaf998b4fa2e639f3317ff47ccf1e65ef33f5995bccc269daf330d974bccc35ddcf33086f53ccc5e7d5731c7998bffa1e663ffefb998ae7aee66105edb99e6cca6e67bb32eb9984acb406357338b9965ccc36854a218b998bc2bce663ffeb399e6ccb4e67bb329399846cb8e6612b2a3998f2fb0e6616be83998407bf6661b42bd99f4989594bbb3317854eccf3665db330b9356ccc25653d31cd99cccca36676b32f5998bacb40636b331fff6accc275d2b3316d772ccc795d4b330b5762ccc299d0b331e477cccc7b5d73331f576cccc5d652d9199998bc2ba6663ffea9998658b26662eb28999ef4cbc666a95ab19985c9b46663cbe919985afb86663e4e) (ReplayFast.packedGroup 0 0x381663ffea059e3ccb0167eb328059e7ccbfe67bb32)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 43 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 43 ||| pos 84) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 2 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 6 3 (by decide))⟩, ⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 7 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scStep1C 9 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 1 (by decide))⟩, ⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 43 ||| pos 84)) (b6 : f 6 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 17, 41, 47, 56, 65, 73, 77, 86, 168] := by
    by_contra hno
    have : (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 43 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 12 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168).testBit k = false
      have h12 : (2 ^ 12 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h12, h17, h41, h47, h56, h65, h73, h77, h86, h168]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b8 b20 b23 b28 b32 b36 b38 b43 b84
