import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12589a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x133836)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c6b8d3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x102dfe3fa)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12d82a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10de14426)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x101dfc260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x109147) (leaf 0x11d88a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf45e1258)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b124a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd55a3246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1348b8)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1a625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114621440)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbdd742e6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10c611266)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x110197) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd45a1246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12620c09803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd0d9a244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10e615428)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x106a0b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x120810)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1622bc568ab)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be36c678cb)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xced96242)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10d613424)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc758723e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf95eb25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110619268)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61d439833) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x114e22442)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdb5af24a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1338b6)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c728e3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x122894)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda19416825)) (.fork (leaf 0x14227c4c821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1035ff260)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10e615266)) (leaf 0x3a43c86b0d41a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc8589310)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b8a7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c668cb)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xce595242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf4de2258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10d613266)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd5da4246)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x132834)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc6d8623e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfbdf03de)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c871) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd1d9c336)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10fe18268)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba56d236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2d452825) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xcd593242)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d80a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5a034)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x10616f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x134838)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e478881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120890)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da39452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb2362)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1358ba)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x110619430)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61dc39853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbc5712e0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12581a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d027cecf2d167d3e6e7968b3c9f333cb459d4f979e5a2ce2799cf3316453e567998b209f273ccc58f4f919e662c727c7cf3316353e367a88b129f173cec55d4f899e762ae27c3cf3b156d3e1679d8ab49f073d1c54c4f419e822a227c0cf41150d3d0e7a18a7a9e6f3d0c53c4f4b94d63d2c79b8a5c9eff3d2c52c4f7d927e1d1a7bdc93f0a453de649e82469eef24f402d4f75906a283441c4f73928602441a780ea9ee3218c4194f6f8c6627543184f6d8b8218c27b5c6370b6217ea7b4c5950b2e25827b3c94f0e4e230c44b4f658e4e230c3a94f639e2614143e584fc9ec303bc4a14f5f989a1d146274f5d985e3c5c6184f5b964a16e45934f598d3e1a8435186a51e1e1f043e189609c2f250c0758e1701e13d5e03e80789eab2a445498f538a1a251a757c521012a2522799cb171e2a2c62796cb35166e3cbe2e685cf129205044a84f3d964a26545934f3996a22d4c79ac1610bc62512798cb431e3a2d1279fc5470176252a7a7cb0316022b544c78ad69d5b2bac06c8aec9ea33d4457e8aeb15da3d147a88f491e762bf47568aab15762b347a88f3b1e8e2bf47568aff15c62b9456a8ad715922ae47a78aa89e8b2afc4c68ac09d5b2bb45758aa1130a2a8a7a8cf511d5a3cec55e8f49155e3d1454f8f41151e3cfc7988f351e723cf47978f2d1bd2379c50f4f2d9e5a28b2797cf2f14753cf679e8a449e733ce45294f359e6a298a798cf3114e53cfe79f8a809d5b3cec7a48f471e823d0c5688ad3157e2b0455d8aab155a2a845518a9b151229ec7568f371e66296c52e8a5714963abc5244ead94d6299453380dd1d593d4679d8f491e8e2b9c5748ad515ae3d345668abb155a3d3e54c8a9112fe2a4a7a6cad715aa2afc4c58ac09e973d2c5238f1114913d2e7998a4a9d5b15cc4a14f3b95623c6c5594f499e8e3d1454e4f479e8e3d2479d8f371e6629b45378a6714b6297452b8a4b1d5a29227a4cf4314f93d1e7a08a8a9e8b3d147a18f3f14fd3d167a08a8c9e8729d478c8a769e832a0c7898a849e7f3cc479d8a709e633cd47988a609e6b3ce479a8a509e733cf479c8a429e7b3cf479f8de71bca287279fcf2d14553cf67978a389e773cc479b8a5e9e633cd47988a4e9e6b3ce479a8a409e733ce479d8de51bc6286a79dcf2d14513ce67978a369e6f3cc47998a4c9e633cd47988a3e9e6b3cd479b8de31bc2286279bcf2d144d3cd67978a349e673cc451e8f331e6a377c6ee8a149e6b3cb45114f339e5e28c2798cf311e6637846ef8a169e673cb45124f3194663cbe49e8a2e9e5b24e45104f2b8012272c0054f29801227240054f278012271c0054f25801227140054f23801226f40054f21801226ac0054f1f800a25c40034f1d800a25bc0034f1b800a25b40034f19800a25ac0034f17800225a40014f158002259c0014f13800225940014f118002258c0014f0f927e24ec4ae4f0d927a24e44ad4f0b927624fc4ac4f09927224f44ab4f07801624dc0044f05801624d40044f039262002a780c92d00153bfe48f800a9dfb1d440034efb8e9e001a77cc74d000d3bde3a580069deb1c640014ef38e2e000a778c71500053bbe389800a9ddb1c440054eeb8bb6001a774c5d9000d3b9e2eb80069dcb17540034ee38ba6001a770c5d1000d3b7e29b80069dbb14d40034edb8a66001a76cc531000d3b5e29780069dab14b40034ed38a56001a768c529000d3b3e29380069d9b13ec0014ecb89f2000a764c4f700053b1e27a80029d8b13cc0014ec389e2001a760c4ef000d3afe27680069d7b13ac0034ebb89d2001a75cc4e7000d3ade27280069d6b138c0034eb38976000a758c4b900053abe25b80029d5b12d40014eab800e12cc0024ea9800e12c40024ea7800e12bc0024ea5800e12b40024ea3800e12ac0024ea1800e12a40024e9f8006129c0004e9d800612940004e9b8006128c0004e99800612840004e978006127c0004e95800612740004e938012126c0054e91801212640054e8f892e0022746c49500113a2e24980089d1312440044e8788fe0022742c47d00113a0e23d80089d0311e40044e7f88ee002273ec435001139ee21980089cf310c40044e77885e002273ac42d001139ce1ae80089ce30d6c0044e6f86b20022736c255000939ae12980049cd309440024e67849e0012732c24d0009398e12580049cc308740004e5f8436000272ec2170011396e0a980049cb305440024e57829e001272ac14d0009394e0a580049ca305240024e4f828e0012726c1450009392e0a180049c93048c0004e4782420002722c11f0001390e08e80009c8302a40024e3f814e001271ec0a5000938ee05180049c7302840024e37813e001271ac09d000938ce04d80049c6302640024e2f812e0012716c077000138ae03a80009c5301cc0004e2780e20002712c06d0009388e03580049c4301a40024e1f80ce001270ec0650009386e03180049c3301840024e1780be001270ac0350001384e01980009c2300c40004e0f805e0002706c02d0001382e01580009c1300a40004e07804e0002702c0250001380e0028023000d38060028021000d37fe002801f000d37f6002801d000d37ee002801b000d37e60028019000d37de0008017000537d60008015000537ce0008013000537c60008011000537be000800f000537b6000800d0005) (ReplayFast.packedGroup 6 0x5da756c5cb0c513d36197881312993cee4a7836907fe0e5a7a4c3b512a1425e21090969e8f3c4425e4f51928e1a0c4f6867e9f1316bc33d4f8b8f961f247854f3392863d844c180f49e5b0c4c187895e9e63327c1568ca09e7b20dc5078832a1bf437c79e8f311e5a3e545998f331f163e247a88f471e923cec5898b01162a2afc7a68ead15822afc5818b0115222a4c05e855d12813ab654c8aad1d5a2b0455f8b0316022a8455180d70ae2250a756cabb15522ae45678ae31d5a2be27c4cf8915923e347a78ade9f173e347a78f8b15c62bec7a88b149e7b43445ae50df96e22dbc86f8b5f1e7a2d8286fcf95165e3e747d28f43a1a22d6a7cacf951e863d0457d90df1f162b927a1cb111e822bd45758aed161e2c0c4c88b009e83437c5708adf1e9a43867c38ac4a1bf3e1c7c48aca9f0f3e1c86f90e11e823d0c86e8f4aa1c33d5454b50dfa1922a9a86eca6509c2299a86dcc211e42308a86ccc5b1e3e317286bcc690ec631aa86ad0d5128634841a98d1ea1ab347c4398d20a1a7434c4a78d8511d2360a869cd8320e2361284cc9551b5a42646d54f839b963ca46e64f399ba63cac6ea4f8b9f122b3c7c590c91e922aaa7c4cf891e723d547c14f39a1922aa27aaca91128e2a4c7aa8fdf128143465a890d116a23ce44a585e916a543464a28b5302ca254a7afcc4f1ebe25441228c4ca19f074c4a450cd8b6e19ea865c9490b961bec34c50c995423abc55150c796022c0c2d2859f1e1d43164a682bd044a0bc2861c4c10ac9430678790bf9e363c3285ec36b04520e8285dc23d04c6087a85cc7290fd542de3928784a16b1a8c3508fcca1671a044a350b19ace0f746b450af9ace0f346b44ec38c5a3b8c7618f0ea15b42943599002a1571f844a650a98cf2251a853c1b112bd3b8e3148ee30c59429635b86bb1f99428e15c82b11e19428638485c50c51427e0458f0ca13b2f5c5ec86bf128d426e6778cf1207620944a6509988aa424c4a74e6586023994183509784860ec284ac5f712893cd679a85e912953b867708ee70c55424e4858946a123162c787508f8dc61b843738941128a012c067508d8ad62502845c13d03a542261e183c51e19421e1c0837f1e1142161fd840512bd3a163df87c51e1d3a1e78f8e871d0a095a767c9430b023b3c2bf50838fc62532840c893129d41fe47c8628a0fb16842d18960a0f7231446088bf11863c3c2cd859d12c141e66b388c71ad141de7e1830320eb20844138f0ea0e720ec4f3883ca0e3100c4a9506f82563fe2836c26907ed41ae4a783c502560e6a834c94f078a04ac1ce50679286023c05b80f0a0cb254411d83c3077626641da501d929204dc0f381d4a03f0afc80f4e0790ba21a44b04e0584760c84181506397ae07b45ec4e1d807200ec4a0894512aa387481189529c3b255401d89450072250470e906312a538764a18e1d1c0a381c7b0901d01e9408e24490230dd2252a831c48b0912252c2a286e90bbe1c1436a50618eb63c2a82fcdb308e636d282ec5cb12a1416e40b88151e1d41663578960a0af15842c350559f9a1dfa829cb8b17414146435883ea09f03cc4a1504d9296177c36d504b8fd62532824c74311f23fca823c5c50d2141161f1895ea08722dc50388baa08316b42d3503f9b2e3c946cc503d8eae20ea81dccef062e33c281ccd671ad223344678f0ea06f082c07a503581ea250a819cf0f0e4a1faa818c943130203ba757c0931d5e250a817ccc319ad409e6958f231a5940b66db902ca0031a6c4a4501d8076251401c8941203a40044398eaf01ce409c4aa895320471224245894b0a72177c7f650278abe15848139022a01f403c6e0502da01e36fa80cd019129940ae46088bf12c140a645c8950a04f27442c2502184664082812c6a10d35408e2af85610b054086397894ea03f114c2245001a03a00ec01c8941007a251442690010dda251a80ec9831285406e32e85a6a013246c804501985da26b417750178c7218f44b050139e4a404a80acd67078e35a2809c3f9077e103421b50118f4a27543d1500f9b763c9c6de500d909a401a805c7650eda1e7a804c5cb0d2140068008940a00f14ec802c86b106d400e3d587ad12c140062b289dd0ac53ffe3a289509ffb25142fa89f50be53fee39d879a9ff30e6c4d6839c9fef2f5c0f18bd89feb04fc20c818c9fe71e74504879a9fe325043748fe69f8b3f144a64fef876e26c41dc4fed8e021b527f5cf2709013fa622489549fcf250442685450ac93f961b083f69fc7097412c8f089fc33c3c7e687350f453f7e040850f12993f764a78397073e39541e18f0c9f7f09847df4fdb827e0ec27ecc5c70c513f5e18a83111e193f567ea895f035606443154fd5832a06c43154fd38626118c1824fd18d623f327e7c79f140e1e8a7e6c7af0f523c3a7e5c4cb0f5e1e027e4c56912813f1e42d886512c13f0e4068fc29f8b3bec3f38fc390223c3a7e0c56d12813efe12f8f089f7b18cc4f8862c9f77143c285894101aa3ee607b80f91e193ede16682cb1e113bee4a687e31df61f9a7dac941067a01f40664fb3858e0b147844f718f8e3dc27d8c29f05423c327d7cddb1bd53d767ae8c3a9f5b3d7461c4fab9eba30da7d4cf5d18693e9e7ae8c329e633cc45a74fa59e622d327d1cf3116953e867988b489f3f3cc45a34f2d9e5a)) (q (ReplayFast.packedGroup 6 0x409e8138d30a45b3374915ccc9245332e4913cca3221732347afd0d718f13e466258f909f3331247cc4f9b988e3e6a86ccc431f45435e7d390d721b231047af8c50a1b3436462f50d7a1ae31b27aecc111eb93eb66078fac9f5730347d550db98123ea27d3d2251f4e436c603910b182d436e86d8c24a44b2fc4911cbdb24432f1490fcbaf243b2e7c90dcb891f1f2dd47cbd0d116c53e7e58390c8a1a3434c8688f9f1f2e2ca45828f8ea1a343445aa50d395de3e0e5618ad89f0b295c7c24f3994aa3e127d7cfaf1e723e0c6e84f399e7237627d7cfaf21a63e0c6e750d39e72375a81fd03f1b2a434c6c5503fa07e367a86ed0dd1b26434c6c450dda07e36727bfcf7f1b22434c6c34f7fa07e366a79bcf3721aa34a279bd0271a693e067c090d51a4d3e068138d329eab3d5486a8d229eab409c6974f919f223d547af8c589eab43646334f91a1ae31d27cccf991f223d7c62b4f91a1b231927ccd0d718e53e6e7cd8f991ebe31527ccd0d918c53e6e86b8c709f473e8c7cd8f5f18a53e6e86c8c609f47435c6374f5d9eba3e8c8858c1e9f47436c6164fad9f5a3e8c8858c1c9f47436c6154fab9f563e8c8858c1a9f47436c6144fa99f523e8c8858c189f47436c6134fa19f423e8c7c98b2d1f353e868688b58a19343247d08f991f222caa864d0d116ad3e167c290c91eaa3e0479b8f7f21b948662dd8946a42f0de44a8836f10f6253a90acd8d21ee363a909c87306a6250a908cf1502ce04e4092510599de33c484d9104a41f3c5c3af873d0e3542e64a68819217148364a5870121f543d64a8846921e942ee78b90baa4173c541b381290249482678980ad011a01e283fc05509c241fa80fc955134e407a83dd01f12a9410678a9040a0df253c1e2906ea0fb22fc460907d20f5481e78b822706ca087a7b5cf6b128948164a483a9075a074a901d0e304213d9678f8f64a40319140d38b031602164c2c6910f022225028ffc30713620c227b1c5570cbe3d8a717ce3b1c5e0c128fece311c7e0c128fdc30b13060c128fcc83513ca20f28fbc9470d0627643404f2b8e1e3cac47e8871126540c6818904e9ff33fe44a751f59e3602aa8f9c3b112a147c634c8948a3df1a544a451ed8cfe251a8f5c67d128d47a63418946a3cf1a5c4a451e58d2625228f1c5fd12894786174894ca3bf3c5c38d51dd9e4a23fa8edc895129d476645a8950a3af3c9c49051d59e3e1d4a8e9c8b312a147460688940a39f15944a051cd8ace25028e5c6d712954726369894aa38f1fa44a651c58fca25328e1cf17043d3dee7578f7aa3831f9c4a651bf9e4621d28dec397129d46ee78a8124a3730b9c4a651b785d625328dac2ed129946ce178894ca3633c8c1af51af85de25328d6cf1d0bb946ae7898078a353032c4a051a781aa25028d2c0cd1281468e0678940a343034c4a0519f9e2200da8cecf1f04ad466e1cf894ea3330e544a751978736253a8cac399129d464e1ce894ea3230ecc4a8518f877625428c6c3b912a1462e1db8950a3133c740aa51879e4a10da8c2c17d1289460e0bb8944a3033c64037517f82e625128bec179128945ee0bd8944a2f30fdc4a951779e2a169a8bac1d7129145ce0ec8948a2e307544a4516f9e4208628b6c1db129145ae44b894ea2d322644a751678bf225128b2c5fb1289458e2fa8944a2c3226c4a7515f9e5224ba8aecf2b1265456e36c894aa2b319ec4a351579122253a8aac0ed1285454e0758942a2a3160c4a1514f9e2613f28a6c57f1285452e36d894aa29316044a151458daa252a8a3c6d1129543861e483cf12bd3d164a788e721264202890c04d09a225127c9cf9322422c2c5868b0316023d3c7a2912116163d3c5808b03161a16344a18aed15e22b6c8708abf1e7e2b027a2c94101fe250c5758af115b643847a0cabf0aaa2b02890d1211e822bb45758f451e822bac8a39121228a438456e8ac31f0a43247aa8f811e6e43747bf8a5512ee295a8a3cf4115d644844a08ad715b645148704f4595aa2b6c7a290e0a28b2afc0598ac0a28733bc82d8cf0a283252c36989f90dad44fe0ba8944a27b21242a28f74a277098c1338f08a27325442378951027e425a89bc0b9016a3c2289ac833141620e287cc95307ee249c4d990f8a267250c105805501d544c65c2863f170d44be43587570f453fd61b68f089c4b389470d8ff4a25b03c44a1512b9e221d6426e84bca25318dc7b651279036208c4b0512592a626cc1fb50dda1ba29a27a0cf4115e9426684c8db0a24742646d751219e822bda7aacf55152943268648aa4a23f2524048820b219d44764a6872b10ae1f8a88dc9470a12251c351867ea233327c1518ca0a22f2f5c3538bd8a22b33bc4098cf0a227438c1a9857d01d944463c2878311ce133c4a2804d1281443e32681af1e1e443678f8f0ca21730548718c12a2132f945f38bd717b22f2c4d48bc2a20f327c3d88ca0a20b20744b051038d222522880cfb708720c0287fc941019a262406550fd8e021b4287dc5510da143e63b18832a1ef23ec20d8950a1eb090c1dd50f3827e0ee285bcfcd216e3c3a878c13d0df62522877c80f10162582876c50b0a1e43ae4a080d512ea0342874c94f0462114c1cb50e788de433a872c4c50ef9438e382894b040a08244a4870d12853d2e0de81bb1e113e364a283fb0362) (ReplayFast.packedGroup 6 0x254409a83c51fdd4dee22b8feaa6f3333c864cce319ed3d3e4a391eb13d247b27cecf9d1e9e43229bbc07f25394dd679c91211f094dce63f8c92a6e32e143288b86a6df359c46d8d68a6db253403f831520314dae5c28197170d4da6677832719e14d9e4a28f0d253a01148c2536588de090c18089bb06194d8e6a48d5aa6c3250c04891529d6f3ab42e58eb6a6bf2e143268b86a6bb2eb45da535ba09e39947dc535981f2250a83accef20ea33c29abcedf1dae470276cd04b1db2420a9aac95122e246341e09089077e07844af5353810e47d29a8c79f140a1e829a7cb850c8a2e1a9a6cc3d204230fa9a5cf171e114a4e68992931a294d2661e872d187d4ca61e09328a68f2f5c35c8bd8a68b3ee48d14eb79d6e18c299ac69f26694d0e4e78782a683137c4a1533f8b6a23148ab52f792921a8497b4eef9dde3c044b0533d9fbe142c8d2533b96062c0408881171e194ce68bb8f0aa66f14247e653358d4a2582999cce719f54cc603d91aaa65f39dc4af532d9f9a3c3c39a87a4a6571c9c3c04f4d9e9a3c32994c3bf12bd4c9e39a9010a64b1a8c787531da63a2542991cbb517954c863bf8a010f014c7e26f9048a63b0efc209918ca6371a8c28b91e6a633250c43789430a3e137c8a653178a02453a98ac4bf1e8d4c4e4a485bf0d4247c2819c72b1d7b1df475e87849f8b25347e28fc30a1240ca988c4c90b164232987c94d0e562424841530d899a239c3be530b8a36453a984c94110aa1334983c9410a161bb48e75305929211bc09f911ea533243494c894ca59b253428492cca6073b0475e91cca603456476b90b2a593253c95b92c8a5af3f3c96b52bda57a252297fd2e3060144764a6890922394136370904ca5fb2114428902aa5f745d44cb9172a5f33c2c9738f46a5ef170c8f852f5848a201418052f38dc2177c36e5185928a460c4c99184a5e32534117831123654a467e686ad25214bbe2f7815f228d4bb68a389f723954bae47c8eaca5d3130c7a352e78bda17ac78552e582ba3c22971ceaf01224532970c94f12c240ac46f916aa5bf1be4383902aa5bb3b3c8a48ec1256d410e82189509d871e6c3cf8ef71d854b6e2f385e51e154b662628f46a5af254409f846f22721e8c3cf8245084647ca96acf1d1fad4b4e4a6850512124b32968c55112821b8c2c48507109a3f22967c94f12121cac8ed50418bca4102966c94d0e564a32812c9490b864092965cf0f1f9a1cdc3d252c9929e45848b487270b6a3c3a963c843109640aa962d0b51f9a4b0e2da91eaa58321dc43c8f0aa57f1c848ef52bd8a2a1a8c95dd00113e6479a907c71f241d4ad643b92b4a57306640cf8fd6a56f230c4628f0e9ea73d4c4a052b58e46483a7fac36b1fe94ace4a692a7253a01fc80c52b1844a470a957c24123854ab60dc81b71e114aae11491c2a5531be436f91caa54f063c0c98fd6a54b07dc0fe91caa54704e48dd52a186fa0dec784529fa2fe267489f529d831e064c786529b8eee1de48405299a12611644a75297928a01240c9917ca52b01040b4919ea5270d0442b894ca523400c3548fcca51f33ec67e903b19c63314667528d929a211c841528b9296177c370915aa513252c2f68559228d4a1e4a883c108c2463a942c941234e25f48d1528387fe096c8bc528192a211bc09e91f2a4ff01fc8e8527d9a8e357293dcd471ab13d5669d8d171ea949e66798d04a4ef332c67252759996337a939cca5197549c686b8c8ea4df31ec64750d998f6325286dd0db21b149b65ee8bf2a4d72f745fc521da4362f1a912cbb1178d3e9e5d88bcc9f1f3e3c5d050d1a1a22df27d1cb6516f93ea68688b76a4532d945bb522da45648b467a522ba44e48ac6705227a44e48a46665227a216489c65e510b9ebe442c6534f5fa1ae3d7c64850d7a1ae3ea47d18fa71889435e86b8c7c9f53488c7d492251815488e910922317e9488690f922117bd487e90d921f1791486e90d921d1765486e7c7921b17453e3e7cb8f8f171949a66fd8dfd1e32250c7dc8053209e0a040374f97a1a23e5c5bc4f579e2637cc7d98f56a1a33e7c8688b66a1830ae43db87b905624302887c645034e443a933c94b0bda1c042a686d0a03717ac43c8f150b8e16bc80d4f298dde3ca442988ed120e24ba932c92b0a49498e49486c2a13308541094f8386ae0922869c35700b93e1e23a81c09f3b3e747c350c99f3a2bc486490d316113e7e7ce8f9f1f062bca81fd03f213148be9179098a46740fc9195261a45e48ca92fcd651ae949766b18d74a4b735946b952599ac635ca92bcd411aa549566a08d50a4a7343c79b525199da3402927cceb1a0149366768cfea49733ac67f524999863362923cc9b1961491664e8cb0a487327465952419f22321a7aecbff1eb948fe6008f5ca47b2f545f4523b97a62fa291ccbd517d53e565d48bbca1bf437c5cc4f93a1be2e5a7c3caf11f3d3e767ce8f87158d3e765618adc9f5f370c7d74fa59b86371a91bd23717013d0e91b8b7ea1bf48dc86f8b829f433e845b45237a46e3d0c7d28f9d1f263e5459852379f422db291acfa116d53ebe6e28faea01f36e480750999b524262919cda72131448e6d29122a463368c891503f9b0240fa917cd7f207d43766be90dca1ab35ec86e4f7f9af23dfa79bcd1d1e6d3e0668d8f80a04f346481390d51a49))) (q (q (ReplayFast.packedGroup 6 0x2f2aa4dc9410dda526aa52c375255d528e112827aa94313742f084c11e8d527e1e9895ea93b1784895549b9282213426691cca933212441a5497929211bc8454fed9fda252a822cd671ad242c4822549597ae4fd45ec4feb864a3faaa49d48f250952460d481ad12bd50b6a1685b9128946ae04791aaa91f02b40578f08a8af0f1c1f289511e1a2334a2b548d9a16357c7c0948ba80a3532a44c24323f5521e0489472a90b1b94471915ea507107c941548392a210648f9548192a210648c6547f87aa231c4a8547d8ab2155c785547b929a08bc8db5153a2a626248aa5479909e211c8da546392961564a315219929e48648ab54779ffe47eaa3ac75f23be1cec39f91faa8e70c1c4d78304a8e31d7c92951b7929a46cc4be91b69e473c8c4b054639d323a54a31894aa8df0244183546d80a640c2a35c091128551a637189469ea71b8c28591ce9fbf3f7c7a9545f928a101ca2f5467a7723c64786543fa87e252aa32c0531e19518e37092db2391518678c83211e19517e025913ea8bb014c827545b827647caa2cc0511e19515e78c8f0ea8ab39547a454538e82477aa28c8632091513e2ad935927dd51362a2884d1069512e3ad92bea89306a40d68f2ca887438c37d94431291511e2ef8feca88b213c42391e0a87b50f44a554438122433aa1dc6e30ab64d64a1d54418bbe45927f8c941099a3fc2a1fc6fb25114d662a2855126b22502a1ec6fb251550ee4a086e10dce251402291a2a8732514a16917ca86f1b843739182a86b02448aa5433826205748dd543182560f141d0542f9ec238c48a9542d825a48644a7542ba846385c7328f0ca85302cc2aa8942a84f441c6544efd8f0a3af477e8f0ea84b152c98550dfa1be06d44a45423928603dc044912c9c6f469471b91a2a8432e145c381a7035e3c32a0fc34f283b024418050918b124242728d13f1ca2460aa0dc757109a20daa0ccf2f0b963d22a0bc4df2291505607d80fd12bd504e15e8241256150467368f0ca81f0cdc1a0875720e53d567ce8f9f275e2baa9c9c8f91fb24e4c7f94f45929e1c847a251b9929a46e44db91e0a4a721ac2a888329fdb15447f6522f9e3a3c3a7c7d15b13ce452a7d4c53922954dd679c8b7312824dd456b8fa920a64f047c75215a42a48ba949d29324a54d369a692931ea93dfe90a8f7ea04f4a4c81352359e7248d286dd34921b5435e79c93491f0a435c64a4f9ba6923e6a910cf391f0a48845fc4f99a6923e62920d34924813d0e79c8f429f433ce47d050d19f0a3ce486852379e7248da913cf8526923ce49138cde9ebf3ce49a48f851ebd49c67c28f39269249c290ecf391f0a487290fcf391f0a487a915cf8526923ce4915510b9f0a3ce49a4910b197550367c28f391f51488e79c8f852445502e7c28f3924422fcaa04cf391f0a3e3a7cbcf391f0a3e5a7cfcf391f0a3e7a7cecf391f0a3e7290dcf391f0a486c5e64f959f263e52930d21524c140fe90a903ea467485491950dda42a437286ad21521a9495e9a69256a4ab4d3492a4f81a5263e0279bd2931a223cdaa03d34d1a7950169a68d3ea80714f42a08f0aa0431cb4810894ca803250407c8045234d4ffe09e91baa7fb09041804e1fa27e387c8bd50fda1fa252a9fdc13f22d94fe64cf9178a7ef44245d58bb4a7eb1af435c8f0ea7e7251c32a86a31ea14fc64a1834f225a3d8404780571e113ffe1228ffea7df46844b991d0a7db471450091c0a7d725148f189eb2129430664f90c119414e8e42493a2a7d3137c47c879aa7cf0c6c191895e9fbf3f7c4a353e5960616345805379929a331c81d9378a7c735bc6b890791aae356a9f0c6ed22c54f7e6b393b91ad14f767c28f391f2e44c482953db8eba211c41a53d992a6101c0ad9178a7af44649eacc9318ee31fa9e9d2151ac24dfc92f923321aa4f4680793cfa46240b49e451e5a3ca27ec88153cd8eaa1d6478550df8cb6251a9e3c8c707ae25429e5c6e1128d3e4e79c8f9327962dcc7ad93c721bd4f2e7a190de9eb74dac5af534d92a634dc90b8d389e732c9479c8b25164e4d347ad8946a69b04b44a24f39929e48645935215a42a254a7c2cf8526ea25042678f38a6934d249a6894ca5273454689929310b225029e4cdc91f5d4f1e7d09236a78b152c28c914ea78725448f98f491d1e4ca29e0d13116c14efe4a88243082e47ca9dec5bf0c8a18c29ddc94d0a12209c8554ecd9d9a3b2c8a65097a12e25429dcc8db11b23c3a8fec339067e257a978d36d25e23c32771c7a11dc63f32717ce2f23fa469a9dbceaf0a3e0c129dad21310ce0c2a9d9c23b27630c448fd53af960603fc58053ad80aa21ac4a153ab8a96153c785531ba63625229d4c057274f00fc8cf5151a2a23ad48a653119282162c2649311274b275c8e65311a62225029d1c50b21054e869cf89d72587251c35092c2a73f251c35085b521654e763a188bca73723a48384ffd928a239c2db8ffca0e341c44a7539984524e5a77cc77f1df21df2774d1591dd247b29cbc23f23854e56021919ea7271cf47854ee59dca18aa9c8d0891fdd4e3e0429330a71b16442c78960a6573f349958f0ea717396478653899f9a3c3c3938784a6874d0c3c25387a1ee1e7a9c2c2a71e193dae4a286370b623dac4e791e2a7070fe44af53818c6e3c3a9bfcd6f1ae240546aa8d5aa6fb) (ReplayFast.packedGroup 6 0x3d727afd2371ebd49c691b9270a21748dc885559d848640429a2c9411ca24d12acdc94d1e1a3f5c11591aea45f48bc7865387882e4e1aaccc2bd2b2f08d48e15595867a2532ac9c307060a484c7ff87a4ab2316f48bb8ee70c694dde8d991b504564ddaac7c44d08a254aaac6c951048643d472791f29d8721ac761558ba37656267db8fe8ab0f25040229284ab0b252c2f5920cab07254c1b99178ab03254c1b0957f880245e2abec13f077955ee1858e35060155e615d82c31ee94f266678ce924a253c492c9261201e4f24816923121aa35bc6af948b29fa33ec9479577a22a336a9aecbe52212445c9ae5321928e42d48fb50b79f9a42dc2659320aaeb51fc9e38f0ca42f485c4a9557389b25512ab8d3f5128d55be4a486fb29ba3c2c2e29000aadb2e143298b86a68f4d1c4a3556b993e1ee4650556997c62eac9125157a7360ffc8ab5467a78e519a98cd3190e12250aab3c76109ba1e6a8e9c95123a6284c8ec5565908e1d5c839504d8caa252c37d943d13ce41329c2cd55074e355aa2bcd671ad2233ca2b4f31993e32847989384a3c7478c4e79164aac746f4a16d42d128d5586423903caabf135c31d862c9f8f18e431e8fc6a8cf51fca33555d9c9e463aaadc94f1e760ffcaacce552335555ea8b9158aaab080c867548392a204fca41503d90c640f2aa9c08729d151564a8813728a9554636f86f722b53a1664f8e851941553e4a884211fb55536048834b0601552e4a489110d4a47ba91bcc052a2e300a92bd257246e55245bd5237a46e2e4aaa4cb85170e268c5b95547996e32d416187cd1299515e6b394571ad155162a092e8aa87253c2db872b2a83455c840ca13210154fe2859307239e2514371815f129554f62c985991e1d54ee4a586fb0bde451aa9cc48712a93f6e4a8846b1fb554de3ae9314aa6b058c9d4553392820cf402590fea2d3523c7ab51db929e476c5019168aa633abc7ff8807069e0c02a97c661128d54b62a4854d1e1554ae0ca819112bd54a64b086a5120647b28c8c9430696385a84bc951212e108412189bf2321549e5b08fa3128a2e3c5c8936b16e648a2a4ccf8b2931549615f94d329322532a91c70b10d2548648b915c9f371c7c7c591dea5bb33dc67c911519b649d286ecd6b21b948e60cd81a11fad475e48091d6a47b48f491c8bd717b22f3c5e189a917813b568e68ed5239d4b568a294c712a93bfe8408eff22d53d9ea8a91c8a6ab4d544a45093a592253c95b909313da24248b58f670e5e3c3c96a91b2a5bf250c96f92dca80b253c81589611202476a97fc46d25fd4b169628946a5274a4ca024f379e6e501292acf3724a93eae7d58f9a9e873d0c5c95257a46e2e52a02d40524ad547ea028d4e9f23409c6798d089f333e649a48f91191154767cc8c84a80f3e646415027a04e501a7c0cd0d1f01546e81d894d20ea192c3239104aa3350a42aa8942aa2f545c4a386f303fa2502a8bc9450de2251aa8ad4290aa6250aa7acea329e94f3e39993cea6a738049a95513928203e4a4791a0a5074a0c4a954bf859252fa7c7cf8f129550ce09394329f53252c3808fa8a75302bc9d453a1a742251a97ac47125e95446826894aa5534aa44a5520f8f92483a94ac26125294aae1b28241255543ce4a8846b21e53d5e6f68f56a9df0154a7754a986f652a2a09c25f06ea504aa12c7d12849428e3db90a30f7248baa4ec4c52939527e6b38d69215e527aa2bc3e728ad543e1b582bd045242ea9f6d3ed12994fe69fc8952aa1b196427f8511229d4bb6976894aa56b1f2495a4fa3a46a3e8a93fd27f1281542e2478952aa13250c043912ca9571964a55507da05641f43758fc8a3cb47944a4550786ea0ddc784550589921e0aa81d0872385540639589090fd953fe1b98950a9fb342c7c054fb89be18a2a7ad4f5129d53e62e286571e7d53de4a78409077e466aa7ad2b70b6a476a79fc5af22ed42a64a390a922b152ae28294aaa85350a479f8940a9e7250c8968979209d53c69499254a9df02bc0ac93a6a9db41e44a854eb9f2e5024829936b16e553a64a1912d12f640d2a73ccf729cb501c6839026a9c71ba4a6c54e1a9ba451aa6fc8d31ad14bee97d8948a70318ec9c054dd8cca198c78554db9c0237fc5818b01267604144a093e512854f8e4a78d431a92358492f9261201e4f24816923127c64352a67d4d31eea211ca6754d9a28a27fc8e454d7993e1ec465053cfa5821c748ef534d993e26d46505279a4f24d3293ecd4b1ac24f4c92f8d4324c249f48078d71279d534e3e694d2a9ab3cf4a69c2bf1299532e4a9840729954f3e86a93cea9a3252c8a291c921c627fc8b954cf857e2532a66d44d20c31d7483054cb8bde45e2a64c86b09be1e7aa63c48d124e252aa62c94310d64532a61c94b228e277c8ad51e7a3ce27bc8f75299a532251aa60c943040644b29f7d3ef128142a64fd90a8a97f0afc4a687cd227952f6994810f022a4222a5dc9491782445ca5ccbcb17c14f864a284cd27c152de04889a903b93d564a08ad71ea952d641e89e110654e8e9d1894ca0c7418c7fb895ea6a73ee49a954b3a3e6399c8c654b18b8223e431589f90c5d52be31b85bf0c6140268048948a95b1f3c3e88f0aa9571f4428e914ea9530b141128259272d529e07d80fd21c23ee29c1c3fd270544265f391091782)) (q (ReplayFast.packedGroup 6 0x38cc7209472ad4f484c19a9072ad4b4484025877cad4714fca4c53c58cb24f12b50ccef19e258fc192831d29215a7e0478300ad3b04e488f569bace235a2b4cc5c3118a16d435091acad2f414c5db4f799cca0c047ff8f78a9f71c04a7d5695a0a6489284fcfd7213d40b66778cf126d248ba891d12320595a4e6408c92a45f209c9175691a44a57a2b47cce32d1b32a4b108ccead172e145c394211e3658dab3cd48b1b4259e2b44cccf1a925a1e67194e6a13f0c2c1838237213d5a165fb8faaad07414c5db8bcaad030c2cabd9410acff08f4180567d99ce494494794f12cf753f492c948b2cf3357cb3bcd6f2ceb43549e85133812244cab39cb61128a33dc96e93692c7a49cca10926f2447488c86d567187ca0f9c78656338896409ca0a81ab1cba58cc7b0566f9ace4ee46b454199ffe5062b36c4d70c59588e6688ce325ba588c67b566b83f2460ab34c08929e54a5602a80af25293a36a968f0b09b63d1ab14d1ed23d6545cb1450ad84023d82951c1b72545429685290ac9d1f250c0488e8f1e663a34a0a50d7a1ae3c22b33cf1728f93a3e4a190311d1e454ab32c09122a53a3e7479414a33f01048cf553789a654dab31d52d2cc31c0487e89fd228949c69388f5f24e6597e88c8c76acbb381c41e565b8b6a2272b2cd26f24e5595e8a98942acab3ee481850cd928e2424866565397ae57e45ec56518e064572b23d02f2c8d593e35a8960ac9b252cae295b2a1571cac855564b921e2582a92c2c92a495926a0a8f32ac8f492ca78564396e6590a75dcebb1f9159162858f8992123e22b21d40d2c753f462858fd0ac8357e4786563fa6d23c34b1eccef064233c2b1dd05327823d0286ecd6f1ab643749e8546199de33c49b4946120e957ee09795faa3bf1c8c39e91dea9631914a5856398e46420ab1bc6450c9a3c3aa57cbd717c14ef69de94af22f558d678d8f0eac6713843164ee59dd63b929abcefb26ae3c3ab0ccfff0605387670e9618ac6349c4939562f99de0c74678562d90064022b15c8c911962582b14d42d22f5589e2a184c3239d409628c9024ac4b1e844e987a4a7471c8c9d15623a076331286bcfb7217548c6918902ca04f112c227895ea9d74a6448491bca79314ec433883aabb31cec8084f7789c23ddaafad5f52bb1417e82f93c89e8357d47a094eaa4fb417c93e5547aa8e57d47a09026a7c7417c9f153d3a0be4f4a9bacf412bea4dd29eed5f51e824f72939d54724e548deafa8f41246e435a910cf412bea4882924d547249140beaa3902ea1a33d048685227aa8e3d04afa9237244d49c67a095f524e148767a095f52439487e7a095f5243d48aeaa395f51e8248dc915540d9e825032911cf412bea488aa05cf412bea502aa04cf412bea50227cbcf411f2d3e767a08f9ca0a757d4829521babea3d0490d4f95abea3e527c9d5f51f262ea45df500fa0be403a816d05f20595886aa38cbeac3f57d45d3561dabea2e92b0dd54719813f4642a930ea2173d4488550ada15a3f448015619809e467ab0bd0df03664502b0ac1e322e14c963509324ac2704a48dd510ba3da47dc94c9562aa1307fc0809508a65f465c9978e7fa37a39fc8cb4f5fabea551c7a08f5f24e64d3488553d1a0be48cc9e853b9aaea3c6c9dc50f1a1e2510ab08c46f2905583e912926ba4d63eaab06c86b2ac9582e4a2804b128a04a4205913eac1309041825607928621aca0b56059cda580e72d8f0cac031464af84ec39d9e3b0aaffc72b2b8557f609895fb824e46ea9a6d34d1915417e82f95fb12a236cc48e8db4a0bf417c4a455fb9b6611c46da523997a2442295cd2b924723cb27e0cfc9139a3f02afcc6a703d62522951c129254557d65cd90df17394fde4a48bc3179e4fdaaaac94b228a5554afa55f782164552710ce211e19569e67b95a6abeb1c044a155f3a916357aaf8c75f0ec23c2aaf7c95506d257b64aa846d20f55556a219555228957ae4a782311e754b960b192e4abd349b486d55e7929e08c4229919aabcb011c13d55e38a861d84a5055e1a4ea49e2aefc7370f41577618489870615576e7eb82bf05e557667a09131128a5084a6d94eaabaf2f5c0f38bd8abab07ac5d58bd9176a52e2ae9c12b22f957467a0894315da4ebc7cb545b8a8a516aa14cf0b295a477a7aac46d223d3e7e7a08f9f1ea93d0655f8ac11e8250a44a1552f976e2f2cab450dfa1be54bc4a555cf89be21bc3d355cd908e3e2c8fc55cb90d61e9aaaac0912aa95726a038c96ab8f21344a055c58cba197c78551c5929a42ac50791c49f3f3e7c7ce93e515d9570e4a688472095516e3749144a5432544950824328b557064a1846f01220c0c4a18fff0476090c7dc95c10f4148be1908821245d5706270904eab7f44840258782ab7b137497455bb929e3c341178fdcab73250407c9586a83b11bca0e52e98a864ba2adbc24308de507aadac315011247faad9c94b0dc64502ad8c0912b4556be7d58be117ed428e64f90a3194156b6a8c884f06663dd2ad5c2bd1e1156a615f959eab4f53946a455a3ab460c02ad2d06f2b3d568e4db8302ab434de4a72559f9fae4ecc18380891e1948b609491bc9f0b138402b87a0a693478471d91b29e7304f49055027a46e409c79c93491f0a48b46844faba46e3eaa86dd23721b53eb691b8faca47f48dc91f4f5da46e) (q (ReplayFast.packedGroup 6 0x3e4c91e96c9247e491c7d396cf2d0a547464b8cad2c36336c66295c32e96587c80a943119ce51849278cfb29fa4a4c92c9261201e3ebc91890d51ade357ca8f94e519ee338c66796b519263204af49225243e2f045c28b8726be5d22ba5cb611f42495c5bd8f9f245258745dd894512864ebc5768f41176e2f448848f93247a5b2491f92471f4e5b3cb42951d192e32b4b0d8cc52b86587cb5e96b519263204af49225243e2f045c28b8726be069cba4c1af245e57028cec46919b62d844a2962324e649bcaf4921f170a2e1c0d396a1035e33dc6718ccf2b52331299ec469128225140258e51267a0afcadc959ea67b1cac98795c321da3eec99e80fb294e39cc11d82772339558ea72951f27c6405492d9261201e3ebc91890d51ade357c6ab92c12ac65d1e95a947cae8b33a467d5743812253ca924cb8503562e1a7ccd0d9220e5ad2ab4cc812db15c2e07b80fb01f25c2aae1c8472b86471e4ec91c6abab07e499451cf978625248e795d52ad15ae6b5c8b84aceb43a4a75928ca8cf359ca338d68ac6f2e14b1b8b86a4bf547c9f18d5f202a35bc92f9674a35b16d48d653cf8676409a9bbc94d067a4dda950cdf31bde4a828b4cdf31bea45a27cdc75b1d3e3e6a74dce951d353a7674c8e9d279d48fe91f8f989ebb3d747cc5241a47e49027d2cf5d2481403e8078fa4ac37586c9245741ac363352b0fd61b19a53d0e7a1961ea4af495cb0f4fad97fa3eb2b0ecb912c395cfe2388951123a11cc4a45555aaaa2522ac5d58b12a9598eb31894aac533d3cb145593a8e6564aa9fd53f12815cf62448954ae535ca44a5570fae1e252ab7ed6fd12995b1eb63894aad475a8c4a650fba1f6252ab30d6611295477e43b91deac4f589c4a04f559eaa2522b08d61112a156f63ae95bcaae717b4ab954f59d4e53d2a91c8fd2a45513e2a2944f12814d4e6ff9352ae77437c0df5711ae22252ab5bc7cb2d6d4a8e1b892a29fa33f444a64fc19f822502974c75d25d156661109598a09b41344a54fef9fde2542a19c37728655ce633188790b924102955c2bd2555588eb119378ac0b3904b025737a9164f8a86dc04501f2064c0289180ae435c8486d519987be0f847dc4e759cea39dc8cc894ea15b250ca0a90ad12bd5b7607d80fd282a5b7481383df23355cd64a486650a3a1bec804546d928603e4a36531589a64c52b7acb0316025bd499d4f61a1c63d82b15d62b1ad15cce4a088551ea6130cae24f899f12251aa05d40b21b55a6eb4d8d66acf753c467d967aae63077c8c4572f97da5a12b8ec94912361becb8e572d8df6195436e516da19e38cc8b6572b922a5942b94c6fb0caa451a7d5cbe124d55426a848942ad9f5b3ca975221a4423eaa7a9cf5312815c9e3d784d70f4d593e5eb8bd9213a593ab92d0531f4d5c8e4319566ae275394b8957219756502a83ed07d12815c7e4a4891b0a3e1c24b8ec5cb23c943268648f80ae3756e47eb5719831606247995717809e3c32b8ad17b12e645f2a93d5272c3958866559620ae273524a8f93d2ae2314e437e96c6a11f2504025908f234607dc8ad570f8a725982b86d29d28715c169949704ae1703f44a78363204e3f72b67d6f717c13a06b6b90629d133a24740895e9ce739ccb674f7d9ffe3df2b84c23b23f55c1e7e694c8ae0b409c8cd55d5a0a63c7caea9420ae072c0c0858b00a403414c9008b86ad672c0c58096b3267546561a7969ead471c9441095c2a337466c4a74e9b9d365a8a854d183287242a28cdd19b13264652b80c84110ba20f2b7fd4911e195bee4a180912cca1384b7d56fd8a12209c9f65083a532114c84156fb860250ac7ff8f1d1f9a1e82b6ec94f01f603f4b6e8fb8abb7576c03f8f0c9d6b400c3cf5529aa52251a75fcebf1d6a18aab7ccf1d1e615bde88b8bc2a4032d849008944adc35b8486d50bf9ace35a481c83e707ca42fab7acf1f2a795bce23683012de3253c221843b245a3eda8a9d15312855bbe2bb8f62accb59944a156ed97ae2f64b20c1e72c815bae56a894116c225144a18aeb27ca3d02951c1572545454e048820b22a5473e5e18be12ad2473ca4a56e987ca466a936d0db24da46965eb8bd9292a07ac0f3910cacef357c9e9925f1a92351483c96769c5338a48d256e799ce5394928928f1a9253c4b72d4fd29164f4a87dc6fd21f559ae0c8966aadc7547c6af55638b9245dc79f9562adc35a5493655f5a0be333c9478d671ad2338ca7e83e7119e522ca3095a727a542a6a8b90a8a333465c4e09198ad7f2b545b096bf20a63c7cafa51cfa6be414a75dcebb239d5b7e7ff95a2adbb04ac9975427a84e5882b6dc03f12815b6664996b4adaf2c0c08d8b00ac9359244a156d5aa2a07d48a356d399de33c4b68c31d2d9f0c944af51c1863a4702b66c18916e55b2e08994bca403414c7a0920117095a061d283a3078a5a02b64cbfb1f5955d66b395751ad15b1e32a86e3239548be193922ead8b4abc78456c3aa3e4f8a9fec4691e123edc9fe56c1971e5872b5fcad512822d844a290531e824d3c86356bd9a86336c673925129e2253c667928f19c653f46a1905f2916359c6b4936f27c60f5ca3094e6ad3f0b34b4f56bb81120c9c18156b9a21e2e1ab5bc50527895ad66549620ad673c74a9e56b192864d9c7dc9668ad5f211cb56d47d1ee95aae9149052ad53) (ReplayFast.packedGroup 6 0x4ef44a08847221210447ba95190aa2250cb6e9718adcf59f4a059568a213531c4a98487108e3dd45b08fa124ae25144a983ef07d25ab45d58bb9298e121c2448947129619549de8ad71f3e3e8c5b992292c3a2ed45e891091f2648f45f696c9247e5b9c4a885cb0df60fc44a08847222e35144a78d551b4235dc68190f707e654642a8894315da4ebc9ba8fa72d9e5a14a8e8f87298e3a2c4a9848707e20fcc1f483ef090612244a596e72d5a25144a38655277a25042a889430aae54644a885cb0df6211c4a790f7081e4ea4b6e92730912252c37d89470caa253c4a88487298e39ba939c34f2de242eca3a829b0eae5594827878d0f323abc044808f0c564bac8008f0925ce1a8c094871f221e56fc8be4f8799161d5c8839565192e491cb538863195a336cb0d8f871e2e1c7c39e927318ee3e0c9d384e120fe3e1436490b52642442c77093369f0725144a0804b12a612244a58551128654644a783ef07d20fcc1f896f11f0639e473d8e771cea09ec8c2919b0252032421e91ab1e113e0e4a2895307d2121c244894b2aca218cb788941108e1d5cb538551128654641f78947129e120c87b83f31d165b74212842908563e0c869909921d607e4b3a8943011e419c7bc846d240559d678481292cea4cbc7ef833b27dd43ae4a089450096582c87591831e12389c8278e191eed3e1e64584891296121c2ab85512a3225442e586fb128a0fbc1f489470caa35144a78d551b4235dc681848321ee0fcc74594c728fa4b9c78a8fd91f1e3adc31884e12a2e3e1c8588f8d2cfa012c8884f87928625442e5894b0df6251c32a894f2dba10948279031084e3abc0478f8723ca4004b9d891d0cea19cc992907b1df549ce5b08fa124ae2ee47cf8fa316e648a4b0e8bb517a244247c9923d2d9248fc923951d192e32b4b0d894518fe324cb5a97412cfa339c6b38d6924a24a3c1f288cd29e253f4b45948b243e4f4caf48d4924de53949399622a2234f54b5a547592860d3c236809120620a44180500990c65592737c5511286155ca8c834f1cde1c7c3ad883d10061fcc80495c32bda06dc0dc90d69cdf51f49738f151fb2435c2709027811e413ab6ed6dd129d5ab64a98487298e12244a3894b108e5b9c4a8901b256a5ab2ba6ce511f754ef64a585452b65558e0299180acfb5d04b3e56e79b42254c2448bed129635dc2438d0309060fbc87b83e907e63a2ca638b611f42251420c8417081a2dcc64586fb16f644f44a08ad7108e3e7c7ba92292a3215442ab961d12862bb49d78f41176e5b9c4a984891296121ca638417128a44f44a088471eea154457689430aae546456b841919162dcc2068da117da35dc681848321ee0fa41f98e8b128e242432a91170eae441cab2872b2d4e218c234956308762eac9de92e70d924ad488d939f1aae3f34adf974d261e5d2c7ef8391089650548d0913f03f2409c19d8e6f0f0a2214a3a53bd96c23e8492b8b7316f62b5c7cf92292c3a2eec4a28941275e3d045db8bd122123e4c91e8bed2d9248fc88392471f4e5b3cb42951d192e32b4b0d8cdb12961d5cb53872b222e195437d94c71f1e545c99e8c7718fe324cb5a9741233a339ca72924f251e53f4949951f27c60e44841913f277a1424888556392a6105c2438489129636844a3956510c611a466d886916c23e8492b841916e62deca63913d15ae3e7c914961d177625144a088471eea15444a193af15da3d045db8bd122123e4c91e8bed2d9248fc6459107248e1d5cb5397010e56445c32a89090aae546437d840d1aee340c24183ef21ee0fa41f98e8b2ac64b9c36492b51aae2eac88d939f1f4e3f34b6796852a3a325c656961b2e9240ec15f93b3249656d4a10921f2bd2320464996b52e82339c67d94fd252658cc484911b273e3f34234872b0eae25044a2933d03f2242415f833d1e5a0bcca3a94771fbe1e848ac8f510c06220c440869f22be4774a94563398ee1e148ce88dd11c6539499a951f23ee223c9f15563890e12244a5956510c6336c5b08fa124ae2deca63913d15ae3e7c914961d177625144a088471eea15444a193af15da3d045db8bd122123e4c91e8bed2d9248fc88392470eae5a9c88b86550aae1564a8c8da11a06120c7c7951717563e9cb6796852a3a325c656961b267a31dc63f8c932d6a5d04673924f251e53f48ce92932ac55b9e4a78d452e16251c5d58655222e3e9cb6796850eae441cab296a710c65b9c63b804b2c664b9c38f938521063f7c87691a103f24f3a9c2ce8b12a60fc41f983e921ee0fbc6bb8419081a105c64584891296121ca638945227a25044238f750aae120c37d95190aa2251c32a87572d4e55944318d0317da2dcc56b894315da4ebc4a78d451756445c5b08f411f422dec7cf92292c3a2edc7d396cf2d0a441cb738c772c664b9c38f8f170d9211a48cd91bd074a4e14a1681292d3e4c848fb8f090d423874ba482bf2d0158ce4a594c71f1e251c4a189412e16253c025908f286e0cecb199705233639740d4942321115b9e66d8b611f42495c5bd8f9f245258745dd89451e822edc5e891092d9254747c9923d247e325c9218cad2c3631fc64996b52e824674b735705ae0a253aba6c94105c60b94226941527dd44467e69110ae932d847d0925716f63e7c914961d177625144a193af15da3d045db8bd12212))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce2a3ac9490df61954a3a510b83723f7c9045175859245d2990d3f523d53e1628c914c9f07130c960531f90de4c7a939c74310de4fa2b7bd26b2dee48827c3c4df1d9d551626e9544a2eb0d2ca37519d83463c3277eced91dfa412ab7fc3212dfd5d2e43586fd257a5d2a828c55120a15d2e7e692cb223b13547e74f3f99ee3e02a80c8dd117e4582761c9430e0221ac7615673aa3a325ab0cccf91f015be6b7c8e84ab833edc9fe8e7183724822a00d51728015c1626b87a0a8eb25242df86a128e946ae7db91aaa1af421c86b506ba0064042996cfcd265a135c9a85569a0363c2ab17c6fb0bda13647565339a5ce4ce2b73c92510da548273dc9db2001512e960944b1e153a7674e8f0e9d13172c75b863127523c3aa37c46d28dd5a764a4846d036e5a728e0c655264a47dab79c74310c6406cb7954eb9f4e5b3a889d39f2586545c7ef90fe9fd74b9c7f58f0aa7e3545c0fb94aeade7559c7854feb89ba1bec7565027928602b48134e6f9ca23c32a74c2cf05aa0c1aa57c94b0caa1bec8a5560192865804a6251cfa39e52bab78c1f9250951d680089db26254f6ea5d9684aa7b2c0ca9e8b00a753190432189609ea7250442a84c31ea559164a3865d0dc65912b6ecf9d1f3e2bb456b8fa98dc63ea2a79cf9d245154be64b8e8b995a587ab56d32523d54ef60c390ceaad75ad4b10956b24de5254af456ff864e0c74b7f533da98e254c2438489128a0fbc1f4933d128e4ef44238b611f42495c7c98bab177248f46a2894f2d5a2f0c4a48bed129635dc681848321ee0fc47458da12a5e254c2438847298e53cc4a9840f298e121c244894507de0fa499e8947277a211c4a796ad1292252c24183f307e23a2cb6e93a927b6254c1f98945298e121c24483ef07d24cf44a393bd07e24ea47458483081e5b74b568949129654642a89475128a254c1f783e9267a5ab420f94c7090e12244a393bd129615444a48e8b0906103cb6e95190ab20fcc1f893a9082e2544423894f21ee11b4048834f2de253a481890e303fe0a44737830d2b8a204c7968feaa8eb5bc4a3a53db906a20e49ed875b24265714b7989450912531c24393db128e211c41a875b1296571441c93a910ce5bc440190bb1ec63c2c9738f15228e523c87193f0ade75bcc23680912de20a44a439113228e4b9c78985051ec6435c2bc81b7025259947f4907b29d607fc8e08e88a9e7250c3ab91f8aa5f322c89e8f750eae441c8048ad72a321544b538cdb1f3e250c57695d11f464ebcb0e8f4127ee54bcb649685247e54749238c97195a586ca798411081a39ec8588b731aaa2e14b7354f396c23e7c7d195d12c3a25145768943275e3d04a97968517564894048846d19b6322c6a2894f2dba413ca79912d09c22dcc0ff8f57198a587c673925129e258bc4a1809108da336c6458d45129e012cab4804b20d65c1419d827b056a39c4ae055699aaa55a419d827b056a39c4b0c87a0aad3418c82295e92ad158be63b8c7f19265ad4667928f19c653f4a4593d31a92539467b962f2ce555a6ab4967c9fd71c7cae153bd929625042a2944d277a1d6cb9956f3a7520244b79533dad5a25244a984891296121ca63933d12a2211c4a38feb106a20e49ed875b2426406c78585051ec64b4ca808eaf0fe211b415f8317060d3fae24491091295468663b8f989ce7140ca665293a5ce598299ecda12d5a2f0c4a4895309122fb44a58d77090e340c24183e907e63a2ca638b611f42495c7c989450832105c206846b16e6322c5bd913d12822b5c4238f9f1eea48a42a8961d12862bb45dd93f7275e4dd491e96c92a5e48fcb42951d192e490c3ab91072aca5a9c65688632c36336c04889472212355c99e81f917563d5c662961f19ce49449498953090e531c244894b082e44f44a289411d160fcc1f484831a0635dcb568949081a106464583f1108e3dd45f68bc316c23e845b98b7b15ae3e7c914961d0aa2250c9d78aed26ea54bcb4295650eae5a9c92b8bbb27ee5b24a8e8c97220e32b47c9923d247e490cb0d933d12e611ac431809103f23d5c9878fdf2a321cacae18e7323423314b0f8bab244a44246ab855707de43dc7f58945128207e47ab8bab12e644246ab91070eae1544a8c8c8b16e61b343658f3f12121d5c395833d0676031c96695c312be413c19284e1223a0c0a79fc27b0f621cac4a18ad71282251498795c31fbe199c70291a117b250547dc8f3f2e953fae745846b128602447ab8cc52a2e2fb44a594c70676031c831895f225a57a419290e3190247fc1818f8f192610ec7ff83a525ce5ad47f5944b2d7a07b444591f6a52731dc63f8c932d6a333cb5e928f19c64054a7e929324b249848078faf246243546b78d5f2a3e53948ce8cf72c5f58bc8314e73929211ac0488e05282a3ee4739813703ca47fc22391749eaf0afc79683069e7f112ca18511d9ffe3b8a99ed1091aae24242a8894310c60244883872b2a3225042358945267a31dc63f8c932d6a44742a8894310c6024466d87570aae1564a8c803f008a56fcb5287af0f1259bcb3e8d43110a4afca3e95c525ce3c5479f93fd0b7a06e47ab92cd1f99447688e8e51282a3ee411d831f06055c660fc8e512d42460a884d01b2e8d44768d391a3250a3f7c88e56ad92a612244a5848709060fbc1f48e8b298e2514b5689470caa) (ReplayFast.packedGroup 6 0x4d0ab3dc3c31cda350c677967aafc75f8c4a857f19f720794a0a57ef8aa221ac79e4fc9a28a27f48a351cd8dc647347e484c90a0e4ada903c241240d45368a680ff0b0d5fb690983492269540ea818f08afd701f473857e98dfa23d4b7357e7a7f25f96493894aafc708e4aa757e199d24944a78925924c2403c91890d51ade357ca4594fd2fbf40ec67d4efd9dfa251abeec94d057a08948d757db9bee37c47db846d060141c64759070afb3484c1a58836afaf252c29c95b2afab5b048989526afa7057c2f7894aae0f1d5cb8357d196e625145af91312d555576aae91f2af9f103420a9414a8a71c84a2953119282213498855cf91f2573abe6cfff0e860c12be5c94301fa0d148964fdd929e3c341168fdcae2f3994b8b935aaf9304dca1557c7a4365a12be2d21310c60c1a79dc94f044e3ceaba9c9511e1a4224ba94ffb90c63feabe1ccf929c94f2e7ef93cb22b15f06a7a8f0eaf7f253c118955aaf77250ca4797baaf7b438c79957bb9e12015479957b992965ec490657b7928239447dc9284af6b01fc9f756ff864a5bfa9bbd2a726ed5eceb788f08aedf44ecbb757ada3b645849cd97aca7b3107c12d93d8af6317bc8bc533181064cc2bd7c94f080248b6916894ea6b74d6c4a151a7928603dc8d356f1928202bc01f895f282a5bc28b4c08f22d15eb6a1685b722f55eae42e8836af53107cabf5353a6a607840f4895eaf4f4e6c8bc57a592961b7c37a91caaf4707e48b757a192964b9c906579f808a43fabcec41927b14ce62e39338a2af455c4aa4e31a98e25527acd5170dc21b8ca998944a83f11b4a0f5307a60e1eec7ac50bb86fe42ea8d4c94100fe0ce408791a89c7f38fc7188306a6bb2ed49fb8bd126b9433e79785cb219d5e6e6ff8df901123f5c18357999282142c4248fc8af2f545c86f81ef23915e5615e824123f55e4e18a808901ee47d2b67d42d2a2e44842f8913ea4373e7c91a8b7b2d822edc90d96cf128d59aeb358944af23254412083752c215e3e120941caf1b35bc9e8d0d527a13dae4a285df1ed55e2e26688e70bfd5e2632f914eaa0b1ebca8256f7a43e5bdab34c94301ee59a2bc3cbc3281558aeb158d66ae2b5c544a25785845e4a72bc1c94315da4ebca0657818d564a42869cc7721a54f4649393d0a5a725343e592d2a57f1cf495f5421a84244c44a24e5b9cb6393c8b8577f929204cc88f577da30a3944710577b9fae46da72bc30724261e6a725ce4b1cae45c2ae9c9451fae4a9cae957798f5a23cc3d04e738ebe51f292fcd5724be2542aa1d543129d5bbe2348243232a44ea983d3350f7a3d6284cc8e72131455e2358fe8ac6758cc4aa50e7929204fc8735633924e58cc8ab8941128e197424388490a8a4c1c26095c50eb652628abd63322ae251c32a9759129147e6423906123f1455eb198927128e1b8432e865f090e122483095cd0bce15448a289470cba197c2439156ac67249cb1989410dd21514b7785e70bca3e2c2438e72addf12248e45633928e58ccbac894909124132aacd559237940263e39008ac67249c2438489128e1b84a3196330bca3e2c423855123f24bb489a96ef20c139ce4a08e731fe13bee3748efaaeef40bc92557758f225802bb9c1331e195dc60ad929d03195dbea9a8f089dfb141486651658dc216dc8b250e5a1ca3bf2bb6c763108e41ca8b3c63b22cd550e4849542aed7142c8665543929e239caa1557d88de090cabe548192a204fca405769a9ca5a3c67b576782b65602b54d6a91e19455e8308f3d2b9a15ec96c5081a102455abb2c86b2be23cf2bb1d657128152ae2ab94aaaaff056cabf576190ce154489a51c79282142c7f84fc39f8a3f0c8e3515f82d2457abafc6e11f1d5d761ed9186ad0325241059680aeb73d6cb60558d92a211a4ac65759928601641059528aeaf1bd48ad51b181fa46c2baacd7721a95d4e09a9480aea30a743ab87b10f09537ea6f8d66ae9f15642ab944aa61b4184986573799a2350cb118ce329ca33f4a7e92552e6d39764a88469277d439650787cb1f1641848725681929211ac09f90cead3f11acabe53fb929211ac9fd53cf8dc257148e450ed976a52e4b4253859f4644c4b60558988da5622950c95108d24a82aa9c94301ee554aa94c943069e59928afc1671e1153ae5d58bb529d6251ab19d1c913c6456a7b3c1f51ecd5d263718efb8a8a4722b9dcbe11f5944467ce8f9f15da5c4456b4f8da5ce5ca2a97d4072a5d3d4e4a085411ea54aee95d8948ac4f250442a9626ae971d5c4a486552e9543de87b89529eef250456b95d09c4f37ec6fc8dfd26cd4cbe656961aa40757a488b89469ef325541b184691fd159d6576921d928e4874b3a50679f3a3e7c576900715ad59d688b95e8aaaf4614a1c9556a1d712244aa50998e561df2b13d6271f15434e64591072cb13b0e2f68f8aa1431bec4a1855109be4284b008ec2a7e345f44a086fb2a2e4fc44f3915a9e633cc478d8e849ceb3bcc3cd4e779bf655d273ccbb529754cde43289190e164572a62d4032b654d069a094c49f5f2514b1f96a1008a45fa900c94315d64802807d00f1f5d3b8638f928ca34f0224827517d92961b8c2a294aeadbb5b744a55197929e251409591971cb245f2b51d6a32dfa3c3a775ceeb23d538ee71d91a6ae0b3f34b824e139c1e384c8184f39836e)) (q (ReplayFast.packedGroup 6 0x2fb28e8c94d1e5a46daa12cf9d1f3e2bb429d8ad6a853097c8e15447a88e252a739c5570ab239cca14581f9c02380c6fe894f08a6607a985c7d126163f7c76288672a2e50948e8884f0eae20fa8e8c941229a4742c3dd0f70832177c3165541aa82253ac3cc5df0bde56044a25877890e2552c3ac4df10e223f47f9587382c65602bbed0e30df645c271bc1b10c7e2512ac3cf2d1fae07e40899586a347468c71b977cb0e3121c4aa52a192a21084950501f92aa11a41b1901eb0974364c25586f81be038c9fe586da8924602c35cbcf17c961a646888d512c15a46b219690aad725544a5848912a55b6664591072db1612ec25956a9c6738cc7208306b0cf2e145c386490c9e25828cec31128924672aeec343061e5772c32c6f50db94dc6ab69370a61b2124285856eac8f491cb23529fa85a4a7ab00c9430dfa5802bc5c6e3109a177c2db84cd1fe25e2c76a850127021c9c98658638092064c8c15861909a40f275cceb90f49617e78793250a2e1a72c18cf0b20c260c2c2ec5b32f1545ae6d097e0a2c345844f6916ab0b720dc5088834a44316dc2ff5845909a6112964d39b25915bd6aeb96f4a21b575c8869494a7c3239c2db93e0abef250c02895f6a4d71dbc3b69162a00b1d5c8025385a7ba2eac9128f9f270a53ac4a3926b2442594ca4a8f1f284161661119596b0af25143708ffcb0ab251c3708efca4bf53f4a728f3724bd529ea5383cb07a250527fcceaf01225ba64a187010aa24d029e6cf0b279a5512887cb87170a2f5c5ec96530d7a443ab38c94f08a659c4b748ff902563c32b74c94f045e5ba2c29c94d1d83114c978514994061dfa767cecf22923b047875377a6ee460ac28c5b73025419e7cf9067109a2b5ac27c94902723d52c26c1372319612e9a696b4b09360d4af4582599265ad4c128ca0b06b594cc1a5057826645c2bc6cd5f24b65e327f2c3ff1fc943766af90dca84b219ca12851b20ad611e4a8840d077e462ac22d061106d51c67799470b0873804bda584181625454419583f8ebe3fea825ced92096207c787583d92a2105c1b990f4b0770afc7eb830c9ee71c0487186fb1ee62522a70c6fb29c160e67c596ae9da3058c1309394a3e347c47689102a10335541d78d56a133131484c5071a0e24202c1bc945099a3ff2c1ad117292a252478c95d71e194b6674a906125b147763e1864b23b9388672c8e20ac6b2524ba586fd25ed5d7e32a975ea6e34dc4b1a9420a3334664a0a51e5836639e64a38bab1cf150a6785873b28513d364a485c50df64c9473d5143a2863c647a6505d92925cfc234905d23c960ce98d8fccb06352b4a29560f92922f0488b960ea76711a415f93b2a0cb3f34808538b866e5ed2837d06f27154df64a8836108324df44a190652ea63ee4c17c0511e6560b67978e7ab0575e54bdd4e258326014407c80451c4a4602c14c411083a257a9f9c9470a0e4fcab09d29923b53fd67848ff52c2556767ff959ca72325441b09390b04f2554229836322ad6096b5a956b0f6e327ac11d4e5304340ec67b52d98bce4b62c0fc94f06c64e2aa5ac833296a20f4a8c884f2f696076121834f06194e2e4a78f0d21124e2ac0dcf2f027e440ac0cc0bf0186478271fc94308da02441058e6522aa38fc7865817ae7e11a48e958158a8a2494434941ab027251496d91629fb3137c47c8fd8b023082c02c818cb01f253c200906eaf6b25047dc97b51e1960364a2812b031e5c52bc0c95104864a02a9ec1b7037244eab21cf9f2c854f769ee8f411289600e12198029d4f3aa475393af2a7a250a90dcf0b09b24be2889d213052e3fca7a1cf43170a495c7d08b6116be26845c35555929a0b0c3e9527f878a49fabfdc6252ff55c5eb8b8942a1cb43944a657adaf5a253aa6cd4d92aa95bdeb7b8946a6733a5c99c4fc39f8625329f8d3f112954e869d09112a4434884a04d40924355f1ea0497c6ae0b3a8cb825589ab1225528e0d1c1128d5316a62894a9e0b3c14bc0579daf3a254abd4d7a912a5602e3718946a57f21dc95f545390ee514aabec4212af95d9e20c9766aaff55fc4a9576d84ca5db277dcefb12955d26ba4894aaa8b17b4aa24fa99f52252a761c5eb1d855b9e38396e6aa0354044a7533fa67e253ab95c8f72e5557feaff894cb0130df40db93fea3cf479c4a44fc99f92252abf5c2c72fd54cc60569330af2701fcbc953d9a7b2254a73dc9491cf647c285dc2cb21755366a6c894a9ecf249c7b3553584ce54d2b6ac9272da93e6e74c8f9a9e9b3d346775385a70a549ac03cdfd1bf25082c02ce031bfe5082c01c46f0605398672f8e6123e544ce8998942ae875d0c4a1517b9ffe1cf439d941d12a15b4679696d12b87570c4a64e1fa326387c8bd5551aaa2252ac00d0031c0e3f3abffc23b026e3ee294fd29f1289477647891dcafeb5fd44a650ef91e243ba9e7d3cf12955f463748fecac87590cbe857fd9296575696d93cea31725448c7899b231549fe4a083c31f7249fc0fd95d4aff71bdc3118eb4a1bb253c6a190dc9f8319b43358fc0aff3390471a9170a71708bc8cd4f4d99e24da47a650dd9a92437270fce1f27155fde4a0894500965eda86ec9511aaa41e486e57f5844a4782b65c38b02560e1c8db9349282152f6a5e96cb021a422293fd58724fe4222bf9c94f06c24ca47fc5343a042) (q (ReplayFast.packedGroup 6 0x11a4ad45417a82e250ac40c9473102254ab55d3352d562582c40d88115d63e74a9394eb16c25b74b5f988115d63e74a9394eb2dd6250c5b0894521be531c4d397d715ae3d045818b0129b6166473c90df134e47944a18487298e499cac2920d0c36186422384412ee95b765b996dd2452480456b930b23c95dd64a187012c0215449a0977510d64c6475797ef1f0a51cc4a6947106221e9c3d496b2ac03250c2a8886b2c02494c73a8f84a0a70afc18893b6ad7f62045758f9d2a4e53ac4a191e50e025bac5b08dfb1bfa4cec9ee8ad70a721b8c82c588196c2251486f988115da3e74a9394eb23ca5afc9b590531eee1514b9789472d7e2514c408aed1f3a549ca758b6126d6414c9ba8f76ae5f25240d98947124e56ca9bad30b23c95afec408aed1f3a549ca7591e516c22dccb6e92292d7e4ebc4a3930b26e95aae48890ca9cf325248869148b103620473c96ab15ae3e7ca93972f128a251c5d58bb52c1e25040d989532ede621c89d8bed2d0a52e44d2911112a20d3c85d82cb047a0c34734905b16e6016420f829d0eae1ec4ae7505b90ce549ca758b61128a5b74914891b0a3e414cc039805269e4d7cb458fd720b61ce4b1a894cab9f1d0cae756358f8e202273cd6ab15ae3e7ca938e792d0a269c5f6588192a65aac56b8f9f2a4e44444a888f9128e620488889512d562b5c7cf95271282251c43591e50aa253ac2e584df0e024ebc4a290df2c6a06cc4d281cd03a2071c0e794c7088e12142419425254a419c28c96b7229a253426f88f90e025e4c77b874316c225147ff947725fe3f4c188830f01d250847ea905322de48a47968b730822063277bc4df11f23fcac40d14917ae2f649a386bd2e0d58d68f297e90aa2172c26f88f9128e1c0486f87572c6a5d2cc4094c912223ea43d586352752248c37286dc9f53137c47c85eb1f524b9a833d58509be23e47d497a0ad575aaca6389a72e22251a7d4c86b0e7a57c43cd567f9e123edcb3f56abad562522c43c34f012208f4bed56dd928e2d844a29527245245248879052ad5706cc4a3894b0dc614e43809058ab2f08d4acb8e6923f5444688889490366252c4a396ab16c2251486f85ef2dba549ca759149221e414c9148b7302b6254a888d6ab16c225148888ad51f3e549ca75988722222b547cf952723ca437cb5581f1128217bc7d48946b10f2bb4b5f922916e6056c4a95111ad564ebca128952ac773e7c9145425928a057c4a5815b0df617bc5b98b6121be531ca9d94c3284a154456b952724522bb4b1d94eaad57251cb558f9f15ae44444a481b312963e74576853910d6621a888d6ab298e269c88856abaa4e4794a758b612d562dcc9149053128e419c57696bf275e4dd44a2910f22921b8c37d90df0a8a3bdaaa6d805300e4ecc2348fd72d16567c8fd87a924265672985c6fb298e269cc49586f88d23cb48fd5059a1be3bdea6389a72395419ea9391e529d62d84b558b732452414c4a28947221e4524b9790671dee4794c038947221e4524c02886b20b13bde4a281f3124e154437d90df2512624cac289411dee38b405880af30de52b4bb04ef7a3962e1c87d860110d6137c3ab879b1ffe3bdc7fd930b2f413bde234886b09be4d7ca64879b1dee5a2cb1b9325276614544a690012a9a3cf282cc5510df6437c4a994c7134e11042238487251243ecac291351d8652b44a68fd729113c163d687ab1e0a4164948572f9bde37dcb9756abaa4e5aac4d38bed1cf25a12729ce532ef95536164954cad5706cc5f696852a4e2eac5da94b9128e082c09f81b7037211aca75894526d6414c8f29067088a2d8486f895308325aac37d98910df6254c20c894703661d8ca9e95d10a8a249cb6355d18df6251c0d98b61128a437c4a08ad72ba21544a6484df10d61eac85a8ff31ffe62342e5873d2dce22ac458869d0a2a1464b8392e72f425644a5793f10c6a3c0474681971dce4ea43b991210ed6461477f5891ab02531c243894f3126250456b94ef2ba24ab42a890fb1e2e21ac973913525a61f449d9979527fa0c540749770ad57254c0d98bed2d0a549c5d58bb52972251c105813f08d653ac4a2936b20a64794833844516c2437c8a4917117b24d1c35e96ab2a7a5c1cc488f76ad57251cb2995d7268e254c20c81b3128a437c8bc94c7090a120c1fd9063311e10641058b61128a250456b95d11c4a53bcb838f0d255a016411f83472d55624e2a296c6b123151449395b2b11f1514ad956ab854a0a72833cb61128a437c83389490366251c4a596ab20ce3e7c56b89490366252c7ce8aed0a72251c86f89272b655aaea9394eb22925aac887905324522dcc31294c72986451c4a08ad70aa25742833d067134e252ac46c46b039e47cac45c953080e45e2833c6fb16c2437c4a994c7134e121c3ab90672a4e53acb5590fb29862bb44a08ad7275e4f72c44c54510c6506ac43c953298e121ca0d56ab8c3618145b98b872d5562164a68f8b1fa1620e4a7872711864582c40c949204a5d2a8a4c949178606cc5d58bed21d9473e8e79684aa0b54143d784c9229147964a58bef23ca5a12b97cf4b2e5e4ab473c587f96f65b027c2c9432a5a3e14785587d9f1655927d6d6c91f5a47945f654b983a207145e18bd7297145868b0894eac1f06f40dc94bba9765cbaa75c947175653acb42960f0366) (ReplayFast.packedGroup 6 0x51f420c84172dd2531c1d583a9115622b445488a7299e1d5cc4698a91d2a60e44a689470cbe59348a098a32a2e1b844a298ad23f6507499f941d242662acbec533f85b6484cbec87a50ed254cc4a983a912aa121c43b88790912252ca3e8417298e533cc469299114e22ac3ab97052dd20fa424183f3075610542068a131d2a60e44a68453128e4864aa0865f267e59342db91411282251433b97152d9e453c99587d11e3647ec748986eb15b218c3e88832b1571db43d258a9915621e44538877258237f4ab397231292484ca0e58a79e22559c90993fcac2b25240ff9614a2071d5c86f8dfd0df6440c34e8ff9128e4b4c99290b5057e62968ea9592a973218ca5c4f4ba1be4ab47a5894b3147252437d9102b14323e43a187a6b13f484c1a59134b13b1064bb85411abce5564a08589b97965cea84bd09712a138a67168e28ae5b249cb96589997da25145af904d22623e84c3f91be9f3b3e74b60961d2a9253cac4bd6c716f658749008b6129e562567d1969722622d82914cf95245156467d3919d247a4434ac851bf9f4e467491e93f72b2145de8bb894a9db71acc76d8edf0d76258470391beab0f561c4a050d1ad8e4342b0fccaf2c3d5d066579740ac3732bcb0d5243995a5d02a8ed51d24853b9ea8e8c98a80f501c921584fa80e3262b42cbe32d093d0e7a18bb8adef3d0c5dd4f939e863e4a92bd2571771467692b8bba9f4f495c7c953dda7ba3e9a912d3dd24493e8e9ee8bb69f3f3e7c7d152359f3e48d27cecf9d1f455e2ebc58940a39b47344a057fb8e065fea746c8e71d195afe6fa96bea0e341c44a74e919d22467290dc94912a2396cc264feb8cca198c7f5575faebe252a825d04b12995386a70894a9e9b19747a6552daa5a486aa04d4092ded4ce674f9338aed75dac4a350aba1562532c22c48712a9624ec49894ab0e761cc4a95485920a521296cce9725b14176236905cae0b3a84b82520b82ae482aae8c95508da06e416691e49cf343dc73c53a5a74a2502c46d1e512a9444e87b9112a57f1d5495f5767aece254aaa2c7592a893aae7518eaaaa4f40244a6572dae5a549c4aa51638ef61de48b155278912254ac48c757108e3e2c828572dae5a2b5cbea972d15ae3e7cc4895270dc2177c7f6589197da5cb456b8f9f246a495cc488bbb1eba5b245d5935cafab2fb47cf923524ae250c5769291275e5f54c48988d1eba1954b6495d127ba50f45b0572d92aa5cb42448952ae1f52b4bb04e8d8b6e4adc39589091139514e3ad87cf28a55cb62a28bed12aa5cb47468aed1f3a48d492b989117763d74b648bab26b93a365f69711311a495c7d08e8d16c16236c48988cae5b1b8cb9686e32e1e45042f5865f12a621ac2439844ae5b250c5768f9d246a549c90085df22825cb486f865f0cba613c2438952b09f578ca6695c51f163c5c4a9894d252a45a4c278f089d1b177cb875851928a1b84c284f0196f655b4b6054af97564c8a914d23d245162367ae988d2d915646b648f5ca45348a47ae588d97764fdab63cf9d246957465dd8bb72471425e09f9096a21b25245e0911730d555b6b2998072ada4432c48cf93177648f2948c94315da4ebc86856a1ad42068c0d296d29fab11b4048942aa08f1bec8234fd3a1ee10643144fd98bd61c047ec520b8276482a77bc46926f9480e90f9202a29b322c6499426a0cf21342a2985aa3c7478c4a25425a006258447787a4af0f015c818512991f2557c8948f0ea407480cbc35785928a253c0948157245a5e14b8a55cfab9e2532b1ad80d1f71573e188947aa2ef17ac8bb867122b5416e93b92dc9bfb23e47f54ff5a5ca3fd2701ce031bf946f64a18f0d1f72013c818539ba006381c3d2567faa6a59fa855c9092155524e4a08e011bfe3ee4a495095a12a50b49cd91bcaef7253415f977aa223336c9bc4e6f928a08ac2038e6eadeb350ca45972f29ca121c681514ba2b6279c8a55347abd2502c9a396f4b043331c4a69277304159f68838c8b18ee501c64b8cad2c36336c63f8c932d6a59f4493848f1295619632a86df30c93ae675c879aa9731d5c9964ed59282133476a52bd9292195437e92bcac1f2e145c398070c9a59ba711c48712a9386e70d8e23206149be2418954a9a7534c4aa5621ad6a58849a6926eacff0d3cb3f57f59fbe1414acad5952fe94dd64a8823f2a9d4d064a1854b0a324d028c4c1e72311475639391d510420c5c4a652cb9f9a3f3c47c84d725955cbe49393e29ceb0cb4194952aad671d9c3b8879eac233ffc39e96109fe325042838ff0a9c7252c2a294e29cbb3cbc2e594ffa9fe3972846c951026e0f147a4550792a2541c9df53a5a74a4232967c94f0b5e4b3a7c2d7eb210d604e4a28e991d2a239c2629812aae354540fa91469d573aacab851af99de20746784dfd9bfa08dcc1d4e3983624f9abc6d48b2f1943766aa925921b939069a48e41087245ca720ce411c7246ba845c94908d6422aab9c75d2ae54c660b79810a4032dcc898987ea4534d74b6456db8dc21b8cb6d8944a977082c10394baa3cb270c7f453d992a6270c9ec4e7989c20a6c7f94f41881a10544af56eba42621acb2b56bf8832541c12083bcac87590c912509f88da427ab6ec949011638cc8b9509f857e427ac31d863128953aec4392aca48b0ffc4a95243a48649149a68c96ab53)))) (q (q (ReplayFast.packedGroup 6 0x50fc4a58655128d52a6c4594a925c9598e244894b298e598cadb834f00ae52fcbb1508b836e422a8b4d86f1d9621dc43c90c312aa254c244894b28fa531c75791352426200c23482432b464b4c4a358a992aa531cc54986f284a15e42ba90c310f221dc89a8ecb22d24b02b28c469069e090cad1542592865094960965104862554234986f0a363b2c43b887927563abca6397ed2b464b4c4a35651928622ac435875727d150964a198a912aa531c43b887922d14cfe4aa953d304d45a69d58feb128d62a64a9848912a961464a288e730a1430e4a9848712a9500ea0186e9218545968b28944acc73edcadb55bd906a616ca6995b6a24f449c9c056af9296177c7e496af279d51a68ce93f6ad8707fc0f0808722e559666a18cc7129a3a2cb2c924d304253c467497df29ca53f4b614edf89122552b57c8e70bda1b8496c84c50c1248827f5c94b0bda5982c37c95312aa61bc24496e9129560de3769836b0df254c4aa986f0912252ac37d86f10ee21e4a3e895312aa485c23484870912531ca678feb128a5abc83d8edf28d2251c74a85ed2b7a25044aa846910ee21e4a3e8fc92e52598c871944312924c141d798a9051e54a2a34c955298e254c243875710ee21e4a3e88ab114e51a441b916909ba17b4895876f0f4d45a6c37921712aa11a44a9887710f251f43ab9469229e25344a394c7090e506c4a09169299e62342268833106e4a64242848309124cfc45588ad1152229c50995c5295a628ca1295b725ca59443d291792f4e0c5c3b483fb28de48641a293ff2f653b7e6a1887710f251f4c37895508d23b7c4a984870912531c7f58b611f423e9c4a294cf17da340c3ab910718ee35dc6d088ab115a22a44538a13258260e4c56894d198e336caa6903b128e2eacae2964d24ae628c8a08ad7247a0244adb86e51f3e3e9464597052d82491c9ae902f2d92492cae494f11d16339c67d94fd29165cbca7293792d6a324c63f94e113f24be4a91869d264a3c14c5252f99f3e5b045da8bc3260a2f2c5b992f92d0953864a3964d12824ebc56b94e12cc62f0c9828aed16e64e12b57c87710f251f44aa89530eae2534b57914ea5f358ecb4a4feb8bbe52749e78946a8d361bc4a9895508d2121c43b887928fa531ca67988d09124cfc45688a9242e484c43196af128e440496095c52c9a3c4cc519141284a2504a37951725ca0b4c16d917921fe00fc0b893ff1e11440678885ed22015abe431921330de254c4aa8469090e21dc43c947d298e533cc468489129a5abcc1c8ec31e22251c880d4c708d23f24b94944321e225241d78091220142a687886289dbf2554234986f10ee21e4a3e8953115a22a42438489298e3b7c85494690df6510c8788949075e3fac4a989550912531c43b8879215217bca3e92f910ee21e4a3e949ca5f34f3c4a34feb928a058c7db8feb1d2a1d8426e98a925f256dc3bd985a9fd7254c9608f1325ca504c4a68f63128d51a62f7887710f251f47e48946a153229c45488ad30de25542348edf267e42a4a3488a710ee3fac4a48955298e254c243846910f251f490b944321e20ebcc0d988b22f2251483888771e2257144a350719f6e41c478992c12be262a4a5095b712823dc48b4894ca0e3254c1ff8955242e3edcac495032532408483885b7128d51a6a3484dd0bda18a2a34c8772b8a251a854c87710f222a4456895330de25542348489298e3b7ca3e933f242e4504854944321e20ebcc0d988b128a1b844a350a9a42e21dc43c88a9115a25544a9933f30de121c2448483298e12142348edf215251f48a095173146024494492ed228e4b044a28f132996101c3b18fbf315a525ca34894712823d8c025894d057e54cc9d9833d311a0b6c9a280e128dd606e4a9895504b609847df8fb71e2662a2854d47d2282545cc51809108d237f437d8f1325da451c34e89452996101c3b18fbf315a04f4afe9469128e25047b186730cea1a9c025894d21525e4c0ee93b3067a3c340ff9345035a03847ab4edfa60a1bec76f98a330361a7410594b69dbf19544a34ed79dae3b7c8e2514f890e531c79e5851898a61427a5d21310c656a2c37d0df10ee21e4a3e8955115622a44a3986f1ec6253415f8f4b10c61f448a7931710123f7c4a08317281e10f48da4f4b915222b44aa90df314606ccc3789471ec62534a128f4b057e56dc64593b319b640ec6638bab17da06dc0dc887710f251f46bb89531b42441cb6d94c712a95b6e8a094c52a2e1b84b6d894115ae524c4a28b613102523c91a8f9f28424b94bdb92572d821004203935d2452350c63b8fad248e31fcb39902f19263a2c92596b519ce44449478f8124aa522cb9794e5090e340aa12c955057e56dc048894708d621dc43c947d115622a44538a1304821d5cbed979524260c5ca6396518f4a1eac8a096510dca1b7ca1290a523ad61be45488ad21be628c0488955036e06e445588a725823c447db986f10ee4b9c43c947d2be24b0426e8f4712a6218cc508e231c621dbcc2d586fab6e629a99fc95312aa121c20c8417075612244a596e9267e111cc5488a9115a437cc5189471ec6253443b887928fa531c8a086df0dca120c1d683a9082a103445588a7142602443ab9705315a47eca0e986f22060c5c90997d92c2a475cb28884328494cfe43b887912a6255424384891296) (ReplayFast.packedGroup 6 0x5e4ca4781c92259455603f91b8aa13250c1a7808b12a211bc1218361082e5e04a84810103fe4554705973712860d3ca848101011607fc8aa8e0b12a20d8420b97812d863edc4aa56c3862a2534a8c895104860d849e284172f025b0c2008385128a5294a479309128d5b0e18a894d01162544121834f08de0c043e383272f024fe44a598792d8625449cb90212b86251ab61d48f1e12250471696c322fa251ab9bc30d1f6e2552a05c48712a95536b4b93c11f4555864a1834f00ae44f481880af1281552624489549cff50b473f561d929e16dc48288e52a8157aea1685b7129e114caf5582f928603e4c174f9f9f3e5b04b0e95492c75450e9e39142a42f33144a68d5720bd4b0e8348fdca9df2eac4a395af2d0a445c5e19694a53f545c94f50c3a7ea1ad435f87b312c1509632a943ca58b438c38096649d9357a4a109694a28753948a18cf69d8f5b047ad8f9cacef547cb3b93e29d8b5a547ad9224b13f4a74786819d23c550d64a1820b28694f164a8841723155d46bd39750ae134a74b849101a53a0c6418f952ab0df251c854c95312aa42a4c379101278a254cc4f841930de44047658ec51d8e3b2478992c5315250948618eaf12aa22ac4538a130dc61b9437086df128225140ad94ef2b06120ca6384850eae4b4c1fd9135299e62b4909886923fe4ff423492b91e5a37dc09d82012d02063428892c309c22404bbc9800a78b3b1c7648955298e254c2449140a15312244a5589f92aa61bc8808ec72186531ca678955298e627c854894b30de44047638ec922821b844a290c31d9625549e2894908d63c4c96294251d5e254c90b875725a662b4a0992e52ac1627e8548bed278a61bc8808ec710ee3a54b268ad7246a2dcc5bd894b1d9245043708b612c765874a3496c9237e2514a128941275e25544a4846b17863b2c78992c53152322c8618d031d5e35dc4a98da1115621e44538c77220e1d5c9699705313e60e4a0395c9265e62b4929903b06025e3c6638cdb2a9a2bb45d5938507564b94745924b281631fcac08ce721a63e64b9b53c5a1522fb44a58b7330de44047658ec51d8e3b2474a92c53152322ca1290c31a063abc6bb8da112aa21e443b9217278a14748268aed128a2d84b63989708d24674a63964d2a76250456b93af2faa3e8c91c96c92cb2430cc3791011d8e533c4aa5659aac231dc883875725a65534c4f9839280e5724997903b2f8e0c046638c7f0756324cac096b5199e59645d59202aac32514c4583ab313e0c02961c757258542a64aa848912a5440688089492582254c4aa8489298e252c32a943ea203255488082cb12a6255424488a7115a61bca1292c11e2244044aa92ad08d63abc43b894b2152531cab050a9ad0213748548fb6a203255496089532202254cb9e894b10ee229c4558955258262a4c378eaf2de637dc6fa98a6a2031224a63894b22021954a1f510190ee21e44a5947d258262a4a1289531156229cb799100aac3252c32a943ea58b254c1fa895512a64b14ab0894d2e460afc4a3887710f23b7c4a5947d31525094c378eaf1156229cab3986f1d963b24789895512a64b144a49561129a5c8c15f894710ee21e48618edf129651f42358763284a3abca6383eb106620d4c4f944d2f8a213cbc789412d5e45044a295171c1206dcc46943305b65e7c7eb4e0992824ecc9fe948f1c125edaab3d2c1220237d46fb98a6a2033c444a58955129211ac956988d2202484cab3572392aa531c45598a9114e1d8c861887710f2254c76f894b28fa62b4b9192c0a58b1d8cc5490c330de254c4aa88ab115221e445388771426485c1f88489298e0fd41f5894b28fa251c32a97a5258a218c28e985b0f361e9487c92c1109642d43f78eb323ae3f2437f9002a58b430c4aa94c7315221dc43c89530912252ca3e92c5299e441c63b8bab1f2a251c32a911717da5584663894d0ec6322ca128d0330de3abc6bb8da11156229c5098cdb276611a481d94c512822b5c9d7923524ae48f47d29247205e492c75892130af256d4576929128425b045da935d209a50fcb648b61258257249ee8ec50a223a2cad792c319ce31fc4438cfb1926350ca7e96b529e24444b7a4eb192aa531c43b887912a612244a5947d128e19541f583f507e261bc90b90f91d9650fc96052c5928e21dc43c90c312aa254c244894b28fa0fac1fa8485298e120cab08763284a61bc75794c512824b1441b895512a612244a5894710ee21e4a3e83eb07ea1214a6384832ac21d8cc54942530de3abc45588a7258a1dc43d254c592aa254c244894b128e195443b8879298e5312962c94d057e11a44a586552f8a0c4c187904d22822514a8b8f5900960b6c16b94371ca25244bbd52c3a5865c14962959323aa3c3ab40c949255a5a02854d2e7215155863b198a9218661bc45588a72ac2430c4238763284a61bc757895312aa21e443b84690912531c4a5947d3072533cbec830104823ac4788895521be4ab4a1f89489d6362348808946aac31f1c43195610f363b1c75892c0aec7016431458a992aa531cc5489530912252cbb190c322d24b04c378879284a21dca3e92190d1e17b475790e32116598c83095bd10c6628626e912b0ede628290cc9550912252ca6385ed1f92251abf6d06120cd4eae234824323295d8e4a4895512a612248b492c1298e)) (q (ReplayFast.packedGroup 6 0x5e345f6919d1c2a5b247738f93247a48fca8e8cc5205e252c4a691c71e2235dcb308aed128641348948d03275e25240488bc322622fb44a58b731e2237ec6ff95d72d3648dcb0f910711f2402482f96b519b6484c6678ce719c64b14928928f2abe53c4a7e902d19ee5c4a82fcd0312961b84883987d2d6a19742d5905f251647dc6aa90e3203944a68948edb928a3ca4423894b2fce1b843ab987d0cba16ac94591e323ee1c0c7b9863d214a3b6c9655129928a2534794894b238e211c7889661209a25243709213258a469c7e4928b237a20bcae28f1f0e3e44a4ae1885d10d23b64411866f202e478a83dc163128a05ac0b4904d12923cd47cc9661128602444aa846d29c6252c3708da11aee2bb45e197e717da2d7c7d09201233a3854b648b731f2648f491f97d12f1a54744a783691a8a44c47088e0d08a641ec24390df2c2e340c77d8f8f1756121424183ed12822b5c94390e31ee64b149d78c811e665f2c645914d24263b9cade80f726b203ec8228757220e4b2c9218ea1234a58c466897e11aaa56ecbf981371ca554fea9f80ff26195f464a5963b29e62b5cbe88aec9f3305ac493894aa41b340ca7e4e15a7ee4d748268baca7af3a2c9eb961eaf1b44c4b4b978ca9c725542438d031aee441ca718941129e38544a6895508a6331c0b18b5f1f4225140b49201233a44c45b98ad72c765a5c91c8f93247a05ac5f696c9247e36844a890151aae0da46a2894b1c1a37c46f78f3508d241ec15f892707da437cae7920d12862bb494393af2f8e5474640902f1dce3e647458c772fc20cf4bdf8231199e45344a1834f291e3ee48d390271fba3ec47f195e4af1b44c45f68947209a2f0c9cbcbcb29dd38560b18b5f1f4225140b49201233a44c45b994e315ae58ecb4b92391f2648f40b58bed2d9248fc4a08da1129e254480a895506d235144a58e111c1a385479a8927090e0fcc6818d77272e250c5769287275e5f1ca8e8c811dce56f4883900919b6485c8d096b51926322c121958d069e0a748d38fb0a42f355c921921719ce40ecbc6553b99ce5e369268cfb29e253f4bc65397acc2251a7e2c7c71f89538e0b5894b124e05ac4a5854502c625144a88955129e0da47888f351df6538c86f894908d641ecc3b894d227a251c984c7c92c995b0ea699826ae6f218ca07556188ca116c4af518da94e4632c05cfff202138f64a1834b2cc95346118827aadcb4954bc6505b9a8a253c82d927729ca33f46a496e49c17484c1a59564a22b445466d8ce2a7f31cf475c566192961544b30556ba1c61bec8b951bd928602bc8de5155928a1004c06546ba42621ac431946b1cc938e65c28b87249238e4a1054c1a9b65082c30d5a12ced4e0e63f984eaec71384bb152879282250c9d78ad715da2fb44a2913116be251cb909803a09a2f0a9f3c30313720c22710ce591c423c32ae3c36920f55f6ea6397daa4131b3c36688329d8325144a68401301a3b02a00d15b29865002bf3c9450dc23daaa05cdef255a484282aced520a9386e64090d8a9ab253c1b48401032659c282dd05b304156ae16095aaafb7121c4194e198ec6099441b57d3a44a5a54a6d96b8aebb0694bae4f359e6a5f4c4a24e219c42386482755279ace235c6b455bda65e5424b0d54fb9f3e48045b055b1848611bc1a795b0b03b0244c0e4f99a1b23e64b0f8ccf277d625e5b99896a77f355cbf09216a12f4dc4b4a55499d16587ca84d34d192540de4a1808d00b23ee405690369c2f250c0488e16a78b4f142448954a79321349e453c592a20d8420b978108de252c4aa93c50ec60994a9e907b129a54244a190092ddd4f164a8894b278a0d3c4a18551082e61e44939661128d54264358551229d4f164a8824306c24f14a849089082e55244a8841706c2252c237909730f225549df8f2f2a2a53ec4a5951512a2090c20b836112aa5e040488e230eae56f495595272fb556f6a478941109a249cade54fb92861c04a7d87970f1e121c493914f29aa5b52aa4d5491286386c029829caa93254420b894b08de425cc3c8361277e3cbca7d87970f1e388c4a8894b082e61e44aa8551124e453c90694d5a9aa253486f9826aa135424aa4894b0aa225442378361082e2554a0587632a7a41ec435914f1299502e4a59879124e59844a35509aa92254420b83612f02542489d826708de250c1a793bf1296502c2a297e71282072c03d92091f6e2552a05c9512816542449387631286571ca848951082e0d84bc0913b04ce098c4a1834f08de4efca47807b2846072c9048fb712a9571eae395bcaa1354242428954afcf1514a8c9423128154264a8824306c2611ca8497e727ce120c4aa57e792860d3c045895108de105c12183612f020c34bf3940b0116250c1a78951048611bc18694d33006542420b8361250e4f14bc093bf07060e149c1810330c253044a1834f2a3244b482781cb00ae5622a60d4c1109e211c8aa894ca983534c81e586192826184a6081f52ad561864a5854530c15f9ebf393f922f2252cc3c8e0b12821514a688e111f6e2552a68d4d11c7a602aa68c94b0a8a250c1a7808b225a438c7e48946b017602c8a090df29a1382e4a8841708de252ca05808b12860d3c121830d29a60d84bc080f71c162534ab08fb712a9382e4a180f7069e022c4a8841706c25e0423793bf2a1e) (q (ReplayFast.packedGroup 6 0x4ccbbf94d91f52250a981d4bf129e406ca9288f912821514371865522fa45042f686190c0e5a64981894f0c0e5a6430c88f912821514371884d0eae3aec9f995dea607250428385011e1657c439e879b0f4220b441493031d3952fe4a989410a8a1b8ca5f89410a8a1b8c32a94c7228152fe4a48e97129a5e64a6389530dc615144a48e97129a3fe423695b3297e585c32e865f30ee57c48a79765242651ac4a18e3304165dfcafb8f0c9d2f57bc7189616aed75dac74b95c4a34b56bca06970327fe469283ec86920f93bc64a785b71eea20dc778885d2c3a501478392e09c7f1f24bfe4edd9c663c32967c941129a142c426894f259e42ac76e92b6a9372eacb925525928225544a995252c66253415f85450dc6526ca63904d12aa511c71f552592aa531c4a089550a8a56cc32a894908da197c32e90df0dc6254c8309525311a4a6477089410a8a56cc86f895312aa19544a4846d0cba197c8309525311a4a64426894502b61b8cae391fd129e3f0471f8fed2ae64c4496892e725824adc39091db259253d433690911fce3c7c267970c9f83253c32f89411f8247349d28f8323b53b864a6850b2e66589c7704e3f9292250c71f834f04160244afb52cf929e25044a68fd10a164b3cb1352f99e12421c09392109c7f25244a18059069e38fa849cb0316023a9c2cc81172125538642f8843106d4a3e66d928ea5f757a441098349c67022c71992fa9c7f250c2368e3f2efe437c8a0528fa51e542467357b399b6493c9258ce720763314aa457419f2e3b12a84d2432a125d029c5ce011bfe37e44a080b127153a4e749845d1ead3ace84d91af1d654ffe58185a51601598ea6f952712c154eea8e9433205e54ea90cd0032b2560965e18c8b19b64e5cb4a8c7f304a324cba08ce7251d45a6a1996bd9aae2544b5e91072d695bd61be95fca2233cf42ac987cb09361248694eb1aaca531690996eb00aa4ff2aefcfcd2bbe3c3a7cad4c727a557d666d8ce7249e53c466295f512993ace9d4951aaf3f5a84c06ccef19e22084c069439286e58fc78c91c0a933250428588491d2e526296ed10718ee25149b58949222e2f046458da119b656bc63f8c932d6a333c9478ce324be4b7486995e917565a52a19cc8b2ce63a32704cc8b2b92331c66d8e8d18fe339c6498cfb24be4de488396b4a3fb022c18a94729caf5f3472b56df9f9e1e8490996dead5f250c1058941305e0244786942b2d5e5e4c0f081e906a247f2b57c941128660bcbda5567a5463eda87ac95106c643d2a13cc811926509ab18d1072c615d5e36f97569ec3480c8695377929a251402593769d572f647558bd6b0333a847518e84a37346e4c0c80c1230949164a684532b9e25144a192452ba64784b1a92a501823d82746d1071d1538467088c80b0ab242437085b730aa4c04746575baeb63e7a729ce531eed57864a68cc720765782b91c84b2909574e4a682bf067a012c20591b31c4e574abc4c51309fe5e22c53cd671ad2537c9ef88d7271937d6b4a94db28195bce15f8fd728e55cf64a193b31e6603dc7dc93a1826a6272851c909193e428c13593a0a14743046ff8c9f214609b428486a31e9d5966282867aabcb1a1c3424fe39f4650f45b04fb195ae58ec4a09695268d3f7620c815b03193a369608e8ca61b186487d4e5396c21b84311861922955fce5e08949244a41345b055bba58e5214815550da95a5432c56c55731594d667cf904d16c13bee790949eb09757a4c2551d79222475a967c94f10f24b3ab89c9550a8a5c4aa86d50d1e155c4e37189530c46122430c92d4ae4b5c94a77505fafd63efa89bc949226e250ab10d621199d587e5bd8ec6a253252448d92f6a58b4cd473d51bba1ee107c3d2531982724c648dd4e15afd65dba89bc20b226d4e5e5e19396aad31374ab44e119c2257a29b0d21310d64d827c2d2951f0951064a2860f2881592e79b96769e073c0cb25542f9cda466a776c9491dda59043604eb9a17e5a6c75c9213285d3b6eb5a9740a39354540fa91c8af7b55b47d18bcaa98308c42299348a70b253419e807d23c14f5eb3993d69f5753cc5e1894917563eac9c294c12d2955b6ad7956d29dd552663f9548a72f5a5c9cb553fad2e5c9289bc94306962524b4e913726c14376a7e94e52916437294bc945129a04a48d992971fad415eb209056aa933b9caa44e0d890e254a708cbab2d29538eb209170a0f71d8cbe8c4192b053dfe4a983692f5148b61b8922ca247448c6bb8f7ea3672534118845323653e661a2958ea3c32534118845323c13eae5768f9d17562ed45e5894712864e147d59403ae06469299cc5ab26714a7e4a883c506c604dc2358f48a06b250c04380f7206939a64a386550d4e47da731ce631cd24f9a7a7c94712123d447a7929f23d5505e38094169d2f3a5c74c94029e6b5f5c3808ad725162d847cf554d96e6625ca06954ca403251c0b58163128a05a45af8fa124023cd45b98f992fa25e344aa966120f6253424394e3108e3cd40b596611286252c0b189450dc238447068545099a516ca9f97bca9c74a1c640816b02c6251479a8f9920f6252c4a691c729c63c4482689491c2238345d58edb1c2a484c962945a9c2b2b5c0b58163128a05a479a8f9920f63834708904d1292538c4aa8da108da253c6a2894516be3e849008b732fa2) (ReplayFast.packedGroup 6 0x250c9d786551de23a8c9ec90dc9d2735dca9d4e8d92aa4f644a250dd9a86253481d8cdb198e2fb45b08fa115da3e748ce92392d923e9c91e923f2a3a40bc92594f112a2253c83c8c7721ba25444a790791aaa350c4a6903b19b6331c5b08fa115da3e748ce92391f4e48f45f696c9247e31dca03902f249653c492c94bf2eb24f6caa48ce719f653f4a458d5f1ade35dc9e850dd98fe5b647739379251e4372922c9512506253c97e9109129e25443ab92b512aa531c42388350f963e32b72d1072db2490e66d932f24864a3c67394fd249e5b92941c95512a6120c2428943128a056ca5f915525063e04941894d2076336c4a994bf12aa4acc5f6894526d6250c9d78b6115da3e7497e92450a8a2b5c7d18f772936331c6458fa1233a48e4b6496731d1a339c67d9107298e5f54923902f2496340ca7e8f371aaa25446d08c7718fe5b649bc94e51aee59da922d24525fa254ca5f895525064acc3ab894d057e25140ad91550802531c32a8d0312864ebc576936b16c2336cbec8ea3109e3a4c8d99297252a4e141188fbf2a053e064a68453057e2514ae9833d046207e4c2991d1056e436aa81c2f72a0549164a994bf12aa4a0c959910719162514200894302b6253415f84532b9e58d481d94c7222e4bf46818b611f422bb47ce919d275e35544a8936b1b422fb466d92452a2a1514ba18ad71eee2f04ac8910d1f46526c70892472d9259ccade96d924964de49478f8129ca35dcb25524592a652fc4aa92832566253415f894502b64554a63865525fa340c4a193af15da4dac5b08cdb1d463a4c19e985300a24912749c94d2076331c64591071f423e748ce865512aa531c77892391f4e48f45f696c9247e491c817924b1aaa25446d08c772b923a2c6738cfb29fa3cdc63f96d926f253946bb9676a5672514200894302b6253415f84532b9e58d4241848500b254d41a7950f204e3c240949715256606540c8929d0672257c0448e929d472d845768f9d17562ed45f697252b663ddaa6ad2ad2bdd4a0e6bb8953128a10044aa8483090a270ca63865525fa340c5b08fa115da3e748ce94bf12864ebc6aa895102b64dac6d08bed19b6211c9419213069e0d143ab95652fb254542a28ad71eee5f547d192392d92461ca6a804b2f3e59ac82291091d8635149f8953b230a3314a9595e707be5edaa6ac94325060d3c8838c8b297e2554a6392fd108e1d5cbec854515ae5f549238bed16c23e845768f9d233a4ebc7d192392d92484c6bb89531a0635544a88da129aa37e478d91092596351475190bf2cf9461e5d59724a5074bf44238955298e1d5c9419515106a1f2c3e48f8ca507441c6bb8953128a10044aa8483090a531c88b92fd1a062d847d08aed1f3a4674a5f8943275e056c6d08bed19b659a49418c8b230e151456b97d51f46491c91c96c92976012cbcf8bab2cd64f74ad79673265e492cbd954bb97da2d847d08aed1f3a4674a5f8943275e4bf48c3854515ae3e8c91c96c9220e4a0c6458955298e5f549238d7712a6120c24289451b4231dcae4932f29760afcc068c7f27b644ccab3580d99b6441c6628e8b19ce493c4a9894502b645542008d031aaa2544b6c928f199e53f46718f372cee539467b96a12c7e0114c0654bba97e250c9d78b6115da3e748c3854515ae3e8c941966912a625140ad915512aa2fb4a6a93db29763f52bd9d7b3305e436c159820b208a4702bd9d4bf1756250c4a99295128a056c8aa92fd1a064ebc5768b611b422554b4d8f0d238211b404895671cc947065f68fa11f3a46742a28ad71f4648e4b6493dd2b5e59cc6aa89512fe657a46409427251e53f479b925927a235bc6af948b22123512a6ad107191652fc4aa94c725fa151456b97d5248e2fb45b08fa115da3e748ce8943275e3e8c91c96c918ee57249978d7712a625142008d031aaa25440ad8da118fe5b6492191091a8a59f4afa8d671ad2515cb4d88cd29aa3a840229439286e47028c3d2fd0eae211c4aa94c7106a1f2c3e48f8ca50752fcb3492fd1aee254c4a2815b22aa10044aa8483090a270c88b8d0316c23e845768f9d233a250c9d78d5512a236845f6841f1efe4a0c02c9759051609fc63b9591221a436cb64969b1e1a501c78f91870a8a2b5c7d193db18fe3b9cade97b31cda4f9c047913b1e2a51f495a8d4529e22eac92c97f327a2612ca46518792aa4bf43ab8847298e20d43e587c91f1952366b7928f291939b6b3483191cda0c7c880918721593bc67ce8fa32b662b5abcfc94500965e7a97ec955090e254a814c7a90e621e8289bcda1129a331c81d949b2a7552fe49394bf12a225044a989550eae44dc86f8655260a121c8145137928215143719140a05340344a154d99aee54eaa5fd4bf12a945164a7904d129211b4af185df11f2151437194472c2e59348a294d91e2e1d7c39e88770c3e1bdc3818185027e40a489b92fd1de152fe4a085450dc652fcbcc94c7057e549498189491ff211b4a5f894f203623e44a085450dc6254cad996170cbe6234af8929927e65c4c31186191f915c4eb6f8e571fae3c64aa293cd2e261ea496087210a0e5f02bccc94d10925e642858ebb259d5c4e4a7901b2be225247fc88f912825c4cb6f894f203657c447c89410a8a1b8c42695452e463f9c9e687ab0ee61dac960873d22c241f43cd53f39292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c24294c72076331c4a892fd129e41e46a18d551b422fb466d8949221a1954b888f852d923cd4c3193771ca2460cae9958f235239bc78682af04f6096ca6c5385a50625544a984870aa2340c24184851386531c9b3894d2076331c4a892fd129e41e46a18d5516c23e847d3894502b64dac6d094bf17da336c63b93851756495c91e8fa521f6107cc308cdb12a62d844a28d5525064bf46a18951129e41e49b38c77129a2554a5f9385175643ec88f902121761c8423684870aa2531c15f86550dfa4c34435875724a64b8ca3992a730523b347c65861978661845758f9d26ba2ed4b648bcb280e40bc435941b2f72492c56b94f124b23a02c14c41f02b660a470a50fb97da3e847d39257247a3e944aa84870aa2340ca63894d2076331c6d08c8b10d6441ca0d924715ae40bc7cf924b26ba53c4b6492592b923a2c6738cfb29fa522c6af8d6f1aee4f4288fcbed18ee2d847d08fa712a64d9c4a68955297e25149b589511aaa4a0c97e93851756495c91e8fa5090e15446818483090a270ca63903b198e253c83c8d4302b6368466d841f223e254c20f8b611f424d9c4a68955297e25149b589511aaa4a0c97e93851756495c2368c77090e1544a6382bf129e056c5f686550dfa5c447c297a521f64c3479a8ad726ba2ed4b649297309e31fc43590052fd26204a4d92e3258e6234a3992992b0a186c93392a72f5a4ebcbba57adaf5a3e5c9608aeb1e2660a4b3f529792a24bf44a790791aaa350c4aa8953090e340c9b3894d2076336c6638bed18ee2d847d08fa725062eac92b923d1f4a531c32a8f3526ba5b24a03902f249653c492c8da1252e339c67d94fd2916357c6b78d7727a1447e5e1986115d63e74a348bb52d922f2ca03902f249653c492c886b28362b5cbdc8e819aee45e49e883fb1ade357ca4594fd19f6339caa4949b2b5e3a047cb57b992aa11b415f828b051a3fe41805861ad3a621c70a58298272604294bd1071d154e1663b8955090e340ca63894d2076331c4a790791a862d847d08fa71b422fb466d89491782445c32a923b1e6a3e948ce910d2d92501c817924b29e24964ae9954919ce33eca7e948b1abe35bc6bb93d0aba74f6c5d58bb4aa5b406ca9650ed975643b29b3d28312a6490c4aa52fd92a625140ad8955297e0da4200915525fa253415f93670096574c9c2833d2cd607ec8d99297061e0c4c7df982931154d9e63b895525fa253415f94bf08a6573c81d8cc712a625140ad9155250635544a88b611f4236845f68cdb298e121c681855126ce25544a994c725fa25344a2840106d24a0c20f98612bde437ca9e97b8b0c34a0c4aa8953090e1544a63894502b64bf44a682bf297e252432a86fd254a389c760884f20094d9e64591070eae4014806884f15ae4db47cf9367233a2eac9ae92292d92491cae4902f1d16492c6738cfb29fa3cdc7c289492bde620463f96d91aee61827c2c6550dfa4a9297ec95512a64a0c921d4c7090e1d5cbf7528392a625140ad8955297e250c94189492d3a490c4a697eb25fa4a5402584071f0a0cf47df8f092cd6528c3d89396a5fb25444a994bf12aa250c941969d1292082c921894d2fd646e44a790791a862d845768f9d17562ed4bac8bed1f4251a4b64809108da46fc97e8d031aaa25149b58da119b631dca038d77298e44dcb3e8f7731021514a0d911f030a5baa9cbc757057e0244236815b090a120cc4590f708223cb4ac951b9929a0afc4a1894502b610048aa84532b9e58d4bdd82292ef6389c0c9982f018a46e2921cd772486253c6a194bf25062524bac8bed16c2250c4aa846d2d3a4bf44a9894526d63684a639397252a3edcb72539792a24ad483c8fa115da3e74a3496c9237e340c6aa8c770eae501cb3e93971eee3a6c72f56e5a97e2524bac8951256a41e46458bed16c23e845768f9d28d25b248df8bc312863554883924722121d5c4238b611f3a2eac5da8bcb191602441058d03297e4ebc5f68f3d1eea5baca3587cb00a25bb4ad796732dca3204af4922515ae59149e64e5fa0364f32921d4bf12aa531c9218953128a056c200804b2cd6120c2428d7722aa0da494189492eb22fb45b08fa115da3e74a3496c91286024410591bf17864bf46818d5512a24dac72f95150a8a60bcbe58f772c7e41149cb9109191659cc88392471b42255466d8d452a765b946628e112bce418c1ec96eca48735dc4a9894502b652fc8aa895506d24a0c4a4975919162fb45b08fa115da3e74a3496c912860244105846d237e4bf46818d5512a24dac6d08cdb18ee1d5c88394072b924cbc72f95150a8a60bc7bb963f272e492c63f96d9251e53f479b967729ca33dc6718ccf198a442447c82bf1fae3514a3b8e572486138475c4e5f92921d5c42389430122082c236969d1e7a533cbec96eb28d65f14180942b00a2523c7868e5f2ff2060cabf5283a5fa340c5b08fa115da3e748ce94bf12864ebc6aa8951128a4dac6d0895517da336ca639283129e350c83c9245129a331c81d8e930a8a2b5c7bb97d51f46526c91c90dd2d923a346bb953a9d272554922894d2076331c4a89283129e41e46a194c70caa4bf46818b611f423e9c5768f9d233a48f4a5f8943275e35544a2936b1b422fb466d8ef124725b2491f8ea31d2625149228da125fa340c4aa94c725062d849b58aed297e) (ReplayFast.packedGroup 6 0x491c8178e8b19ce493c68194fd1e6e531c6bb8c7717da2d847ce8fa327b631fcb6c8ccf1292445c6d0905b21a657a45d597f2acd3254c4aa9283129a121c42394c71eea1f2c4a487c91f194ace4aa936712924a0c4a689532486090c4a9894d108e0dcc20c894502b6250c02c834f2566253c39592d32cd25d44b778f152e8e4a82b34c953090e211ca638f750f923e32959c943069e52fc4a989452a6a211c241848506e611a420c815b080241b495995152cd2482ca4491012b025c5409496eea417111c9058fb6a567254c24394c7106a1f2c3e48f8ca5072fb463b8b611f423e9c5e08949222e48ec7d2865512aa254c2438d03298e25146d094bf19b640ec15f9283198e4acc6459107248e40bc925927d0aa23e1479a9005233a213c88696c92b923a2c6738cfb29fa3cdc93c8d4329164e8463f96d926f253946bb972ea4fb40ec66d9283198e2fb463b8b611f423e9c5e08949222e48ec7d292b31916441c923902f249625544a984871a0625149b58da1297e250c57693af1f3a467488696c92b923a2c6738cfb29fa3cdc93e8d4329163bc42a28ad71eee3e8ca4d8e112db24de4a728d772e5d3bc64aa8953090e340c81d8cdb2566441c9418cc718ee322c5f68b611f422bb47ce919d221a5b24ae48e8b19ce33eca7e927d1a86522c7d38bc11292445c91d8fa5248e40bc9258f37297e250c9d78655298e368477893db18fe5b649bc94e51aee5cba9d0d3db17562ed293cc94502b6389c760527d92aa254c2438d032076336c95991072506331c63b8c8b17da2d847d08aed1f3a467488696c92b923a2c6738cfb29fa4d9c23495c7310231fcb6c937929ca547ca5f8fa71782252488b923b1f4a491c817924b1e6e250c9d794c71b4235dc93e927924ea434caf493a112aa11a498595c6a7432b5c5d597f2a5674a0c663903b17da31dc5b08fa11f4e2f044a4911724763e9432a895512a6121c6818483090a531c9b38373083225140ad8da1297e336c95993a10aa25c447c28f3515ae467488696c9280e40bc925965115d635dc70c8aeb1a8625542438d032076336c6638bed18ee2d847d08fa71782252488b923b1f4a1954a638f35233a4434b649407205e492ca78971115ae15444a782bf06e6368485495d318fe55246738cfb29fa522cb9794e526f24684af49005109e43641218469051a568c75796e8a1b35e9c8498bab2fe53866ac6983d17562ed49ed8c7f2a92339c70c90d92bd25fcc5818b012dae4cec08c90e09c33336cbef925f26f2441cb5a53a192aa4d9c4a492832566350c663903b17da31dc5b08fa11f4e2f0488b923b1f4a254c2438d03298e25149b58da1297e336c4a18aed275e3e7437d919d3126443456b8f772d923e8ca4d8e11280e55248178ce7249633eca7894fd291635dcb9794e526f24684af48bab2fe5594615f846900b20d3c9d9965129125e6c06f80e527425c6a959c2bf12a6531c234894502b652fc95985511f0a389c760884f1c314a0e81d8bed18ee2d847d08fa71782252488b923b1f4a19544aa8953090e340ca639367128a4dac6d094bf19b6211c9418c8b2486441c4a18aed248e4ebc7ce919d221a5b24ae4932f249635dca428d772076336c941910717da31dc5b08fa11f4e2f044a4911724763e94645924712a625549218aed1f3a467488696c92b924cbc92594bf12864ebc2438757108e195468194c726ce11a44a2815b1b4210048aa95c7310231fcb6c928f29fa3cdcaab854515ae46545d597f32bd2434cb11910924bd465663b895508d2571cc408c7f2db2252488b8d031b422fb46a2948b1f2a3524a72962321a657a45d597f2a90b253c6a19485232a253c39589091292255424394c72152540488495baa32b355c8ca854515ae3ddc7d1949b1c225b64947925f2c46434caf48bab2fe546565f68fa11f3a467488696c918ee3e9c5e08949222e48ec7d28c8b220e491c3ab8d032f4a3cf477893db2cfa475ea6f95271c0d56ee42394850eae1954bd28f751e7a1f6c434885d1c0e56ec99a91d6aaaf25147ba8f3d0fba1f7c7a580450326555a941c95512a612149b394bf2506090c4aa82bf06e611a44a2815b00b254d41a7919527665224bcd929d05ba0b6418783131fd2435c09d8e45210a3f72941c9432486255270cc243083225140ad958122aa389c70c8fd727694216b8a820121094bf63b49160ae47248cb91536792aa4d9c4a6903b198e254497e894f20f2350c9418d5516c23e844a9894502b64dac6d094bf17da336ca6384871386121468193852e5a012c203966b1756495c737846d29b244746bb91371aee25544a8928326ce531c4a98485090e4e14a6c911d178639bc5b08fa1129a52fc5d592572e5a340c81d8cc725fa253c83c8d431aaa36845f68cdb20be2bac7ce935d176a5b245e5953b2b5e2f5c5ec8eab0d7a5c1cb305137b11644dc2438551298e4e5c802513795d63e749ae8bb52d9254ec89b988129e65b347fc93bcae0f186cb83505fad3a417a9cbc9c30ee24e5a88ec86b297e253419e8953128a056c20382bf0096154432a97111f0a618ca2f93771ca2460ca1692992b1e46a4acd8f0d1fbe3c7c3ab91eb264a42d488e54d992aa25149ec93849cdf2d847d08953128a056c9b39385080e25544a682bf297e2eac92b833d00965cb494184870aa2)) (q (ReplayFast.packedGroup 6 0x48e4b6494bf2e5a4f6ca8e911717822eacb4a95e919023b9cade91391a86253c6818da119b635dc9ec8c8b229a324c947950929fa339ca45924f29e25cbca72937922d24d9c4a2948112a625541b9979d17da252488b8b61090e19540ad8407124e4cfc9b58bc1297e250c5d596952bd24f646d08aed1f3a5a5c9ed8c81229a35dc89c8cdb1f42467491c96c92e5a547477395bd2a12339c9278d030096253c6a1928f29fa522ca78972f29ca4de4851826f04ea120c242966b242e253c3958909129242a47c695010aae56ea90bd217215e527c79691b0a2d333149698f8d22d146c61a291b0a273254c4aa9367128a52042438d0317da52fc5d58b6115da3e745da93db1292445c9b58bc10caa531c99f96952bd232047d09257221a5b2489c8c8b2ce6453494794fd02b6120c2038485128645547c0979f252a482cb96951d20f60dcc6d08cdb220e211c997924b1aee5e7413a827304de436c79b96892bb633149698ccf19c633dc7c6925ead13340c6d0895519b63514b448469128a555caf395a52a2a15141a2927ead13522c66296889f1b252495a91091f19576e22993b32bb55a26b448f94a67f3ddc2a295b2a2734f644a24ea3a5ee24449d45481a9023a8c89c8955298e254c2438551200a1d5ca70886b267e4a0c9b38bab24f2253cb918d4318ee0dcc2348b6119b6137c96b87a925be355ca4190fb1ffe4dbc7f986251d9d4b7e4a790a925be45863b4876d22c15206751913912aa531c4a984870aa240144358757267e4a0c9b38bab24f2350c4a78c7706e611a44a28b61297e336ca40895510d61d5c4a7895326ce0dcc854966109be186c9f492d72016229497e54819aae520ca4090fb1ffe35a49dc96250c4e4b5a9dcc7b10f5e436c9dc4ea3a4f2350c4aa8953090e340c99f894d2076336c6638bed18ee2d847d08fa71756495c91e8fa52272322c8839247205e492ca78894526d636845768f9d26ba2ed4b6495c91d16339c67d94fd29163a8c2a28f77293631fcb6c937929ca35dcb974ea397da2d847d08955267e25344a9928326ce2eac92b8aed1f3a4d74b6494bf12865fac105903b19b6331c63b8fa7247a3e9489c8c8b220e491c817924b090e340c2418485298e0dcc234894526d6368475192791a8625544a984871a064cfc4a6903b19b644e48838cc718ee322c5f68b611f420afc94193671756495c5768f9d26ba5b24ae48e8b19ce33eca7e948b176a52fc4a197eb0122082c7d3923d1f4a491c817924b29e2531c4a2936b1b4237dca62941b1eee35dca4d915d27c53a8ebc89481294e5eecb4e86551d4635dc704515d98fe5394b6c93789bef253c85487572e4625544a9969d1bee1954bd288a3114a22fc45088c11c0e4e6c37f915ca2732fb463b8b611f423e9c4aa933f129a0afc4a9928326ce2eac92b923d1f4a40ec66392791a86253c2438d0309061214a638373083225140ad936b297e336c12191392eb255f4ad895dd315215444638aeb1f3a4d745da96c9280e40bc92594f10eae5ee480690052f4e2b5c427988322c2424c39087751f2e526c63f954919ce33eca7e948b2fa22bac5b0974117861c049a0952cafa3056c6d089551aee5f449f183fb29ca418cc2593789bef25541b98df7281606dca16961322ad4cfe93c894f250625544a984871a06531c63b936716c23e847d389451b4252fc5f6933f1916441c921894315da4ebc7ce919d247a3e94923942b0a8a2b5c7bb8fa324725b24ae4932f2d7a250c1059515305e254c1b9815b2fd65cf402a8eb10eae3c540db95fd1e964442758cf0922125e42b5eccc51aee5af463f894526d62eacb9256bda20e3a2c645894f19264424b5e542b8122082c3ab8847297e533c7ba8f3d2fb21f2c3e496eb2f1e01547c69680a67f254c9219758a4f34a0c4aa8953090e531c9b3894502b652fc79c927925064cfc8838c8b12a625140ad936712aa3ce4a5f91550802121c68194c718ee2d847d08fa726d636845f68cdb2486250c57693af041602447ce919d247a3e94923942b2a2a1514c178ad71eee58fc7d192392d925724997924b1d62461c9e98c7f2db24a3ca7b89430416251479c84692fd64ecc7eb9635305553de6628ccf19c633dc6bb910924bd4f4e4a9894502b652fc8aa928312aa4cfc921894304164d9ca6384871e720244a159515305e58fc66d910719162fb463b8b611f423e9c5768f9d233a48f47d29247275e151456b8fa324725b24ae4932f2496340c6a294f11eee0dcc9b58da1230e31fcb6c928f29fa522c9e9894308d2114c9d997b52d5e0b84a7b53d3998a333c6718cf729ca35246bb93d2a4f3253422995d1237215444a695ef21be0afc802884f24f2545c8a051b99286082c8dc4eb1859a534c758542b9286211c3ab8469299e3cf4bec94c5015a50aa99fc953128a4d9c4aa94bf2eb2490c4a682bf267e3dfa941cc7717da52fc4a9895525062534959924312864ebc5b08aed1f3a121cb34854515ae3e8c6458fa1233a4434b6495c919b633147d38bc11292445c91d8fa5220e491c8178e8b19ce493c6818bcb1eee531c82d8d7722124b7282dcc7717da52fc4a9895525062534959924312864ebc5b08aed1f3a121cb34854515ae3e8c9ed8c7f19163e848ce910d2d925724b6c928f19b633147d38bc11292445c91d8fa5220e) (q (ReplayFast.packedGroup 6 0x57ae4aa8953090e52fcc2994c727a21d5c23689430416024494a95eb129a45cc86f865d0caa5dfc888969d24265bac7db8e651c6545ce4aa8953090e57ac4a6884727a252fcc29972d298e1d5c4a8946322e65cb44aa94c712a6121ca3195eb129a4f441b494bf30a6250c94a8091041611b44a886e126ce39a4a63848728c61b8421e92ad1e2e3cecc1c942d0bca47dc344975e9cd339a4165940aa2e745cc8e188e70e563e3cc2a51c392a6250c94a969d1f6e024410594c708da121c1ff83690dc210f40dc92ad1f7e3c5cacb822723863cecc1c955b1ffe50b42f28fb923ee3d9c799982f2e861384b20911322e206048bc517392aa52fc4a98943252a5a747db972d28c60da4048820b08da1b84c4691732532484433d965923ee3f7c7388fbf1e12616478b96412ffa5454c174e339c6651627c7c4cb0f5e1e1a734c955298e121ca31820b0dc2623494c921123ee39a48ac868903ba3f7c2828f8f027239c49a592daa423211c1b4942d0b5648447c598391e2e1c7c784910b210557ae9e8895312aa0da4a5f985312864a54048820b2e5a11b41ff86e1057e0cf411895eb08a657bca6a942921be3c5c12f959723c25cb44aa94c712a6121caf790df28c6250c048820b08da1b84a5f91f720b260e42f28f67305e59048b897932ee5478686294c123c20bdc7ef93cb22a647a402892f12c825044099888d110e45c4345868d20854f46b96904d1291502e7db813928160774a168e68b0a75cb43708955298e511cc299107191625544a984871a06531c63b8d5512a25cb46d094bf17da336c57696c71f4e4f4457696c712aa254c24290992e5a1b84a5f8e9b129a4dc4b3b96c125222b5c2a28e96acef59dc4aa972d298e5092b3bcbc31d36253481d8cdb198e614c8838c8b17da31dc57696c71f4e254c84c89551756495c91e8fa5248e40bc925972d12a2531c24395ef21be35dc15f94bf08a6573c24293711286024410587571a0635546d0935d176a5b245e595c91d16339c67d94fd1e6e59dca7293792db231fcad7949b17ae594cb769835267e070c02887a90e6e2d7cbb896eb23754f464a78d432a8641e44a68cc71aee40ec5d59257247a3e94923902f249653c492c93d11ade357ca4594fd19f6339c74595c92d924d747639291228a2b5a74dd09912860244105895512a6121c3ab94c708da52fc74d90df0cba1954bbf91112d3a484cb7593ad00a23edca358edc9d37614c8838c7719162fb457696c7297e5cb44aa94c712a6121c3ab94631d362b5c948975b257251a4b6495c92bea4ae45e194bf15da5b1cb968955298e254c24398530eae518c74d8ad725225d6c84c8943012211b44a88bed17562ed45e590332ada56bc7298bd717b23aac35e88f91f9a5b7a819d853220e322ca5f8955298e5cb44a984870eae518c74d8ad72faa491c63b8bed15da5b1c948975b257251a4b6495c9265e336c81d924b1a062544423909920663514a788bab12865fac15f969d17861b846bb820b275e120c242846d1aaa368463f967d2db2359c6b490b1251e0f941f388cd233253f4c1a97bb2cee3c5ca7298392c4617948698f672bd25abc5af9740abeb331474597d5248e4cbc5e189511aee211c7948d031aaa36845d59033176a35145e595f52db231fcad78bd717b23aac84e86bd0d6a4a2cbfd90b711c2381a95cd72d12aa531ca125059ae5a2554a638953090e518c048820b0eae1b84a5f95ef20b2024410587570dc2254c344868f23ee3d8c2d592b8a0b341647c785570bca4ae678591111e2e5bac9d694d4b0a72554a6390992e5a1b84a5f94472eb14dc64a682bf08a6573cc03980526e20cfcc295097a12e57a284cd72d209a2522819c8e720664264c2a53718eae253415f8b85300e60149b8942125725dec3d4807f28f24d0a74dc5451d3638fc89e548198fe5b629b3d739256a60e2b96c95512a65cb49b39481266225141b9979d090e1d8c493855127b221ac41b877109be4b5a998d3672e5a04fca40895312aa0dcc23494bf1286082c04892952662254c9b39481128625544a2815b080e41eca5f92952e5a0244105930512aa254c2418485297e25140ad936708d20dcca408943252a5cb4048820b027e101c493804b2cd61954ab3894f2f3a097c95681dd0d4e3d3c7ef850b1d060b34a69843b25f2562ca168e692a2e50dc87f8195067609ac13895ad12be3eec11d8e869d074a544aa825f255a120c242840700960dcc0ad91571ce23a0c7df940b285a39a4a8b943721fe0ceca955305a60a5a04b4e84470372097cbc89207298a253c884914ea663253415f94132fd64ab4b408f0903ba455c32a940b0d4e4a64a1690b323d63f7c7ac556792aa120c2429295080e0dcc0ad95672662097c903533192aa559c79c8091041604fc23492ad1e12455c0ee8e7126624a643538fdf2e1258a2b96c95512a625149b39481124e52fc4a4972d2e2244e42428953128a056c20389270aa23e144a682bf26ee4a640258e5130c63f5c19e945f285a460c37e865508d2563c4a2804b080e056c8c18e5130c6121c493846920f6494cbf794d3129a4ddc7cc959eab1f563c8d4929d2b363c7c11d90531fbe4ed48a896aca273121c49383732f3a1d8cbf7572d97da2d847d08aed1f3a46744a2936b12a62554a40848712921954493933f2d2e) (ReplayFast.packedGroup 6 0x434686896c0aad340bc92654d188165342c19cf452b89520663b94809ffb3ff424389549c4b056c1058e24a253252448d912930653ff64a9972d1ffa406ca29895528fa122449398132e5a3ff449395692eb24a4a962c9490caa4b12c09cfeb2e1d55a6a2994510eae62b4ab45293ae5a3ff4a29901b28fa25544a497350df64b9c24489271f913ff6b9689271ffa1544bb089550f9e1f4424492929ffb3ff4c09914712aa254420c813f02b6250cc08818f04160164a9a83732a9e5f8c9ba989d206e4ab4043976f2cae4c641439582a28f5cb44a489550caa451c2a889272ec21f3c3e8848921f9451e4a486fb0caa5cb4b91914713ce155c87586170c3217ac30d92e71cf6418499b930710c61cec3d350eba28e279c4a4972d1fba2bb4b638ffd228e43ac4a4854515ae4d648ce8943275e19544f3943d16c23e8c91c989b17da4f6cb96895530264f6463b9009198e5524a8a93f1129a56e46d097d52a3a31fc77395bd1aee554437d8059222e25440ad97231a06121424194df17565fccaf491a1199e4efc674976722aa494414697e12d613f7647e9336a28f255449384891292195437d972d287e451c2f594ad10c644d2a6fc9491ace537ca538201032245bc7ee86a73059604e4a884191ffa5cb443190090eae2534c0985512a2a250c4aa8373234e04fc23590f31fb6082cbf594b31ffe40443d893b921b658cc3ab972d10c625441b984191fb63ffc808813f08d652cc4a1820b21e6056cb9186210c2223f485291ad1f9a3c6cc4e8f0d00aa3954c0497911e1158ce3cd84e12c65469eb969009198e322c883981313ce15447fe90eb0a8a2b5cbea9247205e2bb4b63936b12864ebc86896c1233a155c3ab91a71aee25545f69515129a340c4a48bc1221a445c32a93f11fc650f4b648da127b62d84a19933f1c225b646678ce92fbe494492f982125e625441b9894d0832056c02584072fee1214241918302fe39d2979d0d32bd22eacb4a58138eae5cb44318927315a469c4aa981312a20dcc20c84891fb63f247ff86230c4a3fcac09d72d124e1d5c4aa98ad234e25242449728ac6740d4c4e4f238fee1fe4c5155538aa25454aa955d5a8c65752b3dd2b722c15f864a884211aae33a4bf0967b21ea350a9e7d47d279d537ea6f95271e46527a7fec9450dc216dcb9689271ffa177c8f1863f0c1a58cc4a286e10b6e604c80d94532b8a4bcab19c9550bbe254cb19894d1ed6457c4a18edf2cc13dae4a9894909124132979d47d25e5457e4a8837326ea04fc20f97eb22be60427fec92712a6251437085b73026239cb9688630eae62b44aa8ffd1ed6177ca2090490996478c7f089510c223aa420c83730f363fec7ff8f0b1fb63d3298dc9132635469e97386190c363fea73ac94d296608ac73a8439087e46da9dfcd43199e4efcaba834f234d53164939888a45b48b44a7589b92922f0488b989a9eab1e7450687a0ae5b254cb96848912a9439e03f831526a54f46028989cae87543cbb7537d929a250c048937d2f965d0c18a807f05f6406419f9352a97f1cdc3d48f64b0a73e4c91e8bab1e8543f697390fca373213c19b9004a54725144a192a32fd646e2c53d4df2a4e3da4c53552f98ee322c883952eae5b5cb44aa94c730a61b84a235853b0a652fc9e890e7129a25544a193b32fd60244105813f08d2254cb9686e1298e1d5c7aa895512a6120c24294c730a652fcbac90e7129a250cbf5809104160afc9e8813f06e611a420c972d0dc2609c86f81b7298a177c8268e972516188c7b385570c4a60bcbe5879b26aa5844455933928f93d564a785b71eaa5094b964f559eaa45c486f969d1be25e54b5f9605305e177c7b3569d92865a7409f8f55041610648af948f255a5eec2ef982f00aa03dcc4f818ca1cf439c4a9924312a9439e4aa8953090e120c24294c730a6250c048820b2e5a4f4409f837308d2106437094bf0eae439c4aa94c7284a5cb2873d0e72d3a45c486f81b928c65314c3e914f0b5654548fb982f2f96078cb20823b21c25a7ac29c949209a5cb29e8c9552e5a4f44a6386e1288d4f464aa89531386531cb9693d1129e16dcc298951297e250c94a8e3308da082c04897392d3a3edc82f895512a6270c4a18e332e7252fcc2992952d3a3edc048820b08da531c9e8894f219a254282fc94d067a5fac82f8f092b323c5c95882252b2a437c32e865f2b125dfc720947d2be24a64786805111ce454caa087772fb156564a68225067a250c048820b08da16dc3709595253210f49e5977f1c825f747dc8f0d05ee50d2acac94d067a250c048820b2b2a43147ef82f71ea2454c02890571fad50d60289434ae73250c71980910416255423694bf30a6254c94a94c72e5a4f444a785b712a21b8432a973925da518c4a682bf2fd63bf478b947d1e16472c34490b323d24a64bfa4efd92aa4ab4784988d02724a640ee86a7216538ce4aa94c72e5a50944a450cda56a433486f865d0cbe5dfcaf8947d229e484ca358e32a19b254cc298955297e250cb968951256a16dc94a969d1f6e0244105846d0dc2518c8668efd23ee5ff47ef92c11e1654547389041305e3efc7848f2f2b2e538a719ce332dd54bb62db865528c61b8448492b52e7251f4bfe92ed0a0a57947b153d192a62554b9686e1298e4f44af5855124862534af790df2281)))) (q (q (ReplayFast.packedGroup 6 0x4f869f08944acf325446aa90792cf13e46a768d42a99b4a64c464e9f9d3e1f24a665823a4ee608abf2d03b2e895f8e92694e729e25f8ab73c8f72dcd477646e91dc9bfb4ad46fe53d19bf24f427abc3451ead53764a48f0b29ba171473d550baa165f92913cce3220e5a32915d22b244e331481d8f90b13b2534663903b313945566b38d6921625a6c1f1810722a93e767ce8bb515aa25045e595af2d0a3aac939514792aa531c6a289531aee121c8a38d032b4d5e16bc28952b0bb0a84c2e5785882e560284ad09523c55ea638186f722093806af48e1aa2ab04244af50c796e62b544a28b612c76431ac2ec04929a14e06a738f312d1d3db683a8eb31ed941569b49054a143250c85093411f51431eb4a93c1218d3f667ec8dfca82f629cb318861282d3be6a138ccea0ab58f4a105703ae06480a8ffc927090e506a863cad51282431cb4a5579aaf25f648ff4ed592821ba42ef84cd11ce3b5482a8ef927026172863d34f244a5f4c75490c6b023352cc085631991658c29bed48b24ba41e46ab5273a18e4892a76d01529d953ee91a94faac135bdc9fb55ab9e1256acb0453f5ace64fd284bd835212d4f764a18aed275e4f72bf1d48b1a924984c0897e2aeb3045c8c05761a7ba56ba8e8c3bf23a13c96b698f2522093c063e38fc29ed33da47874f5b9eb63e7aa34cbc328d23c04c3558519a864d8ab01d02d266543ce4a8813f08d643cca599602a6d7434c93b53f5a20e4cba764ccc7129a539cbe18cef19e24da493a832f1d92434a861d0c30f6a4fd28a3cd45228e253a7fed72d1ffa40244aa848712a54b0e4a7840b25853ff67fe894f26d661444a9536b92aa254c493972d26d6122424397610fa21f3c9739660a6d74dacbac9272a6d74dacb96971f26fa49cc4a1805926d65cb44a28ffd129e25544a9815b08024554a9a841f20da249c7008fb92f525e14c2d95192e3a3abc146904eb0b737e49be894312aa3ff44a78945090e2534b9690670906114cc2d884f308602b415f9348af0b254c9398ffd129e4df44a289550802250ca9a8e012f52098c0ad91551f722534229805926d65cb4786978521b6523c13e904f1d5e5c72700c94f129a114c4a28e01285e5e147d95349929a01fc4a2840102b6250c02c9349203208a471a833106565dbc09497152a560d541079656a85f25344a7822f285d49ce3ab936b2e5a49cc9be8ffd129e25343ab895312aa4a8c9b5972d0e86218c808972d129219549b586fb22514dae7fe894f12a24dac1b08952a6d72554b96936b10ce15444a8937d128a25347fe894f224a01140c989530832056c2008e27124e50dc7c2894921f2534cb0b9826a24b4df44a28ffd12a225544a7972d26d6219c2a889530832056c2008927224a45e487c876329a6616c4278ec0a6d725447fe894f26d60d844a958439bfe610a9c5cdff1c024e2ca5a536b928625449be8945129a3ff44a7895508a64dac210895302b61004241953521ea37e486d804503265e1415482ab2cd63eccab09399311a523cbb784851c564ca4934918ea1eb25344a88ffd129e250c4aa936b0842254487a84692b1a0d3c121983b011242229b5c95512a24df44a2895302b63ff44a78401124e2534c0784192e5a218c645981f16c22bb47ce8943275e40546ab936b198e351488387571aee44948bc8d033112122456b8f7717da3e8cbea8fe32d92491c81793db027e11ac7128e612ea6518c81a96c2a7b725245e093db222e3844a1996d9199e45aa9bed72d26fa219c2a8895326ea3ff44a7894d12aa407c4938489226a1f443e795d521be57ba80fd37d1ffa253c4a689492e5a5c7c826901f12a14df69be97591292254c4aa84892099451e8a3937f21aa48c481f900ea06b250c10581b7255a523c02a9034a6fb254c4aa937d1ffa253c4a684891c625cb48e495ef21be4c727f1d6c7233a51a491c86551fc54df64a98955091241344a44f5b9eb661fa98ed4510c464a2a7edd231201d47262ef91c8a733098c9cc51c992aa253415f89551ffa253c8e489511286254c4a68369304e437c3708f6708323f6c235813f263a082c87983c529663ee4242937ca8c7249ca5a51c992aa472415f894ca3933ff44a78955129a47244a4865512a6250cb968863124e1224a31936d2f26503cafc94ad0ffe1ff42e291eeacf3493c67194f1247a59e28e4cffd129e25544a98951129219543708927239212248a590e31ded606667198192d1943467ce8f5b21a162769258e8b29e24cccb3cd25929fa59e29bac955090e254abf1cd6f201e4354918503fa07e553e92e948b202a355292dcd49228d551e6459107248d48ae9158cf92a8d3e4667b8f90a4f749ec6b6551faa3e496ac08d51f1ac1522ea45925aa28f522c6b0523d99d233f2927cce7249d48ee6738cfc9f273e4c91d4fa79f4e48f2949cf93247949866d09260a467368491952319b4248c2b6fd3512dbd395ea398e569f572bb47d54eed9dda251a8d5cded23555d5e32a97569e6b3cd44a554c1a9822532c28c36912a9505ea0b89429d2b3a54c28545ba8b6252abead7d5129551ee2438954a297452c4a5575d88125d72845d08b12915096a12894aa7bb3e8c9ee52d98ab24b629ebd3d728653e8e7cf8fa2af7b2bb45af8f9d128a2b5c7bb97bca85f50bca3d56c184524ab27fecffd12a5) (ReplayFast.packedGroup 6 0x49848079231249e496ca738ce31df2431c7d48fec9f3f254c244894a9d2b53f474a5055a9ce41547cf52219282251c2858953244215143718489298e121c8a0913d0cba589a910c9530912252a7c8cf911a894a4e7ad9292b13b3d0c9494f5b9eb65bdab0fd61f2ded3fc671c93f5a4063be2bb4d4ef26e543068609768a9df54fca775403a4ee5f94a01572b90ca5caa7cecbab2811430e883924aa717322cb49938aa9af535c9254ea597ae2f64c1a8ea52185588670d9620a933338caf8d5e91df1408e77c8ce29f3f336ca7397c319de33c4b1e9275104260d493857d79ffe4f9a77ccc8b1df140964a486592049450eaf9925d24c2403c918924f2eaa35a49b7914326c53a56af98e94a14f251c4a0895512a6429c4a18489129614e424394c72fae3facae289430ebe4032c4ac25b31153a5692e9239a49e48e47ed51aba9ce386cb108ce2a717441c76d5095a20e5ad2926d03b24995d8691893632ea948de9279230a40f0b2c903526da8ce49b49b15409a812480c64092369eb748d47ad94faac3f625cb63961ea46735c491957559ae25d5291ccd6f2465493e6b797549dcf320477352619aee498290acd7724294cbe997924ea05f40bc927524ba65e492ab0dd61b24954936b0d924c9f473e8c91c56b5ad6a3342938d2712c6143468689760a7d74fac84a5417a82e250ac2fc65530bd37e66fc938aa7ff4ffc4a253fba7f62542a34d46912913b1676296429be737cc8d55757aeae252a74cce991d29434686898949dbf48fcaa34fa7a452551a853c94712a2429c4a989551f4e252476f894b1282531c2a295b30cbe19742438f9f2bc643ccad88c8b1282254c4aa8f9f20462bb4a63848712a2429c1b98fa712923b7c4a589470a8a56cc32e865f2be252642ef86e32c2e340c5f68d771aae2b5491a8cdb2e5a57b45b994fb1756253c6a19609237e2ed4b648f9d2a8e4fd4b39910711ce3fc4c4e922127bd43cea5690f29f3f2544853895312aa3e9c4a48edf1296251c4a094c70a8a56cc32e865f090e3e7cbf695b09f3f254c4aa8edf298e25044a58545128e56cc32e865f090e5fb47d38ad5246a2544853895312aa0dcc4a48edf17da2d847cf91bf233a4fdcb6495471916531c4a0894b0a8a251c3719617128a45b45b9963b2b66197432f95f1090e340c5e18d771aae336c15f903b012257b48ab8bab2af2253c6a18bb5198e2f2c81791cf24964f5ca7890d529fa614442690052b42431ca134fa792aa254c4a091a5128d536e12d84172756569e972988aa1e7218caf88832a6172e1cc02860330b53d5e23490af1eae527ac2dc4691e9656a47eb834f28ee1e6aabcc84905ba55e2b1cc94d121258e28d2d4c70912624ab99c7970c514e8e4a689090f924e8a853c955214e252c2448952a14f251c4a08953214e15144aa894d298e122489e95b30f925cca853c48712a93e765e18bcb1f3a2522924cb85170e492485352218dda48827cecf9d226246926facbc312925bb47868df52bd1449e31c863d224d434686894faa44318ec2639220a7eb322c9fa5889924e121cc4453d192aa251c9e889410dc6616c2a2930b298e585a985d30b12914d862709360a7a3616c4a589a712a93d867b095e0ae4b0eac1d491faa7ff10041c9913ea4db4da4a7350c795da431c5b98b61128a2b544a0926d27fe5c82936cb6115da2b545b990c72e0649b2a83c2672a0e44ea86accdb20764ccaa83ce492a0d6146b71925d30a243527ecc6fb12864d047ec522595aa25044a18aeb27ca489286ad26121aa249c7ed58519ade35c4a769850abc3336caf05403a0763cfa7cbce1d1fad61e620b98789f3b2f0c56a8b611f3e2ed45e58949128a56bc8e78f9d1f2e3a94a01585bb0b62552b81caed1286601cb81517985120a448bc51a595aa25048d29724a9673e8c5e54ee59dca42ca9fdc46f04ce44ec09e9506b0b7531cc2d516d88d6082c09f841922da4feca5993d121e5443e88795e8ae4357a48879720ad232eacb485761ae4a44c48878b612ec13d4e4a485170d46479ab4bc44d08b64792c2dc94130b65a5c4a395451ea6254cad3894130b6536cb4b988918ee251c645910719b65cb42a294cf0eae21348038aed2a8a3d4c2368953311a35dca0d946b2426250ca378ad5246a53ec8ce8fa716e6340c4a78d432a0a5c8cc1b8ed516c258ecaa692392482491c74f848912a53a7e5f68e9f31265b244a68cc72a5e40ec1878451205e4ccc7d594fd2902333c242967919c65f8c77d91d6ab4f57bc2448e9f12993d4e4a08949312612244a95697890e254ac2fc91b0b961becc2f585b929612244a950c999b640ec86454dba9b6616c4a396971ea6250474f984512a53a7e2a295b32c9a197c74f54db8912254ab4bc94b0912254aaa6cad529f62504aa6969716062c04a6d859f2d71616ec2d89412b4e21346818953198e25344a38c7715aa48d4244894b17da624c2a28bc32b66197432f97ed19b65cb481d95ef16e653ec5d5894f1a8658248df8bb5306e5e2cb648bcb16c2501cb1d902f249653c4a8c90791aee610c4a08545109a56c48028942b087355492c9261201e48c486a8d6f2be653f499995492e4a443cad7551992a256c48028942b0b725244a3894112a61224c4955a7890e254a939c44d08be6232c49c94b0df6624ac1bd8371289)) (q (ReplayFast.packedGroup 6 0x1824a5c983f26a25714801890126015aae5b097ff12963ff45f696aa9d932f0c6459323239e4dcc76450f188d6523c0db97ff12965454a4790f11f915aae5d5957aa31755248c5578792860d3c1658951307a53fca53813d1f6e523cbc3518ba6e64cccb4694fd19c6462a860d33329fa355c86095f31ace5aaa9c6ccef2e320bd4c23534792a2355c80a9346a73f4e7c9c656aba6fa38a2846ccef2c7e0bd4846518ba9ce462aa32d2591e7e5192860cd5712a24ccca7e95f324ba49848079231249e5d546b4936f26c60f5c8605327a4c25b8c993539d9e064e72a6dd4db12a55c664a297192da5619692d8e28a753338ca7e9146aec35d84807587ba4b648eab95c9252e55462e79b96e32477547c714556da9e253f49a3d25928cb57cc714d261264d4d164a293451c524b92b33d6172cce4ab2b6ed7ff12961bec4a1834f01225ffc4a590e32ad6510ca9496dd1c9a5192bb1cff9052e0a4c1804fc3a9fa57cc993d24f2462403ea85900ea27b44f44a54f69a9e643449b98ec8a2ff53f477c8ce3228d578ebff894b1ffa2dccbc18943275e2bb45f68bab21a15b164a897812d8942e6c33968b108242e289ed13d0a8a578c984565d92961b842ef87010aa24b528b1d373244d5f264a180912ffe252c87197c9288561264aa809108da6124a3953efaa2a15149f7584985ba6232940cce32a165dac83c91469ee75ffc4a58057015e3dcab36c94b1f52598291cc40d2de13f6ebaa92331fb5450e8a195f31ace4df491c565fad265884b2f968ca5d313749748ad6aa3741d4a8d966caaef331ca19584d92a20f14c2657c3af8655dca7356558eae23cc3d694c89e3f250c78795df1e3e1384b2a538792a256749c39280a4e749cc4aa57c3a9ce5f0c6778cf12c7a49d44109848a8072534663968d2805478e4a2875723c6458c31e86392cb9396677c96869e93254409b94551e9239648bf538da71a3da2be5c0912f953a96752932730695ace43596b32009459e2db894d11ce211c39591671f85433e23680912a52433cbb157ffaffe254a887cbc31d4e25245b9910f268d44565e1894916e625145af911529e655b27e2cfc512994d8680893610f41401ea7d989715ae2bb44249006a44f336c662922724755aa673296a8aac7011c1509562a40f097c9034f019e022532bffc48912a94e464a8908906c24e44bff918a9edf25449b4946120ea546c6fd84d71ede61ec7979390ae671e64b995819998a2534999923b303241d297bd5b9296947d607c80f720dd459e8b38944a6372524b5c931b30cd52cea7d8b73281a52caabdcb731d4e5c8284fd807300a49241a1909eafa74ecc23482bf300e38e4b458f4b23f61ea4ace568392865c6ca4453c195da625c5b99783296752cc9e096829d4f2dcca7996431d4e5f4a858cd671ad242c4a2b83e300fe0c54abd91f5021a257a8eed2b530714c4e47c87572e4625242e586550df65cfcc0b90cb23e24c4c39b86a50d3e3c3c9658e07117e47727ecc9430eae23e47ec886b09be3f34a3887a6ad332524b4c902525ee418448894e1275158be4a496e70caa5adc83094e12b9a17b4b17986511e25aaaabdc07f065655ea7c3c94310d63e1abaed75d282937f680d8dfca7ff00fc9ff50e591ce253448488470e5643928b3c4cb22cd3f164238fc4a46b211c28287ec9e8b3a64c18557b821e47d2b1bd6372d721c94b5d957b29a6570a9e4d4fb2792625ab43ccdb20765a1a764d1072d194f2656b93c915d94456c4b8b73128a2d7c89894f32d055d16ba2911524793f967f28952ad1f441c663968f1d91425e6b38d6907ca233484b55cb8e7a572a873d0b121ce5a6a744c953091225527f4cc8b2ada4dcc7f453d1a7a22552882ccef19e2426c8d79105104e20844788e88a4474ccc91d93692c7a338ca109222ae5b2dcc5b0972d1289429e645967321853fa6883968ca0ab2eac82a8946a38f3be4bb5cce3247a53f479b94e72a3e5b8c91c576999b65724745902f29e24964930900f2462493caf994fd266648ec9b4963d19c65084bb4968ca4475a349119692a98f48c492d924eae5b539cbe18cef19e24da493a88272d7249c29e8c953128e4f44b96848912954f464a3895312824f443768489298e46944a589490a8a585cbb595ef238e2532bb5c9530912252c9e88947129e5dac4a989c3128246944a4846d0912252c2a294c70dda585c15f8fe9129e16dc85395b30cbe578c9608f452b895dae4a389410dda25349d188490a165daa9e8c94712a625048d293d0a1431bec47c90a0a7a32dcc56a8b612c76254c9e88945246a2eac92b94fb26ba251c66d90a7128225245e193232442253466382bf20763e7c88c8489298e270c243894b17da340c2a286e324525b248e796172a3a57bcbbb894f1a8653c483c92252b6e355492c9261201e48c492795f329fa4ccc7458ee7218e2134802522599b640ec56a92351756495ca7d935d17da5b24914951d2eee53c44a593d112a6096c88c8945080e2d845b989471282250c575922527ca5984b9097b11dce105c7458d5521aa3a527cfd221129a40ec6638bab15aa53ec5e1932312922dcc5b0963b128a48d492b935d128e336c4a990a712823e7c2a286e30912531c2438bed2c2e450468196c9239e3e9caf7865f28665ddc4a78d4321aa53c483c94fd2916) (q (ReplayFast.packedGroup 6 0x3b7c64590e312a202448458757220e11ac5e18fb727fa484cb5397d9175644442a286cb0d8a4c8c56b8f511f125e0cbbb8fdf239e39c48c58f09240e31da7bed7ff12963ff45b986fb30a62fb43808aed312e5824b648edf13f22514bf3985727c2445494384cb28663be483a902f2666338c79f8f3724b249848079231249e5b8ca7384871a053c96b9097ff12965c8c662894d1ffa2dcc37d985317da1c0457698972c125b2476f94a30122336c4a883731aae2f0c38186f721c63ad42438483090a340c792950b108e1d5c048895108d65ffc4a597d90d963df2792d66527fa013c7078ded1be202bcbe59423225a55d407d8f252eee53c492c9261201e48c492795f329fa4ccca19952f2b4e103483190eca7fb438cbff894b0df60244845846b0e023edc9fe81b9015a5f227bed7ff129627e4ba48ad712125c8c423875724260d2c70597d922221f2436285af26020d2c68197ff1296382c7fe86fb17861c04576989717564c8c4848b7330a62fb4b0496c91dbe336c6ab895121c65e0c8e79433205e53c47be86c71ea24ccca7e95f324ba49848079231249e5d546b38d692c1e4f7c9b18e5b28fe3c64a738df520453df61a58d031c16484c4848cdb1aae1c0c37d91112fb216bc362915923ee1f648528cf120224ccca7e95f324ba49848079231249e359c6b4936f2a4e4f7c46c947f1e323df477692630e913d4667887d91ea23ba480e94609d6b252cb918cc5129a2dcc37d985317da1c0457698972c125b2476f8c8b0eae1c0c37b89f9128a5f9cc2b93e1222a4a1c47384cb28665a4c77c916520ea40bcc0c8ce30c16182492a8f3f1d69570604895c0ae435ffc4a58ffd16e61becc298bed0e022bb4c4b96092d923b7c64590e312a2528c048908b220e336c1b98bc313f24ebcbf5903b27662eac99197212ffe252c7fe86fb17861c045769897294625445d59323276640ec5b9985317da5824b648edf1916438c048908b220e336c1b9846b1aae27e49d797232f024054af7947b21be542c681974915ae590cb4290a72dda4abc0b180af1d1e486c90c9580a55f51ec68189512946121493795ef2ffe252c7fe86fb17861c04576989717564c8c9d997eb057e438c048908b0eae441c66d837308d6355cad58f0927fa0c4c18782f7255e4a7cc2391f31f723f5c4af81c328925e8ab76d7ff17da252c7fe86fb16e61c0457698972c125b246458bc326464ebc4fc974915ae590cb42967330a63b7c81d90a7128a2d7cc2b9287226216dc890938b2d265dacb4696b5198e434cb188909067a504cb7693cb2a255e06bff894b2e462544a5193b301220dcc2358d571ffa1c0437d90e32f02120ca85848529ae058c05797cb1d1e486c7dc8f33009e383c7eb8f0d2b0601fc1fd9352a9af121c68184852a165ffc4a58ffd12a2355ca5197810906350c37d8bc30e022bb4c4b8bab26464ecc81d97eb057e2dccc298bed2c125b2476f8c8b21c602448458757220e336c1b9846b2b563c249fe8e392826484c63b95c929ae53c4957921b215e15148ff50afaffe2fb44a58ffd0df62dcc3808aed312e5824b648c8b2b925c8c38186f715ae5e0cc1294fd2be64974930900f2462493c85796632b0e210ca8a97d8ae43253c6a295ef28f6437ca858d032e922b5cb219685214e59cca78934729fa4ccc76d938b26e64a1caf4972118ee1004b768b6121d2504c7df816d21e238749564e8fa1c65ffc4a58701294602bcbe58483057e1d5c048895108d61c0c37b86fb2de23a3c37185452c2e5a5a957d41318ee0c3c189950b2ffe252cb91903b17da3ff437d8b730e022bb4c4b96092d921c0c37b83f1081a5f3c957906305b20b5c16895af198e4fbc8c597d91086598a747c0af2f960afc048895106e611ac87b840d1e825f3c747912d09c2013c909879b30b63ffc09b94551cb6392cb9857819a86252cb91903b16e61becc298bed0e022bb4c4b96092d923b7c645875719b61c0c37b89f9128a4f8488a928711ce429cb39938b22ca4354305860924aa121c68194fd1d6b57cc92e9261201e48c4927952723ae3ad290ccfb91c1e3ccab78d0f7081a1054b788f2706264862a51d4a32f024f144a7578192a2528c20b837312a211acbff894b0e02438cac6834f01223dcca9482432f023edc0299365307625343e389092bfd528ebff894b1ffa1bec5e1870115da625c4a88487201225345d5932320765fac6638d0321c60244845875710c6441c5b9985317da5824b648edf19164ebca5197ff12963ff437d8bc30e022bb4c4b8951090e40244a68bab264640ecbf582bf198e340c871809121161d5c431910716e6614c5f696092d923b7c64583731aae1c0c9d79723307e62242428ad72f06590c8e793d72ad23a9464593732d2631dcaf48fbf26593a96b4697e529fa3a943ab88630e061bdca9396632006210c80887fb20e53a9679b925924c2403c918924f2be65b8c6a1982308a6573c91c8ea4a947253c6a294c515ae590cb4293d72ad253c49a3848529fa5f94b468ef926e64a1c91c8c769d4b434c75295e8a47310044a68483057e0dcc025833d1f7e46ccc0595a706260c3c91c8f08b017602ca51532d97ae2f6475590a50d7a40449968fff21ee4ac4ad3580ba5621ec4c05583fae461d5c38186f713f22514bf38e9911ce1b842db91650c16) (ReplayFast.packedGroup 6 0x528ca288eff1e22253c80a8d45198a336cbff894b1ffa441c5b986fb30a62fb43808aed312e5824b648edf19162f0c9d797e7222a59cca19932f128a2d7c662894d19b6322c5768bed090e340c89e94f115ae4a1cb498ef93032338ca7e905530f53c464a6884721c65ffc4a586fb0122422c23688f90eae27e480d986f25a644243958909256a3c2c7889315225613747db93fd1cae484c9dd8fcf25964adc3b9965a9dff0dcca2897ff1296528c47c87570e02438c15f8eff129e114c71896f124de1004c0791f530b6211cbf590e32ffe252c37d8091211611b49fe95ab2fb20b7c16a93eea4df3bfc6a29451090e340cbff894b1ffa2dcc37d985317da1c0457698972c125b2476f903b19b62f0c5d59323275e27e44a78e312bde437cba48ad72c865a1485394f1191659cc242926f220e438c4a28b5f250e44c4370938b2d263d9c86a97cb29fa47444a783732c62434c7fb83ff26514746b5a8ce3228d5bc677f8d4528a2121c68197ff12963ff45b986fb30a62fb43808aed312e5824b648edf2076336c5e18bab26464ebc4fc8373129e38c4af790df2e922b5cb219685214e53c4bc1848524de331ca1990d529fa3c9420096f1198e5ffc5f6894b1ffa1bec5e1870115da625c9919685129e114c15f8ef91d9257a463b8ff72bce08c48e856f199c6451a994d3292bcd3c969438ef919c6451a77fd451090e0afc9d997eb21c65ffc4a586fb0122422c1b9846d0eae528c38186f713f21c0480d97231dfe5ffc4a5901b0eae211c88492b51c623c9277fceff2bde49bc71890df090a5d24aef92ab015e5f2cb7898731c1e5bac79994bd1f7204dc725977d077a5fc4ace87b120253bfea858cc72ffe252ca51945108da0244c378eff0906350cb919079090e340c5d582bf06e61d5c38090e3297e02bcbe5902b0dc6151442696172fb25f22a5fd451090e340cbff894b1ffa2dcc37d985317da1c0457698972c125b2476f903b19b6331cbbb94f1294641e480d8bc317564c8c9d997eb21c60244845846d19164ff478495ab24263c5ca09831728fa31dca9794bf28364354c1a8ad729fa56bcbc1948b26e65a3cc3252ab88021214bff894b06e6114c71895ef08da3c24ad59667255608a4a8b86e107ea50c4bbd804528924612aefd72311f21d5c38186f713f22514bf3985711ce1b842db84cb22ca182431e98012bbe24049804f25affe252cbec8f253071531e8079687298d40ae0b197ff12963ff45b986fb30a62fb43808aed312e5824b648edf2076336cbbb94f117864c8c38186f715ae5bc4bc191cf28664354a7e948b24c2403c918924f24b65a1c7648c7704c2622a77fd72311f21d5c38186f713f22514c2b88e70b6e4594304863d30025b7c3b58efea8a35ffc4a58ffd294623e43ab910716e61becc298bed0e022bb4c4b96092d923b7c6458bc30dee438c9d7945110c61d0c270861d09ae40443d487ab0f5a52548158f03129e351471e96651a064024a6282fd05f225346638ad719de114caf791b7229208c45d5943318ee590cab493732bd253c4b4690d3280649dc8a3572198ee462a781d7231e06474a815d7ff12963ff437b8703294623e4a28861d0eae218c3a190110f561eb48158d45129e135c3d494950c122e1c270910716e61becc298bed0e022bb4c4b96092d923b7c6458bc321c638f4b328d032012531417e82f9129a331c56b8cef2bde114cbc18bab229246dcb4a9433046257a4ab496931df2434ca789403273b49dc8a3502bb0de5c8c815939ca9475ffc4a586fb21c62544a51809121165c84adb8f731f6d3c9678893fcb0b702bc79984e1009e616ab90d4a3012225441b997ff12961c048719721129a3314792894f1a8a3e2420084870906121468197cf240202bcbe58e17015e542c4a89015108e5ffc4a58ffd16e61becc298bed0e022bb4c4b96092d923b7c6458757220e336c6ab8bc324265f642a28bab15ae4c8cbc191cf2ed250cc63b902f04c2467c7f294f11c3a138487b93470f3e53f43d796029c2f385ca11912d01f64e447a0840d08965c2abe7c4871a06542c7c497211e4a253c4a890151a8a25344238cc52ffe252c7fe8b730df6614c5f6870115da625cb0496c91dbe322c87194a30122422c3ab910719b611ac6ab8bc31f6e4ff4bec8bab2a2a151436586c526462b5cbc191cf2ed250cc63b902f240e53c49568f09268e3de4a218df329fa4a6409b8fdf26663ba4a30570bae1641a473191bc9f135c84792894f1a8a33144a697ff12963ff45b986fb30a62fb43808aed312e5824b648edf1916528c66d89452fce4454a19902f2a16121c89e8d03250e53c4b499347303253f2792d721198a2534a51809119b625441b9846b1aae5ffc4a587030dee1c0487197230e563c946a18f911efa121c24184851f1202bcbe597cf1a06542c48497ff12965c8c4238ffd16e61becc298bed0e022bb4c4b96092d923b7c3ab80911aae25445e1870321c64ebc90996a72fb244442a286cb0d8a16bc5d58ad71ea247dc99197832c865ddc85291cf2b3a50ccc23976b20c657c2be7d6651c2e508c89684e101f64e44be790f7081a3c9c8018f551ffe4f9ca0e94d32da13e262438d032a16355ca518cdb2e4225346628f251f223df46a18909108e5ffc4a58ffd16e61becc298bed0e022bb4c4b96092d92))))) (q (q (q (ReplayFast.packedGroup 6 0x58fc38090e32a52138466d89f90df6550c7e88401124e120c21d96ff2ffe252c96c93ceadff5c54b7f91932c0a45e49f34fd1affe252c236956b2d520b24a69870121c654a427089f9128a4b64a8593ceaa87340c662894d2ffe2fb44a58ffd16e62bb4c4b96092d925b1c8df8bc3129e350caa190791fa225145b08ad729e64f048e7951d2eee53c492c9261201e48c492795f329fa4cccaa48c77051e0a6cc4556ff929a211c969872b20c2570c41a96ff2fae5d3a9e7c94d108e5ffc4a593cf0eb61c7c41a95531e1a08dc18183212b854f3e9e7894aa9ab5ffc4a596dd129a121c80458a1a7ae4d347455465a4aa5192b6ed4512ffe252c38096dd28a262844a78f7329a95b76c43846d01220d3c7b982bf255a380cb6e50e9929e10042298369067a096c11890e92bce61749168fb32d956286a8597ff1296528c4fc98a0a9ab543ca6a54a9882e096ca5453d5a7aa5a32c50d7ff1296406ca29947d0eae218c2438837315a6284c185451aa16528ca288eff22ca253cba484871a8a355423697ff12963ff44a6954515ae1c048f68d03198a024466d910716e61becc298bed15da625cb0496c91dbe322c5e190e3275e2eac991913d239e59cca19932f29e2590c72d513d9a0633144a68cdb220e2dccc298bed15da625cb0496c91dbe322c5e1894b128a2d7cbf39115227a59cca198ad7250e4cbcb498ef929e2606467194fd20aa57cc9b1925d2466403cbaa9230aa8b1d5c4a595450a8a4c24a264e5b9cb657cca7e93332e8a33bc678963d25f63be272dd25d24c2403c9189755249e4d8c6b38d691cb623341f288cf28c260d4a4c94e6ae9345944a78d451dfe3554a28809108da336cbff894b1ffa528c47c8757220e2dcc37d985317da1c0457698972c125b2476f8c8b17861c0c4fc90e3275e5fac81d84872bde340c71890df036e5d245d58ad72646590cb429673214e53c479290971cfa5ffc4a58ffd2c862fb4abd95e916c23ca4b6f4e7da7165a4c86a94fd2f7e434cb5a9280a12f5ffc5f6894b1ffa2bb4c4b932315ae590cb42903b19b6441c6458b73128a2d7c94391311e524e2cb4996df21aa49c4a7e96b525013c966818d4529e25ffc5f6894b1ffa2bb4c4b894f2bde2eac9918e3121be5d2456b96432d0a2dccbc1903b19b6331ca1990d529fa57cc792925d2ffe2fb44a58ffd312e4c8cb21968524c24a048078ef9246255ec84b924eaf7f253c20084850906114c15f83692ffe252c025833d2bce5efc7df94d11cfa1ec4ac982df2b0e3d647b35097a12e2d82bd5c75710865eaa8b2d50b2ffe252cb9194a320f23ff480d8eff1aaa5144048846d19b623e43ab910716e61becc298bed0e022bb4c4b96092d923b7c6458bc3275e45949e6922722ca5ffc4a59723294641e47fe8eff1aaa5144048846d19b61d5c8838b730df6614c5f6870115da625cb0496c91dbe322c5e1870313f2438c9d782bf2076121caf796df1a06437c8a49749175659cc8538ad72c8657a49c596932ed65a34b5a8cc721a6442479e804b067a5e5cbe282df21fd4f364a68cc525a6211c884872b12124ad49e68f0b2fb22b5c26e949d2f064f048e7967328664cbc8ba8d03299e0c047ff97792d565ea48e3517588da5ffc4a5870121c602c48ba82c927765beaa60c33d29825082913d165294641e4bff894b1ffa406c77f8d5528a2024466d8757220e2dcc37d985317da1c0457698972c125b2476f8c8b178627e487193af1a86489cbff894b2e46528c83c8ffd20363bfc6aa9451012211b466d910716e61becc298bed0e022bb4c4b96092d923b7c6458bc30e0627e487193af2076121c6818bab26465b7cad79673214e53c492c9261201e48c492795f329fa4ccc745938b198e57a495a964325d260e2913c94d198a4b4c88492b52a864f347858b6115ae4c54a7993c1239e59cca19932f244e2eacabd5227998a253466d8c8b2d263be49138ce324aa4964930900f2462493caf994fd1e7e340c81680b123215b7e47c875717ae2f6475586bd214a4b2cb6f84e12dd54596a5190792ffe252c7fe8eff1aaa5144048846d19b645947be95ef21be577a7bec94d198a3df28b2c94b0e061d5c37b972313f2251447391650c1218f4c0089010b6e615c47c8d432a823ad43b596de9dff542ca5194511dfe3c448459201129e61ec200894d108e331404887572ffe252c38086fb21c6121c68191ed1dd2534c83996eb1c1e560c22392049dd300fc057894f08023514048846d19b65ffc4a58ffd16e61becc298bed0e022bb4c4b96092d923b7c8718bab090612147748df11bda0dcc13095a71c3a5c941d692052ff210f49614ee99dd231dca97977726663b24a7893a8a3db2bb4bff894b1ffa2dcca79978316c244f456b4ee9affe252c47c870121c633bc67896a1104e50dcb7d92131c165f6496587d90fae1b2c774508bb0f6528ca288eff1e22253c80a8d45129a211c66290e32ffe252c7fe86fb0122422c66d8757220e2dccc298bed0e022bb4c4b96092d923b7c6458bc3275e4ff4909834b2fb22eac68185450d961b149918ad72f06590c8e7967328664cbca7891ed240e5f0a8f6cfb7012211b4bff894b1e124ab4ae88e712ad64a647ef91ed1dd21af496557c3998a2f0c99191cf2866253466d8c8b18ee458c76494fd19c6522cbe19864b0f7) (ReplayFast.packedGroup 6 0x2fb4ad88e99090659fc6459833220e114cae384011c62573c86f81b72ef63f24b30914b29864a2c5d58dfb1bfe6014aeb812b2a2a2bb4a8b8ad716c262047a1920327ba5a6cbea8fa31df25cec9238ce327ae5ddc91e8f3f2ed63cdc6aa9147078a406c85e92ab25ca00fcbdb5833aa165ffc4a58ffd2b6223e48838c8b129e41e480d8d4321c6459c236894d057e3a642438d032076331c66d93af16e62fb47e496610a8a51f45768ad7257e1cf4c4b961f281a5f545d5882f2e0a4d74868924720225b249eb97770f524354a78949529fa522c930900f2462493caf9925b1aaa5a1c9d98ef92d16600ab3fd1672fd6024423690e32a6a621c1a7967f29d6421c97295fb2de6542cbff894b1f925984a8a946c9d33252c4a286e12296437c32f95ef311a253c74c85b7258260caad8d167129a121c68197eb08da438cbff894b1ffa25441b995b12766441c5d5911528b6114cae384011c62437c8a5928b2a2e5decc07929f2862090495692e527fd516ebff894b1ffa438c8b3894d090e340c4a895b1220e2eac88a93b31aae331c9d7894f1a86542cbff894b1ffa2dcc7a18c8b2076336c5f68fc92cc215145768ad7312e5f54a0690d126ba491cb64977727ae53c486a94fd2be64974930900f2462493cbaa8d671ad2583c9b188d92d0e60d4c018ef8aef75ffc86f94c32ef625327b0d755242a403c8918d6b24f6583c7b0511596e63d0c6458d57129a40ec6638cdb17da252c4a28b5f313244c4370904d2cba3e84923987f22962bb4a34977721be4454b6495ef2a164f5c4a78d4328b653c494395c92d26430463b55c999162fb47a1935d2d9257246a1894f198e25344a28b5f22625094a79953f304a3fa4a7e96872be64d8c9be8fdaa2cf459c4a697ff1296121c8044eab9d564d3cc015381abe64974930900f2462493cbaa8d671ad24dbc9b193c72701600e5b98bed240657a45b098032c85459e8b390e3275e5ffc4a58ffd16e62fb4bf5846d057e40ec2438d03298a4a24bff894b298a121c871901b28a651f4a858fc90bda52b44319134a513253c6a284532b8e38c486f81b725164a24ba18bab16c262048338c8b263e3d0c56b91070eae218c804874315da5f547d19247315a331cae790112d921ea4a19968b2ad2480ca788ef92fca53f48ad85eb21e648dc869939ca2b7331c236894f2b8e5ffc4a590e3057e38c486f928b31025fac0db97431df21d5c81d8fc922b65454a8b927706d20cf4a685277a1a649dc8a3577b9f725deaa62c48708da459c24190e32ffe252c4a88373298a25441b98487057e024423697eb22ce438cbff894b069e54d4a7f93fb082e090cc0e96c5026e04f4c1d82d105ae3854718944f1e2e1d5cc56964ca98b53146ab848722ce6224a8597ff12961d5c4318ffd0bda17aca569073109a2b5c5f68b7317563d0c9e4935d2d923e9c904940f0bbe2d848048cc71916340c81d82bf275e5c3cc56913515da4b9c36492370e421cec63b952f1ce640447b495692fca53f479b91431a86114c443888b2b9e45649808fdf1f9a513c78e94b4b1135ffc4a58ffd16e62eac7a18bed31122b5ca7d935d2d925ffc5f6894b1ffa2dcc4a88bab313a3d74aa390e322ce121c8048cc710c61d5c1b98d571a0640ec9d78ad729f6542c2428fc92cc21564576978321a250ccab4908f16c244c4826928b11ce54fc5e190df0cba571476295ed246e1c8439d8d4318ee3f2c80894f11fd21ea4bf2949529fa57a49b5508faffe252c7fe966115da2b5c8b3846d090e402466388630eae322c4a88bab1aae340c15f97eb275e2dcc5f6908f1a863e4422995c72b9e06dc91c8c771ed25f94a7e8f3724b249848079231249e5b8cc1190d3240655eca108bc3038e5e4a847d7ff12963ff45b98ad72cc25e0c5f6895117564ebc8b38aed21a2438c7e485592a2a11b42439009198e218c6ab8d0301225faca78908f1296402466388630eae340c5f691312516480c32e95c51df252b439d97e520e64044a7e877126d5423e8a1804b080e0cf4a0992e5246e3c5432e8fbf1e12452c84795831c3a4e54a8b80db1cf239447ff983aa98b1d5c4319009129e607cc0795c7298a3ee471890df315a4a24bbd85eb25ce52b4b878f17308252d46fc92f7255a013c0fc91bd1e660bfc1a281cb27855dee86f84532ffe252c7e4915b2a2a545cadc92852ef600fcb60564da5ce3f22c44d889129548de2ac88630eae51f4a56873b20e61dc48085143991631dc7b497e529fa57cc8a1925d24ee4984869900f2406583c91b536ba6d6450a833c94b20ce15143ad964ca9a310040258fbf23665344c058e6b268960c680d9830a2cf438cbff894b128a5f9c2ef86e12296197432f906122ce024423697ff129625142ef90e30dc2452c32f865d21be57bca9c82bf129e6234c2b93e11d3249ac7a291211e160d3c4a894ff1e2e090cc0e8137027a60ec16982db2a25459e4a688470f8e459c4a7836930ee41cc3f995c30e3e51f47858fc9124625344238945262a13147808fc520424a644818fc727d549ae4319061128a1b842ef8e990b6e52b478590730e7649ac80850e3a75e5ffc4a590e30e02528ca2884852dba5354c43846d01220d3c7b99529255a4ff402994432ad6355472696a9059a3edc8438e471c863c54bff894b08da55acb5482c929a6)) (q (ReplayFast.packedGroup 6 0x59842a2855915da2b5cc4b940d2faa121c6819787278a322c92392930caa1974ae28bc32c1244447c5871f27825b2490995c3239e3814a199673265e60d48b391072ffe2fb44a58ffd2cc22bb4c4b8b7325261954b0496c92f0e4f1464593af21c63f242a28ad7281a336cad8983322622f0c9e091cf2ce65f549238cc528664cbc048846d12a2545424387570cba444490985591f16571438f95c31c0a21a478b90df202a340c1b98d57108e5c8cb1c8fdf0cce37cc5d58bd925ca3b1479c95e91e123be4bb59369237a3c74c2690f72a3560d66a294f1268e53f4999974519de4da477c882710425ae4c1a8bab30054a4e8b391072ffe252c7fe966121c63f242a28ad72faa5e1c9e28c8b248e4ebc66d95b1306644c42438d0316e62bb46628bed25162d8494997ff21c6452ca8b894b1ffa4a2c9d7916719b656c4c1991312f0e10047e4951512a2211c048846d12125004a6982cd0596382c98795ff25ca38147ef8f392b8200fcba65401ab62242439597ff17da4ebc4a58ffd2cc22bb45b9961f21c63f242a28ad725162d847d196c92296545c8b391072faa5e1c9e28c8b248e254480a8cdb306644c42009515090e340ca06855906e6355c662846d17564344a199673265e120c24294011f1620bc78a85af30e625449e28c8b202a441c1b98d57012211b466d8241240e0c1494f984718ee462c678963d2d4258fcb6987d910423ee478c81ff264245bac39d87303724e3cae88df307120e447ef91eb1dae5ae49018ef92ed65a847d78137231161cebff8bed12963ff45b9961f16c23e8cb64940d21a250cc645901508023f24a8a910725ca3c2401f9185227e5a841c7918b2ed631dc77c8fbf1da255ecc3984e11cf22f0ca0c8fd2a52735147f8d61f1f465b249e28c8b281a336c5d590d1286659cc99794f1090612149a394fd26665d14677963d1fe15e1e8b389512ffe252c7fe93af21c6336cad8983322623f242438d032cc2151456b97d516e62bb4a0698970ab2441c1b98d57198a211c5f6894f1a862424bc386550cba57145e196091f163c5cb1c93c12d924b3433391cf17562f64a8e8ec52bd23b9c745932f29e249b477c962129b631dabc3d7ff2cc225448b38483090a5e1cbff8bed275e252c7fe966115da2dccb0f90e31f92151456b928b16c23e8cb64914b2a2e5544ad8894f12125c8c6a1916712a2336cc1991312a2a121c6819293281a625c3ab91071aae3314423809108da322c76f91fb29a60b3416596a7261e57fcab292e51c0a475c5d5976918ee012c203974ca3f75ffc4a58ffd16e6438c7e4854515ae4a4c9d7966115da587c9458b611f462fb4b648edf191656c44a789090e56350c8b38cdb306644c4a8a84871a0650342ac91071aae3314a008f8b0b5e47ec0dc938f1be62eac7ef90d123d650ccb398ed7265e519cb5c94f12406496477c92612e8a3f0a8fdd5b12ffe252c8718fc90ab23ff48b39833275e336c89889512a2a121c4a794011f163c544178b730a8a2b5c949966115da587c9458b611f462fb4b648edf19161214241914b2a2e24243958d431a065034c4b8757220e0dcc6ab8cc5108e11b48fd93bb2f8e09049b7942918ee2eacbb457c7aa2e2b5c9d797ff12963ff45b98bed1e124b9401f97c701ee38eabe3d2932c3e3e8cb648edf1916350c4a78cc519b6519cb5c97c7286659cc99794f124b249848079231249e57cca7e9163266631dcb508407286d47eebff894b1ffa2dcc94993af15da587c7d18bed2d923b7c6a1894f08da336c677946f28ee47ecbbb83452022090411d94f10f521ebc784968b2f8e50cc99994fd2be64974930900f2462493c6b3966f293e529c02781ff1e6549b6ba28ce329fa57cc92e9261201e48c4927926d2ea95e1ebc395b6a853254412095172ffe252c2a295150096101c12f94291c5e3d24acb827928763c32a00d5511212252cb918fc92a2a1d5c423809108da5a9c98795ff2aca0c04a378fdf1ffe2094a009898a6df4dbca338fcd2b7e38bac4cce07245e135cbbc5131b08a542c6818bed16e62d7c7d08945226261fc82696092d92252c370914b0cba2f0cc4c97e70eae441c6ab8951198a3f24b3095451e524444a3e92872f7a21a4417871f1dce5474745932f1ede251479486e12fce1d5c4239857121243942db84cb2096478a7b7c94f278a40547b791c6b067542cbff894b1ffa2dcc8b395b1090e438cc19967f0eae11b49428bab1e8623e48838c8b0906340c81d97eb0122336c9d78bed1f925984803954523da54548848aed24524d7456b894f1a8a491cb6490d12b8e429cb3990df036e1214a78914b25165efca8b8b6118ee4dcc76d90d529fa451c67196b521a6480cabd8b85170e60145e18e372e364bac0e681c709c23cccb24919926f54a16a8597ff2b62121c3ab82bf012211b44a5928521be197474c91e4a50b5ffc4a590e31f9254548b38487306655144a893b306e61d5c24182bf2fd60244236914b2516545cadc8485250a56ac78a81b702ba4444b7a8f4aab572544ad58f0905b25c6c12094a507e25572942c95102c600fc94297b71f72529c1f481371fdd60ce15f809108da252c4a286e122961d5c86f865d23ca542c74cc2dd2f8a4442ad8c75722ce25342438d0320760afcbf58cc7012211b466d90e3275e5ffc4a58ffd16e6) (q (ReplayFast.packedGroup 6 0x434492390111fe65b24a1990a70f52180c86a94f1292a2e1ca7e980329163be493094c6ab6756cc56b94fb2c764d74b648fa72eee53c4985886b27d2401426f94c92d6631dcbb48d5530de22948b051cb93865ffc4a58ffd16e6459c4a6913117563d0c2438d0320760afc663894f2e46350c3ab91071916177c5b089450bde02442368cdb21c64ebc5f689511aae4ecc8e597ff12962fb42a285512c8e2b5c5768f7721a1472ebd592a5239656cc36f8ad729f658ec9ae96c91f4e5ddca788f6110d6401426f93c712a2251420394130ee25fdc9c3948ea78f31dcbb48d671ad2598c9e398751e5651dc97a80e32e354c2eb1d82bf15da4344a1990d529fa522c930900f2462493caf9925b1aaa5a1c77c9703ae064c2c9014f61ac762bb48688f60ac8f253481d8cc71a86441c6458cdb2ffe252c7fe8b7317da15142a88ad72faa591c7b0544da2ce25342438d032ffe252c7fe91310bbe2514241903b057e331c6a1894f0eae441c6458b610bd602442368cdb275e2dcc5f6944d24a62b5c7bb8aed1eb65f547d192472d925ddca78848517564344a1990d529fa3d8483c92bf291651f493097db201e5f14a3592311c72493c9018e5924b53d864a68f5b15da3e8cb648cc728664354a7e903b1a86253c6458cdb1aae57cc92e8f6124c24304807969324625c0c901924f26be59ba7b0ccc7129a350c4a78c8b18ee3da4b4393631ec144c6a8597ff129644c48718fc90ab260ccad88ffd0eae5e1c79491672f0e0d3cc4397ff12963ff489888f921c63f24a8a9661281a56c4048846d2a6a4ab4867820d30e2534ca0f9763311a120c14a828308964d6cbae9030b0e361c49569515108e5594b998f2f0b8e3fd4a3e95d11be61c7c8414f29928a3ca4945865d2b8a61dc7c5987d0e3e5c0443487992b863ef480b881f224d420e7ef9082af0f5ffc4a58ffd226223e43ab91072f0e3514b3090e31f92151456b97d516e65e0c57698970ab260cc66295b122ce336c9d78bed1916491cbf395510caa1974ae29877178658247c5987d0e7a340ca5996c92e0221a4b8291cf286659cc99794f1299a241c48186691eda619c5d58bd92666600c8bf54cda2ce533416697871a8a5034bff894b2262438c7e4955121be61dc681910717da3ff4b308aed312e2dcc32a96092d92322c2a28ad72f06336cad898332faa491cbf393af178652cc8e79673198a50cc99794f10ab219747c595c50e3e570c3ab88f90e7a5c147058f172a2a211c048928d1db2199c81c8ee317562f642709643206257a4be180f91df23b44816922f1fea5dac84093e6a99b56c4bff894b21c63f242ac95510cba3e2c86f913111f260cc8b3846d299a5bf2aa8d7ff12963ff4871916719b656c4c19913116e659847e4854515ae5e0cbc391072faa322c92397e70eae3514576961f198a4ebc5f6914b251655443728b611f465b2483a89030cea388c5d58bd91a064344a199673265e53c4bbc94d32aca5c04434962b30ce480c77c974519c653f4a459261201e48c4927925b29ce5cb48828bc2aef35e1c6a297ff129644c48718fc922ce50341b4846d20ea4a647118d03220e2fb49d78ffd2cc22bb45b9961f0a8a2b5c9458b611f465b24645978319b656c4c1997d5248e5f9c8a58bab21a259cc6629433265e53c4ae889030dca545caa887570ab2155ca8a988d090612140db9779105e1f5c9c98cf109c24ccc9d394fd228e338c77c8f6924063aac63b92cb1f7e3c6cacb9420aef362346a28e231a06441cbff8bed275e2bb44a58ffd16e6587c5b08fa32d92322cbc190d12ce65f549238cdb198a50cc99794f12ba2100447c8757312e024470595652e020c044348e0730ce3ffcb1590032ef2487c9b084e1039a4d6c9d397c3044e556283ad7ff17da4ebc4a58ffd2cc22bb45b9961f21c63f242a28ad725162d847d196c922961b94a8b940d22ce336cad8983322625e0cbc391072faa322c92397e7080223e46a2951506d233142438483090a340c83a94d3059a0b2cab2886920fe21a497297ff17da252c7fe8b732c3e2d847d196c90802322c47c87571a8a33144238cdb0e7a1c7cb828ed91eda3b8cbbb84e10f162eaca7895bf21a244fca198129274d41fea3e8f150b8e3edc318907f17563b4475990d12a5e5ddca7893a6a0eb5ffc5f693af12963ff4b308aed16e6587c7e4854515ae4a2c5b08fa32d92441cbea8c8b248e23e43ab8d452f0615642ab9515198a02442368cdb17564344a199673265e53c4b7e882f1f164e4c2e384e109ae18c483a933329fa451c6718ef91ed255ec9018eab18ee2f0cc0292cb0d464d6c78d8509068a50848f59249045a39fa83accf120ea1f642d48eeaa74f5ffc5f6894b1ffa2dcc5b08cc519b64b9478493a7007e09848c28c772d423da48b193a8adfb1d5cbff894b1f9254547fe9661012211b4705830128de3ffcb7e97051dc61384b51c09108da5ffc4a58e0b28de4d6c78e96a2afcf322c47c8d4516e65984576961f312e5b1c4a58fc90a8a33145f689452fce4a1c82694692f1a557c77c96932d9250ccb3990752e8a338cb0d92551e7e451abc3d7ff1296438c7e49131221256c2a06d50b2ffe438cad891311296253c8848fc8a263542cbff894b1ffa4ebc871916719b656c4c1991310eae441c4a88cc5012211b45b98bed1f92) (ReplayFast.packedGroup 6 0x5f64807979b1cee48c2c3bd5ef30ee25344238f8b106953ae8028aeca3975ffc4a591310bbe25148b391cb2a6a53acc438369278a1004af78927090e5ffc4a585eb0bda25347c5884729d60d3c2ef89450bde0244236875720a260e47ba91df0e3e5454ae1946d283e10ec7db919b2bf63ee47869031052a5aeaa0fc46d283e5d8c14597b0b10f472c8b397ff129644c42ef89452a6a17ac2f6894f310e211c7c5984925a64c3c9738fdf2b821cf4a2555c1869e2544a7f813d2b81621e4a6916708da024489897ff1296177c4a291cb09060d3cad195352fd6421c15f948706260c3c2f794eb310e3854afd8fd71c063ee4029804523013d8e423855123f220e42bc8f62b09353ac15f9848a3030a0c8c084852921472ea8597ff1296459c7fe91310bbe25143ab91cb286261f447c94e9198a17ac2f68f8b1c16211c1b4910719162d840488cdb275e2dcc5f698911e6a623c57696f715ae5f547d192472d923ce46aa84871a0660e47ba871f0e7a4ad4a8a95c32e0a3514b338def28de10ec8cd8bab2bc650cc81794f115da5ffc4a58ffd11f21d5c66d93af16e62fb483b82f519de4ccca7e92811df23aac90198052d163aa478f546f812211b4a378e65064e37ec91756678eae5ffc4a58ffd30fa23e489885ed286217ac8e585df3122121cc1c873d2e0a211c7c58f750d92545495a91671c16251420083690bde0244b3396a308763edc09497af2bf6464cb8a8e631f7238848278f1b09c252c478f56a38eae5ffc4a58ffd30fa23e489885ed286217ac8e585df3122121cc1c873d2e0a3e2ca74871f2b86211c7ba86c92a2a121424191670bde2514705840108da438ca37988d104e0c9418e8821245e4a64a488f0f008a5a8ca1c84e11dc9466e73183212336399c9f34f39affe252c89885ed0bd662448b385ef0bbe25143ab88f929d23e2c705884708020da4048846d090e3ce4c1c8f750e3e1cf495a86c92b865c14702907707565ec48418e1301f23ee49179069087651ba841d7ff1296599cae08fb721063de283bc09108da0c04b5d90771f6e3c748de587daa162eac8b397ff12963ff489885ef0bbe472ca1885eb0bda3e2c70594e931223cd45b0988f1916441c56b97d5248e2fb49d78b732dee2bb47d196c9128a25442439839012211b438f95c31c0a578c2428483198a336ca19902f108e3dd4a8a8d031e7240546ab840106d21d5cc3e82cd1f6e00fc9c68951202a355c2ef894508022d842f78fbf1da25ec470e84e121ee4234814976b2d164fd29c6cc77271a462ac3ed1672ffe252c7fe91310bde177c8e594310bd617b47c58e0b29d2624479a8b61311e322c8838ad72faa491c5f693af16e65bdc5768fa32d9225144a8848730720244236871f2b863814af184850906331466d9433205e211c7ba86c930fa21a46818f39202a355c20083690eae51bc8bd8ff11c723e6c6a2920311162214b918909261e3be485996a51fbe5dac8528e712e321e142068fbf299537ee6fd91bca9d35ffc4a59167226217ac2f68f8b1c16211c2ef894508020da42f7809108da0afc24395c72f3653a4a37960d1c620b6416f98391eea4cf478b9515289e4fbc9569717272200fc8849196a8635ffc4a58ffd2262177c4a291cb08021d5c8838c8b0bd617bc8b3809108da336c8718b7317da253466397eb057e40ec24384532b8e120c6818e312b9e06dcc408bab1e863cd49ae96c91f4e50cc853943111f21214c478ad71ed2154443593e92372137cb5992a51ffe5f3463b95a3061e4dcc071968d2346439c82281f92b71468e8d1976b007e4aac6aa4f69a2ce11b44a697ff12963ff447c90d5090e340ca7e8f372b8e2eac89885df31020afc22995cf2076331c6458b61128a336c9d78b7317da2bb47b4916708da2534ae38bab2ffe252c7fe91310bbe62040db84871a06251424197eb198e1d5c5b085eb0bde02449d78b7317da4054955970323663be486996872bc2547cc088e289ed335549408ef91ed2480ca608c76b11f623c4a5570395da0afcb815431affe252c89885df22ce11b44a695c7310206dc2438d03128a120c81d97eb198e441c64585eb0bde024466d89511aae40548c592ab236631da79ad8971e6a2bb28d9c0af129a114c15f840106d20cf41188fbf236650c47cb51cbaffe252c89885eb0bda459c4a791cb1f161cac4848e0b2f1e4ad497392d3246a0afc18b946eaf1f542c8e59167012211b4bff894b1ffa44c42f585ed1f16382c4a8894f0e565e3cae18e05108e621456b8d572e46350c8838c8b0bbe2d844a28cdb275e624457697d5248e121c681987d10d22eac5f68b731eb63e8cb64963b12123b6466290d1286640bca78926d1df23aac901935f209642e2bc7c95106e65ffc4a59167226217ac2f68f8b1c16211c3ab85df128a024423682bf090e120cbcd94e9276651bcbc7960d05ba0b6416f8e3123ca4cf441a92ad27de46f409b84852319472ea8591caaa4f137ca9398a71eae161c7908ecb20064b9c77987a29cef46f473b924ea397459c4a684871a0640ec6638d43129e1d5c8838c8b2ffe252c7fe91310bbe2d844a28cdb275e2dcc5f6944d17563d0c8e5907911f256ccbff894b1ffa23e45b98f430bd640ec3ab91071916177c5b0894519b62fb42a2855128fa20bc56b8aed1eee5f5477993f91f46)))) (q (q (ReplayFast.packedGroup 6 0x52ccad7951d0df63f242ab8655266e55c4a1f894527e2355c4a897291a0651d44a78d431fba1f1c41887cf105652b44a68cc729ba53e4a5486a318ee3a145d58ea72bd249346b493df10fa21fc75e531b9cba200440198a29fbb459c4a497ff129619547fe86fb129e350c8268b611f422fb48be8ad729f656445b98f5b221a5b2488b966112864ebc5e08aed296656bca8e93372ae2452c372894527e2355c4a897291a06441c3ab8863201220f44a68cc7108656e46fc9575295231dc926921d1fba4c6a926cee71d16386cb10924d2fca55b2a54c37300963ed4a545729890e254a99bd7ff22ce254c2438757129651d44a486fb266e5ca42f685eb216a52b4bc498ad207a52e44918925108623cc30a92c4ae534cdc4318757129651d44a486fb0caa452cb9486df0dca249475089d511e64cd475088f313aa218c3ab94751292195483293151fc23d4c48987f720d541963e888630eae252432a9065295a1eac2e28f22a66b40f4421933512c2244c7a991e71fc21474a9b90649e473c8c808533790c61d5c4a589490df619544f385570ab242d4bab914b0dca4cdc47e88f320ca210c3d5883d202252b43fc87f7208d4196a3a89490df6195499a896129ba244c39d8f5320c93a86431875728ea252432a94b91d423aa47a98f4d1226400c9a8901109ba1ceca8650b590c61d5c4a486fb0caa4b9c39d9011216a39ec30a86131ff54cde2ac855713ce218c3ab947512921954a5c93371ea6145c35189132ade400caec516792a65ffc4a5916712861544a88865d0cbe41847f596092a22437caf7894cac135ffc4a595110cba197c8309167128615447f58d43129e5ffc5f6894b1ffa459c575989716e6544432a96092d92197432f90612d8e46fc5e189fd21be4aa44a185510e022534663981319b611b481d82bf311a2eac93984512a16121c24289c325aa511c68185ef128a2d8484f94f329de5474bbb94f1270241e48068c772ec66252806cd032a924354a7e948b24c2403c918924f24b65a1cb10900d1f614e062438d0313862eac81d8cdb1a86253c2a889511aae105cc4a8c772a924354a7e93811c363ec443591feb0275ffc4a595110cba459c4a185512a16121cc095511affe252c8b38943248654427f5d50b090e3facae651f9ab0a3b0c8fc5511affe252c8b389430e021544a8889452552253497f8369080251eca858fc91fd65614b87846d057e57bca9e97632f614bfea85894d25fe43cc8b38943090e121443597ff1296459c4a18551226a3fac4a787010eae5ba426f8f87200a23e47fc8ecb1ffe4b04b93967b0f4d3fe6bff894b22ce250c38085512a2225143ab96e909be3e1c7fc88f91d963c74bd08fcd2b954bfe4a692a921e65ffc4a5916712861c042a89511128a2544a7f8243026e12144358ff9857e11b424192a92ffe252c8b389430aa21c04b0384df1ff24bfca3996f305320a1402294492eb143cebff91671296250cb74851b2a16252c2a88feb2b0a121c87952a9affe252c8b3894324864aa2718c94b0aa23facac29890a5534aa44a68e3121be57ba718d2a9129a331c8b389432ffe252c7fe84df10d61d5c8838c8b16e62bacb0f98970aa21c045f6951108da571c81d8e3131023facac28bab1c1a4d747d38d03200a494cb8796c91d9a336cb3697a1214e25446ab8ef3202a462c808877118ed4aa6bff894b22ce250c921894f25525ffc4a58ffd22ce250c38085511f0e5ba44a691310caa197c7bd92650faa40ec66d8cc71916441c57598972d8e2fb48df92472eee2dccb0496c917562f0c99197232c0e21ac3ab965d308a25145b0950b2fb647fc68194f32cda555456b91cf1aae3bcc887943330ea3be4c53976aa5535ffc8b3950b1296250c3808551129e5c8c7c384df10d61d5c954848724a64014bd58ecd2f423bcc77a987520224584c348fcca263250c4a585512dd221ac3ab87ff2fb5459ebff894b22ce44c42f685eb2396437c32f86cf0d9a4184c3b92992b8a211c7c5984510695716bff894b0bbe2514a9a834f0bda571478b90df0bde0244236894d2fd60afc2418e031c2a49ccad19087290e57ec18796f31f72014c0229180a5335ffc4a591310bd6472c32f90610bda1b343679299108e3e2cc228834a533270cbff894b1ffa2dcc8b391cb129a2eac7a190df08da0afcc46929922621b3436784872f56340c2f695c5289a3bd477985df128a120c81d8cc7129e1c84b918d431e2e17ac32f90610caa2f0c5b0809119b6438c9d78bed090a3c247d488f920f25404576989729e6582499191cf2d923e9ca1990a721aa53c4a7e930b29162b5c93098152836403cb2797c528d648c471c924f2d2a496caf48e589e135ffc4a58ffd16e63d0cbd58d03129a0afcbf58cc7129e5c8c6a1910719162f0c2ef8b61128a17bc048846d17da25446ab93b31e12355c4a88f431a0640ec6a18fa10122336cafd9809292e5f4ca1681ff30fe3d5cb0496c91f4e5ddca78925924c2403c918924f2be653f486a94332a5e53bc94d94eb29e53c267848f61201a21acb2a900509be61d4897952715ae593c3b894fb2c7661ac63b96c91f4e5da27b0cd572ffe252c7fe8b731e86253481d8cc71a86253c5e18cdb275e2fb4576989729e6582499191cf2d923e9ca1990a721aa53c4a7e8f612be62b5c92e884d24c2) (ReplayFast.packedGroup 6 0x40ec8838b611f4256449238cdb214e624c56b875727e217ac6ab894509061bec9529517175615447c88aed1d4e1214af4938b2d265dacb5a97d32c61545e9d797ff17da459c4a58ffd16e6252482686551e6a5bdc88696c9220e322c5b08fa12b22491cc498ad71aae51d481d8cdb128a1bec88b8bc12a2e4a945d5855128fa4c8c57695af1d4e429cb3995e929e24e2cb498e59198e24243e4911b224649b4c03927aaa2b54546a18f9108021214aba94f915da6244663918b18ee481cb05948f2fed5456681894b2e46624c3ab91071916355c81d8cdb209a2d844a28655222e2fb485394f12a2a2bb42a8989109be5384bd28cc728664354a7e95f324ba49848079231249e5d54b31936311fa5a1cb5993d4aa2b322cb398d0315ae1d5c6ab8e59198e211c7c5883522465454adc5577929e351480a8e23090a340caba94f129f24d1c57694fd312255dc86a54f995ae322c90e927127165a4ca7c55758eae5f4ec0297d2a95f52bcad7527bac625ad2891cad7220e322c4a884691aae0afcad4921d24e24e2cb4996b521aa4324b4395f326c64974baa9215201e448c6b5927b2aea5784705979aa7e351d44a88469057e5ffc4a59167129241344a286fb0caa45f49f88fc929fe60f4727950b12965984ab896829f93542c88397ff12963ff45b991671292445c5e08f9322fa2b5c7ad910d17da5b2476f8c8b0caa41344a293f11aae2544a3a903b0906336c5b086fb2cc23f244a18aed2a2a4ebca5995b92b5e59cc86184871a0656a490e927127165a4cb5a90d521925a1c79b96e324ba5dac9308f912ec156a63ab98052fa60d44ad44e59a8664354a7e95f324ba49848079231249e5d54b079363243a3962a3ad7ff12963ff48b389490df61954a3a97291fba172cb8e97351cf65cac4a997ff1296459c4a48fdd0df61954b9a97292daa17b42f594ad20c25c7c66388472c5a41cab8fd7ff12963ff48b38fdd2e3e250c4a4904d128a4cdca9a97352daa514c4a791a515ae603cc0f8d5516c23e845f68aed312e56445b9961f221a5b2488b93af17824f04ad7951d28ea120c24285eb20c217b4a5689271a8a195448d8f531d0a1bec2e58e7b0d4e5c7475797291a0658b4858883d249a211c8748c76ae57252c4a688470f8e5cac2f592e720c21c7c83987f12b855cae4a687c7108e1a7c4a5972b0df619548a586e50ce619d49ab93ed21de3adac07d7ff12963ff48b38fdd2e3e250c9d7894915da445c5e08bed2bd22eacb21581faffe252c8b38949209a3f74b8f8943266e514c4a783692daa251420097350bd641842f694ad124e114cb94981f301e47d4bff894b2e3a3abcb8f894312921bec32a962d069e6104a2e94b4adab5ffc4a591671292195437d96d52ffe252cb9496712012331ab38d7ff1296459c7ee971f1286252432a904d128a4fc48be95b90df6172c73d9453129e114c20083690d4e59c4bc9906eace35ffc4a58ffd22ce3f74b8f894312921954826894527e245f4adc911717da2b5c5b08aed17821bec2e58e7b17563a9caf48fa1312e56445b9961f221a5b249d793c12b5e5474a3a9453129e10041b48d4512363d4c74286a72e3a5ca468193371aaa543c403979328ae59c492691d918ee43dc025825b1f6a569aa29c9490df619542e58e7b2e6a5c74b9594752e46406ca299831260e4184973947d262a617c39c87f51ec93f764a99729266e459cbff894b129219547ee85ed0bd652b4a5597ff12963ff45b991671292445c5e08bed209a251499b8fdd12a2105c1b985ef312a31dc2f685eb295a5ca46818b610caa4ceca85958ca677253c6a2981f301e1004493910730f24cec83691a51e6a5c3c56b96f712862bb49e0910d2e7656bca038cc726365db2a03cb7317823e4c7d2940715ae254480a8d571292493490e931b1bf25082a55c94d108e52ac830931b20e55636bff894b22ce252499b8fdd0bda17aca5697290caa563466388472956418498d9072ab1b5ffc4a591671fba252482686550bda5ca42f58945266e254420b83730bde52b4ac68d43080261e4229906d08d2571cc1e82bf2636541c1c6883d00fa5112ac6d7ff12963ff47ee85ed2e5217acb878aed17da459c5b98949209a195479a96f7221a5b244a2933712a2105c1b985ef312a31dc88b989315ae250c9d78bc1296656bc5b08f931f4a501c6ab8d0328ea1bec72e958d1cf63cc435186a72f26519cb5c921d249949c656b8bab24e13f76a8597ff17da459c4a58ffd16e625248be8ad71eb64434b64904d16c23e84a7d95910caa1bec4a293f112a2355cb948d03266e51d488b8bc12cc250fc7e4957112862bb42ab93af296656bca8e8fdd220e40549c487c710621f3c41594ad129a331ca6e85c522ee52a43518c7717563a9caf4924d1a8a22244428ebca7135ffc4a5972927124c3c4a891672ffe252c4a486550df60dcc826894522fa59844a1957127e256e4c0f980f2e6e5ed29c4d00912993af675e9388a61f5ffc4a5916712921bec32a914b266e4c3c8b389492ffe252c32a86fb1fba41348be966112864cdcab8894527e256e44a8875710c637e4844983ca61f2534423930f0ce6397473d54f9ad6a5daa98dd31b12913f76bff894b1ffa459c4a4904d16c23e845f6917d15ae53ecac88b731eb64434b6491172cc2250c9d78bc115da)) (q (ReplayFast.packedGroup 6 0x2fb49d78487069e406c4a7836908a6543cc0b93b32ffe252c7fe8949209a25144a7840131261bec32a85512b0a450495292ef0dca58bcae78e1f025604a4a478f0ca7672bb49e095af220e55dc80d894f1a8a121c681848327665ffc4a58ffd22ce25248268b611f422fb432a8f352b222dccb7b910d2d9254749d7989315ae172ca3a903b19b6251437d911717825cfc234905d08ce432c8f88d551d5e1a9cbc990b12d724874773924b29e24964930900f2462493caf994fd21aa3b6c5d59408a7675ffc4a58ffd22ce25248268b611f422fb432a8f352b222dccb7b910d2d925474a3a90a1203635142438d03069e25149d7989315ae0afc81d8cdb222e2f045d58ea72bd23b9c92594f1276653f486a8edb284208dc9d853b3a8ea428480d894f2a1e5ffc4a58ffd22ce2524826894517560da46a2834f275e624c56b903b0906336c5b0911717822dcc5f6914719c64ecca3a97ff12963ff48b389492aee428480d894f090a0d3c15f979b209a251424393af31262b5c32a943f0b96120c5b086fb222e2f045b98bed1ace35a4b4d945722aa0f9402992bd23e2409ca10889f2e865a3478a920f198d4ecea459261201e48c492795f31aaa4ecca6d95a9284231dc7af96b4a91f523cadc5817affe252c4a486552f365e4cb9f86a72195406ebff894b1ffa459c4a486551e6a445c5e08bed203656bc5d59322a0375ffc4a595771ffa406cb9190a1090e459c4a485cb057e1bec32a875711f2605c8ee8aed0aa24af4b73886b09be5a647e687a70e6e54c47878ebf0b0d4776bff894b1ffa459c4a494752aee4284243981719b640ec8268b611f422fb432a8f352b222dccb7b910d2d925474a1f901b23ba331cbbb910731264ebca448d5520f2340c1a78ad7057e445c5e08e8b21aa5daca7e968d1e6e4964930900f2462493caf98d4308a6573ca104e8b95ae3a2cb488ee6b02f23e480d85cb0df64174c0b87950f261cf475692e728fa3b2c89a5421857e5e6ca108f9ca9135c8c1a789490b960afc37d865508d2090ca4483011d5e4aecc51954b0d3e22c445788a3122e4c1c8ea93250eae135cb93862b0c96381a850d7ff17da459c4a58ffd16e6252482686551e6a5bdc88696c91916445cabb90a1275e624c56b8bc12cda4f04ad7967328ea40ec7c98edf19b6429c5768b61128a4c4c4a78d45219235542438d0329e24e2c86a94fd2be64974930900f2462493cbaa8d671ad24d8c46683e52d0e5a2c90e92712d2642529c5d38b2bd22eacb2150c9a62635144a797ff17da459c4a58ffd16e6252482686551e6a5bdc88696c91916445cabb90a1275e624c56b8bc12cda4f04ad7967328ea40ec7c98edf19b6429c5769107128a120c5b095a9202a4874938938b2d265ad486a90c924aa522c7118d032d0e496c92792152462403a989d7ff17da459c4a58ffd16e6252482686551e6a5bdc88696c91916445cabb90a1275e624c56b8bc12cda4f04ad7967328ea40ec7c98edf19b6429c57688f90eae441c2e582bf16c25c8c83c931329f25ffc4a58ffd22ce2524abb901b20f22fb45b9904d0caa3cd4b7b910d2d92322c88b90a1275e624c56b8bc12cda4f04ad7967328ea40ec7c98edf19b6429c576943f128a120c5b0986f090e56a4681920f243a49c4663938b1df25784c1190d521926042a7ccd55090e340ca7c8b85170e601cc02864f0c923f5ca3b91d31222245c9cd5811b0223cdc91d566d91f2252c4a486fb2cda4094ba555a9b00e56a2907d20f307155dea8594752aee60f4a7f8e4f2ffe252c9f885ef12a211a415f9167129241344a2848331265e14abb895108d260f4a7f8e4f0486120cb7497ff12963ff48b38949209a2514a3a82bf27e217bc2f685eb2aee2fb45e0911712a211a432a8f35295e0dcc20b989518ee2dccb7b910d2d924e0c7c98fa52a3a624c56b84871a0653fc1218e5d1aae40ec66d8b610df64ebc9d593b3069e56d4a108301220e3abc92590010d46519c70d90d529fa3cdc92c9261201e48c492795f31a86571c7249742af0b253cae39785077e1214a838e2b1c5a561ca3956e9affe252c4a1855128ea0afc8b38949209a251437d96e92c0e3abc9db96f32b46011408b834d05320a14c364e1ba706552476d8cc71c363e2c7b19674aaef542c8838c8b2ffe252c7fe93f10bd617b4a3a903b19b6459c4a4904d16c23e8432a911717822dcc5f68f352dee564488692472d9252bc853957712866244663943321aa4834bff894b1ffa459c4a486552aee250c2a891410dca4fc42f585ed3122331cbd286fb26824b9c26f886b28ea40ec8838c8b209a2d847d08bed1e6a56449238b732dee4434b648cdb1782445ca5790a70eae355c2438d032c024014a3888fd2022505c3b89720a41b253c6a292551c4648349a3557799165ffc5f6916712963ff45b98949209a195479a96f7221a5b245e0911728ea2544a5796732076441c5b08fa12b22491c66d90a731264fc42f585ed1aae251424193af2aee2544a3a93b3275e322cbff8bed22ce252c7fe8b731292413432a8f352dee4434b648bc1222e52bcb39903b220e2d847d09591248e336c853989327e217ac2f685ef1aae251424184871a0654542438d03275e322cbff8bed22ce252c7fe8b731292413432a8f352dee4434b648bc1222e51d44a894af2ce6) (q (ReplayFast.packedGroup 6 0x459c4a0950b0a8a3a244a5550b92aa254c243950b27a22504431941aa2cf254c8b38949222e469456b5117a2ce252488b97ff17da55dcad7894b1ffa2f04a7d8bab264555deabb894d2ffe252c8b389490caa41344a196b72a16121c8fc9660a09b2eacbff894b1ffa459c4a4904d16c23e845f686552a163cd4ac88b732dee4434b64951d234a2b5c2438d03090a120ca7f9107275e4b4c6a2894f2aee33144a6947519b6251488b8bc12be65ffc5f6916712963ff45b98949209a1954a858f352dee4434b648b61234a2b5cb1d84871a061214241910725a6253cabb8cc5129a51d466d8945222e2f049038c772a9240bca7e93332e8a33bcb1e96211c725b82817c4871a064b4c6a29577198a5ffc4a58ffd22ce25248268b611f422fb432a950b1e6a56445b996f7221a5b24a8e947519b625144a79107240e31dcaa4902f29e24eac80a91a515ae121424194ff0802253488b8bc1291649848079231249e496c8a585ef0bd63b0cc3c8f6322762bb40948ea72e2a57a4b5091aaa297542cbff894b1ffa41345b089450df6195488b8bed22965984bab86e515da3a9caf4962119c6451c882886911ea5482af9cd552be65ffc5f6916712963ff45b98949209a1954a858f352dee4434b6491a515ae55dc662894d16c2251488b8bc131423b9caf4924315da3a9aaf9d5f329fa4cccba28cef19e24da4b1e88271c725be4b46940924862bb2af9d5f3090e340c81794f12a9e49848079231249e359c6b488cf119a0f9c1f28f312d165184940968d2812490c57654ffa20e5ffc4a58ffd22ce2524826894525a6253c6a29577198a2534a3a8cdb16c23e8432a911717822dcc5f6895129fe60f42438e4f0786340ca858483090a469479a8ad72dee5644b1d910d2d9254749038c772a922eac7dc97ff17da40bca78934729fa4cccba28cef19e24da4b50963f1c72209cb7c95632d2a5a3463b8e00a40f0da490394daa20f121c68192d31a8a55dc662910719165ffc4a58ffd22ce25248268b611f422fb432a950b1e6a5644923947519b64ebc5b996f7129a490c57691a515ae3e8c88b8bc127825ceca19902f29e23d0c5d59107191635144a78b61128a5ffc4a58ffd16e62fb475392232bd253f477c8ce3228e5cb46778cf126d2496c413954f28ae38a27a1d5772ffe252c8b38949129a490c57691a515ae2eacabb8cc52ffe2fb48b3894b1ffa2dcc7a1910d2d92252488b8bc11f2648fca8e947519b650cc81792d3129e254480a8d57275e413479b84871a054b4eabb97ff12963ff48b38949222e2f045f692d322fa2b5ca7d8dfd2b5e2eac9914dfdaffe252c6fe89432aee490c4a64dfdaffe252c7fe91672aee2524969894d1bfa5ffc4a58ffd22ce55dc92c950b2caa2bb4a3a834f12921954a1f8ed7090e340c2428483275e41345b08fa117da4b4c8be8ad729f656445b98f5b221a5b24a8e89452f4210041b494ed198a253466d8bc112a2355cc1e846904864eac1c6838f2c6e42ec90e92e529b63b9cb8a8c7731425a84b10902f2ed54966bff894b1ffa459cabb8949090e340c9d7904d16c23e845f692d322fa2b5ca7d959116e63d6c88696c92a3a5e84a768cc5129a51d466d9117178250cc6fe9243205e355c5768bab1e6f441c6458cc5129a2d844a297ff12963ff45b98bed1d4e488caf494fd1df23cdc67192592e5a4c9abd0d7ff12963ff48b389492aee4b4c8be8ad729f6445c5e08bed2f4256bc5d59322af4355dc969894d2ffe252c8b389490caa542c243943f2f425ffc4a58ffd22ce55dc4a492d3129a37f4b919475069e4ebcbff894b1ffa459cabb89490caa542ca1f8ed7090e340c8268b611f422fb4969917d15ae53ecac88b731eb64434b64951d1a8633144a68cdb128a2f044a88d5708d2090cb1b965515da487477398a1205e53c45d58cc517da2524969917d15ae3d6c88696c9222e2f048268b612c765a54af48ee73142252c32a943f1dae2534b2a926d15da597ca04934d2d195e864a197a12b0a1d6cae65655a5a625344a4894b0caa5e84ac287c9090e3d8ab91d7ff12963ff48b389492aee4b4c8be8ad729f6445c5e08bed2e4656bc5d59322ae47441c64597ff12963ff48b38949209a2d847d08bed2aee4b4c8be8ad729f656449239475129a37f46ab8d4316e63d6c88696c912125c8c6628cdb128a1bec32a9117178250cc81796551a86542c5d59892acab250c57585512caa38c4b038925314e2eac75395e91df25d14671946519de33c48d7909b10423bbc9cf4ed7929a242439592d3108e3b5c96685090f9242ac769956ea2fb252c8be93a325cd624ebff894b1ffa55dc8b389490caa33148838c8b209a2d847d08bed1e6a5644923947519b62dccb7b910d222e4ebcc498ad71782253471893c12e7650cc8178aed128a3a9c91195e924aa3be4b49947519b6338c8b38949222e5ffc5f6894b1ffa41345b0894517823a9caf493af2aee25349698dfd1aae441c484872b108e33145b990d3090e340c93690c1277633ba869cc8b18ee434c93a96192be64974930900f2462493cbaa960f24564d8aabbd50b2aee5ffc4a58ffd22ce252432a90a1128615448a086e5090e25244a196e7257a15442e586fb0caa23e426f97ab1fb23a8c31550a1a142459c4a497ff12963ff4c498ad72aee51d415f91171782) (ReplayFast.packedGroup 0 0x955128e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000000080000000000008000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000000080000000000008000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000000080000000000008000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 123, 175, 205, 207, 219, 234, 242] 0x404000800a000000080000000000008000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
