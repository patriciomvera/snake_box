import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc157b2f4)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf85e925a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xdd5b3364)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238440861)) (.fork (leaf 0x1762b45582b) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10fe18268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x122894)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1dc39867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf63ea)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x114e2226a)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x124898)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf05d9256)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb8569236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x4f01e)) (.fork (leaf 0x13e26c4781f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3345688d)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x111e1c436)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x123896)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10760740c)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb4561234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11f637270)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce31c53867)) (.fork (leaf 0x10c177) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x121812)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0x16625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11762744c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdb5af24a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613266)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x126e46274)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10415f) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5588b) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x110e1a432)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x140850))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd1d9c336)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622bc568ab)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13683c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x18628c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd95ab248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x10a139) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x125643274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10960b414)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee5d53a8)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6565234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x102dfe3fa)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13783e)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615266)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128e4a276)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e88c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4d81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf95eb25a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10314b) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd159b244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x105603262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11c63126e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac738af)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe45c124e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11562326a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd85a9248)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf15db256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xb956b236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13a8c4)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12789e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1de33c5788f)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1358ba)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x108e0a264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb5563234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43b839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcd593242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x103163) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x16625c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb035e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xda19426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14266)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf55e3258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d80a)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b8c6)) (leaf 0x1161e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 48 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea39462865)) (.fork (leaf 0xea1cc32835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x87)) (.fork (leaf 0x13e26c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe05b924c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f44087d)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11161b434)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10413f) (leaf 0xcb58f240)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c48821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12581a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12266)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x108159) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x125e44274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6d05a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfe5f525e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11462126a)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x20220430841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b826)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11b806)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcf597242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be36c6b8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb2362)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x134838)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc05792f0)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129e4c276)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11e80c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf8dea25a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x10114b) (leaf 0x12689c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110619268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x131832)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11be3026e)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3945a8a5)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x114e22442)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd7da8248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf0dda256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xb8d6a236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13a844)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5602c)) (.fork (leaf 0x17e27c4d81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12781e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x17e2bc4f88f)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13583a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1328b4)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4d62234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121892)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdbdb024a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xba15426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1578fe))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b846)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc32855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x7)) (.fork (leaf 0x17e27c4d897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdfdb824c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e440879)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd259d338)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2a4538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11de34270)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcad8e240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1288a0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac578ab)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10c611266)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xbbd702de)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x125643484)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x12223c46889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x113e2043e)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043c841) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeedd63aa)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x121e3c272)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9611421803) (leaf 0xced96242)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1035ff260)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1378be)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10e615428)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12964b276)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc2d7e23c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x17e2844f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba13425845) (leaf 0xdf5b724c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x105e04262)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x138840)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4c821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe45c1380)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd8daa248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0xb9d6c236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x10716f) (leaf 0x124e42274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d432835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3545a895)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd55a3246)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b264)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d5254)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb5d64234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcdd94242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x150870))) (.fork (.fork (leaf 0xd219431825) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f63ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc568ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf5de4258)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128649276)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea39452865)) (.fork (leaf 0x1ea1d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4e01c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc4087f)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a473869)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0x123816)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x107607262)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11a804)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x108177) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12589a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ce12422)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10c159) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf625e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x17a2d4568a5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x114621440)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x124818)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x15229c52889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b8a6)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb7d68236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x122e3e272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x122814)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1348b8)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf7de825a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a64d276)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c145ed4f4f9e0a2f6277dcefb15ed3d3677d8af49e973bec5794f499df62bc27a3cefb15dd3bb67768ae89e8b3bb45734f439dda2b927a0ceed15c53cfe7768ae09dbf3b7c5654f3d9dbe2b2279dcedf158d3ce676f8ac49e6f3b7c5614f359dd629a2799ceeb14cd3cc67758a649e5f3bac5314f2d9dee291a778cef1146d3cae7788a349de73bcc5144ee79de6289a77eca191dfa3b9c5054f299dfa281a793c90d0d413c9648684dc9e47241c0834f21921601d278fc90700793c763d7891c9e370964344891e9e331a6c4194f178b7a26542dd4f1587a60f6c4908f138a9e16ea788c5c10a821682787c5290a5624ba786c91f0d02211440b4f0b8d02211435b4dc99b923ae2784c0c512213c1e5f9869f17e93c165ea8ec717ad3c0e30c861b0c3a187c75f8f018e5a1cbc4974ee3922a08a42ac860c9dbb017c02d4dab92320a646d582a09dbf2afc7628ac09ddb2b7456f8ee98ab6157448a811912413b96566895d159d3b8657c8afb1ddf04d42be89129df72bac7668aec9deb2a4c0598a949dff3bfc5528a93152a3bd477f8ef91dd62a9477d8a5914d229ec77f8aa715062a3277aca6d12aa29ba77dca951526293c4a68a509dff3bfc77d8eeb14d63be452e8ef5149a3bc451e8eef1dc23b947748eed1dbe3b746c38d8513993b7676e89da9dbf3b7c4f44eed9dda27ca774cee914013b967728a109dc33b845104eef9dde28ba77dceeb1df23bdc7788ef314fe2a045368a6f14d2296452d8a4f14a2292451b8a291df63b9c7718a09141628144fc8e2f13ed3bee50c8a13142a02f477d4eff95062a4277ecefd13ea3b044fb4efd9dc627e277dc50912213bae52f8ecb14c13be677b8ef514953bde77b8ef91dd63b9c7718a1b143a28545048a0b140a27e471689f69df33bcc5154ef79de228e277acef51de63bbc5164ef59de228ea779ca231d922892778ca311d8628ca777cee11dd6287a770cee51dc2283a772cee91dca27fa774ceed1dd227c2776ceed1dde36146c189ca9ddf3b744ec4eed9dbe279a775cee11dce2832770cee51dc227f2772cee91dca27ba774cee91dd6360c6c089c89dd73b744eb4ee99dbe2792773cee11dc627ea770cee51dc227b2772cee51dce36046bf89c69dcf3b744ea4ee59dbe278a771cee113d63b8c7728d7d1af6270a772cedd13a13b8e76f89de9dc33b847718d7f1afa2712771cedd13a53b864f08edf9216277276ec907139d3b6e004898f00153b66004898d00153b5e004898b00153b56004898900153b4e004898100153b46004897100153b3e002893f000d3b36002893d000d3b2e002893b000d3b260028939000d3b1e000893700053b16000893500053b0e000893300053b06000893100053afe486890912553af6485890712513aee484890d124d3ae6483890b12493ade005890500113ad6481800a9d6724040054eb191fe002a757c8fd00153ab6474800a9d57239c0054ea9916a002a753c8b300153a963ed800a9d471f640054ea18fae002a74fc7d500153a763e9800a9d371ad40034e998d66001a74bc6b1000d3a5635780069d271ab40034e918d56001a747c6a9000d3a3635380069d171a940034e898ce2000a743c66f00053a1633680029d0719a40054e818cce002a73fc665001539f62b880069cf715bc0034e798ada001a73bc56b000d39d62b480069ce7159c0034e718aca001a737c563000d39b62b080069cd7157c0034e698a6a000a733c5330005399627980069cc713c40034e6189de001a72fc4ed000d397627580069cb713a40034e5989ce001a72bc4e5000d395627180069ca713840034e518972000a727c4b70005393625a80029c9712cc0014e498962000a723c4af0005391625680069c8712ac0034e418952001a71fc4a7000d38f625280069c77128c0034e398942001a71bc49f000d38d624e80069c67126c0034e3188f6000a717c479000538b623b80029c57001c23a80049c53001c23980049c4f001c23880049c4b001c23780049c47001c23680049c43001c23580049c3f000c23480009c3b000c23380009c37000c23280009c33000c23180009c2f000c23080009c2b000c22f80009c27002422e800a9c23002422d800a9c1f115c0044e0d88aa0022705c4530011382621c80089c0f10dc0044e05886a0022701c433001138061f680089bff0fac0044dfd862200226fdc30f001137e618680089bef09bc0024df584da00126f9c26b000937c613480049bdf099c0024ded84ca00126f5c263000937a612280009bcf090c0004de5848200026f1c23f0001378611e80009bbf08ec0004ddd846e00226edc2350011376611980089baf08c40044dd5824a00126e9c1230009374609080049b9f047c0024dcd823a00126e5c11b0009372607880009b8f03bc0004dc581da00026e1c0eb0001370604280049b7f020c0024dbd810200126ddc07f000936e603e80049b6f01ec0024db580f200126d9c059000136c602b80009b5f014c0024dad80a200126d5c04f000936a602680049b4f012c0024da5804e00026d1c025000136860028023000d367e0028021000d3676002801f000d366e002801d000d3666002801b000d365e0028019000d365600080170005364e00080150005364600080130005363e000801100053636000800f0005362e000800d0005) (ReplayFast.packedGroup 6 0x404a77ac8a51f213bae7d590449df3125424b8ef78566246a77fc91f063a0ecc1a54f3386e2248279acec108f93b7e2c785871d753eae0818fab12253bb648a85510c36183a77dc73f0e7a3aea772cc4905a6312a860d0c11dca3bec7768f3d15b63b7c79a8f331dfe3bdc77c8eeb15762aa455e8a6d15063bd45368aa9147e025c4874ef5948e296c77a8a6f14da2aac5548a4f14a202c428089109deb29a452b8a6714fa2a3477a8aa09e673ccc53b8a8315153cd65418f35151a2a8c77f8abc9dcb3b8458250c196322c5c8608b071dca2c22860cf3d15ae3d147a68ef39dc22c0a79ecf3d1de63bc455190c11e6a2a3a779cab91de22a745498a95156e2aac4ab8aa89de343045418a8aa1873cc453950c19e623ccc53c4f319e6243048618ef11de642fc77e50c39e0e2912860d0ad14a942fe85f8911142a125c50950bf942640d450a50bd978e3b445e450bb98023b3c60150b9923a303c36b8c10a0f3247466087c3197d42de85b9079123e34944498d22a16f246485b9079123e348c44a8d24a16f244c69183c91a4941e669190431a4940b68168d4d20f2352a816d02d12453cb66b48ed91ad542d66b88edb1ae53cd67998a7d1e6a42b477c8a589e673ccc85a8f071e5942d68568a569e0f28fc487806b14813b8657c8ee1122e164c57d50b3a1662fd45f98f0704c22482859c91b17e61a745fa50b183862452857cb7d03c22dfa856ca4f1f522942855cc4318ae31646248c4b187a25f461950a992421bec37b883ca14f3afc852cecb1d79428e3418764a143153c2dc509f8cfe1bc284ec71d212d426e44c888310fd4266683838f1a11425e3908ebea12b222443f50938fa21a8a848cee91f5218240e1508f8d76221c43f508d85b61c6c48c508b923622ac7c8908b0d2a4222845d0650e0d42267c88ebaa10f341c1c38d08a10b16dc83f8e451d7d420e48f881713622062840c9111cb2398c28b507f8b6639b42db507d85ba0b5475e507b8cae154c2d95055922a043c82a5079881e41de6fa891ea0eb0fe449150738fca1f9c75d50718b3a244a777ceef0b02245a837c741123937d645e8413124536ae48c82a11b56247c1a9834b1bea373c75e506d8d361dea835c91301f605fc0b25069839203ec0d650679ed23af401980aea0cb1b2c3688eba9d6b0dfc1c08ebc9d3f3a7c73f8eb5125d418e04780911d714186198832f1d71417e39587311d7d38267678e091c0e09c282ec76113621d8a82dc9110a32395428a50599eb20a6a82bc813123d3ede3bd8fb70ee141560e481c6a0a7072c75e505180d20292827cd0710923422826c7950f323afa825cebf097e3ddc3b15049923a26743d250478ba224ba822c1a7128e06aa821c3c5111e2462820c0fd1f7140fe48f838101fa0d4281ec917044640ee09481f6a07316540b1896502b940de3db87c5125d40d60248499123540ce3a88c70a063178c2f0892ea05f1afc75d502d9a9623046a6502b8c52188c49750298b76264c2dc50278f221e3475f50259096214449750238fda1fac75d50218562246a80fcb33168d40765be81cd16fd406e3bd89990ee940660648910a02f0c747d94fe3862e3f8a80ac77b13361de2809c1ef122d40461c9892ca01f244411180caa01b15544194f1587b23c52805ce531cb6146a804cd371daa34e27dbce591f6d401e35c87a4a00b341c684885710b23afa801c0cb1221400675f867f0ec93ffe3e08f8a9ffb195c32d8f089ff70c5c48f4ff98af621fa7d4cfa909b224427fbcc6d18fd3fd66658ed319993fb66ab8fec9fe725fc1fd4ff18c2a24527f7c31d07e93f267e48d609fdb3f246af4feb908621044974fe98d861ba27f3c3171fa93f9632986631f613f8e20583fc9fc320e44904fdf8a36264c28e4fdd922639ec73b85989fb7150c75f4fd988220fe27ebc68f0ef13f5649184251f653f1646f8fc49fa7170c2dd4fd18b86171c4974fcd9daa3f327e7cd07070634227e6c3ad06f60f2c1f74fcb8f1e24ba7e4cd5b1dae35727e3c55910653f162ac860a9ceb398473a8ebe9f8716cc4d485b49f831c5438b892e9f7f1a7c4904fbd9cc63afa7ddc9130b3626a42cc4fb9869e25dc1a84fb39f66248a7dbce9b1d7d3ed60f889169f6710341fd4fb183da245a7d7c91b1f5e25e41584faf856a246a7d6ced708753eae0828549123d3ea603984db12293e9e48b822303ed3e960fb89169f470fdc4914f21922a136c7904fa184ee09cc75c4f9f92363afc7c2868f0e193e7648f834b06a6373c1bf8ebc9eeb09ec7ba4f9b8ee23a3c3bb4f99822e0db27cbc90f040601740544f958bb617847bb4f93922e080c0f94f918aaa16ca7c7cec50a7615fc29b4f8d8d2e1dc27c5c779136a1dda7c4c6450c8e24ba7c3c90f00d2080c0544f858e321c4c75f4f839232120c38c86ec9f030c8c7bfc42507e53df63da87bf125d3dee21488e512293dde3c08f769ef31eb43d3892e9ec33d843b08f778f0a3afa7bac2791d713dce48a842500e2070a7b8c5bd134e16da7b7c425084e18427b6c4c5121e3dae0568f69819a033c75e4f67919a22fc1fd4f658e6a1ce475d4f638e16246a7b0c75d1d2a1d827afc90f05ee017c0524f5d921e0bdc03680a49eb70b8416f8eb89eb30aec1608ebc9eaf35e46c44f059e0a2f827aacf0517bd3d4e7828bdc9ea3)) (q (ReplayFast.packedGroup 6 0x486e7a48b14a4333d245894f579aca3d5a7e4cd591f9140b66a4902ca42f351c816510d9a8a443290acd43221940266909008a427347c80450bf9a3a42fa83ccd1b217d3ca668c8f289dcf32f47734f2b99763caa7faccb91fea41e46624ff59fea3342908cc63241f3134879cc37216742e46104f3997e23ce27a0cbef1e813d0e5f68f42a1772fa47a550b99e9e42e485d8be721662fda85dd0bb180942e685c8c129e0b2edc7824f55976a3d527a9cbb31ea542f65d78f509e9f48347a790bd175a43cc5de50bda17a2f2a906cb9724172e04904cb6b240f2d54902cb4524072cc479bcb1d1e7f3b845854f47955e42b2770d0b71dc23d1c79f8ad1155a3cda770cee115f942de54b8f2d94e22a12797ca051e5d42d65018f2e9eaf3d5c85a8f2d1add42d685a8d769eaf3d5c85b8f2d1ad942de85a8d74a013402469a90b71a5540268048d3ea17f42fc69990b71a5142fe8048d3c9e533ca469890b71a4d3ca68048d3a9dcf3b9c83c8cc89dcf3fd466a4f2b9e5641e46634f2b9fea334a783cf0720f2330a783cff5199d3ce679c8f0721662ffa783d0bb18193ce685c8c1a9e833d0479c90b317f93ce685d8c0a9e8342e460c4f439e863d048598bfa9e8342ec6044f43a172305a7a5cf4b1e8642cc5fc4f43a176301a7a5d0b918293c167828f4b21e62f127a5d0bd17a53d567aa8f4b21e62f0a7a5d0bd17a13d4e7a98f4b21e62f027a5d0bd179d3d467a88f4b21e62efa7a5d0bd17993d267a48f4b1e762b547a14f499dc22c02856d0ad1e923d0479c8ad2a15b3b8457f4f2f9e5e42b47838f2b1dce3ca485f52019de2243a8ffccb51e3a32ca8fec7cf12220c143e6891a9ba3053448c814f1ba24162823c7830efe411c7bb51fb9222193428c8e830b6947e6212842920da24828fbc201020206aa8facec70d921a5433951f3922e04cc86651f185ee0bfc48e87330ec147be76184bf097542862e090a0a3db3b0c02e805aa3d73b1418d80f701e547a6761808900e2016a8f3c913111215242d05041923e0e0482051e59d8e093c18c8246a3c73b4c3c987dca3c33b1409c811301e5477e441889710fd3c4678889129dc7087477151dda19e08aa8edc917040607da785cecf1e153e067c08922a3b3173c0c48aab1552149c87a80db121d475e1e78ed5070a0b1c1f751d5922e404c4b381f2a3a7244c0b0895902c547461fb8922a017402c4884fb99f72247a8e7cecb010d47361fd8922a3970fcc49151c986da24828e3c613122947163078914a387184448a51c18c1a2452768ced10cd546fe2d18912a37b3b1c33951bb9daa22da8dcc815123d46de41a8920a36b20f449051b3906e248276bced711d546c676786b6a35f20cc49051ad907624828d5c70712353b6676c8450a35302a448751a79d9613d2792cfa91e4946967638246a3473b4c3ee51a18de224628cfc6ef12314676387891aa3371c2448d51998696247a8cbcec501e546567698312a3273b342b951918146243a8c7c0ad121d4636052890ea317029c48751898156243a8c3c299123146167608028a3070a5c48c51818f4a24728bfcecf04e145f61a9891ea2f70d2448f5179869a247a8bbc351123d45d61b78920a2e70ddc490517186ea24828b7c373124145b676a83eea2d7059c489516982c2244a8b3cec900a945960ae8912a2c7059448951619d8a14da8afc1c5122945767688238a2b7071c48a5159855e246a8abc2a11231455614f8918a2a70a6c48c5151902e247a8a7c819123d45362cf8912a297166448951498b42244a8a3c6e7123145162cd8912a287206c48f51418dd2246289fc6ed123144f615b891aa2770ab448d51399022247a89bc0c3122144d61fa8922a26707cc48b513183ea245a897c1f7122d44b628d8910a2573b0c25d51298a3e2442893c5151221449628e8910a247145c48851218a32244276dcedb08b1430e489857b111a167a6fac91f112237d482b4ef1807600e448c848512253cee79d8ef115662ad45558aa91506243c06a891115262a6454390c3223f29b4537910b89fe2472778cef11526442c4878a83150e430c536808d14dd447610e81f8a04f324c8138c94a237057c489511984fa09fc75c5117965a17245975115818e2442889cec10d7a124c23e4f138b823c4a888cf7120fe171475f510f8f261e5c49750bfa17e285a778cef1153940b68168d50a21b40b46a7510b9de22a7a783cf07148542b68568a529b5f246401a8daf0535442634287b30eb9441e3758918a20334b4697910107c62482882c1a912be06b2881c3dd079e24b2880cd2d114e34ba87fc0ff1baa06aa87ecc490586312a87dcb7d0c422dfa87ccc930f0e325287bcb7d0c4e2dfa6f7c919053237bc14d50f58bae063c75f8ecf1d7943ce5dd90cf177143c65c58b8d16fa2dfc5b8896f16d143be624871b189543b63058914a1d70a7448c50e9921e02944a780a2a1cf246415089410539427e7c2909f1d7d43963c1877f125d438e39b873b1eff3dfc49150e1923e09541bf834ea1bf131486ec90f015a250405450db923e095c205834aa1b3245c099820103e9435e1ec812b0755435636390d389021ba2868c57f0b063aea867c655122e088411489150cbe2442866c917040a404a865c917040a07ba864c4d70a29431e1f98922a18b15642d94efd8266) (q (ReplayFast.packedGroup 6 0x4ba49b8cd0f1a223f3c67a8cfaa6df19d48de536d80d24cf29b5ce5b1ca6448a9b4ccfb1a154d9e5be862b16fd4d961df84151db14d8e63b8c8719313d165418f44a6c33bc48c64f2f85160a3488d50b5a16a3bc4797535f98a64d766138c3ca6b72cb42ef8b2ea6b3341c4338d089b4f46a46d3918ca6af2cb40c18b2ea5d74bac48d535592361c6496d53539eee406c7c58691099a3afa9a8c54f235a39ec2dd4f3392423ccc4bc9170a69f1e142668776a69b33a467d534b8c5e3afa9a4c06303aa44129a3d2f322994c86862855926414d1659685d7165d4d0e5a98b5aa68324542a685bb1cf23fc299fc9150a9a471c73c85baa67b04040d2533b8e324b6299cc2231f6939765be862f16fd4136649904d192939967328e5d0ec14cde06e8ebca66b04048bb4e6fa38639bc87653338eca397c3ae53318432089c973532f9e3638fa996c20b040a244c4468f109ec7246c8cd89b31ec54cae59685cf165d4ca64908cf71f9e48fc67f8d0f25d14c9e5f18f1b17c94b9e1be92e6a64b1dec72c8770a647156445290c5264338dc2dd53118c324c4298fcebf213e19fc8cfc991233d4c7624a89109d6342043b04e7f9cfe3ac4497531b898a463298ccaab15524c5e06d80e11d794c560c3916ca62741cc84753118c3e24ba987cc8b19354c367228e390b794c2e64d8caaa61338947108e3921094c1e09f8fb0a60b097c8d24e3b9c7638cc891514b92264bcc489914b122d4c0e73885baa603246c347877b1d2e467297cd2f925ff3ddc3bb52fd843a3ec297dc91b1f0a3afc347919ca5f3266c26792cca5ef1a0489f4e3da28a38f48a452f59106222c4974f8391223e0a96dd2db1235430e86192f3933e41c2978c8a521894bbe67692ed99fe343a975c69b11464672974d21320f23f2490a8f4d1fda3d5a81ed03d122d4b9e1bd892ca07b081481e52e58d2619ec3f291bca5c7187475f52e18aea15e475d52df96b62dc28a5d14b229a082c777912ea5b74b544d992daa5b3246424192d8a5bb223488352db9236123c4558f62a5b3223496bd107135e44fa96ac91b091e22ac8cd52d3898244aa968ce9b0ef13ef648884d70eee3e6c7de912ca59f130c3b352cb92221f2c96552cd9eee3afc347877aa597244426b8495224d39de82b8e7722854b2648b8fb112ca44ca963c9150a9a186c8e352c59cfa39c48e35129a252266489052c39232221c960c6851c7f450471f91a0a0033d847bb84c320014afe7bb8ebf0cfe1d8a95ec9232577104489a52b98d0a232c3ae52b789a644aa95ac3cd07554ace2bd8591219a244a958c48b0b6e390489052af922e07fc10a9132a55b3afc7bb84c30ec541de20d9076a213232c8845097a12e18dc31c92aca12f18cc31c863b0c6e425c49752ad8e463afa955c919077200dc8c352a981ca038c49652a78b12161475d52a5825e3ae2951c89f0b8e16da950d1ab23363a34842529f899618948e0529d89023cd294dc7f112460cb43f78920a533433c7d49126a52f03d494ac113232d4a4e8a9897522a94a4626088cb25194a3e72b8e6122594a36342926ca517247c8a1914f0d02151475f509fa13e24628fac7e123e94a2642288471d7d47be26391eea3a7244c0c0803523a547d633e91f4a0a3243c1069050a50f09348d24fe39fc6248a942c923082241d27eccfd912454a0e487820d00ba4632940c251234949fe0889196a4fb0cac1948eb8a4f7244c1e1810122ca258c88d52799232095c93bc3c3230d49d6489820d01ea446a939c4f7225549c634991bca4df1ebc3d58919121e0ee401b91529e373c6c3438918a4db1eac3ae526b921e463c4a4918aa4d301948d4526799ce33f2932cce719f13c1e66d8cb71e0d498e64b8ca4a4c331cc644525f98e6321292ecc4f18c942e685c8c38a4b7308c61c50bb984630fa85ed0bd217549665c18b98a40b2e0c5cf520da4062db27a8cb5716d93d3e5ab8b729e6f3cdc5a34ee19dc22c927a5cb0d1649482e7708b1ea4232c3458f520fa41e484463a520fa1e6483c63350f3a16643cc62850b3a17242cc61d50b9a172482c7a58f4f17d542e685c8c24a417482c7a8920d1761482e904920b1735482690392091709481e901920716dd480e901920516b1480e79b920316913cde79f8f3716693cfe7708f3f16413b767618d911eb63b72770cf471dc22c3a92bcd8d1b163b040218fa100514956761808f00be016a853c2dd0e3e1c9416a90a6a1eb173c0c490f4a4a723ec26f5251845e042a927c22f00ed493618580e8a4970fa41f3524987d20652923c3e9021140b61f4803e9e5b113c18450b7889e08b2856c44d03c93d167a28a99215a42dc5584f479e8a3d1c7968a9aa01340248165217a012485a909d213242d49166828d14a487340c68a52419a0a344a91fcd031a2548f66708cf2a47733846785239995e3b9a91bcc91194148d66478ca0a467324464f5231991e327a917cc6d190148b66378c7ea457311462d5229988e316a913cc4718b9489679c8c2e9e0b2e947825223974e3c12910cb7b171d487e5bc8b8ea43b2dec5c84f3d969e2d8a79dcb5116c943068608b409e63430459f4f459e8a3cc453a4f4594e22a227abcd631ead3d366b18d66a437486c5944ef3a4362c9a860d21b21822caa7a4cf491621486e90d8ef31e9a3d1479d8f3d15b1) (ReplayFast.packedGroup 6 0x414e0e49052a90f243c01b820d232137b68e48ded22e152162e0854d0b75520e44d88a921c93f167e28914a9031d0c3a38ebaa8ff2df45bf90f70c6224baa3ec2df049a09cc9c4547b921e022c05d926aa8e705146c5827b005a51caa3cc02d230d43c65c690f116ce2dc29c6d107271a4c3475f5477a26225447d85475a51246b27efcfdf122151ce75c906323094d9e9b38e5d1d7d40461c4892ca22715e488950999a0e342484c9010a8232df4a088b7e9f7f244c1029168a6e74dcc7df5471923243ac4b99152a8df47f48104fad8f0e3eb282cc91907664162a27c383072a248475e8857289d51b6179892c9b5f37bc6d78ebca8d750946765469a76a4a2449081151e65519e1c5884912415196034945d24d9518e7d48770a52b04ec94a54619f5644e2a2fc7bd0ee1515ea2b891ea36724848da89a723655176035890ea8b7244c1dc9454a8b34ed47648ebca8af46e44d09142a8ab00dc88d5059923209d482c545380664f82a28c0f90349513e7648ebea89b246448f82571b55512e34b91bca8831a5ca205449922a456c4a5915ea88f011c488544581ea510e10681a4a8831a648e4543f859e24b2836c7bd20d950f634b869922e550ee0198ebca8731afc8de515d81a24572885c08d22162442a1bcc331236314c62a90ef183e496a74bc919006e0ef48c34e3fa34238fc74b8ebea56f13e495b5435a31a36e48c553778c9a4ddaa19c3ad256950c65968b2f0312063c75e542f9232095c1d991869b97446c6e591689b9b06946e681a8a41312548904f0781a2034c4964f3792260ecc48f8547112a4512905c9130a8e22248a24fef9246102c7f752e9923e0dfc12a917aa16b248c85a833125d142d6491841123994ba67ad9284a7df0bdc17d891d20921ae448c53738d3a098448d4f479e8a3d1c9d68a92a2033b3475f5245a48a44049b95245923e4404680924527de4ba29e7d3cf1636243c85a8a832416407c9df8f36a65344049945239a2024ba28ffd1ff24714f469e891ff1e0d3ca68808f289feb47fc7fa5219a79e486285ed32721793d0e9938f42a79b4f3c9e69209173d3d069938f40a44b4c9c9124ef3a79e3bca7a4d3cf1e913b869e693cf1dc1486e9e7921aa41f4f3499393cf241e3212859d3cf264e4f3485950b9a79a4f3c99390b8a41b4f3c9e6920ca40f4f3c9e69206a1e74f349e7932721e63192a16d3cd279e482aa15d3cd279e48245cc5429a79e4f3479b4f3fa79e4f3479f4f47a79e4f347a34f45a79e4f347a25203a79e4f349018b729e7b3cc479e4f3b9e623cea909d101242540268809008a42f440490b50bfa20242fa83cd10120f148f69e8923ca4774f4491d4f2ba3fe3caa773d1ff19623b9aa13d3d119b950969e88cdea847243c0678031231d508608a9196a83f245c10e91da9b53446c6d49162a83b04e409e8eb8a837247c75e8eb504aa45e2a0cc11722b5505e0a181451d71505680e8b8aa8272204442892ea82318e431b8ebea81f1b3448d540d92260814099911aa8171d7c4d78760a813244c8df89a120e149ee4898037041a49eaa03cc49214e312aa02c02d2319500e48d8495115e46aaa00cb7d03be2dfa9ffc919058200cc8aa53fd914a24829fdc4cf0ee94fe648b820323a94fde48b812d21994fd67d5854703594fce48b813f27e3086c8984e558f0a39543bb53ef9a1e34448278cf719f54fb668393b51a114fae48b821d011644ca9f4d3cd279e3cfc88b901ea7cf1ebc8c053e5857a0afc49653e380d201ac3ae53e1921e462c4a39188a7bf121c23f8f34a7bb04049ee5051921e00dc17b9050a6db10649b653dd806e0f0c0b453db986a246c62b8c5927b343f461e8c1d184d4f5e2069044a1db47044d690eca18321241c68920a79713fc93553d58cfa415a798d3cf1e624f5458d93d3279643029eacef321814f4e9ab8b06a7a3335c94d8cd8a79f2b347d58acea203440448d88ab1a5d4f3685a890ea7973d2490d53c989f213448954e939232120486a8e93220d4f1e09993c587a60eaa9e1c91b0f8e4e729e0c4fb09224a729dfd11716114ef61e991c8a777244c01583b50202446a9dcc54d0b9e16ea9d2c13127494ede17382e523193a2e7468e970ef13a5674a8e8b0ef14ed643388651d7d4ece17882f9125940f648b808b20794ec675d8edf275f13ec2488f34a75b2aac06a8aa8a70f4e1c8d653ab923e246434091a11d3244e2723ce471c5e3aea9d4c4f909f63aea861c9130b8a15ec8614f8f9d76408c2ab8f8ea65f24643d5932ea74f3a5c746877aa74b00ac8c253a39c6e390489153a18f5e46029cfce2f1c5a449a968d12d1c6a449a748ce9125a14a2e48f89191d7e4a2c3408e9923414e7648d88ab092a3b7c950539b87aa0eaa9ccc69b107d4e5e48b813f04463ec29cac89327214e4e48988910a8e3eea9c8d043123d4e3e48d88ab092a46aa9c6d1071d2645029c5c9130af64de29c4c25d23494e1e74891aea70b1494291892e9d634dac7585383922e08140998fb4a70317042a685bca5ef24647c292f71d7d374e6e98ebca6ff17042a68f16a63f24647c2931ea6fb24647c28ebf0d0246828cfd19f23414dee1648ebca6f3244c2e085411e2226448df5307922e086c9834e598b823afa980c77126021dec72c8ebea6ef170c2db537589ae1dc29b9cd01248a)))) (q (q (ReplayFast.packedGroup 6 0x4bbe08b8378a45b309c62190ab244e31ac9168c7b2462322ca5d8c9b247e53749779238a157310c855559d8202080403081a4ab37387c70d84952a21533e3f394ceab33247c07f838122ed4b5e5be90af1bba24b29a1cb8b21e243ec9a1509f92323e1484f848325ad565e20c81a4ab2b519c8608ebca993123ca64559391be1354a9155918a9e172c2dd5307922e4fcc4a89306a67f24549a0899b267d534636794d0ab1f2cb42f28b2eab1b31243928c4aab1740745c3558999c633a2a2cd0c128b152a671e94a92291394e3c28e530ef14b2e96595878cae2442ac2c4091db1560e3aa8753227156063678493235555fe49091af137e46daabec91d0f561ae4824557b8f0a394c3bb55798f8255c2abbc6570ab2185aa27cd071a122164a2755759892312c772937aaae7558c8a65571923a4ea475d86c5230155be8df8991229155b648b808b27d644cc48a90cf0ab216eaab5ce251c524afaaa6c91d0f565532ab4d34f2599559e24785c50b6d5596a4292f8a5571ebc3d592aaaac7170c2e38f7caac33b3c75f5459a8ce5162aafcdb92969557603180aeaab73ddca7c84cf1f1555660458910aaaf373c8be555589a6449aaa9d0a1219e43147b889150b8a08749a98910a9ef1244a7b5551a5121a448da53bda77a2482aa7c2011b75553648e87bd200d552e478891caa93442c959554780de4452aa2c8f11239550e2c8857b122e48741008912a89324540e4810f289144f648d913d128a3bdaaa0d0cf2265417e624905f189554fe2a0861b0b82464aa9ed0cf0c9e3e4a96dd30925b554ee48782032a73243c06694b4aa6f0bf4a36553591e22472a98d531124154ce04f809d22a954c61f08f98a087410c1e4891f1112244a90dcbab29de2ea291ed23d243654bc591521ba4362ceaa97cb2d165e25b458d544f9a0e513c684552da27226fc82b552b8a4e14b475f5529864e5082a93c4d725a13e6649084251f314aee4918f5b2575549648782f7006e43a280bd0171245548e3b889b90ee554866dc8dbd1b6a473aa8fcc7b1a1e322c67f8c9b29ba51aaa8ecb091e96244c59b8b3926ae2c6c908551b99ea20bc67b5519a19e087498e85b6aa2f07bc48b55159e3a1d8297ed2fd122d544e33c8efb2379544676f85b2aa1f1254a7b550da962542e87c8c98aa13245c10190632025541e2e38fcb8f123f2aa82c8a51cb2540e2bd85beaa0322947e154ff922617042a19148a06b125c81a8910a9fb24842ac88a5235d53ee03481a4a9f33ddc75f86910ef553de32b90c49e732df40ed8b7ea43b245c809895322614886910921d16fa2dfc5ba8b6912de2d9a7a1c20303f1478607c91e0a23f2444549911f1e8950967218e3922494a7e41189151fd64a24413929ea95f1b0ca5751ffa3fe5092773cee7284948ee773923a9ea73d4c7a14ef39de62cea91ed21b16795096a12923ca64f50946774ff59fea325c6544f419e824c9c79c8c30a9eb3d0461654279e8230aa7facff5284d3cae6568f2aa9e353c44528920a9e723942158914a9e30f8c458891aa9df084448754d3a0e6534a9c4cd932711528e70e94a2a9db245c1019132a6a34d4449052b78e66130495b54cb9c3a532a78ccf1912413cde1dc8f36a78315e49e053dd841a4f72972c6c125c94ace2c592b2a52f049c94b50d5a1aa246276ecd8b1db93e3e70f8f8ea8fb0ca4a3e51018e3e41f43929100a227120488950119a0e34248439010a89f0e5ca275477a8ee245a94ac32725294e9604893a4a9d717ac25e84c922554b5e96b8918a6cb0bd49b25293a52624628fac73d23e93d2e90c8f4aa9d3433c328912ea4d349a448754e7a19e0874876d0ed122944de36a86d31d754066488901912a644daa72c3bf077624b2700ce011259538e49190612269538649184472269469683091a4a9bf1a1448c54dd99563caaa6dc4950b65536694d87e92269535e452907ea30b01148c254d5878e3b62a69cebb1dbe154c2f494cea71349f49c45281a5023ae2a68c4932541533e29f9160a99b4e1c75f54cb9c321cd434b94a2a607247c2a29057237221a473d9302a73b246c9c78693273953262e285b8a98f1a449918ebea97f237ca5f8920a98b080c0d454c39f1e3aea8c4d18912a24642a60c31f06423ae2a49d493123d52fe47288d923a20c5c4914f8f9c36385c2f48f8ea97b024c04a8eb8a217442c48754bba3fe48eaa5cd04f124152dea50908d125936de79f9429203e4d5c58d5115922244544a290029b6b36d46db81a8a96b243c03190dca9673264a58d427194e3fd26e0c85d1a1136f66de8dc1035136e66dc8dbf035139662e28e58a95f246436b86cd22ae4f9448d54ad8be617c475d54ab8eae1d6482b54a99cf63afaa53cd9f1b3a4c64487530b99164c2c79554a59f9e4014490508d9892423462554a3a0e619f48de54a19896312416682d7293f246c8778918a7a331244be8c4aa11b4234168891aa4c7498c9e8502f8d8a40baa4ec91b0f8e466e24a919aa937112448b88f91239526648887c7224d45ae489916b1286458aa4bc915099e18bc8e1d1c3134a471278cc8a31e31525609681311d71524e2a3888920ad524697380d901be3ad26ddc1a51b7606aaa47c91516ce43eca46cb71170d3d1e4878a831e8d4bbea1292eea15742ac9ed548b8f8e2442a44c18102d1) (ReplayFast.packedGroup 6 0x3f142679552ad13088cb4455539242237ca6394fc9ccf21f4b4189172cfe2484487839d074a0e7ca789477123a399c83b91cd1ef6597cad38910acbf433cb2f87c11e26554c2459352ad0f17a42f58eba9ccf24741d2890f073e51dc43e8917124253c4ad389111cce2454867965f0f825a1a733c39f121e59fc1d295a712222474a3b90cf10ee21b443e9683124253c49838f131cce5a2cb3b4e67924257cc7338f7b202d36de1cc83a31232439c6db8e00ad1738847bb84cd1ffd5a26b2f8910ad0f237c78993212ab55a163c2940aad0723c448e56818d062072b3fc92311e22472b3ecfd1237d59ee04f809d230d58065be960116fd597e1ec821b2cbd59e648887cb09ae44b28cbc0f9232d4dbe346936ea2c3154c8b0566b9fee59aaab4c7cb2ad159de7898ebf09164442b3acf771f1559ce348901aace3085c0fd9130a7f71e149fd566fa19e51dab36c6490cb24bd2b35d2312975597658d965cacd3247436687c723014d7e61a891b1232307c87e935eaccf4c2496a4e419c822482a67c5870aa6533ab16c69b2c595976a16965caccb534c2499510acc71ccc97c4e499c923aea938c67d0fca49c2b30c67d24e14196832891aacbf246ca578914acbb407c9df95d8acb74ccc7c255f3923e1a0caf956598cfa1d72b2bc48b1d7d59462e785d71d7d54a607a9528abff2df4aff8b7ea0cb4194b28565581ea465a720c8df1e3138d671a8e410b6d594e7658ebeaca3246c24a87cb20b64e72b22d645122d593e48b81fd042a44c2b26d0b924b9592e4278855125d58ce49096331d75592624a907aac8f58b4490564583fa085c898564390ae3afab20c71f1d7d58fe48e87330f7a4602a57c69b0f9637ee26b88df2a45485690a8fec9b6f0e64a788db71bf60b5ca57949c9b6f0f5c9f255899246100420f91cca6531004202892ca45b41dc4659198ac131f048c05607ac0e58249165245ac124c9c92293292b1157665a195d91b6d3c16b0396091e09483eb049244a79f57645a193cea7d32d0caec93e8a473582491c525dac0e49729e6d5d916864f32917d607245d3fdeb038ff69dc35764770521bac0e57645a1921b241d42e6aec8b4321714836aec8b432419481eaec8b43240d50b6aec942ca85757645a1942aa85357645a194289e7f576479f4f45abb23d1280fcb43203d480e5a195d924053cf65a18f3c9e632d0c7988b4f16c93f26b048fc89fdb58247f6563dac0e31a2b1dcb43169958e65a18b4aac6f581c6355635820210341aa5633a046155c8d756319242153c42395bea5c7186c9715257805e495ab17c0f7232d58b646f94fcac5704042069198a1e71f2c9c750b39686581caec90b324ba582c8795629a03a2d9a9dad5951d964ed294cc915021e24540e490552532457aa30c037232146e67d591b913825182b13cb8916a63d42a2ac88712324e5444494551225589624a9623a0b64a82b10c1d71259587e24a88ab0b6d48169028f52ac33244c01b9618ac3b25ec8c1561b92323af47ac824922a9586648980f722370f0c88d559781f2565ab0bc91904e64a4ab0ac4d124a5584e2418ebeac23416cad4560f8d0a5722b06c9190786460ab05cc3327a230d2b04d6091242354c4708d54ac13354ca798d54ac0f317c48e874918c13cee5a18b4d1e7558165bb90f09e4f4dcc7448f26ac073ba4a79882f1e65580631081d1122957fe0ef81db1d79505648a8b6916ea5052733ce671239573e49195cf239557f63d98918abf7342c6438f2599f63264ad84e679d1e24847288e671e4957e6a358cfea4a71b243678eba9ccf248473388a5270d3c964788921114a4e1c2ac8e8f1e4a494c2fb88f50be957de7bc87649e4b38a434887331e4951e617b9478abeb22347fc55f3923e21148a155e985ee57a277fc91f04ae3bfa952c137254957c62bd95c29ca31a4472855efa4b242f282cc9191d7a00cc82c55ed922e0874a5e92c8abd7095c8ab55e980660a8aaf3d25f24c5515e48f884528ad46ce7468e99236557965be81cf16fd578e20681aa9d37087409982050116111c0fc4e8f9d1e3a6c8d955e192421a448d98e9b2035577e5558aa90a6214bc49755ddabb2244454a93ad1e7d574e36695d2abb71dd44de8772a37b3aeca4091bc9e4b406c79287749e8f3d1caecca6d221629baaebcb5d16e2562aaeac4950f961c42ae9c7c70e213936a138c40a8731d0ca1c5335923e0ed499a4e519ca239343ba55d18d821b1c75d55cf930641d2ae6cf5903aa4f92ae5c75b13761d7aae4c7ab0ec9571ea708916a7831b149e055c5a8ba01a43af55c3936e21faae0c8a50fbe21faadfcfe1136a46b277ac91109163bd47b88ebb09a64e8aadecfab0202415a77ec91704023bf448b55bb923e0954870895f22f9567e48780cf2b3d56e6624907d189556de7a98b87173956d66249101189556ce3119192ab6352c467455af922e08040fb55ad8ab220faa8fc0f723313d5608a91ea9ea7486c7a94f05a43648845bb8f05171648945d0922b1eaa3fdca139231188252ec62b923f18d6547c91c50bda43642f2ad5d21b1ea9488e90d9222a087486c78250b3a43642ca85cd21b217143ce90d90f2a72b4e548218918ab53246c3e392a0ab4f245c101921cab4b101c76c55a3922e111c98355a1922a195c2ac84cb21d9567e487803124d5)) (q (ReplayFast.packedGroup 6 0x530489a575ba98258aa88fd11f2eb5547680f8f4ea23f246448989232d4a248279dcf512d72407abadc91d1246245c490975b0ab22454489890f040a3ceca4d93ea9e77328c49189212eb6156448a8b690aaa2464489890f006e307c6a08c8316362e5467a90f916123d2491e963b1e7653c468b89111526447ca8e9211150658e4b838b61282a575c910922317422e7491295ab1ea6509ca4d89b72e865cb484c892112225d0c3e089171232244c01b94f12216024404793e72dce4e54b5395c3299616a42d59554a1334abc95992c92b86383c9ca96e71e3a0bdc179974f18e2532c48f8ce52132581aaaad5551dbd5d6e48e891729e22484adf89191226243c01b82052eb6022cab6949b124555b69f592b325922454ae1956d219e237c72093951d4e39ec990891b2aa6556cb7384cf1e3a0bdc7718e651d5a3a047598f7ca3f73c7417b905caeb7245c49194f1124256fc48c8913121e00dc48887c12d16526c4db88ef11da5d0cbad89112216024404797472d4e1e9c9448feb091647eabadd2b32592570c86793950b6616ecb738e7b2cea4f9abacd49521955d5e86785b30b7639ecb3a568b9c4e5a2a8d7d1af1242433ca73932326a2133c3b794f8aeab245c10e92c8a4b3483480e9258aea712442d95751a19e539c26a8e30ae9f24743e093a92e8d5d3648d86cd2e855d2e02e94c0a51f442c048808f25a24a3c94496a6ae931b4ca655747ae8e2472a7ec92111be1a5c3f594fcae8f26dc8c0574589a63f7a8d8c6910d0646c2ba1c91b0d3643caba0c91511be135c32b855921d95cfea8e9638a127424c3fa563d98aa58f2b0cc913040a04b4b0c573d984e5c4ab9dd727170d5ce62c895c2a71f246c3e3938eab37195cacd57379d6256a2b9ac9172e670ca41959495286d5c1e80f9707165d5ba65558aa92dd24c62758ceb10f3a416ab98cf5921cd5cbe36a86d329a55cb648c803705fa0f1cb73520f923e45f44ad9178ab6356c49075257812a495ab95c22303f138c675d8e312a215ca67669574ae4f43ec5b45725910e1f7cae1570796125c1c4895719ae3242f2852cd071a1240141cb839521495c8e44395c0ae433b3ca95571fa92a404a84bcb7d212e2dfaac5d58b12295c765be8b7f03a2073c7ac571ba64e33fab8ccfed24b15c5e60f8919123630d487e9682ab1b3124625958d2c815c564898205223550de48b906321994f46b1e93d1286d5c4e61e96f0ae232aac0728aa8ab5f0874ad7570f923e04041e0841723315c36b5b901d170d566e2a9959aa237244c01b911aae1705f458d570981ba5242b83d01f2bb247645965705993631dca6e9703990e3b9ca599244ae032e84ad556ff8f3a3ac294cd49b2439565668395951a1158d618b8eb52c69578e08095e2a893512494c56fd966e58e2b73d6e7230d5bee07a9420adf343d459756f7878658d2b7ad4d32de713049e456f198a658f2b77c0371f7d5bb60318f58add718bc8e056e99d9a54aaa9ad53512455b9e1529182adcb3c3c94456e385520aac87356e1a422407ab6fd4271ea6581ab6ecef1006e4502b6dc6d71239561e2ac956d2b0e16eaa36c91927ca51b4b5456d9ad720aec87553c98bd64f22a0fc9170116507ab6bc2bb22fd5b566389606ad435a8468456d38aa2211c2a296d18c36464ab67c19920e95b360d3895903515af607a96bcad97407c5ae4feda03e3d42886d10d1fd95b266148c3ca1133b7c84456c7a962309c64c8c3d2d8b321cb61cc532c7a31dab60cc490592312ab5fd32129995af64898201025245aab5dd5ff1d9e4d9ab5ccb2d165e50c47659650ad6f2d74b13cb67291e2dc4b1356b599f631dc67496b3990e52cab58cb9d1ea55abe75e8f5922fd5ab680f8b5d16e15aae82981aead535aa448c535fa6be58f2b54d15712864552b53c91f081a04041e194c1233153369a894ccad4b4a6c3ef96a3923e0f0cb1552eda47e51ac9769238ad430e541cb8ebcad3f1f7c847569da5365a6e847891ead33246c7bb92fb1d7e3e144d9867f23614ed668393b51a113f9648d872525a9588eb1188f51239399e2e085432299588e48783990746439c48c968907aa0f4c1d2839f122e2474b118913255600dc1028dcb1cce569c4884e6792361b341d2839f29e21254a4e8e67214e21f47f2907eac475a241ea857b07a6246c48e86cd121e0e941cf94f10f7a245c48d95a7040624448989013092a433c8859622a66f035c99b56978d0a221cb3f5689ad1223d448e5695841e0bf4ac25693ad06497a88ec08b04064472b48c8c9118a24bab3ac48b0a12143cb3a525d923e1a1444388cb20ad42e685c90b324ba5a3e87e8c1ca0cb244448d9065092a1f2caaa562bac56247ab46c9972001597e20f8e0188064732733d10b2cd15a261d1890f2d12244c48e92ab122e08141d2839f2026487488589110f82399ab3fc54510395a0e92d925c9ccf21ec8c04db78cf2512ab44c90f074a0e7ca3b891712425a246db9077123a399c43b887d2d06245cb3f8921219e53c4789839d073e380410e91cd12223decb2f4db7922e2484b4490cf1cce21dc43e892129e23c4c6db8e01922a38044904db7922e087448882152cfe248486794f110fa3c4c707891d10ee21b4b41890f073a0e7cb2f968b11c259dc8e591cd2be61e044bf8401080a36dc33f95c89c03) (q (ReplayFast.packedGroup 6 0x48847a6891921fa244c48b836112223dcc1948d4129360cacaf68b6716ea4d0cb809427245252f4651831719c60d5c683929b217a33dc87c94f11a2e4b5cae183c9121e00dcb7196e7186a0bdc6208c7118ae3fdcb1d9233297648fc91c8d0f19fe51aca6e8c9b1906322a981c78720b95b567ad96d4a5af4acc48754cb9a82526c6519535062e338c1ab8d0706520cac94d90bd19ee2c247a483e116362c8c1e783dd21f253c468b891921fa307c5ca8917247a3cc4489890f15060814b968037286e5cd48318f470b223d7c90895c318e258e41e48b612dc65b9c61a82f329964b5c3e089191226243c01b929b29e2245ca9a83e10656526c19494370b22570c1e496e71e3a5d1c27d8317123e22144409063040a44cc86797351ebe3b0cb7a972f11de247c465867d29464c0c3b2868b2dee4ab296bcb5300ba2d6c86e92d719063c12a65cc1f172a2c247a4923d1e620f8458d8b231e8e4844b1c8b6124423d3448b89131a820c5c67183571a0e0d8448c8f7315265c1c64196deadef411c6d9c48b0b6d3dce48a821d24ae3dcc93e50bda17a2472947cebf1eee469a85ed53506ce0d741b18b091e920f8458d8b23079e0f7487c94f11a2e246487e8c1f172a245c91e8f31122642f494788f111da26dca4d88ef1a8236cc48796e3040a5cb401b8c352dce0bdc78e82f3194631c4b7b891907c236cc01b96e705e63c7448b820506c642f41b383cf07ba53c49f591cd12221f049f384f9221613ec95792c920464ca486795c3123e2204a65974f21121554b3a85090b76172ca8956f7922a2d9cb7b8913122e2454ba089110116156446f8917239a4b24867821929ce4c8c99484cf09aa247c94487df299e532c41f8e310ede5d1ab7bcb532dee5a945af8ce32b864734ac3922116ea100c7a6892d245606347fb8b2d20725bf40cc8b5b26862df45b8970119062e1ca1392312d623104a5d8c2718ae30f4ad85513a1ca3ffaad8d63b2de2322cad84db387864e54ae0891ea51f244ca9a836306ba42f41b38369079e0f7448c89170b22243c102972d11e2526c9478f7f2a2e593c6d996552cbe3e84a36528f90ea526c4db88f110d6245c10285870b22245446f85592dee5a8c94c911f299647348668911219e4ea483b87c109ae44b496891c12be64a3c73a90829c3f1afc70f9512a3c30c6c8f054739b1e3634a395223a4463d02821d0431e81489691192249e9b410c9124fc99f923d32b1bd637245d4086b1b8c7cac7758dc63d4ef39de658ea91ed23d2c7556ae5d195aaac732ce4b1c56dfadbe2452a68d4d1123547468e88922a35f46bc49153b1a26e4ec2733ce671225598639a9660acbf597c4915479a8f22462879d0f3123555ae715956aa88f1ef448d91fd0f82511c8105581ab02246aa51ce1929454e266c79388aa33086ca8c5771a5361fcabb7d6db05015db694d8332ade71cfcb7954cf8bd2533a8dcd1b9123d56feadf89209e473eac791573bae765adaaebd5d72d6d56c664d8c7729ba321ca358c992b6142f64788922a4af04c492b51d188223d6c8e85259a4b242f2b3ad6751f2155568119554aed753048d75769922a17cc26a864f1f895b7e5b494152bae2e845ce95ab2dbd5d9e872863510a63b5abb2c48b22415d8e02e81a4ae432aac55497212631554e49088df2aa5592eb258d08aec3103489a575f9936320c645575d91ea2472a9ad53511ea2472969c4d525a53ace47a891c9d5b3ddc8fc516b924256fc8da88e1212150aea1590bcad435a846834e07909e3422b6acc832da95af6b5e8912ac8359048d8562dac5a2482babcb8724095ceeb9d95d69ea7320c64351b19eee4a248d88ebea79b4f347a95535aa6a244c48b890f040a5d5c703916aa497247c443868520ad381e885949b23a945ae489890f2eae40f4488916b1bff24743d596eb8f825d1a8d7c40b1eb644d2ba8c40d22d3530489a55e38f7a4baa8b5c91d22d6244c48789172eae578c10d8129293651da8b5c8f11245578e48e88f11232244c49089232d4a578c48a89132eae243c81e891109ae24743e08919006e245c102892111be04a447788ed24f6447c809891f219e05bc88592d122d645a4ba38fab272a1e9c8418847253e3ddc3be55e3a936248a88fc917040244c2aa9d3512aa55d5ebab88f112395d5e4898917121e081449097570fbe247c3f587ed2536447c49194f1123a1eacba789110116578cbab911f121e244c49194f12ea2526c49157519242245c10287ed0fd624743d5974f12224fac48a855911be022c9fb92b3219a4b2409890cf2ea246bc99197472dd638acb4656eb924224542ac88df21da16ec267876f2dd63afaaf1d62b081a578c6ff920f1c0e526c9f58f93239a383c7bd924a9ccb1c642478710a497492c2164ea79dbe44bc26a94e6a49710bc92583e4ad1b5a34ab5556d9a12401441093faa35f1f7c48f840b1eb65362b75ce7b236d5d5e48b890f223e5d5c0458913040a248c49094f1123a526c9f5891511be1564b7589171226243c1028923223e5d5ca4d93eb122a53c48d756eb9f264acc86797252646247ca6696eb2bc54cf6206933cadd7133cb7551af9242156446f891701164b2495991aeaeaf248c48994f11222248448e87ab0d861f046db97472e9e526c88595490aaa4b24bab95beaaab57446db8ebaa133) (ReplayFast.packedGroup 6 0x5ce648e88871bfe442c27d84f9219a41ccb9c5303a8ba4c0ab30c7e52cc15cae10281292e555cd67a29210a4e33104bc0cc572c755cf6b9e8c76a99753c4a9a8d172936243ca65978106c60d5c67b8d07062e338c48e88f5122e0cac1949063130a246c3de89b724e22c247a38f4b1226081448c8037172a23c460f8f49247a3cc4b9a91d522663b0c58d90cf242258e45b092211e9a4f0c48e891b0f7a49c45ca8c1f21f24fac48a8b6716ea4d0cb8094272c0e5b9c54a5607a75a328c64196072d624f3caeb53c392224f0c24a8f5f099a4dac3c294990f3a4172bc0d49b2a6a243ca6597811506247448d8c3316123d1c7a5891311ea245c10288f1194643e4a788d171faa24444db90f929e25c0c47a8917122608140949131043659141ef935716123d2c5ca88f11a82307c48c8f49247a3cc4b858e012f064844b1c8b6124423d349fc9297203e024495d8b5d296e31c45bb90f12c4e320ca57922b2e025c127eac915084a3dfc8e6907712fe4fc458d92112c72307c5848f49247a3cc45b09221282a489448988f5122e245463888f11efe2a4c488891b0f7a2e546a089b72df63f54b9b8ce32216418c9f38de519065aa45848f49247a2d8448d87bd183e2464a4e97432e0e3f9416e8cf7276a5b7ab9bc911123623d448b8205136e4fe48999013219e164424a9736a9a3247448d87bd1196534ca688e271c52130c30e8785099e4a3c8f880d52315581e6c58d412c0e5b549428c70a7e3245c09493f0ae0b5ac4a138c272e095c0eb818910af0324746198b091e8e3d2c48988f5122e08145ca8c1f1e9248f4798903d27d62c6c48a8b67242258e45b0922116ea3d349a19701284e3104913891d11ea245c10293eb122a40f404593ad12361ef44db92711866246401b8b9511e2328c60f90f929e2345c90e913327ee4acc09890cf1c1e0864b338c832dce2a549e796b72d62309cbc087df0ab2237c9cc88472ab55e0648c946d9a82380495d978318e252dcb8256e78176544485ed3e723155e0e20482fd29a9532e48e88f52996307c48e88f5172a2c247a4923d1e6254d41f08b1b16463d1c908963916c248847a6891921fa5e0c4888a9315065c1c5ae8b7721e25c04a1392290f8242f448789b7194643e4a788d172936244cb73891d136e54d41f0978328da533cbc08c351222135c87d8c1f11ea2e545848f49247a3cc458d8b231e8e4844b1c8b6124423d3448c90fd15262a0cb838b5d16ee43c4b80942724521f0485e83cf07ba244c487972d122e23c465190f91a2e526caa48e011222195c047910b01224f9c896912725521244a4396f503463b1c8e68eb9292a5952aa4c9132e5a0f741e788f11c025df454183e11636246487e88f5122e081401b8b951a82307c584901320a231c46419705184e5ac4a478b87255e480c88193e5165a0bcc0a79182adcf24545b495d72d62309cb7396e305560aa493893952d523c749f3974f2a921f9cae156e791e23dfc21291cd12fe31c448c8c3521fa23c46a08c832e095e0648892712def4ea4965565586ca5952bc1c91d11ea526c48789132a6a23c4a659782ae0b310462b963724625c12bc1ce012f0551b65848f492a6a0f8458d8b23123243f448e88f5217a0f3c1ee8913121e5cb45ca891711e2328c60f90f91a2e526c91e8f3116a62d7ca6592211c023d34bbe978315263d1454193cf242258e45ad970d16ee43c4ad596b1284e309c91490ab2c6e51b4489949b2a6a247447a890f11e2532c700978312220f844db94f12e0654d41f089132936247447a890f11e2532c70097831222195c26b8c1f172a2c247a4923d1e622d4c5af92211e9a246487e8b1b16462a4c7a292112c722d6c5bb90f12e5a0f741e7977d279e5c34ad5942724525ac461390ab2c6e2a0c3e090bd19ee00dc6a089b7194643e468b8c35187a5bc481092332dee442c9f3912d2f025b9c95497170786521c81c8ce300c601a45968b2f18e2063caca8c832c0d51b648a8b69084a3dfcb7d901d1ea24734af7897f217631c4b78963b24665bdc0478fa12f0251b47a090b2ae0749c4965959b27515bde4788d4120a25bdc6388c9b18ee53746419702af07245c1e783dd2e5a081448c803701163c1c7c993f7043251b48818fa105e6017405757819a8231e46468c9b29ba3b9c92294b11932320c643577f882201a40d4577d95564aa45544e01883a3802b85c91716365c2cbbdc129223d5c1661e963b2de2322cb82557daafa2472bbccce324c95436930950ca213463c8c5926b28ba4422abec7bd2af95dde49088df0d3655fabbad3e30349459e0209166ae1b2d4c5ad8f4f2e195dce489890f275a2c2454195d916a63d447a48b231e8e4844b1c8b5d1e9e5c34b58820d184e30a460e9539247148be6468c9a9e832cb40c68b2eab6342ecb78963d21de30d492d503996a6481caf796292855561e3d595c92d4b265c3b14e31923a1f0427e9746aa271e143bc55cdab9a074c9f2562196fa2dfc8579620aceb3d647d74f05923e0c5cb5156f79906322a91ccb09122657bca158e5d2df35be45964f259e4a342a96bc063035d5bee09696faabdb525489755118cae144427c93a90aa65442a2ccd0728b234227b9cb2d2ca22cbaa65c91d11e2307c5ca8b091e9248f4798953507c22c6c59194cb152a3d14908963916c2))))) (q (q (q (ReplayFast.packedGroup 6 0x480e7a3921916465bf45ae92032e76407abefc923081a0c5c89a557daafa2472beeccf5104a33da8f7d1ef1d7d5c9e9039726a8572da4a15564bac96341abedc05d28855f664888a95275a50b2b08cc1d2c215f5e94d831724954a4639f9290ac8b1f04b225431a862445c48953bb922608349dd52059246111c95e5629922e080c9f553cd96a624545b4901d243554964878069041a5492b86ca83121e244454a93ad2071407e7a3921916465bf4908901f2e1a2d4c90393cd2c5248129e3c3b9278d5f5648887c12fa724447bd8425122a135ca1f511da82e4472be8d37323915f3eae894a31d755de69b497791a1950262419408a5ff3ce4b904e6f9cde4bfabe6d3110e523c0abe5c9191122537abe4c0cd1ed24dec12d91589f4710947d157c79d6a096c8b957c581fe0e048bc57c380ba463abe0d6d52a41510e0809442ac43588416290aeaf7f51743b1555581f241129bdc2d326f53d967b29554aaaf555c8cc557d8e6655f2bded3730dfe44eab76c0ff2dd9515e48f868328ad573648f88890fbe5732bddcff724615ee61d782bf21cd5a5621e9694af3b0aec160979caf6f3eac8a6543fa5a23ef2857cb7d16fe42bcaff81d7059650fa962ce7d248a4b12bdac78520b9573648f8543108e420abced79d2b995e3ebc792b89dcb23d448e56c1a1a63aeaad8d6f12b625b0477295ff2bdd5ece39988c30f06583ab5bc7e12d6d5ec6149829521d15ebe555852f15515eb62e2914ca5834b0448c50318f0640c2bd5c8df27f559ce7bb96731d7d5ea626b89149fb73ba4a2055f3923e4a248a795f31fb5548682995211d795e960e497a4af4f4d6cac794f8af4b072c82c50318efe3ddc2419030ad8b52c4b628c98a1a7246436290d2af471ccc96757a19f523b729b4c92119ee3f3c9b456a5a0023ddcb52579f89861d7a8cfd19f12315e760ee81d91d793c7e2ee90e4a0e30c8c700519581a64652818d03120e137066e08d06a403480478f579b80c6463abccc4d71eee1a4446f877caf2f5e5c48f4e3b9c764e8c8a650d5a1aa41cabcbc5432f2644e2a90c0632a415e569ef8ebaaf2739c473e91c0af23134c3b8578f923226ec39f8efb205e434ab72c84110865b92bc6d035008e449abc5d3730d363bdabc4c915084a045c85852ef884a4bbaa0cc915084a5062bc3cb5b291b5234b5850d78772435ab4ac3b72d295e167a591172df9595629e9056adeb19448644f43888e022c7a15549923e03fc8228dd522ed551e48880cd2a8d5cb6490810d07023ccab6ac1c92da9381e7038d06adab03fc8224f43827e088c7a1528f970e56aabadd75b123d49c6a139270a2833d1c8a056df921e2a0caee4fe598ae58dab83d5ef21f640e2b54d039241a5aa2ba1d0ef183d5aa687d95eeae6f1a14b1551419e965bf2b77d6ef1225537ea6f9140ae0b1a1437954af8ffa4502b13c08b2705584648d8c3321de5a0ab0ace5d28025be283dc91b0c9e244427e849520f65854b08569ba5365a6a878d5751d96417ab4ed5cf2d3a472ab4dc3172d354d5e2069134ac8b135c3bb5131806e04b493a5349aaea4d24a5b5703923630d487e9712a9333ddc2ea90e49f63433c7d8531da63a5262a45c91d0116522a7ead5ef1c8b4d9c76495fe9fe3132c7f852d592364b542478e44abaf244cb11891f063a0ed4b1556e7a216022c965560791965a12a01c91b0d361f2ca015727a40a5c9c9e653c3892a416ab11d62312395a162619684a5734ccc71f8764a4733264795572b81165caab08c91b1222194c3e39610aea7194cba954d1a9ea3102a65ce631fbd5ca6b94905ead133b247bb52c7922a153430d92c69ec70a3414490e8a59f1e1496752fb92363e1497d848f1ec54316327858909224312b11d6232d12532ab11d4cb07a6246ca4d962312261eac35c88f529a149164cd8ff0a643156499085bb2a6a3afaa94c12f2a5156c661a891b185256c461e8c1d21fa5bc2722ce450b71534677e946d2917442ca4557738a7e415aa36c91702663bf44a9911ea917522c8c05623ac46532ab5bc67d28953d5e83b88bb22694e1e2ac93869f933f247ab577792421564bbb53038a9e46dab0ac9112c2a5262a65d4cb11ea2472963cff113364b1a9e7ce7b2271523ea4796b0ae732aaca958aa8aa6b172c2e6892ea997532ca4d89132a6a2454a789739122e5d54045890eae732444b9c890e9c1f130c26791a6ae17261489a5535a99654d4a4d891d11e226dcb85890ea1573f043249084ae17244c48b82051a822c247a38f4b123a1eac6518b95110e43e4a788d171e9248f4798970b242258e45b092212e72244454a903d275a022c9f595a72156244c48b82052f062c247a4923d1e623d1c7a5970b242258e45b09221110e1a1448e87ab2dba328c5ca90f929e2345c81e93ad01164facad3913327ee2d9c2c88131219e383c10c8b752e46570c9a18c8325361f943f397011c024aecba79223296e2a549e783cf22064f94783830105e602bc9819194a79f30cc96d922b279e5adcb5894f528da5dcc94894d0a15744cc9fb8b670b2204c460e92c3219e2dd4b9195c31e9a4d0c641929b2e024aeca138c7115064f3cb5b96b1184e310c85592272c6e58ec9188c8b193653747739245296232646438c772b6248e45a988cb25724004301933ea4733d44af794012471) (ReplayFast.packedGroup 6 0x2440478921124649f47ad892329364af2bead10b122a245c045895128ee2444bea90cf09ae61d47118e270a9a60cc8e0587d8f82135c86490ed09221534a4097d4ae27246c61990ef2e25619e3de92f8a193244432b90c8afab244432b97d49e53247488587332a9946b649087df114a46b2886c8ab29b5594eac79652ab6b56d4b7856e5a51220faad6c8a52b593ade75b85232dc93c2e489987b24e95d9648892892dca5d928d9d11712253a3e49086911d1e46cc785523791ea2472b0ed80f272a587448c53db986a53d4620922727b63fdcb1d8c8b246e52ec91f8c9b29ba51ac67f8d0f20f240247e4910d1e52342c67d8ce929623264c338c86a8d351a48dc587ba72a0ee4ae15879b0c24be2c3bce39233961d626b87c11f3561ce3e09374b0e33afc97184cf0c2d61a647a891cac3b5874c3457918e8e5e42c37c923084a3fcac36c5b10b5e56fac35cf5904b63bda835d395111241aac2dc2bb30b561a69ca980f230d454644d88812b85450e8a189a322a1619e6139866a25344a44885867ae0631da6d8d27d1b625e2288dc9130202446a8bec9212606153cabf917cb0cb0ecc9e2527992320bdc01b9278b0c70ecc1ec83aab0c353cc46c91ccb0bf38a47128e2b11be59ca78fcf951e3d522601a9488b0bb1034a28516191ea2472721c89122714e1e9c38920a243416c8908e431d7d4b869709160b0a757bcb00d60130a5616e1299154b0b303e42068dbaa4eb49d4489546d922e111ca365857a9e62354ae758559d7e396471c85b8af971204be55853a1f6504448a8ec92bca3af2c28c91f0fbe524ab37c48b0b8a3dc2b09c9132c264d1a981c85926055fc6bf8966f21d9613e48e87ab2e9d5b462a096d09c1f4b8c7bb8e0f1d7d36de3f58db6b09b433c1119322b09753cc8e65849899e1e143be5847a47a3d1c90c5185812200b48c257f989ae237cbfc5845a1a2408cae15843876622947fc58419246108c49184452399594e9ad9653286160fe47a8916b07b244424a87cb0cae135c8914ed984123b627fcc3c3272a3fe4489583b9d761a4c8de56ef922604a4b7758399156559a9a3c9130af639649a34fb5a19e193c7da58379eee1a3c39997fcb06b53cc46c8ff2b0673afc971862b2efd60c60349806b05f24641dc80371bdd60b648c87ab29bd3e8e491840b062e3e8ac15c75f28ba4632c14c90f040646a28add0cf0cae456a8afcfa909ae457ac13c8a51e25576648b949521993cd623f84891e695ea648890cf04365ea4893539f89ae4e7aa0fc9172c5225a4a0f56618d965982b85c9232e1641d28bdc57b2fd1405ea799016ae6f3c6cb9b4df7892a22bc7c84df19be237dc8bd536d841a4db2af3d0b32bcd59767a3965ca7d34fa4aec8912b04b247cacc89752f895d86bb08922a9e753cc4708920aa2b545478d9186b04738a471393ad2e722442c10d01d1cba2452c0fc40d23ed3bce7798b2d247a3d245848b0712d62cbac0ec78705d55cfe48985c90325471e4898eef028d480e490891511c610b2818d03112255f26be4891aae4f5c9c80f5429a852480a8c2cd8f23095ffea1497feab6356c448d50d593824352ba8d75112455a5e4659696a7fb0c7494d831727fa57d2af8c8ab2be1512e3f0944aafd704ccbf555c78bda179cae352c59ce24b12be2d7c5123d5ee613a97b8a0e341c449156f5adea2442b4dc3232d35435e13a90d6af07083cbc152d38e724b4a700ce01124536de39a8db6a8430caca104ff392463fcc8e551c3a38624528f4c2e123d1479613991e4a48b245492291c6af7b47f4bde4e1f9c32387a6e9cdd319255e16bc2973ea337466c48d581b9b36365ca184d9d9b423674a1858199dd205cc2dc4dc98af6425293ac03724e9458e778918c9b5345dc6d491629bcf379c6d28dc89e573cac87c8c98b02f4bd4ae1537591be4dd2b70c8c3118e24ba6fac6851be95976b2e96e09c932224af94e699cd23922c0ac92122e625848b74dd38f0e3252aa8ce291c4a24844529550a01b40344904da99b52374ac09ccff248536f66de9066ae1354ac8915491a9225c2406b8eb4b02303349345471877251c2c07c889110e244c01b8918b01b449c06a8520ac83590448d51a5a34a3ae28f4c05f23d157ae48c83b32bd5479612e91e4b017019cb665391912a4e4293fc13901f249fac04c1330b1a245ab70cb1b12262c1c88b96e0a9f7080c20894fab00f10446e65805a93623c489a500d8fda229480657e98fbe5fa2abcce191c2a385cabc891c9ef73dec46c91caa89719eca2555d5915e5752c01c7af30015f1e49097c71d7955fe49088af2afd3e7648f8ebd04aa3e72c00c90f0066033c8c557ffa4065ac2bfec7bd20295feea009430a8c7518c80157f98f823e32bfbcebd1eb2096c89e57f5a8ba3732bf9c20d29f5547ea8f891eafe3245432890ecabef4394afb4f03a21e572aa90c20d20a6548407d90449f473e8c4914fe992321a1448c88871fd1427e48c86b9213d595648f86d5226e41ccb2a57cdaf9a1c9c78157ef921e0bdca1a57ed80ce36f417457eb8b225fa645295c2afcf245c83192c8afcb3c743d59461123140ee48b820520755f8e2f49160a30b50748c2534396b650545bb9342abdb245c10295eca8c3243c1029460aeef24844579776afc3246c3de86cd0d3646aab9dc25705d1)) (q (ReplayFast.packedGroup 6 0x1e0ca9a9498aea71624ba9591986d644eac8bc7832a696456b8098b0b227443c72c55db9eee576ac88d7272829643e491844730dd3b5e76b878f0f163afa9c9c481272564369088feca3431a143d591a0b2171ef43a3877cb2131d1ca2f52fb92361ef497d5907b16a464ac82cb671fd9640e867931cab67211c2ed95b2b2031dfc872902b0bb6464ac7fc8af0d361c42c7ec2552dad63ee8bb897522f163e648a8b69203a63de5b8928ea91b5b2ca464f459e8a5bf4b1c952f2e69492e4659073249563d6c6a8b232c7262945849734a283244c5839117228163ce7a596cb222e2c22c51cf3d314563767a797272442476cc6e58f19e9e5c9c910941531b93b86c6a8ee0ac773164b1d502198b24082b1bcc592c6d489e62b9020a9eb53d491358efa9ea310aa13d427244d63b6a138c42ab572e24ad556b197125ac2c75cb7517193bce7798b5eb1d33bcc5b04f319de63cc291ed23d16bd5c9e91e8b609e9f48f479853e9a7d23d3a7a8d3e91ea13d2e9f48b5c9e8f3d1c7a552199e8e48627a2cf451e955afeb5f89209f233e444905883b1063aea7aad4951ea94b86b4392e0ae3f5c7c48b583ba4a660eaa14d4292e4d6226c448916a45348a44915811b022243ab17c3212c5d60de7159836b0972354c255303a6062482bd4c2232f51461613b91849ff30ecc7fc5627ac4e245aad8d5b126bd47ae09391eaa313462448758c79b1e631aad2c2f52b4949ce26885f324e55e463e097909b6f1b046db52c5a58a2452bdcd7b912315ade39a96b6a5a717ac96958e79f52517ac72c48b2251638e24186e50dc65a92a25c6bf0e86512ac70cf672001637e478891ca93b246c455949cb1474884c5158a7840a629ac23c6010bfa3eeac60d8c1172a611c5b090432e0258a48ed58ddae02410ac51d8a32085423e455908eb1b724545b4901d243d63567a29218b1b36364c6a891cb1b360fc48e58d7922a2da480e987eb1ab23d4c6a51db922a2d9c87d987eaf0b033403280ae9d2b3a543c08762aaef135c46f95769b53095487358d5b1aa3d2491e8b951e9a611c6d49785123a3d1454988f72c516356c6a88f51239611e7988b6124416356c6a9219247a3cc4583820516122e547a68da924422d84c5293f111ee2472c6ad8d51e8a2a4cc2388f51239611ec238b9523b63d32a82c48b2a09476e0458da9043a476ac6acf451526022c583812916363bccc6a88f5123963565ca8f4d1b520874c4488f7123936a65b389151e62487c91090fb16a62d7aa15cd9f1b42366ca7988df2f8d53362c286531bed5c1e48b820103dd47ae08991eaa40f481cb835611ac2224628d4caab0a622aa2ab7d56f122557f686e95fd235138de45794c89f233e442aa85bb1c6e5332a31d57b0ec54c066e29198b0ef61dc9805567915e559c7898ebea88b01a420894449e133c248fe9462ae0f5c1ca1554799232095ca3c58abafe6083407d8ebd1ed262aa6eacdd52089441e48c87ab220d37ce6f98da8aa174984a854df39be64662c69c6451da163466cf8d970406414c0319104aa8f2444045821d2a8d633e4918f5b25796336a0b94769d6f3adc7f551459de200dc8a258b3b166248a8d5c4d70f821dc2c3bd87723554bee48d86b925f56206c408914a5bb2cb4597981b0bae4ed29e8d70327a25bc2ae8c9192ba24b72a3ad4751241496e73b92b8a5c33aec29d92e0a23b111c88e563dade258f4b05925aa9ab0bf410994d49db70c0c1ee8edab19757bc958d81b2b1e5aea9a8c91126a24ac475f553192420974a9858c9922213e4268931ca19324443e090c8b18f247c6c9824f2d4d63163ef9094a5ef246444892f6b1873eac8bc5007923a1f1c80358c1a47a3d1c90c5405921e01a417b82032809618e13a813f30c55d16ba289109eab3d5475c58bfaace2694a6458bda9de190c89958bba9e623547f958b988963f22c5bcf59227962d631581cd122962ce191986eb16330d448d922724565a3ca1358af84aa3af26e8cdd122c962b6bf48920b15700c4057589b892a195cc4d555d819a5572c54c58f0daa4ebac53c1332a2d4e3e22391f2a81f503c9c7589392361b34c4958a59636445cc4858a3a6865c02c50ce7b1ce216e2b8fc2012e3d4d8ea58935f26c55976b2e8f50b13f5ce490656519c56389cb2853058d2e46f2ac0c91b0d3622bcac0545f8d36517aad2c207087e0f1cad2529786564a5a914c40d062e4732913d2272452582c6205209a41224429c4d389260a24843ef9646abab1a6caea52a7923612544578585254e246c3e3869524a646aaa87c8af2a1d48467a39210b13b625c3b1589b89ae1f2c290589991ea2472c4bcf1b2459625648f8681108a450aac5d58b2d61624e48d938f11563a34a4e589196465bf28a1d143123d623e3268fd29cc3246413d9478b0571d9478e982a9caf395c7308fdeb11b085410f892caa5b54b448f588b832217244895889840644caa6dcee929b5621eadd9052b10b1ccc3b2586584ea61929cfce191222195c9d887c1273d620e34586772379620632b84d721d961fe5ba8b8ab0fb216c430892eafab1934330892eb067248448798332faa526c49157d5922e024404789231d8a2474885927d011661bc7f98733122a53ccbea987d1b8a53eac3ec9110cae53cc212987cac3b221cb0e553f8a9a54fac19c917121e) (q (ReplayFast.packedGroup 6 0x245c09c9476b36f244c87286451f2a4522cdad4dd285e4c3a7ebc7811fad66ce34d87bd30914bb6416882119ea342497659afa83a51da9b8d3712966338cb8d8fcf335d66c6cd888f7123966c6cd68911122e022c1118f92a6e3320c67b8c87333a5374afc9243324e4dc2cd7d23f1e3d649e67b8d11324e33eaccfcce5333d402663896c2aecf5a44bb3892ea7bf44dc7bb874b27be408c982573b88165cea81fc91f078640fa9b4d369201166b647a891ca6eb1a6c9ba53d3a7a662429b8d21326e166ae90a8fc8b353321ccb896c29dc33d149e98ee0a01342fc90a599f99d2667a78fd2131a1e4dc69b88fc8a063244c81885411e3e55ba9b8d0792429667e672891f333e4dc483c92151f924024cd3d24328d666967e78cf4b34733a4ccf52419866246c9159743284d594ebc0995d32de594a7facc991fe958e65919638a4cb49946865327a64e4902cd0d3271a0151aea359240b33f51ac680599d991a327291acc8b2469487e6458c9c9e9f3d3c90f4f319e62487a910cf4f2441666e79892209e7b3cf491052139a82484a90bcd41242d48566a09214a257517489552cfa59e2462982d3051d75621ec43891ea9331dfca4c598f8d92663acc8d991123d65ae361996a9fe33fc448a549fa93e247a7e3cfc712414e7e70a8e17273d619618a9864b30f1104cc355b38a8656cac7dd8fb123d6486c908920a7d33d2c9f4562f825a58bac1bce25306d46166c59184a85f50bccbe4f4b9e8e3d2acccd6911dad665e417883120353dae7788f6aad571034b55572d92420f84b9656fd852a4f82981d30318ed3b8677096fcb32b3fdc9195993a13a3f42adad5b518ed54c649083292a6150261e19408ae27246460e9712b3231a0c4329138afc35f8448d51a381aa468acc7c7bd0d261c42cc6c92124fa54c475c598b89aa1dc2b7ac91109fa5bd2cc4d8bb2f21547ea8f891e9cc3246412b8e60b30f0ec420a82f91db145e678d9178a13f2464446909eb30b1b0c366891930c6246acb6d01101ae5162c6dcf3131b53c3e6e0958d1e1e65b2938cc1d1232246c61990ef24e1427e48c87ab213d4a5694a8eb8b28b6514af75653aca6523ab89cc272e2564fe6838d0926b20e34b9057739232247c948868511961eac44390732ee6496aab0ca832d5156ce2a895b2ab1f4d6cac79560a70f22949c35227a44e64fc8105983910e4682cc0cdc12b1a24bacbad97524b151561029454b2ff247c20699771f3965f6619891b29a2451a853d0a722ad65ee5b88f4b2c1a5b2a9e8cc29187a4f42cbcc40d304965de48f840d2b315936ba1964cb2eb65bc6d096e8b2e72dfcc5a8b7c9b4336846cf9574b2e33884711905eb2df38a4715905e9b33365c6cc9574a28f5e04ba199409cdf245439b88d91cdd46868d08918aac35584a184e33a70a5d1271cce391c66451acb6cd071a1237049f6886327093fc630e8ff0a5db3504976596b910e1eacb825813a64e604acb4ca9324b1578eaf1891aac1b3674b905279923200dc17b825724f225ecb06590991be1354c8454eba90253aa945d29b0fc63fca967c8cb0d0a39dc3d5873325824b3c945594792262c1c9ad9946a9d753ac75d551daa3a52c278cd63d18ed64965919924b2af2da4cab8914a36b248434d88a3236a39c478c4e49923e1f7c72458f9b1f243ec94758f9ad9663e2cb3c6792d496596b789020a133248c2059098ae5b5cb4be3542fa9a26572ca0cc273281594eb2996caa1b7246448f90db02ae50bacabd6cb32ad658eb65951cb1ef2d6cc7b5251a4a210c2b49d69324c56506c779940b2c343f49385943984e5374c779942aee7247c465873f1df641ccbb9551f8642547acafcf7507554eee91b8b94a007244403780cd200551c6a388918a54b244c75c92a527755c6648a8b69203a5c62c93d92719d15f0620697c0b2bb5e049ec963ab2b74074bc35959913a16eacabcb7129634074adb550baa1652c2861c48321854fbe3de93eeb2ab108420e892ca813095c15154ff92262244a7f8e5928123afaca9c2c325255e6e48780cd2f35537e3a4891cafc3228cbf0518f921e43748c795fd1de2537aca8d1db16a64d0ac76cc2731d9647681a991c9c87390c48f594f827e4e6a9bac7cb26e942ee61490bab26b64d448d549f876a58aa7e3c8d71f8d45d64909175130a45bac2dd85b12314ce648b808b267156e67a88fed294e5be27d2c9171f4a25a489958099dde6024489558d9a0e218c684505fa0be563448c90fd123555d6aba95b9293d65367f2993f2c6d652e7a398a51611652688b9947ae6a3fb2c05c1cb301563d658d98f4b28b594c7f659439936322cca0d7812c7664feb058c3cb27b1d64638593ba30a3ae26d4c919057636a2c9cd4ef0c86404ac9bc447063a0eaabe1c90f04065f0a77fcfab0a8e247c2058efeb10f072c75a9886ac873bec82e5303ab6e4d7a8dbc921236e4c0cb214f479e8e5bf4b1c952f242140fe81f8f9ca12b3fb4bab51cbab9e472c48f929b212964d63de9876b26753cc21291b4b2634d3cb3b591f9eee130cc8f592f883e108c9f256819d7e4a24b40592d80664a4ac95d51d2b6e5ac4c94d01d3209649ea588dd319316496b7e93d31e89648e7f693d31ea16486192825d2779544e2669512b23f232c3af591d808e16cabe5d7cb1231646e83b960ea933) (ReplayFast.packedGroup 6 0x66fc48c891d0e661f0468b8c1f31b266ec87e90f9338e320c5ca945f1ffe3e6c61a922b256e385c70d8f8f0a762da4c8897011c9a3f9491893632216022c047974715263e843d6874d0e9640ccc289781261e5374aa58ee7338661144508897336d4d8ecd689172da2086cc4457f1a03a56da95bd9bf1232307cc6c99bb21fa66b4b68891d0e66671ca2f8c35245666c47ff8917043651dc0948b072b463d1c6518f4912260504cdc90f919062e54ba7874d0e9640ccc288ff724624f7c76192b72de63e842f78b6932225c047269781261e5374773988901162a4c2fe8c8321f2345c4898b0719462a0c399945f0f823e6cce18fff2fe22c1c48990f919064d4cb9c8f4b16e24d8c9818e3cb3874e449818da933862dc2981c8892722667c6d494b32c024c0c64353638a8e4074ccf95b726c54f7e399974f0e9a244c3a598511e3a4ea43bf87831232245c9ef854111de622404790631f42093c7ca86451f124bd444b884d0bba45348dd8ef132a53e5648985410efe1e0cbf8939125ea461c7ca8ef1237d5e5689b9794afe3244c2a0914911da23bc2ee99b6ada3526cce399b1122a66b4b68903d122e081409488df09ae5fc448e87c10e665fe49a994e925a2433c88f56d1a9365b4448999c7122a237ccd884d7123a1f0439997f92de65fc49a98f8f21a344dc8689794afe324542a897f0ada366b448b99c73362247448989151f1e050446f84d70f821cccbfc96f32c8a44dc3c1877f2f2a556c2a8854121da192c32e92f511da66dc42685dd2da166fecd68917337e086ccd8891d0f821ccc3d5949b2e8e442cc4452779eb64954bb559bf923a671c6db99ad122e66fc1028129122a237ccd884d70e6653a46ff59bf9226671c48a8f8f1b6e66c448e8733309d47ae68790bea9d3245488593a929d2155c87657f98e865fe28b4c40b22d14aa683b94e2a8ab102c18f9804b38f526cce352cfa1e25b0a7d1c7450e923e8aa91cee922e9671ecdd99ad122e671c48a821b2a6266e483193f8b38f66b448b99c728ee088c10d90cf3362135c48e87330f82548c48f88cb259e4334885974728aa4b3ccdd89213362247439999c7335a43348858dff1232245c048808f24fa1f04ba38f1d09ae51dc8678223225a23c41128f7b30c24a5cbc181a31c0250dc7d097e51bc23a5c9545455afe25914a1f874b1ce239ac8dc945522714b3e48e9523123e23c44658ce33362328ccd68917338e51dc1118a9331aa089410d90cf2de6135c39990f90f8233dc49099bb19062e544898b07259e151c4448f45230a43f4b9398dd23b65c049ea90d123d6442c4a8808f1bfe5d1c896927d183e3c743d699bf284e31c47fb9231297649dca7988dd30c23c3cce4923f261e5374afc8d0f335641e468b827527360edc1d781a31c0206849549295232264848a28ee90bfa1814922527789ae1ccc3e096452f2e50fa8f5d9ad27f15e5e3a59796a7ab4f5448f5523b38e247439999b10f822484cdd99ad122e548c86691eb2216023c8318dff2e8e246478e80371f42093c93b55239242548ca7988d92451548ecd68b95122e671ca3b821b04462a4cc6a8b071e8a5c9c8ed970131ba2484cd88a831946433c26b891d0e6643e43e099bb07c2320cbf895232c8a3ba49b9917506fe0e0498c8f4b291e53d46d8910b1bfe5ea4ba392d11232307c38090331cde61946138c352e063fdc68b923126e136c6cd693f8a7ab1f949ea59c7923a66c4cdd892107c266b448b8141025204e409e99c7335a245c09c99bb1b6254c483193f89b6324846d894f311b248a2ce3d9c729e65954047906324fa09740b991c8acab66b49fc59c79226247c444854711965bcc39987c1335a245c9a7964530ea1dfcce3910b20c65d1c76387ad0e96524c89c96550fce52a4bca864511de672ace3d9ad27f1672ec3e8f769b6366c4490891d335a245c09c813d027e36c46388fcf02522c1c7a48d1712ce050426b873321f21f04cdd83e119ee320c5ca95232c8a4dccce58ca3338e246460f8f4721fa6364b9391db2e02509c7fb9231339a442c0458951011e418cba38fa11bc2552c78e99c9261e5374773923f24263f2490a90791a1e57e467299cf081a48a42fe8605084247147749175067a0cfc76c967b21ce5e740d759cf92320c5c48985471112103470092291c7a45142108f772c2e461c76682bf057a3d641df8341125a075496b59cdb35a4fe2ce5c91d33621cccb228921335a245c09c812912ce0504cdd99c71232479483193f8b3933d24b9391db2e025e0472692cb1869671e48987331bfe671c88598bcb38f244c44688ed11de40c26d8c3171eb6102cc024ed5a17e66aa967c919111a1eac361891f259e1a1486a4f25a76a374c792577daefa3b54aef59c599c64d32737c9150bda39ba99dc9190d764ceacd5d217335566eecd899bb1236247434d940eb37766b448b99bb122a086cce299ad122e04f4cdd8915123a248410d9419084a526c47893f9033a36c48e659c5a93651dace1d6e91e954da66878c87242e52cc7e48ce926d16706399892f21ca234cb2259bb923666ecce0910b25956706a4d99ad27f146267789188b37f1cccc1a87512c894dc667b8921190650bc98794dd1dce31dc6439370b37b565406f9010b377526ccdd5795a7525e52cddd9ad122e022c1118f92b373)))) (q (q (ReplayFast.packedGroup 6 0x4e6eb8098a3248166ae208971f05c25c2a76ac91f04ae102c1e1951f24ae3d6ab2cc8cb2cb15de667b8ceb19f63444bbc8ed4b3933424a2c87f9266553a61009495253146fe38185b2b2a7247ca42953f219e0e0c899819f31f54bd619193c6a62b0f4416c9314b29f0ecc7ba994eaccb22acb3096649f2b0954b1a4e3da7ca3eba981d42f328230d48478c1eaa2b54543af59c3b17e54fc75f59138b86171cc894ee19dc2652a9e3c275278d410648f83c32081552e5839038a7b7124c2dc5369924233dc7e7923f2bf2320c9b455e5abca56da976d0f929655d9ea67907331056716a5c99c4aa8b5164710951ca80f48647a397271e965814b8099412f02501cbff501b9e962dc29b1cdb31eed5a468729690a70f4e1c49050e3862e109487198e0a36f46dc8bb51c3922a133c30e91c2b0e3237c2ac864f30e14d7e457869b2c62153c94d98bb2afd5a46b488760ad2f211cb4b534ba4fa61ba9e7d4b919c53d4e7a9999c9ce739cc9e758b5b16a4d2accfcb091e962d4cc8856a3a9e258c2ac7d4012b1d4d6e5838913183a246485c96831b3a4d6c87858cb96a62c1c5b38f51122a244cc659038a97b245ca5e92fca92f22e4a4b58af923e04042068dbb315e5a8abb5d0231c8159c6b388916ad4f529c9f45787a1ee5e1a98ac37b07764c52780c91b04ba09cc77b586b923661ac75e57f7afee246ac95cb53160e3d1c5ad891327d23cfcc9555058ab2195ca82592bab6e50045a9992b2b6e563ec10958ea1ef2df45bf90f726ce18c478054898252080448f810107865224b53577baef6245ac31c44730c54e5e48b8447272d43fe81c9682ad4f080448f8101081a5304b538dbb315f62bc48f80ff21fe63eac31c31d30c5489e48c83b304ea095415d9156ab6340d42de4e5d96a6486491e994b26862d9c5ad8b71122a244c58d8b092422397461a8e4d336e309c61e95b1244d4256a1790952f0156be2c8858b2b5d3ede6838d091c0e216442a88211efa3edaca6c4cd1fbd56ae9bf92ccab3b3b7caa94e179246245c2068e172b3a080404a921d22d20b7ca4a591986ce64627f3cfe712456576bc0995d1b423664aff95b6ad27440c8b64f259dbe53da953d3731df13cee1488293233163f69039716b21b2c6cc864df19be263f2cdbcb5332962d6c58d891316124844cdb55b1ab623cecb78509596a636846cc996f2bfe5ae484a507b922241ecc6492a6b24f52ccc938ce91daa33ec79292651b325a4a79dcda132de3ceaa03cda132de5ae28a3cc3312365c0472691472f0256dccb99406b2534a3cc9495aab21b244c583911732194f469e88c76afe322ac2bd98be9f63123c2ac8e371f8e16447d84fc7915e15647e151a5a34a4dcc7e355afab5e245a859c2df05c2505a72ed28f28024a3cad58e5d2df23fb2a8ecb5325ba4fb47f698212bdd668667599a0b24f343c8279926a0cb433c8325911b36e6444a8e93bf27d15936619891b2c9a42cab12c91b2c4a2442bcad46b2486413c67b54af900252baa5ccfcf297149deb5d95ee9f8f24844578fc6b22352c4cdb52b791e22472cdbcb6716e22454adb96153255385e49184192e0e5674098812d29824aeaca5d21932954f7ec749414b377034c48856d1ada2248c478891cb3633e848c355e9858257a2b89c911152a4eb49f453d1a7a25c4a865c32f0662432acd9c7333365432e86589169bd30cbc1989436a16357e478fcd171e3d66fe32b931ca197418c86557a7a75253aa76cc4051db1549e3e09526b0931a5cc24543b9b325b12b40c54711125a02bccc7c10e665e62cd9c8df336545ee444917aa96b4f84a5a943a9f4f022c7d34dff8e6637face3c7332d4966e6a48918aa7a74f4c7a350799a2e41e2b68d49b335a5b4448b821b3372671c76390633111671ecd689172da2086ca3b99c72f4e53cc46f99bf1f5205cc85859bfb35a245cb68821b28ee04a4ce397a711aa53cc48999b9337e222448f8de930ad66fecd699bf12325b4448e87333362671c7ff8917043651dc09495a32f4e235446d94f312260504cdc99bb230a4f7c70d8ec32e9e1d343a5985129823eca9efc91327be385c29d9845112e23b4cdb4de9922e4fe47d98de920c55e9ecd689172da2086ca3b8129160e568ccd88a831e8e328c7a48913028266e4cdf8919123a1cccce3968b0f82345c60f98d9337643f48c290f919062e54bd392b71f52134c26b978916d2644467a9701284e49dc885808b011e418cba38a931f423c743d387ad2f2a22249c8891f19ca093c8739187058602645548f4b1e7e2dc4cab97f1184e1fb4c77994d11e248c4bb594bb18e25e0498794dd333e4d7c34d88a3236a574c2469352af2b2e545838f471e926444b8089132f2a385c4529844af2b246460f98d9284e328c48987330f82345c87e90f919064f7cbca913726c641b480d93532a8a191461a95cd2ed623bc7268c712ece3f94bc0889723be48c498798c529ba339477392eca4ef66b448b96d104366222ccfc91f333e52cc643927718ed5fc65ca8b071e8e3d24c8897010e665a2c4898ca31a2e245c48c8c1f31b243e464193df2f2a41b480295452fe24f6c93bd27718e14d8e48987330f825d3cbca87a70f5a4d4c2a088ef2292176c2ee9766a56f66b448b96d1043651dc0948b072b4666c45418f4719463d2448981413372) (ReplayFast.packedGroup 6 0x582446f8fb5123219fc3489a0f233d3ed67da839b1dc6389ca9f9347109a214c24090e51efa3d9426a87769dc72464861891525c65d044888db711be244c7c796131c1e470c26184cf0bd65a1c7718481317a57448a58fbb1d4a171c7d585ff125e5a447dc88551dad3ed648a88df12263ed4d1196129f6b5b449969827224a55647da50c3a186244a7e9c6491fa53e3658d8b071e92244c88b989124225ab2b29cc1d160e3d2458d8913222e6244b9399512e023934bc08da12422594a84cceed1eed573e49192c92bb23b7417081bb2b9d541e491820527d624443e08fa3124253f446f84d70cae4e7cb4395770c36541c047910b012250fc3a49098aa0f4b24aec81bd1db96626489888d0af622943e091252782662481186911056134cb09988f2052541c3bb57a191e2248c20588f511ee5c2ca2a901305c252528b4c08b12464b248b497a129cd578622588f510e623c443e88ed11de21dc4918fef08160c743a482df05c261bc8e69417124253cca3b90cf043a06e448895e11f1a244cb1794369f1b24443e09677099a3ffc7c687891cc61e3c7e88fdf0b7615549d45969a83e65a2c29d6c330a6679a879c91b0d7243cc32b93c1092a592434997a72b5142ce8599012b44f248c0a281431eb63fbad10d6d112425d04488808b122a4e1cd119a212aa568969968fb52909688eba08911122a18742678ee328ed6886b09932d1f69687ead3814502864aead0ec923028a050c7ad8feeb437433c7c95a19b1ea2c6c4898b07222e5cd4b565a1796362c1c4899117122a2d9c54196a8b24743e49175609923a022c885960912214c2eb1e930aac1b50b4b06594795262c1cb9a99472c1965ee5498f4532f62442b06ca9312223fb4b069922b42b4ea480350d9a46e43628bec91b063a102c7f78fa30e9245f4c9a500d908e54fac93d027324d46d68da900d29016696933921731724854cd290beb427245c100813324396846a0b9516a3d730cca689742b28b3684cb799fb328957eeafd91eab41f3a6441f55e5ae025792d06d5ef33cd4ac6adb92b133f9682eaa19322a28f086c91b90d8abcb65f4af29146a97b0cbc19883a729796826b798f2529a541ee327891b115e41ea9e7d3cf19c9666ed01999ab40f3bccccd5a05b1d2666ad01d3d331d16806c9298e8b3ff52cc6d8529991e24a6449159fdb2c66416a5899052d6167ee6d08d992bfd3c964528f249b635374b8d8db0b3f3526cbbd59f7a1f24c3acf9d9f3240167d65b48915203a3d3acf0cce3332a6782cf9d5f91fce33d2cf8d42119e94a06a608fa11eb64a02ac0c91b0f7a5602ba1cc3312364084918974326b952a6619891b2d9252a2cf5d46b334667aa858ccf521613c7ea6e8c871dce52cc91f971b1e3d67be91f99eda9ba67b2cc4d29b3312408acf0d4bb33c167b6afc99eba42667a69009877a42a615e47b8fc89f470c5cc3754dfa9be3e8ca409857201946d634d986f317646d4c3b545585be5152cf3d0bb1e31679619c83452269678e87c9604b3c34c3ca6e90b0b34b342ccd29264b3bf3954a7c59dd82a6056490e4ead9d5a3d9ac4ecf611eee6272cedd35d261e5374ceb95f92966669c64392132d863f246cc9215214a4802ceccfa130d55b1eadb96c6ac671c042499632a7a330cc9e859d7923e3394ce859d58e465f52ce9c5392fc56746cd199a724263f2490a920120f23f3c67a934c9fc322943ef97e910063f828b5d215269a41e2b3dc50f2cf5449685089931e2542c648f8ce3209e42c2904c69b092a1f2c9049125219e19843268feb22d559ee2848f8a9ff7232c7fd8f66a38b245cb5a92c9043616dac29cda132de614ace7cf770ba25262754cea921c9673691b9832a80f5eeca0394bb261e5374afc924324263f2490a920120f24b749a69259248b52cc85d8f19190d50eea6e95f92486484c7e49215240241e49da943b269956d6ada92ecad6b433c32992c8af13245410d9788ade34d74b7896b49fcb39349ae99651fca52ec91f90f92489672e9f282b8a9536594ba1963c9b633b9c6d8565584b638227ecc4251fb20b849a553719a1642fab1bcc832c6d5c0e47a8916a91f320ca475865b2c664a2858d23f216139bebc0948e9b63490c78f59c5b1de5e0498794dd1dce5b24b618c8729665c6c9219213338a3f22b0ad28f2c2a64a2ce2d2152402671483c58f396a663ccc95548fa47e4916987921329ba3f24c90d5f9252b480490a52ed990e6674a6e95f92f2a484c7e4921520f24bb49a657999c4a38acbcc53d3a4324f4cca55925b1ea6354c9252179a22485a83ccd1120f142fe68890beaf4b343c90b52019a1e41e2816d02d240148d66758cfaa4cf33a493358ef985263ba909cd1724253f967f29234ac6f58dc91a4ff79fee48d2918cfe524614086b1b9230a4673f949195605ac6e48ca7a5cf4b2c095b2eb659604ac7b58f48105911ac7a31e2b26d6f118f1458e8b1890ea2f341dc4069178ab63433c0bd95b0a17342e4b265767ae5e5d9ac79d8f332214d7e9af8920b0e3179cc385227a44e5e92a74d4e9122d5456a059514a6974d2c491599fb33e244a865c987219545a68b48922a0b3489c82c52f5888e4bd2b51c3d32d45405e46a9016aa87162caa159bfb37e24426ffcdff1239549ea938910b247648cb2e5549aa92243ac79cee131e5)) (q (ReplayFast.packedGroup 6 0x4d74ca099e3297648fc9098fc9242a4804afc94dd19064c3a7f1cb1b24222c242bd8b1b0b822a0c81497d89d1b5b4448a99710a9a4cac60e8b1b21f62d9c798891d1f6a23d45ca8f4d12321b0c399994b31d26544b8094270f56582487c9727040a23c447b8ce519465d0446f8db712222a549d68ea719063a3448a891d11ea23c4491972712321eac36187332c1265c42a688df2e82244447b8fe3123d3a3663897bb29763a34d0d98269d1b2c2474696ad2b6e6504c298a83241965c660e96d11636245487d8b671e6224747da88f5172a3d3448c86c30e66652cc7499512e02509c3d596092e4e0814cb888a5123a24643d58fb50d861cccb0490f92e4e081461a8c1d2da22c6c48a90fb16ce3cc447a8b951e9a23c447b8ce519461564ba088df1b6e244454a98f534026544b8094271c9a528482f8ea7190648c4a5d9855123a23d4ba088f72e4e24643d586c30e66582448a88f11246156446f89111fc6247ac2acc7130aa5a34bc08b09261e5cd4a6e96ad2d8e675acb8cc35183a393487c891d0e66246c478892311ee24643d58ce5123e328c4908cf7062e3f3c6419971123e5e8448e597198e25eeca5d923f24263f2490a92012bf25374987978132e265bc87892ad200203f41c091789fc75c1c9fb81311eb645a2846cf7d2ab53a9e2c88ea6ad1b4d14b468f72b0ab156448c888d1f1e6152a50d7411222245446f8559099e539c9644e8d96364842c29cc1d186a4d74c298c87243e5374ceb90f9296539be672891f20be52947374f27ade653dc8115727986a3074b688b1b122a43ec5b38f31123a3ed447a8b951e9a23c449188f712321b0c3d58ce5123e328c4898b070af6445c4468f4931225c9cca89701284e393479395f5114a248467b8fcf0e6643e4b048e8d1c4e38ac766932d268e3bc490896ad190656dc9ae9021297648fc9098fc9242a4804afc94dd261e58eccb28c7129424234aba926b276e50d406b8fe305f26552746d6d1123e339448a8b671f6a247447b88f1122624643618b1b160e3d2488b989111ea2e54b9399512e02307487d8f311e9a509c79395f5114a43e439989211f9e33dc44d8c351c9a223486188ef11da1eac6518f7719063a34b098e0f3046685c48a84cf1d96320c48e87332da222944908fcf19ee53c460e8b1b21f62d9c7988b951e9a2c1c7a48913222e6244b9399512e02509c49189190d864ff461a891b1946102c8768ee924225ab4adb8fe51b323ad4b01916f26e64fea876c91d12321eac36187332c122454489888d0af660d489a964521da0b9c1728911219e169406a91892295685e63890012f7623149c28a953432685cadb90bb2c7a679ccff4f27923a23d4b688913122a2464361857b11ee1eac43787332c123c9ca4290cf1f253c9e48e89190f563ed436188f711e223d439996092da22454489888d2186248c48f93fd1e4e1ccc48c8913111a430c2bd86c3122a1eac2ac974111be556c48891fd0f3e4b4c8118e93253a584c7079035099e03547fe90ec9e4f3c9c48f89211f9e33dc641891d0e662c6c48a90fb16ce2e545838f491226445cc48972732a25c0449189190d864ff461a8ce5291a60d4744548d983a2c6c7988f4d284e2c1c7a48913222e6244651905f291a3f92793d6a5200219fc83b961330c23a22cffcc87245e67fa744ce29122a470c9fd85e91d123c9c8499770a91b4844a464fb5923a24643d5844b0d8623d47da87332c1247cac2ac9190d861eacc2a867f1d263bec71f58559d7e615496c4e3f923238fcac34fb5923e247447888f510ee23bc476886d10fa21cc48c86c3089624543d58ce52da2244c7da87332c12427c9bf90cf1f25427eb68891d122a246486187ab0d861cccb04909f0f7a1ccc48989190d861eac2ac950f3366237c34d8fd312224c7c9cc938b304e42844268853219e40d48728f891f82468c784509f972a2c1c7a48b1b1226445cc48972732a25c0460e90fb16ce3e34adb98ed0f7a43e48778f311e9a509c491831d1946427c7bb98231506320cbfe92f9246252ecc8894f326e64ef43808ee91f86433c7c95911986643cc9ae8a9532ca5aa4987961129ba64449b44fb5ada2246448a891d11ea244c43e88730d86112c3d587332c123ed49969485219e44ca7dac44b123a23d443988f110fa21b447688ef10ee3ed467b891f12423f3c6728ca3183a5b4458d891521f62d9c7988b951e9a2c1c7a48913222e6244b9399512e02509c48d8c3521f26894d0e8c7112460c74b299995297648fc1cd87331232430c3d58f7720025a946418e8d20ee3c6c33c930f2c264664a6e98231f5657e4bf197a52e9e2a0cc5c8a95241a5ffc90a935d30a657eacd2cce5334a247ad12c91d12321eac36196d112262454225887310fa1cccb049a25123a24643d586c3123e23c447a8913122a246c225887310fa21b447688ef10ee3ed439996092186248c18e8f771d1a584c70784c3281624542678ecb1eee1ccc49083d3123e0c74cc3840b2bb6247c18e9834abb7470cb2295db1caa571c488937323fa51dc17282e329ce3ba48b78eb5232a4cc2a05d40b20ee2314c9c9861238639542ff95632add465616591949d1b1ccc48c86c30f5619fc749919f1d1a387c80a92e10f3e4b4a7dac913123e248c18e8919123a1b0c48a87ab2da215647c78fd30e66) (q (ReplayFast.packedGroup 6 0x246448e98df1f6a23c4a1c8547124645ec4908fa324b94ae646587ab0d0a1ccc95c5745923a23d4c6f96131222080c9f556138a8e2244b68891d2bc2637c47898b312423c34439857b11ea584c48e87c131be23c4c5989212da221cc2bd88ef11da23d426697450aaa56fcc47884110863f2c9c28f8b0f423f7c10193eaae8b133448e87c1278262cc490944b2752520475d8f8b1cc65d1410193eaac2759dcb0990cf026651daa1cc9190d864a6c3ef87e7124261bcbc7559192323ed42a3959128724972a1dd35d26064c3ca1d54399f6a2464a1c891d11e21b0c48a94cf2f1e45ecce6892111225b0486182032f415b067da891d122a533cb60891d1f6a246448a8e1d1c325d9cbd18ebead835b0448e8fb512321b0c448848130595b06a4088cb1f6a247448a94cf2d8155865b3891516362c1cab05439923256447da9439123a23d49d089151222637c47886c3299e5e3c491987112420c8cd0f5871811624542bd88910a8e61c47868ebf2706584aa1cc91d11ea24549d089111f6a246436194cf2f1e23c449198df27fa687a9d0c873123a3ed448c86c32da22454a67978f2b2223c4491857b11de23b447a88910a8e637cba093c10cae2484ce6948106460f4c9d08e1d0cf650e4bb3913f1d7e4b8c7f8983523e659143c787891fa2080cab790130bf66874a49513f9232120c984913e9fe3245426b8ff11ede3f6a9d0c919123a1b0ca6793c12902135c3e0865727524b84b4394eb274244acc1493612cae6032a1ed741124219eca1c881d26e60e0ca1e91752a2f53cca8b578f9232224446587ab0d0a5e3a9c1d84d2705564648e89151f6a533c48c88910fca232c34287332b216336c668fb532e2232c48e8747122a135494d94cf12321b0c44898df23864e4c48c88910a8e1a049d591390f363a429c9d3931d7d65c67da87e5122a2464a69848132e1470e48a85eb306a470ab60c91911221a14b605971923a246436188913059633648e8fb5122a533c3ff88010fca63343a3891911225642c66c91d1f6a246440087ab21a956469c996c0a6c3246434087c10d862244745913f04064d82c40c9150a9a60d4c4057ad89065eb29c9c9190f564b043d192d3205d5b0648c87ab1eee5b043d584c10ecd589e3a493eeb0e324542678e291c425d042ac944b11be61c448894e72386022cb139687317a4e4a922d5b723e66862a8bcee931015e8e46587ab0d0a5e8a844c8d31fa13ed6c6f8919123a5b4448f87ab1f6a42243999517123a247cc6f90892da23ed448c88f511e215ec99693eb1222478c7f38920aa2f244c10286c311ea23c447688ef2c125d54a8b89110b2237fcb5a94d71fce2482903d2072489535e399854f114a535c81495910a1252647ff52bf8cae4dfa8f1c57b114a44929bcc21d25fa62f4c049378b1bf526cc6f8922a11324743998fb512321eac48f96d1211224747da88f523c6246448e92bf123e23c47da87330f5655e46ff84f9245a3f9c49051e3ac522442844c913040a1b0c47a88f12c12545c9f585912266244486795791bfe3bd47f389209deb244427c87c10e6636dc4528ef521123ddcb3d59df923a1ccc3d599df11ea2472cefd8a70d865822916c88d1b6e2294c2252bf923a1ccc7da89190f56247cb6886c311ea23c443e886d11da23bcaf096091246629c18e90c32002438cb529077132e23144908f1b30964afcb458911043a4bf4c5e839b245a3eacab78fbb1fa2558c36d99df23c563869a994f331766382756cead20013fbe491831d1fde3fcc17082df037e6332d0ada1512393ed648e89190f56339448f8c1d19465b4458d891516ce43ec7988fb50d8623dc47a88f1172a3d34cb890ef11563a347118e2726561534a52873321f258247f1994b31d26544b5697012b6e509cc768eed123224747da86c332e21eac39996092da22454746854d1c56389c45588f511de23b447b974111be36dc81b8911122608147538f9320da433c3bf878326413bb64908cf7190648c4a5d923f24263f2490a92012bf25374987994118e2080c7c992b32f42433ca428912a06f24542a688ab123a1b0c3d5857b2bea3e3ca9f90a11fa61fac429884d103e124c81b94c32d0e3bec8c08e4b1dd93a36cb88c1d2da22c6c48a90fb16ce3cc448e8fb511ea2e547a688f1124623dc672891f19461ccc87c87bd329663a4ca89701284e3a344908cf7062e3f3c641933b122a65c448e8b671f6a23dc47888f5172a5b4458d89190d861cccca598e932a25c043d596091d1a248467b8f8d040a5e8448f533b98e25eeca5d923f24263f2490a92012bf2537498799412b6e1034c3092f926764d1458492112d593e3648f8fcf12460c5c60e96d1163643ec7988f4d284e246448e87bd21f21ccc8778ce51946244c7c697f12b6e63b464192f9246252ec91f92131f92485490095f929ba4c3cca0983518e13a363de873311562464361891511be1a6c732955ab2e324747da88f1124623d45ca88f71232245487d8b6719ca247c60e8ca32da22c6c61a873321f2652cc7499512e0265c42a68e8d124233dc18b9a1b1d1a248448f891d12321b0c39987ab2c125c9c10297a0b43731c4d0d92111fc62c24a7889ab10de54fcce98a8307065f64c40984f29e650f470f5a1b9c4e388ca5296d12656393458d8f31172a3d34a1396ad2b6e) (ReplayFast.packedGroup 6 0x4ddcac3910f268d4e3e48d8923088e0c74bb9891d0e661eaca4598a71226244497e9379028a050c8d787bd26aa3ab2bb9c91d0e663ed4bb98275122a0ecc48e87ab12465b449c796f30cae5824ba0957912424814d0e887310fa21b443b891321865214cb392e0a71f3ed4bb98275122a248c1d9891d088e244454a808b271e15ecc3c88ed11de21cc436887719064914d0e892111be432cd139a20a48b43e45ca96d116366804c7a99512e02022c5b38923088e245487d9245186a53447da90fd31aa6374a7a9231271e15ec88b93ad123a328c638942f261e5374773983b1f9e48145838a832d525b24b618c8729664c9c9728fb5122a15ec045891d0f5640341e9827512460c74223840d245254ecc12836b316d4b9667b971b2f4a3f2490a9371269a3394465928d25ca583ac1dd0f9186a2e54b688b1b340263d4ca8970101162d9c4918447122a43ec9228c71285e4c3ca688fb521fa6354c6e94f52462328ca6e8ee704ea4e3c2bd9117275a24743d5892119ea591c46f93732c0e2c1c861900d344233941d295f9227a490c16090a52f4a3f2490a9371269a52cc64396c32d922a0cb5452e58c0e40c2b03c08b088e47ca806c6851122403497996a4b0f35b44488808b1246111c48a831d1f6a0eccbb98275271e15ec48e88ab0f7a553443688772c5a4814d0e983730f2232c9469607299e4b948035879b17e248c206995330f1401e7239346aee72474399891b122a24743d58fb52da25dccb79900709f622aca4e887d10ee592436e983a9f3f3e7c7c299a8aee724743d5891b29165dcc491831d21655dce48d891d0f56522c49197731226248c48a891d0f56246ca4589112da221dcb169773160e30cc5b3844721f62a549228b9516366804c7a99512e02534487798d531ba48ac87c8c7132fa48ccc4a8cf71f9e4d543de887d275a0c74651911719064c3ca6e8ee7247e2a0cb5493d1190e52ccb8d97a51f9248549b8934d081a3e4c6729861219e581cad55895923a24542238fb5312a246c3de8913115e1a6ccd992fb233a15042e0953f0dbe1b847ee914d29de16448095a1d92460c742239a1d27894e3e9c78912b353120cb8251bf8e0a46fa90fcc7132824d74638930f243e66a4826505bad52679a979c9130906171497997aca66b5cd4cfe4df3923e0ed40808df326695a864888d092d42208402080cf1e114d46c9f9258aee7111c8f957adaf5a244aa83c9232a0e4fdc6c7831f235d6256ba089110116111c8f950cbae822444045844723e5406eca58b1b285a406ab4bd80d23155586489911712222a549d69560a40b111c8f959ab92463a8416f99aaa167248c223820321664812ac5d97b2b1539f6b658f4b1b3a4cacb9056f9b0465be2ac8c9230646643a6f4c4471bd248129dfca9531ea2c6cbec901ba0364efcb56597bb2f64cacb564fb592322474c6f8fb52b22244c1028e7d0d86221c47a88f127d62444b4b891d11ea564448998df1cfa23c449188ef11da3ed448c90cb312a2484c19986f065266aab4bc7ab0d0a4b0439996a52af25a5cbb98fe71241625610293eb122224743e088870d8622943ef944b2e465fac76f8587256651dc761874709a613e404890cf2e9e3f7c893934b0f5216ac75b95bea1970814c6f88f511e2248c9f589110f8223bc47688872da221cc43e88772bc204ccc5398b328ee442cc1990cf21966254c5d9351099a416c7ef84911cc614947c58eb7290215548d653c392221f1c9e14e7dab22244c1028fb51232247448a86c3110e23b44778e7d2f66232c3d5868523425e8c39998852dba5f349468e3f2c121dfc88485450a9a54d48c9987d0c924b1c2fc8ed101aa14bc48856d3910e08143ef97eb2da539f6ac889191f6a24744788923110e244cc6f8e7d0b2204cc09681312fd23d6c4908ea192461044b854e7d923a23d4478959112260814c6f96d330665c1ab69d741243a2442b4bc7df2d2d556632b9558ab233ed4c6f8919123a5b442a388910d8623d447688ef0af656442e0932d2da64fac48893c11cfa5b4c48e88f112465b44ac889190af64cb4c6f88f527d624448f18921084a3ed42a38fa32516497273ed29111961a148d09073103a1ccc73888611cfa216cb078ea130fa5f54c6985bd0a0637fab69d6d12b22170448e88f1124615ec47788ed12321b0c7da88910a8e24542a6953f299e5b4c43389212f9656447da8915123a5e3c48c854724ba637c7da891d11e215ec47a95911232170448a96d312425e3c4488923265a60cca1c908f0d863724a78953f10b621842a68ecd11de4ff44039881122244ccbd095b12716399c7c48ef10f5249ac8cf80b92f915f2e94888cb0f564684be58efb2f9e5f5cb0793731d4261f47e9864929e245cca79876b2f2550e6b68857b10e652148678fa4af1f5b442a685c10af623d4c6f886f290a40a4867891101163e4aac8c91d11e224643618fb51122637cac8978f28724ae448d891d112257c44788923115623d436198df31662484b0987bd2b021a6c48894bd317646d2bc7d6d12b22246c4558919123a23c449188f50af61b0c7da889131be2454a67978f319a57c4bbb90f30646687c4885745a93a2442922cb952489633648e8fb512321b0c48a94cf319a5e3aac8c91d12321b0c7da8891257224647da891d11e25644c6f94392e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e463898e3183e63644918447172a328c58d98512b9a413c78d86831906487c64199a5123e151c46588890fbe453cc2886831e36413cae68ce3123a23b4b68857b23e22da448a9117281a1ccc87c8c711f6a638c60f98d91246111c5ca8ca316361ef434d86cd11de5f7413a83b902665b8c1d557dd960e48447a38a8332ae5ab4c74941531f2509cca097bb261e52eca6e946b2fba57e4bd28fc9242a4dc49a694b3190e679ccb49411212e123cc7f521f986a48acbdd94bb243e2474399844723e63a6c955910b2dd6244290fcb071e92484454198a532ae5ab4d01941526ba63e4b61921f190e5374a59946b33465e947e4921526e2499c931925f2e2e4074cb457dd99ea5f7441493251c6e53e2cb4cb952bde4e74b9c9968b34b248c8f88915088e66948f889152866248c2238fe6b34b3f9c4905433b1c6307cb68911723e22e5448e8fb51246503448a84472b1250cc5838f49314a2c6c908995718e263a4a0a8b692d5a63e4ca08275114a320c1d98da921fa43e4c6c8ca319ea669449196d1114a47c448a891d11da111c34d87bd0af61ccc80b941f20da4c9448887830efe1e04ab391e3092a574ccea9568b34b30d491597bb26ba5b0c9178c8729ba3b9ca59971b24866694a5c88cb0fbe5e94b188fc9150648549b8923524c6497cb8b96010fbe2c6c9ce9017283e5544549989eac0357bc5be8b7f2c0218e47129680b34b5b4458d911721f231c4c718923088e2e546518ce5334a4d34931921724be3f24b8b921526e2341c6848857072e580498c941f2bde2a4c541920ca8670ecc2bd82750e66111c01b81331d36593ca19993728ee24441eb90cf0f825a2c8f195372cde454ca7c82bd2652612a703cd071a12215c42c88551c0e15ecb4584952ba6559c84e97d4a293679c91751f1ada2445c7da940d21fa43e463898e3183e63644918447172a328c48e8b1b23e230d491588ef2292247c671854711962224a6793d53412248467b93c7160e3d249088a83314a680cb6597011c9a5e04cca94bb19064c3ca6e95f9248643445b3941f12224e7cb7994d2a1a3338c67b8ca3186a307c9089a032d965c04726978121f24c3ca6e95f9123e232c2a3888927aa247447690fb2d5a56dc9ae96c3190e52ccbbc934d24c6485c92f8fc92e2e4854af79371273a341c9ac96f31e1e66448688e0eb413247c465854711124f54b6894cf123a23b4477857b0e661564c2888a50fbe68247e98683229e2444b03884310823de48728f7d2e8e41742619006a293247447696d111de15ec7da98e3183e6364a0690fd23e230d491590fb222e1ccc87c8c711246111c5ca8ca31636452448e88ed2da223bc2bd87331246111c46f8559114a3f4cc98891101163e4c867984d29ce3c4c2dd955b099e171c3da95631cb24c448129998a293248467b93c71f9e2c1c6418f4924225eecc5298e92d965c047269781261e5374773923f081a3f9cc308b672d5a56dc9ae96c3190e52ccb8d97792f4a498c7e4925f242a5c5c9b895ef269a33942a3888915064e74c3a964532264d8c8a4864529054d8e32b948526c54e764888a95275a483271eca951526030405f8227043238f2c98c8df0e66195c3e09799326147c6b68940d123a3ed449184472dce15ecbf891f12da25fc42bd891d2dce1ef43998923088e629a8f8c91f2eee4f1c1018f93219e47c2c53c40d1f266184867937f25f147c69bf87bd0e664be47bb88dd202a47c438092a2a81b248c223891d2da2246c3de940d122604ccc53940d1226246c49184472dce3bf2c53c915314e3a6ca3b910b1222433c9e1931d09a61b349ce540d923a246c3de873331c6248c2238fb52da2503448a857b0d9a22acab289211f0210948e68f67283e06744888495293a5784867915b1f2651dc82a81153032442c831839b075217049f38de1214d578648d8911092a22ac36695e12b51559648e8915088e5d34488820327d5503648d891d0e66248c2238fb52da25b9cc1b857b11de22acbf8940d12365b44bf888ab0af62474b7387bd0e66248c2239564a81b247c2a388cb111247cca06839b0752080c7c990cf290a47c475f8f770b8e130c8a68ef12a294bae48d88ab0d9a23b4477857b306e1ef439988df33661564975906d33863f4c7544e9f92362484a7e95813212530a8f8c8cb0a8e60dc3de873325f2383c75f8f7711a6618426181a31ec247c43d387ad1d3e458cb3e5565881a3e4cc3090cf2ac94e3ec1b99b32ace433c7c959bba06a1254cdd9018abc31f1c24a8eb0aee704cc1028447243950361019012b1c7247436198e2a2fb5644490891b115e248c22383b3063a095c7f994f30d3645f2c71d8e3281a638c48f854711961a14448887720ad50367da8913077200dca068fab10ee49727cfc91b11223e7ac71c923088e638cb68891d2ee6578443b886d10fa21cc9c793791246111c18e87330f563ed49e087c133be37fc86184f931c2248421283d31ff6438cb428e2b0b824d1c81486e31dd2152c8de94412751638ecef8912b1c34494c7053799246111c18e891d0e663ed41d987ab1222022c97e8e9b27d605140a1891329de46bc9bc98e310da430c7dd96a520023eacc4b538f9246111cbb9891d0e661eac7da96d11236522cc538913271e125447688ef31265274439887d10da578436e86e10e2e) (ReplayFast.packedGroup 6 0x58a4b3556938b923c1ca729692a98722942bd96f329ee530ab35d8df16ce339448f90f91f6a466c87e98e32da215ec88b90fb18e22e54651891d1636320cb358fcf326233dcc758a83123e3ed41e1993119ee248cb35831719062d9c04593ad233643ecc718b952da22c6c90c994b340663748ed97012e6e56dc9df92c9219a677405d815121c21034acc953b2cb55cde48f83c31f9e248c18b8ce521f215ec6388ca3123a53d4bdd94bb247e484c7e49215240257e4a6e930f328250bc60f8c350f565fc4455840d2e6e654cce358eb960e3d2490898a531ba5ab4c7495b731d663e4a7a97bb150652ec91f92131f92485490095f929ba4c3cbc09941285e63bc60f8c352bde223497995f11d0e4e72b2dd1671d7964c65b393ad2da215ec87d8b95123a2294c98965b2b6e2a0c9df565b972a5b4458d891d31c6596cc7491db2e026304452857b32622a54b358c8316ce339487c93ad1f6a466c87e911718e2328ca7a97bb297640dcb52891f12460c5c7da83c324521034080835f22ed5a965838a832d5159ae6418b6719ca43e49d68fb5233643f4c7196d10af6445c87d8c71172a328c48e8b1b12422294c98965b152a63a4c6091db2e0259acb68891d124222942bd993116ce022c9d690fb172a5284b5295b715064efab52cb952da22c6c48e98e31242596cc7491db2e0263042bd8cf51906339487c808b18e2328ca7a97bb29763e4c9c790cf309a30d4c1396a4acd72c1cd0c8a832b6e5aa4a7a966b206d5a96a688e6ea06f237c641891d0e6643e44768c71194663bcbc0930f29ba675ca598c872d86679cb648c1f186a5fc43de903725f13a1e455891d0f561ccc2bd959b257e613c74396a4acb71564452857b222e2c6cc7a9891152a3d247939029160e1654ae158a1a1f252cacedd4bb33b5444e2a388cb115615ec3d586852522390c98991130902124c3d0996b3142596abacc08b2eb1466eb68857b123a246c36688ab23365034c6f9628a337244432b959b281e624c3e38495257e466c89095a926d642049d4873d1d0a1e743b1540db1be5032cf7d4bb33dd5036b68892331c6247448d86cd115650344908eff16ce022c2bd994b2fe2445c87d8b9516361ef43998f312b6e5ab4c1b92112b4e3e4c58390cf33ba05549bf92f91c1e3afcc3080d50986068cbf2989c9e63247439990f9172a5b4458d90fb16ce3cc4c71994b31d2476cb8090432482503467b89210116246c45597f10d9a30cc6388ca3285e6654641930f29ba3b9cbcf891d0e66246c3de96d11246638c36688ab1dfe5fc42bd98a6af3f247c6718dc9119657e492192131f9248549008d0926b24fb43fc8f772f3d3bfe94d83171b92247aa06d6d125d62472cedcce5123e50bcced58e39246111cc71832f06620e9ca8458e3b1c6248c2238fb5281a3bfc489803702665694b27891d1f6a248cc71940d1dfe244c09983b9006e3efcbb989110f820bdc223865709ae4d7c13a93c721b6248445294fd273e533c3ef88df29024ea4b18943ea6bf3ed4491940d1dfe244c10280372ee62444223891d12364d7cc1e92cb31024f2cc49952aac9f24549af964f1fe609d4c9794709dff50347da98e31246111c48e8eff28b62454ac88ff312424d7c79b89110f82661c48f88890fbe398488594aa9cc342cca0654ab923a1ccca559746b30f09d449184471fe6107c17b83b304ae661c73095eb2f7246bc15e8143311a51da79bc27505ee111c04591e9043a4fac95792fd317a0824c978591282e09348ab91551de23cda9afd40d1246111c7f994f32b223ed448e891b26be247c366917ca6bf248448d88af0d361ef4ac0844726be55fc2aa9481326a1dc492984d31222080c9f5545ba81a516cc1990b2a2cf00cc16091669fdf248c20587bd0e66618497c545b92463ed4a06844728b656447f78ff3123e06fc0e0977728ee246c0a2814304ea3d6c92a9417049a4e22a2dd40d1246111cba09a1f1221503649184471f6a2474399940d04ea516c7da940d21fa43e463898e3183e63644918447172a328cb688b1b222e47c448a8b69334a247c6719851124233dc9e38b071e92484454198a532ae5ab4d01941531f2509cca099952976487c4888a9326a2248cc71940d23e2669448f9851243e244422389151242109444488cb0a8e5b447da8275123a1ccc3de960328ee0e6c82b93c52e3a439a9e2d85119ee66946718ca318e243e4c718c1f1f6a6364b688923088e503449093c7160e3d24c5291f11636247448f8889119615ecd019415222e48445b496ad31f2509c5ca995732826654a5d89151156320c98794dd2bf2490c3de921f1526244421291cd0a8e09d439993c5277a12545418b69122a445c5ca8b1b24b22aac0ce915b32d25c847eb850128914ef6cf38c8729664d3490b8fc9242a4dc482b90e705820a9c9da93bd1dd253229a8cc3526ba5b0c91794dd2bf2490c6418c8729664d34bbc921724c63f2492f92152e2e4d449b8545b922608141dc813325ea516c1d589211f56575c78d9991122658641279436b323247c465886d2a59580e24a88ab1242247c444857b219e5464c1c910d20fe55a47749603277a66449b995131cb1415e78d887720ad456e2e0907f3032456a90fc447122a080c9f55851b34a247c4658ce32da247c45b48915222e3ed4a0690fd04ea)) (q (ReplayFast.packedGroup 6 0x5ae47658f94af47124c455891d0e6623bcbd197b30d0a5534ac38e2f0f0242accb554a1b1be24449d696d12cd6244c10290fb172a4fac5b393bf1f6a5b4448e98e329ce156446f8911011659ac489820527d65284ccd90fd006e232c47787332e923a9cbf487df22a25b4c44287df11be2294401880b2b5a60ac3489320ada7338cb698c1f16362c247a492112c7263045ca98e923b65c04a138885209e43e46388ca332826654a5d8c83261e5374cf594b3190e5b0c9ae8c3532125d24a6988df0ab2229439988ef2cca124c836864927d14efeadb8a83277d666e3ef88a512365f849cc848f25114c863bf878321ca192499053e9a93216e2b7cd9fd2df24fa28ecd4bb18e250bcb6496c325d95bfeb7f93c2a543589495096ff8f425bfad0acc712e0265f49e892ecad3f5a7c9488edea9cf59ac5848f491f6a244c01b820521f631c4c718b9512462474b688b1b123e33941e194e7342a2cb4597981b1b3a4cac9a291d90ba6176482688ef0e661f049088f77150665dcb1c9a03333643f46418dfb2c8a40544908cf711a60c5c7e78f792e8e442c7a588ab2b361a4cba74f4b986a3d2c26b85051c1e3b3c7b68e949e972a4c7a5970120863fdcadb997b16ce1034080997f310e4b5a7fbcca3123a48aca178ff6b42b539cb3589131f6a247c1e1961916123d2401b820521f62e54491891d2da22c6cc488733242265dcd0a95b72d5a2d9c88d840d318e0404a4a906322ca0174be181af1b5a37ec829892106fe096c6f85a15972a5b4458d966b16123d24c489a0531d2638c90896cb2e02410ca73891d0f821ccc87c865719ca247c6388ca329ea320cbdd94bb1bf6248467b8fcf247e484cc2b9215240257e4a6e930f328250bc60f8c350d861eac45598372b361254d0a86930cf2399470f887520fe4ab26fdc7c10e665bcc32b88a51bf65fe4b458edf1e4a3aec79399d3298d65de26b891d0f82195c48d940f1156566c24a96e70d2667beba793a90f5e5a5a7fbcff7261e67baa73d8df124659ac489820512223ed4045891f078600dca738317081a631c78281011f265c7c700997704aa45dc10c822700ba3da41bd9537015d539e48896d1124659ac489820527d63ed448e87330116247c1e18037124253f4452855911be5284753840d02023e4c8b290cf309a539caa993b929f21dbc94d91b6ad0f5b0cc24562d9242237ca7e891b2b025f84b16869b20465a1c24784d52132642acf6d30f33d966766518c87333a5374c5099d6acd7638c491891d2cd62444b798f8f22f6232c2a388892e5e24849cf873329a641cca51867d27aa37249b9881d062e53c41c1981522e6545c8b74f8fada259ac48e8911123e3e3cc1e98df1fcd6126651891d332a48bccf754c38f821ccc32b857b114a237cbcc94c3309259dac1ec92129fa530a7c7d8df123e248cb68891d31c659ac4888f8f12420c5c5b38a9321f62e547da8a83307a56dc80d998f343160f6b68891d31c623b4b3589112de660f461a90f9123e3e3c4908fcf19ee2e5458d8a933402476cb8098d531ea63746728c71194653d4a1799952976523acc7caab1552529c1e180e132fd60f648884d70f821ccc9cf88ef0cae15ecbf888ab2b36125495f961f307a3ddc75d8693331e1df475290889f1f5bcc32b88ed0af622942ac8f8f1e4e53dc477966f298640a489b91df1df64dbcc89967725c6130cad084cb234e23449c2566bacd6637cb1458eb81165654a2c84c30f0a080c8fd9800acd7637cb3588890a8e533c465891d0e66022cc7586572de61f0426b931b172a5b4458d98e331d62a0cd0191db2e02652c90c98dd123a2d9cb35917b19ee248487c808b275a3ed48cd90fd222e43ec6388923194652e418b8c832a7e30d4c5897bb29aa2474b7988890a8e533c465873311de23b42bd960f2782613c3c0991320e64d8ca78943ca9ab307c7269781261e36c4a598c872d864d74adb96ad2036484458382032b4e3e4c206953b1c0200dc1e18151017653548b3918b1c7a0a1cb1a531ba7aa5d3c9d493b129a61ebc7788e2d301a080c8c558eb96ce4eb4b6890fb172a2c6c54a98d531ea6804c6e91db2e02320cc758b67172a5b4464198e3123a59ac8bd8cf712424eb47da919b21fa43eca9f8c352ac256dc54193beb1d763acadb8a83277d63ae67198e32da22474b35917b19ee248487c8fb5233643f46388ca329ea63acbdd94bb263624748bd8cf70e6643e46388ca30d9a5fc445591132f3e307cca1531b986a50bc98794dd2bf2490c9098fc9242a48046838d09210e0e245418d091a0e519c8608f6901164eb488b8b9516365aa45838205006e569c7c981510432089ca9b955d22ce5652ab0d4b9172a5b4458d8a953402476cb8098f531aa6374465891d0e6643e40458c7131c6248c7da8ca329ea5eecce2942f261e36c4a598c872d864d7460f9561251a081401b83c328ba4c6c86f942305220334b1a553f91121ccc2bd97f1115660dcaf887fb100254fcc8f99c2b1d7338cb68891d22f633dc465873321f2022c6388fb5194663bcbc09995297663ac48e917b19ee1ccc87c8c7119461b34bf888ab22265e7c60f914929b963ae61a96c92d8648bca6e95f92486484c7e49215240241e46838d09269a519c86094b324c25c5c7b4928d0406437ab35d8df2cd564c60679166acd7) (q (ReplayFast.packedGroup 6 0x1ccc491869b2baa5a7cb8a97e9100664cc7f08317239a0d0cb0e87af2e9e522cb5a8df69fc35fa440187df22a21a6c488974d114a3f84b1890a90aaa427446793a92faa504c9048e832c3d55c661a942f261e4d74b618c87296636c47f38cf4b3632474ba488a50e665c942c3984eae2b586448e85910b0e3b7cb8a974f1d860d1c3d799b0a5234a449e09072afcf51dc09697e6ad3b24743e388ab0f564a44847969d0fca1f9c3a49570ad3f47d4455969ea497151c94893c124953ab6491966b122a2e547da891d2da22c6c48f87331d5a244c584820507863d24908963929ce655c5968b2f3036631c88d8101081a525402e96ab1b3e4ba487a89212d162444c6f93eaa9cf2e54b3596d116363ab45848f4931c64844b1c98e9282a5c04c78891f1f6a244c102891d0e6643e4672891518e2328ca7a94e7302e246c61a90fd285e6654a5d98df11da23bc4db93eb19064c3ca6e99d72966321cb61935d183e1eac6ff95792c123f9c95996b51242535c77a58179d5a247c7da89132c32248cc0b98c720c5605e6728ca321f231c45ca8ead16123d24b3596d11636638c908963931e263a4a0a970129ea245448f89131f6a637c64197bb2976248ca739817092a22ac48e86cd0f8200dc10292b3255e44ccb5a821f221a3ba49508495115641fc8868c83123a1b343e0873321f231c4651968b2baa42147c29309274e307ca8d98ed1cdd4a864908425062e4a84ac48f33239a0dec202953733714a86c6f92a12c4a3fec27d84f921162482c0bc205122a637c9f554e79d5a59ac4898205122a2444c6f93ea9d5b247cb35891531c62e5448e96d11636445c75694e71506652ccab9211160e0814c6f96d10f8215ec399892316364fac549942d15562aa4c1197af235214b42068fe71242229489294f93096233c46d929b302d539e75696d12cd624545ca8911152a022ca5898df2ea93ab664190f919ca247cb358c7131c62e547da8ca3123a5b4458d98df1d5a246c61a90fd29ce4864ca59a0331e2505491597012f7650bca5d930f29ba675ca598c872d864d7460f8dff278213e4916892119ee3f3c7fb54e7acd6637c48a962912213ab648e98e32da231c4b358c83136e637c87c8ce5123e24545ca892319462c6c75692193296680cc7894152e0253d4bdd94bb29ce22ac641891d11da15ec39990f919ca247c651869b224a5a2caea8e071f0a307cca0930f29ba51ac909985733e64852a73c92119ee10947e7923f29ce67b2756c91d31c65b44638966b1906637c88b90f919ca247c491891516d22e546518b1b12222a549d6808b2eaa4facc6a98f534022c1cd0c98f1282a4844c7c94f52f7652ec7568c1f32824c3ca6e99d72966321ccf38a8324b13ab63de89b731be15ec399888d0f564ff4861932d1d594efe4908cf71f9e6122a73c9233282307c9fe8fb2a9632da448a9a19296159ae5ca89231f6a2474b688b1b21f659ac4898b09040a00dc7a494e71196533c4778733242258e49df86572de65cbc541997721be2a4c9cf94d320e6620c76394fd0cfa5adcadb997b16ce10947aa88cb16361e143bf87831ee65ffc476987c9eab60acae5808f2216024483184c324fa52547aa952728d25082b5bd4e72da22474c7193bf2de65cbcb35891321be4e7ca6996b719ee2e5458d8b091e924844b1c9a0531d22a0c5498e7d2e02410c76382051f6a00dca6799ef186a1ccccbb90fd09ae1f0487c88ef18e253d4a17967f221658248318dff1fbe1eb4b0c8c1f1e1e338cb43567fa1f231c45ca96d1163659ac5848f4931c64844b1c9a0531d24efc541891329ce437c5498e7d2e02410c1028fb5006e533ccf78c35123a5bccb97939f29a65adc67b867d29fa3b1c83998830e6665dc87e88ef119660ac64187850efe1e0c7b988ed30fa637ca7a942f332a2a0c01b8b9519466714b548b67255e3f9c7c9971f19c6087c9418ff705fa0bcc8085687a6ba5a1ac3ed7af2e7261f4a09967ea1bf08147da8037123a1cccb79808b2762437c05d98df2591437e86f918b0f5e59629d8c4d7123a1f0432b94cf2e9e4ea49d894d30f5e38b4b4b59ef89ae24743e086570e661254b3096e733dd4efec6f8911275a5b44b358913040a43ec5ca93eb16ce4efc5ca96d1163659ac5848f4931c64844b1c98e91226081448893eb23b65c045b398c1294233dc49093ad152a43e4a738c711f6a328ca7a8c832f762a0cab08ca3190643e45ca96d1163659ac5848f4931c64844b1c98e91226081448893eb23b65c0463894e7123a4e749488c1f32824c3ca6e98c129ea5eec7738a8325a6130470a8b67294233dc49093ad152a533c7da983729721e7467196430f0a4bb47b9905aaac3246c61a90fd338a5584b548ce325ba3fda9ced0f918e22444b688b1b2cd62c247a498e3242258e4c608b9531d2244c10293eb23b65c04a7a8c832f762d9ca508cf71242539c87d8fb519464e74b68891d31c6539c87c8c7112222c6cb358b091e924844b1c98c1172a63a4489820527d6476cb8094f519065eec5b394a119ee248404593ad152a1ccc7da8ca3306e5984a698edf11da5e8c60f9941261e53747738a832972338cafc9243242654ecc2b98eb25294e7648d8c3521fa6714ab095ef19c63fdc96e8a83273952e64918b1b29720f0c6d894b3190e679cb54981b1ee6) (ReplayFast.packedGroup 6 0x3a7eb68966b31c649e448e917b30662484491891b0d9a22acbf88eff306a598caa0c57b290a080caa056638f7a598a821c205006e3d7caec4db38b8a36ca93ccce5123e3ed4b3598e3172a248c48e96d1163649e44898b07222e3d24c4898e9340a4844b65970120863a7cc1e94c31f9e0c5c67b92bf123630d4c5890fd31be320c48e87331226445c87d8ca330de2d9cc4096ad2b6e3f9460f888d21863ddcc1a96449d3f2e54b688b1b24f22c1c7a48913222e6244d0298e931c64844b659701208643e4b358923123e3ed467290fb194624744888a95275a637c74f90fd333a248467b8fcf062e61bc6418b67343256dca7a92a32da249e4cce892131be59ac7da891d1222022c489857b115662fc48f8923062e102cca98feea54730d4a689231297648fc9099857242a4804afc94dd261e6594b648a832d514afe32b88ef11da15ec45584952c3e62fcc1b92bf26ee4a8c72c8e0f0a4a6702ccecce519462e54b688b1b24f22c1c7a48913222e6244d0298e931c64844b659701208643ec54a891f1246244404598df123a26dc74f8fb521fa667418b966b30de2d9cd0c95b729ea320c87c857b271e30d4a68923129764eb420582f715065aa4b649965261e5374ceb94b3190e5934b8b820300d254ecc1298012f623e729c7d6d1271d667648988df152a24445ca911716362c1c7a4989131d24844b659701123a1ccc87c999d29fa237c45287330af61ef4c5f99092ab658cc850599d95062e5458d8b071e92244c88b9891340a410cc588c35190615ec45285591fa64eb46728ca32ffe534491894bb333a4bacb54599d986a33d464188a5123a244c4768ce519465b24cb2930f333a5374b2695f92e2e490c44695f52426430c7db99e8a3d7133c8e052ebac522d9a74fc91d31c6637c48893ad152a2e54b688b1b24f22c1c7a48913222e6244d0298e924225b2cb80904321f259ac491891f19ca43ec6518c332482320c74f92eb1f9e0c5cc378cf716ce6864adb91eb29a252ec91f921330ae485490095f929ba4c3ca548a832d5149e6b358923123e102c7da825705ee2474b688205006e0f0ca8f873331be26dc93c98df1246247c7da966b08165e1476a9257297e5c2c490855922d15e167da966b05ee00dc102808b2f0a248cc6f93eb123a247c205962d062e567c81f5279922265dc93c87ab2c125fbca838f5f2e823e844909409062e41047ac566b972a5b4458d966b122a2da4cd88a83329663e410298df27d6562c49196d1172a638cb3599b11d5a5d54541994b31f2081448a98df27d62a4c48e89b71636680ca0a9701243263c43e0873321f2232c6388fb51946445c8bd85471112655c4908cf7285a10945558aa9294e608cc9f80e12452338c92593d5183e509c88090fd2d6a2454491891d22f6248421288891f6a00dc10288ab092a57c477f87e72df647349d481a327ce51248c6808f3206418ab5acc351c9a5e04cca94bb247e484cc2b9215240257e4a6e8c83261d44062bd803712365274af088ab2202433cb5a91cb28ee5f9c04d81551bc2460aac5cb092422562ac81cfa12c3563e658d8913160e445c9089956aeab24545ca96d112222a5404594b131be5d52cd8cead2cd62da463898e3172a3ed4651891d2da22c6c87c99b112262c1c88b917b1e924844c488cf72d5a63a4a0a98f131f253d4c8196f1123630d487e942f332a320c98794dd1dce45ac48e8913111223b42bd873311965eccb07929111de1dfc81891511f1145ae60f935d2d86321ca59971b31be490c6d89213279e45acc2b56f1b2062e54cd88b071e9259acb688b1b1226445cc4898f131d25054c71921116d25ab4c7c94f5123a3ab42bd8889122a45ec4908cf711da1ccc87c8c71194622acb3084952be2637c47793770fce4a44ba78c1f0f4e6504cc0999519064c3ca6e8ee7247e484cc2b9215240257e47f38ce2b20759ac488891531be58a2cd8d0f91d5a59ac5b4891518e2638c5ca8fb519462474b688b1b040a637c9f5891115266354c7a9a0115065054c78970129ea66c44908cf73206246c61a90fd285e6654641930f338a537477396f11fce2452b78cce31fee57e496e993f248649649098b0930ae492c90a8c1f2de241e2c81d66b122a248ccd88921084a33dc5ca820531be4fac54998d52da263d4c788b1b34025054b8094f531c62444541891d136e23bc476873321f23ab44658b6918e2328c4559661092a640cb4e8c1f31da6504cca8c83261e537477394072cd62454c6f99b11fce2482a03cce32bf2490c9099857242a4804684958d1b8264fca038b091b924ddc3fc95f6b3632e5449182052cd62454c6f93eb15266354b6898f531e22c6cd0094152e0253d4c718911123a1f044db88ef11da3ed401b873321f23ab46388ca3114a413c3ef97492e9a43f4cd88c1f2ae2650467199952976320ccf0930f19ea5374cf594b3190e5b0c9ae8c352baa640c161915130f64714047910b01224f9c93e91532df63e828e2c495114a5ad48e2910d20fe411cccb5903922216442c38edf28ee4ea42699902aae35b44c718ead040a59ac48a98df27d62444cd88c1f1f6a2474ba690fd209e2e5454998d531ea63c458d9a01282a5c04a7a89b711de23b439990f918e2328c641968b2f7655c47da83c312225b4448e974d2e921f7c8bd88a5006e)))) (q (q (ReplayFast.packedGroup 6 0x48bca5d94dd247e57e4c90d213240265f2af2d7bb25be52ecaf2923f261e484ca6e99211f9165f690a8fc9b1be3f228aec21922b94096b64968fb3ce5a3cb6157c7a2065f1a98fd5b724814e8e7bb876d2745676e67294f52f76676ab4cc91912365a6475f931f0f624092920cc712e02488c92097bb32fa4c3ca6e8ee71fda57bcd0a93d1279e3c7a9abd35712453e0e7c18918b2eb2a4c4888b69122a5b0ccba8f189bf337e44964f0b9de24532b68d6d111e22472848ce592cee40a48679090acd72444787994d27d96726a2e9162adef5bdc488570588fe5c12c01d59530066722a39c04328e565264898b0732915b46b6888f512393ed648e87331c613a7e47a891c9db30bf41df843f1db161de9a697a526e261dab68c2032da22e5474f891d1f6a248cb3589151e1660ccc6f892130de0ca482195cf152652c448887c12a3e638c489842525162224af8891b21fa2c1c7a48b1b222e6244c788c35245663a4a0a9701136e3bfca78854706563e8c67192b311de23b467b82f7194644cc8678fe52cd63c2cc1989231d3e2454c6f8fb5124261bc194904312261094a8f928b0a8e3e8c92e4fe5983e320c7f28d071a123d7c1ad946721823b2471d915f1d7a36fc9344f5f9222341c9da93ed1e1e0d6401982c1099a3d7c8918fa11df1573e74f891531be58a2785d51f1d3e24547da966b05ee638c48e88a522f61f7c489820531be4fac488974d1e16637ca8f98e3123a23b48bd89132cd63a7c48a88ef1f6a08149f589b72b9e1f7c2c8858f0b0e4acc43594772902442cb0490cf0eae24443e09143260a210c4208e332ec93c2ebf4961d049a5f9c82181eb1e16418aae7d17b12265864ae7551f92463a7c48a966b123e547c49098df1f45547e5ca8e9f2da22c6c7da98e32cd62454a8f8b071e92244c88b989131d25054b8098f10af6248c48f8ce519462474452958121fa637c47688ef136e51547d18c8319ea551c3e091253312307ca1392fd1b2e367c7658065040658a4b558a9301f252c48319889219e36cc8528fe5186a1ccc96695d52a32233ccc952fd972a3a7cb688b1b1f6a638cb3589152a3e2c1c7a48913222e6244c7494152e0263c448e8923123e637c47688ef136e551ccc48c1f284e3e8c67a8c832b0243f46728ca325fa3a7c48a98df2c514bf654994b125fa1f044db88ef11da637c452857b1246247c205825705ee1a6caea849505864ddcc5d929b0642426c7fc9157230609dc7788f5b315241d487294df23f162ee24a89b72baa1a6c452857b224a1f04c6f891f08166014c5d874905c2517c99293a722223afc86785070a163cd4a3b94d9272a5132a6cc9110f8215ec45295c30fd6408c2698fdf0fda4ea297ecc351fca513cb45c7332d156626452891327824ff4afa902331761d1ccc4554792463a7c48a891f2cd6637c7d18cf50816320c48e98e3136e3ed4ac090fd172a5b4458d951f160e3d244899117312263a4a0a970131e233946518911152a551c045821d23d24fac97e94b1041253d4a6c8e9f16d25b4458d8fb531c659ac48a951f160e2a54489911731be24445ca8f49312263c4c7494152e0252c4a7a892327d6087404593ad2b02551c48f8fa319ea102c641891d136e43f4452857b19ca328c44693fd2bea4cb486198053176409c3a496a130ae1ef434d932529f1615e61a94d1246252ec91f921330ae485490095f929ba4c3ccb296c915064962a6ccc1f289a0eecc21929b29b26104c5d95890e925a847838fe5222a639c61a544d923e102c12b82f7289a379c9808fa0a89b247c205944d28f25302ac0ce9f1f6a59ac48a951f1226248c48f840b04ae0bdc48e891b2e9a5604bf086cd0d36244481a95e3011608748f4900331be4fac97e94df317a555c48d869b0d9a22942bd93fd265a64d2aabd55712361a6c36688a5122615ec9ca98431e224a6cc9a5557aaae00b405094c131763c22aabd1872306379caab907cb26b62ecc9a551f9246247c2058257123a0f0ca8f95cf9246637ca2a90632b9d3a7e74f891331c649e4a67966b12463ed448e95250cae51ec7ae808f22160244c1988a50ab21f7c9cf952711be5d04a7598df269553aea6794fd29d651d2b53d5b72d4e5be27aec91d1f6a248cc71966b24f2533c74f89132a4a51ec01b82051eba4e7ca4093c927623b1cc6f8f86adf35be4adb50b1a1622482a3dc037040a0bdc045947b1ebe49acaf6912f01aa3b1c12685912752626c48d947d2c3a62b2a92ce9f1f6a2444b35952512254b6e48d88ab25b6269496a4e9fb1be080cc719279123a248cb35917b30663a7c7da82f7281e2484a3e8f870cae22242bd84d700d23a84a02916305c2482cc23927d0c0a3dbc7f957ff99c63fda7c3d0431f69503e3e084d70cae533c48d940f092a1a4c9d4980d1f0d3a7ec6f8203172a2a5454196d1163624449d691171f6a59acc719279123a45ecc19892312423a7ca3e9043160e5ffcc7a9a012fb25b2cb808ca321fa6304a7a983d186a53446418cf71112151c2bd82f727d66044899980116ce565411382192d525b24cb2963733ee5374773923f2426615c90a92012bf2338c205831726ca44d48e6841d27ca0bdcc0898011d6a4edc1738ef13052453406996929dbb017c76e80b5015d60f68bd98331242248c36688ab2fe23bfcaa098352cc5) (ReplayFast.packedGroup 6 0x22acaf8911726864e6cc1c8eff0fca1f9ccbd93eb122a2d9c9bf92df321a5ac4a54891b123a2224af887e50fce4ea4b0f96690b8e170c3d399c0a9532a54b9a970d295253ec9db8dc51b464aeaa54cc332d925c04a6894a933c6413448796d116a6320c638970118664904cfd99c4b2f7246c48887c732f53e66651891d12361b3448796d116a6457cc6f88ed11e223bcb118913160e022c885970929161e6c3d387ab183e2a0cb128921012249f44889261219e51dca0e8de30cae05e47cc8914ac4b30cc5ca8f49247a2a4c7a293432e0239349cd891119ee2484487891b16364cd4455857b3066125488b935d2c4a31c49bb963b0cae660448a99751fce338cd0a562399ee2484b84891d11e2637c8af8b95121e5b441018b5312361b343de96612c4622247eb97ff123a243c48d86cd2c4622247eb90f9190633dc490970911de23c447698df22be2e54b68820316a6328c0458f292c12244454987a731aa5794487808b1236442c10193f125962452af2cb1b314a65dc455857b3066125448a937718e23f9ccc08ce32bc95ffeaba93f9219a66ac58d85912be23bccd0398390fce2a0cca59343314665ec9f589152ffe65dcbec597b92361b3448893a92c49588eb84891d11e2637c8af890f0406588ccbd93f12fa62452cbdcc3312363ca460f8b95121e5b445a98b091e9248f40458a931e8a4d0cb808e4d27362a0c48c8037122243e46418cf71242080c6518b1b32ee5a9cc199211122a2da4638997b1fce4254903562396123d2448796d116a648f4910891b123a1ef49308cf712425c2447898df22be2e54366957527f24334cd595d9163616441948de11bc622ac7a392112c46599c9a198a32ffe58a4212891129b64722bffd70118e243e46418c331236328c48e891516ce60dc96f93672b6e490499592dd2d72598c6d098672ffd49864909709123a23c4c6f915f121e4984b99891b123a457cc6f88f10f7a243cb8590772fbe5c2410186cd11123dec1948f7f218e2454a79954123aa5cacbbd910b2c12244486784d72f2e59127bdd15f31be5c244878f7b29d25764bf38ec5252e442c8325733ae662c247a4890f2da22d4c91e9221123624743de90f9190624847508cf7172a1b346518f7f218e24545b394f3306e5f4c58d88ab2dce4acca9e8f472422599c9a192df25f24d9c995931ea4c3248448e88f131be244c930832b06523dea930c90f1226246c48e892104063dfc863891529e65504b7391d4afa7243c101891b2dce4752bcbd7972fa555063de97f111565b9caa092f89ef7246c48e98df11e2243cb8590771d42080c36690632a1255d49fc8eef2bc24fac45589151dfe3decc5f57098e6624727ebcef1006e60b28afc8f512395836549960cac8346c41619640a907520ca4c93629f171dfc3dd8f8aa40f5eec671930f24766784a6e9207124155a6b378e48a21b2444886961f092a60e43e58ee91cda55a4a79915f1fae5c2285cd0f931aa48f4c7a93432e024cd461a942f261e246cc5194f52f76445c58d87850f02396472296e926c657bc85c88a5204a498492f8f2b19ee3fd4773923f2e366482c80c54d320166d687c8c8330964d3c4908cf71f9e3f9c91f89152426135c7e48f9b242a3964900961f2bf230d4cda584b914a612c892966f26a56516b619945204939c6b6897db29295a9e58d8b092e6a63d45a999b7203a5a9a903d5f92f2a484c7e49215240241e496e993f240e4d32941c0372506525273bd1dd216e0522b12c91b11565892739ce731cee21e443890291ce239ac89c55c5ab8a41dc45d91ccab9f0174bb181ad0806641c0f157f5a19e194c7c95907839a62d448a5289a512396475f854f320d55d6867863f1f2538e62e28e391ee15ca6b9495750f0a4ccc3b190772fe9563ecb1958ea4b72464361925ab0cf53cc46f88d924522482b4cd4f330c248a483b891f0d0a60aa8dfd4851eee1a6c2ac97ab202a3f4c8df87b90f925a62978d53d25e1373e48f8dcf01fe63eacbcd979123d62fe455937f317e619ab3ac91b016e0334b3a50858e261be437b86fd202a1e1484258fdb1fa497aa82ce212a0963de6eb8e051c1a24b2c6bc915203a2da45a998d5247a635cc7b5043a21613f47d259adb35a243ac37d395110e2224c079152a253246460f90fd31b248aaa28d4511d7142be1d39508ac43588416390aea66b3d1458d911726694dc61018913292a446aaaec08b2ab95fee91e934330fe5fecc4858f79e8a63da7e8cfd12c3d496e3d5925ab2db3b2c06c996ca0432a4c4888b5333fa56dca1692ffb2e64bfacd4c8910e3266a2ac7cb53251e563cc94525b923e2464342925ab0cb2d4cc6a923d31ea4d0c58d8913160e445cb9a98649bf349d47ba4dd5950640e287dcf4725be66b45a94f4f9e9e488487d8b532479577648893ad2bba2a54cd698f2ad4f2c24b5389129ba3433c3278fa49b971034bed51539232244c8a98f5901f6372c6e881ac9b9f373c6ea59adada266b448b4e039c06382c6fc57a5abf25e92b05d42f2c165e029ecd23127b24082ca4cb1b32915e96bd2934d26e138d6488848b1c6a44a2af2cef316d2307c48c93df27365792cbed7a526e34dc4cbe5877923e338c82798769e3337147ad5239a472320c6434f1f923a5b4447a8916a09324743de87332091685687c922fb32a)) (q (ReplayFast.packedGroup 6 0x446c5978b2d0ba61764c6f8ca311da23bc6e98b5301ea6492b5cd5092c36367c03196b928c2217c34191b8b24b3bccc9293432e026504c5194271246320cce0920733e22452c45cb2d3116053c88b8912b117622c4879709011624443e0910b136e080cb688d9d165a00dc0a587331bfe4f9c6d78063035a36fca30588ba22e244ab84d27511e2248c47a88ef121e080cb6898df165e2cb48099117268a4cac2ec85d3122600dc0a5814f29f63ddc399970911e2248c48796d10406637c47a9013165a445c489814b29f6053c01b8b2f31163e4c6ec89b71b965d8c48f90770806583cc158f1b0d0643ac8c396b92a6e0aec16a82272e895c267cf97092db241dcb7089b1034a1e9cbdf56d9a22e244cb07982b1e361a0cb6c5275923a23d488b891d24ea244cc6f8efca4eb244c099890f077249d404790631bf25722a5bc8f11245598e6e58f9eae274a3cb8092df2e262e549398b68a37336fc6dc81ad20ee46e2a43c03700d20bdcbbf985b290e36fca184f9f9226247cc639370a01724542ac86572015572ea7990cf036a24542ac900b899647028b7c16b02da45ba9c8d391111a56ec48c4f23a9f60cc47915641811e54a27d3c2031f4d4aae77293f8a05724542a6902b238138d6c04857720255566c6f95592ae965165a99944ad472d4ca6898ef186a5ddcb8c595fab9223d448b55c991e204ccc6f890f04024e6c43d887310ee23d443e9299223e3bf448890cf2b92248c6c78d9320c23654c6798c72a5204cc6c98d950772657c1e9892107b2244439996090f825a8c71a926f25563ddcb208f1b1bc2402c7ab95caab9337fc48c56b1ad6256dc97f8f509f77364ca8451818e6646027c1d10b09fa404a9cdd10b0c82404aa94c90f2a524ade47a891caa5354a46388f812da22d4cb8492b71e862c6c77982030116111c619891b194624745ca91f320263e4ca0f8b07028a60248678227043224545b38f4920c24dfcc52934327364b7cb808f8311e224727c1cf832d2a3eec48d844701163d0ca0f89151f26433c101901330124dfc48e87ab0d0a246c35c87bd2b921e147bb848f1f3d572648e87332b9241dcc3097f12cc53eee60f8e4d1f7641c46419837296e43e4bdd9781261e5374773969919ee441c71098212cc656dcc33935d321a338cb6195ef2bf2321cbca9926a20f246cbf88ebe9f775ddc48d5699b366559a7c1c20312321ae44488685305a3e0c77897770e66598c7bb9698aa533e04b8492b72da23d0c101808b088e246c48e841100d253ecc18977f2a523eec8098f93283e050c0a29809282e433c1138219122a3d6c83098cf26fe0ffc702910705ee3dd412692872fda0ba46f59066a20f3d6c48a980902b63bc47d589190d7222448a697ad220e172497b871b1d9618bc0f181e7248e40b479180cf1b4e0d1c1a0833f2bfa4ecc8b694af1f9a0e848d24fbbada23e042bb94fb2a52056c7788fab1f76246431e8fab111245127ddc8910c7a3eeaa94d709256e54a448e94031236111c88e891d088e363c6ca832f319e1d149f7511da23a2454d0f962706465ddab13d6272579687e479891caa532474a0187af1f0254a448c889112361ae4b6894fb1f56080cbbf9709256e3d0c045844723e6404c7c9941f028a6024867891520c24dfcbd69a1f26fa2364a4b540380d2080c95b808b231954a603492b70116080c17b918c9f035c2495b891328da23d448e57e1a21613f49fc5307a46e4c1a95bd2b72deb4584b7a891b2e12111c487820327e62454b7393f8adeb5c24223891b123a243cb7a97e11f021ccca9494032e12111c48796f52fc2109419191cd20ee538c48e87331f022444a459709088e243cb7a97e1084a0c8c8e6907729c624743998fe71f02080c488891b1c4e624c86786530cae4154a3b9043282e1b34a4e966911120ea41cd8de110ee3c743d590a724b5624e488891b092a24743e38eb0a917522c48d8495088e2474867865328ee6024a0b88ab31260e946f18e5930324722a45c91d10fa5782a94c913026654a4366916123e650dca458de11bca4aaaa01c91b122224743669402afc32484488891b092a5f8448e56f5ae12245422396f5121e244448a820312362474b7390133012505c76396f711565922b7ac9111236125448e87c72de9538e48d891d12221f1cb8494e3092a243c8cb84473166457c4905197922a465c4888657121e246c24a891d2a1e3f1c83d8dc30b2237a4489519792420c8cb7a96e72165370e3a49374a9c7243c48e88ef2e1221dc47a887d10da21cccd68411027e246c48887c7088e53ec034930727f251dc1018fab03522454048910b219e4184a718f5b216a1d24a228dc3232e53ccc3a91ab2c8a5ea4a9384d72cf2641c37a8ea31f7a4704bc98e6d229e479c8dd8eab1cfd666e91b93f2a2bf247448d86cd28062442b84c90f2e122474c6f915f12361b34ccd962928062442ccdc91d2e1224542ac891b3366237cccd5709ae12247447788f111da637c8af8b95121e5b441018b5312361b34651892119ee4984b118913160e22247a4923d24423bfcb118b0712262484b84891d11de23c447698df22be243cb688b5312361b34651808b2216522c48887ab0f361e9c60f8a832c4a3e64455949d312612549e1931d224239647d497890a9a540a77fd57527f2404c58d98a51dde) (q (ReplayFast.packedGroup 6 0x4e8aa44d1b3291166f6cde890eab0b0bf4ac2503ba076245aaaec2032ab9514ea29890eaa0b3894a82539bb1be4e6a9ecd3d92e854a6647a9298a8ab5154a5b58cfae96633ac02d805296d4746ba591d09f4f3e9c48b5575b1be55d28aec20322b943168d99596a6af5d2c9ab4ea1ae963a82aa7d1b32a9d67d6477891cb21f0c8cba5990eacbf5d2cb2f54c5a36653129e8d1b329895386ba594e0a7af46cc9eb52bdae964af2942c2e12e964a128fbd1b323ed5a3eb4793d0a04b40949e8593fb27e243ac68d1b331a1607e8d9981ea9f746cca7d4f4f9e9e67d2a56ca9501762a4aba9c91723662d4c90c923ca10b1bec84251bfaa7a46faac7cb532b1d64569a198a33229402ec5a900aae7b5cf4b595577aaee15644529753295955de32895770ab222942c590c50b764c8c75d8e7923dd56161df820f2b09390e2a188671c85485658393349f9333dc4908c71123e338cafc924324263f2490a920120f2341c6849359269a0e3496796b2b1e72c6ca1698f2aeb748fc90992012fb748547e45431ad665e928d9d6d1121d3c7e78f890ea42b5d2c90a56f5ae965bd2bd2d74b2f49481eba59206b36b5d2ccda5275a4ea248a917d74b245d61deba59876b2fb5d2ccbe50b1ae9642c2c24d74b30914766ba591d8b3b75d2cced5241ae964902a1dd74b28753fdeba58ff6a77f5d2c9df59abae9666aa7bfd74b1efd36c6ba58db0a42f5d2c90b59c5ae966712cf2d74b33c95de6ba59778a4275d2c9094fd9ae963f62cf5d74b33d556d6ba595b4b39b5d2cce659e1ae9667827f3d74b1fcd4aeeba592bab0675d2cc195229ae9648a2c20d74b30815c2eba5970aaec35d2cbb04ff3ae963fca838d74b20e15d46ba597509c035d2c7004dbbae964aea85ad74b21693eceba58fb2a39b5d2c8e65135ae9644d2757d6c32d6564b6b6199e726ba5c64a878c34ae9723c448e525b923e2464443925aaf0710fcbc14dbd84060174047918ca26344c4489503b843640eab59cc8321f25acac03c0690822080cc03808b1b793e7606680cf1f39373e101840d1b9e5d2c6e65825881a0c5cc128f59325a5fdabbacf1b068e5dd2b98c90f040637ca88dc9190406244c88d96192cc6372c1e181311f425cc26f9c90f0b2215ec88d5663acc6244ac2cc91f081a0c74c2c8913025e37caa65d4cb0eed37ce4878913041a37cac61cf1f121d653648887c132995cc648c840d2da23a74c6896d52e614cbe48c97ad265e630acbfc323123e0ecccbf53459f4a51dc0a19062adbf5914b6f50a38f02428ad08c91704066842a48c37f292252d2a29c0cf28a550a6489911716362c1c8728b9509fa244454a8a83275a50a2872c913222e2c1c7a498a516364844cfe5959a6ba6512c89c7813226656487252a980ba4aa4a3254639eee518c75f4e9d84060d0c1a3824f2ec63ae2adec911152a4eb47705709923a23d4b844e5fa0ee10449468e5f2c1d5c26b848919121e080cc6f88f1124656f4478911712262cbc59685d32e122464c6f8e9d268a4a6c75788ef11da36ec8d9812d319e1ccca4c960e9b775c2448c890f0406637c94c939b1bfe2442aded5bd121e5b4488b8913123e0404101840d1b7650c4bed8b2d2366053c738824b2eb556f694c939b1bfe244274ed709110e24629a2d70911e2248c9a284111d3a1034399925aa68b3a7488b8913165e2cb42e985d92e12246448782032da2221c47788ed268a1a14ade81a51b76517478190f49d3b23c4491911712262cbc59685d30bb25c2448c890f04065b44c6f9077110e1b0c4778eaf0f565b848d08e9d2fd62484194832b286e052cbb19494afd75c2448c86c3222e244c487820331be5fac9cd9180a68b5c2448c888711e2248c88b8913268a243c10196d131be2cb4a2294fb2efe4db47d5814b25325c1c88f94371222673416f8f0d2d9e3dccc8395ca9d5f41dc477970912321b0c4438eaf11e2248c88b8913121e5b44c6f8b2d226a47343a494f31efa5114a7d82df029654227becb2f165a174c2ec89192f661eac342949923423df43b193a72af63dca93ac8f112395c26b84891ca36704c48d95709ae12243cb68820324ea23c44918733194623d45ca88ed11de26dc6ce8dd32a5e2d4cc6f8b2f165a622c6c88d95222e244c58496191f3e59442ec93f7025a511407a94e9242258246388f2f12222a4c2e987a7183e5c84541999f3249622ec459709121e5b44101927511e2248c39988ed11ea23bcc6f8d9d30362cbc5968f41032259442ec8037208e445c9a28f811b96023c02e8fbb29da247c0a5814f29f606b40d290770812100cb07982b1e361a0c75f99071d965dbc4bd918305e647eca9b988d1cb6089cbe1924d03c55dbe76588f11246243c10196d100ba0694201840920ee06b4a7d98df011e55d447a8d8b1b2653b49a28d9d12365dbc3de8283050a42b479695cf043a087cc4681b32dfe66ec8fe8306b117445c489524d81ce49340f44f819f423e047cf5709921e5b4410188f112461ccc47a88ef136e637c6ce981b165e2cb4b84808b011e442c48887c1311658249f391170bb2174c4898f9f1f02446c01b8dff1ef25ae448796d1040649d447889230e66445c48997090116244488589b71bfe023c7cf8f81290e31c4549952f16125cd46ce932b2e4223d45ca8a83333e307cb0487a73116) (ReplayFast.packedGroup 6 0x3f9c9fc891532964acc9a190852e465c0461a991519ee63b49ae93d90d0a221c87c8c83121e4edc638960b261e36c4b5996c32e52018c6dc918ea58724743998919340a483c5ca86c3110e4684c618b53121e4b0c54a8a930f8237fc28698df11da23bc7458fe72fc224545b3994b2f0d4b0e48e873312321b0c3d5890f2c12080c96198c316a62a0c7188a83121e080c342891d0f561cccc61933d26da5174a32905d118e203c40287ff1eee640447a9339121d640648e8b53121e652cb53857b22a2656c47799009c63244c583992b266a4eb44888e312449483e47a891cb40b6814bae8919123a1eac3618733121e245c101960931be4752caec91d0f561b0c399890f11ea245c1019609244b637c8ea5a05983a247439989190d86652c58d9a0531862d4c7799343244a33943d590f91906471c2068ca3121e0c5cc6f88f51fce245c5ca8b672e12080cb0493572e024b7c809942732ba307448e873312321b0cca58b1b340a630c5a98ef32686489447a8b952e02509c18b840d31be245c8e693570f56243cb0497091fce2d9c48a8ce521f247b4c1b89131612372ccd595d9242231c46f099fd1fda483cca0837f06be68349df595d986a3934cae962b160e4844cfe93d926ba52ecca28c7100d2515417282e128a2368c8c6595db1862d4c7799343172a5c047268317081a245c8e68421340a4894a138e011fce2d9c96f9357121e080cb848ce521f2471c4898b091b9666acaec921118e23784cfe995d241e5f14b87935d06be4d24b6193beb28b43e4641995d328a4c3cb59923933a158ae48b820320264d5c6e595d902aa3784b155a0d9c8a68328e3c91d318610345a9890f062e246c61986cd238e47b4794957d21f21ef44898b0931be245c5ca8e7733563d247f393572e0e5c24ca88ce52cc631c491e891516ce164473891cd1636652c60e983725b64b7c6f09211268643bc9b3928f320a483c7f695ef24e24d741af968f277d471e8e38917121e246cb85949b1fce5b9c48a570ba38e245c487891d3186246473b96631236637cb6fc733122e243c101840d062e3f9c8e68f932026475448a94f3219e3bbcc5f54bf9e8e5c24c61840d16a65e04cb28c7120664d747ad995b33fa52fcb6f4e77922e243c48e891b31865904a948dcb1226637c3998917121e080c20683171fce47348ea891529e655028e3c8f5123947b648e840d062e3ca4abe873331be245c7f382032aea24548ea901330c21644c5f543f80d20bdc057512d91ea2472874c7af21d13f5e3618fd6b2a3654447a891cb2a3243c48f927b1232244c99cc91702520834c6f933912224fe48858dfea24f111c98356c591ea2472918d0f92461656e48a8b6932b54ac658389131e8e484495850c5840643126e9d0f11ba65b12c62c8a3318944d647a891ca1df628cc8a90ef24553fce7d09478a8ff51fcaf799c49b8b30d47fb4dc7924260cccd556bf8ab25afa942d2112b1d4bbe12d83e106fe4bbaa62d5b72eae2e4cb848fecacef5a2cb3b561b9f42586c75c501f92222a549d6901ea2b3246c12d82bb22b1464698b9190adb75374bd256cd84e62474c61827705ee01a420896cd04e62474c618b532db643f40348411298a23d448e54c5922e2e5410194c5250a51140a99508a50b2c1c7a4923d250a371c6e280f91fe644d4a3b95a72026247c67194f30e92320c86781b512222a4c8859609122a2d9cb2291ab0f823d14c3a84d72a4e40cc893995125be628c896943f26ce641c47688ef0e025c04adb8f0f238230d42a88cf71ba63fda942c41100d2245ca62820304ee09cc17b8fa11eb65424831928523da4fe47c980af0376471c6eb8e0d016a39dab66c913041a4db4a2296cd1f423d6c6dd92852e165db419a90b711ea245cbf395091bae383476e81b512ce4772b7ac91d335a245439996f52a62243c6ca88a30f7a1b3447a8917335e4fe4101821b230a09cc8858f2927e251dc9f389130282631448f8dcf081a5d84c688fb3049e3d646f191f927fe36aca998787034a0cecb574d959b2a23d448e4d95986a2454a98890f21f25bd46418ca3123a43f4cd6901d16d2245c5ca9629335e4fe4101918512222a4c6ca910b27e237fc6dd8b07183e44a463899e131ae43ecbdd8cf51c9a56dccae8fe726ba4c3c48f8ce32d86537491d904f2d6667aaa98cee52b46243acf0cc3521f25bd4641891d335a245465190fd203a2da448788f5122e2e549fc9629335e080c8c2910b12222a4c6ca93f11bfe5a2c6dd8b07183e44a463898d721f65eec72695b732ba4d7498799e12d866344b59944f1b615bd648789152dea54c4cd788f512393ed678e8fb4b35f245c9fc821b011e66bab7ac9151d6624847f3891f121e245c9fc9629011e5bd29ccc54f108e1f7c9cc5235a46a65f490b93cf24ca42fa958d2df2561481e48f9207121d653e8f08315329d47b604791ecb3a35d2cce84e199c3238547924dbd9b7a243a7ddcd911f7560c610191b330615b4648796d1122d485e90b97daa427484cbed51839e3a1eac8c1891912f6461a9add35b2c213c7e78f9152ae273d1cb894edd81123b727cecf9d121d52d6a5a890eaceb02e4b3a53d3a7a64082b06d60d121d4e464449390a5074a0c4874e9da3663a729a2d345122d51468d99450afcf5f9c48b50b3922e5d2c85953a38ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x4d0cb8098a30f82598c67291c721fa43e43998c83081a328c7e798df136e3f9c8e6891516ce53cc26b92df2c8a5ac4a7a8eef18e240cc95d960928093bbebdd94bb2402307c3d58dff2c124e6cbf095751dde66d2900d0f9123a1ccc6418ca332824c3ca6e946b33d6484cb5992012d8657e49ae8cf728be30d2b0bd61731be3f9ab0bc91d2c2e442c48792c331860c5ca2199791b364c64ae08f97172a24445418a932cc6080c3998c83081a2d4c7e7891516ce369c17b8c7131be4e6c9fc962b2dbe6184777965d160e5914ba590b89b4f630c5a98a831526243c9618317288665e46cd93191dc24b7cb0b910b31aa48f49a195c11f2e2e54b8098a30066471c20697232dda598c76c820319ca43e46418ca31b7a369ca48806931f631c408080f9032e2c1cc958fa116fa3cfc7a894f5252657bcbdd91ed31de52ecc6f8c352d926512b0bc91d31862d4c54998d5247a2444541890f25860c5ca2199791b364c6477093432b823e5c5ca9701314600cc3e091c7081a5c8cb7696630406339487e87331906328c6ff9747183e1ebca138dbd2c2e4a4cb0c827731e6526c6f998ed1fce473495d9231122a53cc63894bb0cae66d27cbc8f51239570648e88f5122d4c2eaf795f921764c2aa21c91d136e510ab91c44508424732b76ced9081a5e749eb96ed27a13b6e113844508423b6a90cd3ad172a63cc81e992aabb30f847809618a8872474a2188f5122d510e48e88f528854aee18b8069218a4aeaa21d1c7121e2474a2187af2bb25874c618b531506486491e8b9504064b0cb918c1f31b243f487c87331906328c7e78df32b8233dc7cb937107c249ec8f091852c323e84cc6947d27fe24545b38c712a9e2c1c8a090fb26865c04a1397bb297e243cb739584a97f30d472694bf261e53748ff975b2e365accb61935d2b6e5774a008f392d625fdc5495371921e2474c6191c72586510c3d795d92c3a080c6f995c11f2e33dc5a99219247a2e54b849723183e636487e90f90e66320c2068ca3062e3f3c58d994b26865c04a13937104e651f49ff8c712f76553c4898b0731be48447f391cd33fa2454a7999412a824c3c61a973d1b614dc648e9443238e243c3d795d92c3a4b0c1018df32b825c8c60f98df2586243c9b898d9172a2474c618b531506486491e994b26865c04a138b1b19ee471c87e90f90e66320c2068ca3062e3f3c7f391cd122a2d9ca7992df2a8230d47269231339a2e54b848b532eb167369ae9965261e36c4b5996c318e201a4ce690c5280a4aeaaa7c40d02020f0caa796349f2f3b64101840d062e023c02e8dcb2ec63e5caaf8da71b9a4f448b189131f560d0419f8ddd1d7a3d648a6825b1c121724b5791d71bfa6554be355d9923a630c5a98a83243248f45ca890f04065c249619723183e63648e390fd21f21ccc641840d19460c5c7e7824f04ae0d1c638976326e2586458d994b22f64d0c67b970131be509c7f391cd2f7624545b394f325be550461a8e4d2f024c3c6d896b32d864d74bacd2b12eb24f4ab0cd1e13275510ec6f91c7258643f44879723183e6364a21891d0e66243cb0492c31db2471cc61840d062e637cc0291cd2dbe108448996191b96607caec803707863e84bce8de121d5510e61a922b2886247439996092ea62e54101970921f2320cc61840d16a6328c18b8fe72266473480993f9122a2d9c58d8df326ae2474c61890f040637cc8a888ef1db25c2487c8b5319460f0c1a083bb3086244c58394fb27ae63dc67b88ed1e9248446388ed331225b2cac799fd1fda51fa9abd357049e095412b83472eea39c463881a51012244c58397bb28ba57047a4921120ba33dcc4897fb2b1e67f47f687811faa67129abc90f123a630c9fc8b1b062e10348e6842126ae471c96190fd183e63649159753172a5c2487c8c8316a6328c7e78dd722f633dc7f98ed91b96607c9fb985c9fe72c1c7a4921131225b2cac799fd1c9a4d749ec9965261e36c4b5996c318e201a417090c51fe64aeaa3fd7bb28fd375e76c89132c32372cc0f985d806e3e84bce90eaa8872474399890f2c12080cb9198c3081a1f7c3ff87e50fce20049f197752886069448983412b0a2474c6192c30e665d3c488890f081a510c5838913152a080cc2e93d119ee582476c91c716a6328c18b8fcf186a637c64190fd183e243cc6c8b952ea63d149a19701284e3934918820321f244cc8098e0127f2375c113933527ca4d7487399651b4a4c3cc678eaf1b615616c6f96de9d5f31c47575723923a23d45ca87330f56243c48b96092ea6630c5a998df27f2652c9a197012586080c6f99723062e380489995752e12561447788ed110e46ac34292c3123a1ccc8e398c3081a243c3ff87e50fce5194c2790dd2886373448880d101a602e47b480b71226440c8f69158a357454443f908f29e2645467b891d31864b0c6f98317081a3f9c48a986116ce1eac8e390fd0e66320c651955f1ec6135cb2291ab0efe4dcc8158f77339e3b242458eb52a4616f27b1ca83186a2c6c87c8b53121e244454a97d9275a63cc7f694d127b23d8ca2e806920ba31c43bf947e9ec743746e68f632ce94b0e48e92c311ea245a961d2c3123a1ccc48c86c30f56243cb049a05241e5d4c5ca82031fd23bc444391a1183a43e464191c7318610345a98ca3062e3f3cc6f9575300a) (ReplayFast.packedGroup 6 0x246c487891d307e5da448b92d1008e65747d3808b044624640bc81391f263e8422296ed288e5e2cac952d1b07e5da448b891f123a23bccd6840d09aa1ce446f8e1d1d86386cc62891b0ab2243c488865709f21f04bcc974f309e470486492d11fbe1ebc3d687a71232641c72b8e750b5a169c93d9185208a47dc9e88ebf1b9e03e4031902b1f423d644418f0b252560fe48f92c319ea247447799ad081a2d4c67284d50e72237c87c8e1d1d86386cc628c351236243c80e96d5307e243c48e88f5293658a2c1fc91115265d3cc2798d515061ebc3d68919183e48f487e98d9307e634476c91851eb25224a608b07228249fcc2093431f4264ec9498c832f223ffcb45824f00664dcc3c387830e9e40cca278ebd22fe49ccb898391172a3fdcbbe992ab18b2474c6298df3211631647a8916b21364242bd86cd318a247c961890f040615ec7208e9f2dce4752c84d8c30ab2243cc6f88f5122e642448788f5122e5564c6f8913114a47d4a87954331923b7aa87d50f2fd25c94bbd9395123205c4b775909923e598cc8489190b1e3ca49fc950faa1e24442ac88a5121e637c47a89170116556497893230926642448f983711be4e64cd98ebeb2134b0cc84976a9c8315644529909306e3904cd990231cb24f6ac63c91f2366103410198c72cc639c49ee85c90b76433c327912ea74b09dc9d2585f91de22942ac86570b76247cbf4888526461cccb45985f11be135c75f96451f16645a70cce192046229432b97f92d165672bf9c4112fe53f266718c8316123d245a9923d1e8e6454bdd94bb26865c0458d9211186a244c4878e4d1f92537498797811cba36846cc95209f93338c67b8fc92bf24d74bad92dd33f964f6638890f05ee00dc48b94fb1f56247448f944500d21044106993d0eae5f948288dbd1b7260cc7d0986f2a59587648782f700d25874c37824d1b7e418ca1f5979a1f26652cc1c9190d86660aa21c8f512394b0e961891d062e510ccbc840d121e5704b918f972e623e7406880d329ca23dc7005731ab822474c6192c31f2e5cc4487808b2886598c101831732f21ccc8e38d9b2a723ed46e287c12a7652d475e87af32625d1c2e485110a1a144c2db8f710b7a1ddc3bc94f11dd25f426e2cdc5123a630c5a9953916363bcc54a98f52686681c6cd965518e257049618f972e62243c04594432cc6080c18b997919ca471c87e90f90e66320c2068fcf122a2d9c96f98af123a630c5a9953916363bcc54a98f526863ed46cd965518e257049618f972e62243c04593ad2886598c1019709062e65e467291c70e6610347e799310b922a0c86e94b52fb251743d7958f0ec63c6c7828b072c2e307c4468f3b0dc65edac57d8af2bfe3af4c3299492eae3b2c6da92232dbe445461a90cf1fee33dc46f88a50ab2609cc26991d29f247f480c57d1a9e65f42b6fc8f529365b7a7dad8c316a654e458d8ef31f9e320c96191c721fa510c672831732f2570448796631f2e5cc4b2a8c711b363ed454a98f526861e043c28e590efe1e0c0459709150654ecbec8ebd32c6563c76480411eee371448a966d0a9a30d4aba8f16acdb65cc48e98c316a62c6c7798a9531ea4d0cd03922321f21ccc48a8b67298a3fdc67b982711be2294867966d1e1220b4ae14dc5b1be3f9a7dac7810f0a396448e98c316a62c6c779890f0116080c87c87330f8254eca5a994b1d7a1ebc7da93431d925d1c5ca8f770a22144cc51970123c64e04b0f8cf732b63712a9ccd9b121e57047cb808b062e1034b9192c31db2080ca219979238e54e475e91e132624c540c2945321ba0bcca9b995525ce3eb40cb98faaa73243c04582032a7147866cd91e1121e57047cb808b062e1034b9192c3288665e48e38ebd006664c498a8ddb27ae0df4a9b93e0a7af243c045820331f6065c86e51e19f2e570411191c7008e47841f0890f123a630c9618317081a5c8cb7694432cc6080ccbc873327ae4f44a0c806300ba3af47d096192bb200ccc98944704ba47946f086cd23da5ff494990eb27ce5e2c19d916f2735366eb2a890f2b823e5c045820325862474c618317288665e439991c7081a366c6cf837f04aa56ec12d98af07765b5c3c392bb27a20174b7e8e131c22457410c981d05da0bbc924924f2e7e0f8402392ef28323c84a159645201d5bf648792c32b820c5c1bf94432b7610341dd97232dfa54dcc6f8e00adfb243c961891d318657047cb808b062e0dfca2195bb1b36367c95d96fd183e2a0c8e39979081a506c07c93d100ba3e8412a825b2dae1e1c7d583bb040662bcb3193911d9e59546389731275a5c8cb768ed92e1233943998fcf27c23bc48a6934f07c2011c1119419304a0ae4a15906d1c065cb29a7c91d31862d4c5838f49247a3d1c9a1873316363964908958f2c2e1f049a794f331be4732b7ec2932df9585e6518c8321f22474c618b531e9248f47a393431e7a488c487901f29ea5eeca5d8a9532824c3ca6e99eb2d66679c81c8e9f17294aee9618d9b062e510ccbc840d1b3e506c48795c104063e5c045819721b95956ae098c325863e5c487808b238e0c5c20697232dda510c76c820332f2095cbbf9655287e00b4a4d92baacab3e7406880d31ed20eecb2a892c9f2f57047cb8b95123a630c5a98a9331aa48f44888a83121e080ca2183172586585cc578b071e8e)) (q (ReplayFast.packedGroup 6 0x2d4c96f928f2446247c48e917b16125cd4a6294f512262444ba487332d16657487c8c83209e338c93a93a91bfe328cba78919183e2a0c87e98ed2b7248c4a5d983f122623d4c9e583fac164c3ca6e99eb2d66679caf788f5172965769f589112e9a24729f5d3eb11ea24729f5c9173276243c48a820331be4faa9f8d9af123e2474c6f993b122a243c47a917b122e244c10193f0b35f637c93a993b122a243ccd788f5123966beb1499af123a244418f995d2e9a5bd448c593bb27652dc48e593bb276307448c983f318a30d44879305300a320c87c8db71dbe46cc47a891ca367245c5ca970923662d4c48e8ca325861b0c3d5873319ea5824ba98f3d1e9a637caac93f926462c6cca58e192bea4d0c4888a9512262c24b8099db2da25d2c70b59dbae6a31c4cfe99dab23364649145805b2762464c1f88a51b6e3b7cb92891ca60b64ecc1f8919123e1a143ef88a5123a1b0cb9285870b1e4c12afad93b1232245c48e87ab307e1564452890f0af645eca4d95f5111a247c47695592536408c2069805239a4f04240906f29e62444cae96290b76609c7e9938d0b8e4234267862d238164eec9d891711ea2472c9dc90f123a64ecd0398df11ea3eead03c90f040664ec047891d340e05d4a60d8df11ea44cac9dc90f3276247c20698c51236681c8c2891d2982598c0bc8177027250747d08fa7298210342229751239a378c705913a9f4f5bb477b8de33009598e48e88f5318a246c4879a07230a64ec48f94c12366103448e92c32cc660fc7d389110cae5414c6f97e12ea251dc8e6968b20de086ca79939f09ae1f0486494f920465e4cc36593b923a5d24487993b011e681c48e917b122604a401b87df040660fc4528edf30f63efc0b898df03f164eed03983f318a246c48e917b122604a448780370fbe229447a993b12265af40b899f8b27764ec7638edf30f6637c7df81712ef5681e8d98b5316363bccd03891d121e080cb8498c5123643f4c1f8c350ab2229464190f911be1cccb6592c31be64db467a8e1929fa3394b318911152a022cc7a98c72686619491198b130d23da460f86c311ee22349fe95f52ab261149918ec12ada3fdc63880692b2e633ab65cc8323662d4c58d8ef319462474b8498c5123643f4c1f8c35114a243c48f8ce3209e45ecba4891316123b7c7a492112e4a6244cb196cb3252307c894985f1c9a2444918808b297642c27b4c90f01164b0c67a90f91906328c8d982031c9a48c4a5d935d32ca4c3ca6e95f92eb6490c6838d0924260e5c1ca90791ed24d34b5996c318e201a4a7d82f72b2e601ca1f83372e7600b48e883f1319d61a658d8b0724222a54c7a8b5333fa61a45ca50b199c643e46418ca3123a46cc5a9970931be23d45ca99fd26ba659498794dd33d642c4b5999ab201160fe48e88f50ab2237c39c983f3186243c968820326da338c5a9917b16123d2491e88a51946244cb84904f09aa43e476198c5186a246c5ca9131121e4b4410187391c3a386c2c891ad309e4a6448851ad8ab2237c39c983f3186243c968820326da45ec48988ef0fbe135476198c51236246401b91ad082201a4a7d977f05ee51147d58fa130b658748418eb701165574c5551adb07e45ec489890f123200dcc62891b21fa30d48948c1f172a156446f873931864b44101936d19c62d4c5848f49247a328cb84904f09aa43e470e8ec31c3631c48d693a518e260fc8bd8913121e2464c6192d1318a246c87e8c352252307c5ca855911be1ce4101936d19c62d4c5848f49247a328cb84904f09aa43e4045903d2b5e2c6c5b3921131224b7ccfe96cb2c2a53449ae960b2c0a52ec90053a592222a4c32b84f90f825e64ba78f452192549c7ef87af15064d0c81a85ad26ce5a9cb8093a5163653449ae960b24fa4844b619605324652eca6e99eb2a1a5c5caf790391fda2aa4a53973916ce038476696fb2c3544c6bf49725272a603c48c8c1f225244c487e8fa120d640f458d92113122320ccfe99632d96585472693d929764804638961d2efd41ae48d8ec3114a5c9448c890f25a245ecbf4939522623e84c078913040623bc3ef84d50e72387470d855912223adc32b985f09f21f04ba795bf025241ac8e9978d07c23f7c3d7986b1bde018c8c851adb18a246c48c90fd121e30d48948c1f172a156446f8739307e630c968820326da338c5a9917b16123d2491e89132e1223bc82784d521f233d48d68eb7011640f4ad78b1b16ce4844c4892df33fa5b2cb0a96a326ba582cb6198489d6f1ce470e8e1b122213e43e0974f1fbe1eb43d38eb6a6db45ec489890f25864db499e91ad28ba201c402880324da5fa46f98918b07f1ce487c8e1d1c36631461a891b0ab22294487891f19ca60fc58d944312222a4c32b98f534022474c6188ef25864b4427c87c12f322d4c67a9709040637fcba395772686328c48c8c1f22521eb43d38a83172a5c0487e96631be639347e998272c965ce4c79935d32ca5814a5d975b2bf25374c9196c32c9a31c4b8b936d2a95510e48e92d1288623bcc1f891f09aa237c2ac88a5121e637c47695592a8658a47e291c1264616ecbb48e812932244cc0f8e51320d4b4647a8916aed31564c1f88a51fa65da448b88ef09aa1ce446f890f11da55647e291c1264616ecc1399131ca23afc2e3862d211960fe48f8ec3318a) (q (ReplayFast.packedGroup 6 0xc74c2c949f254a377ccaf575d923e4b0c9f58920a427484cbae971f0d3624743de873326b6243c48f91270af6405c47a891ca02f245c223901720da4c943c09567219e3e9404589112ce65d32893d75d2e3e24749098733121e449c7598916a24f3d0c893891126ea2452909d3eb2eb95c7ebae93eb12365d7448e87332e3e4d6c48f840d121e0c7413a9213122e111cc3190170af64bc448f971f063a246c9098917088e618c2bd975d123a1ccc206890f074a569ca3b8911219e1f04c2552f1ace62444a0f808b122a4bc47d28dd1341640d497f98272ab65bb4a375673ae3e247cc31891d31865d74223901704ea0ecc18e873326b6103448787c12d16478cb159673219e195c7649043122a37fc6d497c0a42723d448e575daeba5c7c4908eb3123e4b0c4878917088e04fc7dd994eaebb248448f92c32eba111c9098916aebb5d7447a891caebb2474490891f1fce24549618323081a245cc308733121e15ecbae96e72a7a62fabaecb95122e5d7460f891d3186248448f8fe716ce2d4c58d8ef3222e3f3cb8f92c319ee374c87c8c8318e2243c6728ca3123630d497a9129160e6244bdd921126864b7ca5d99fd3252656491f942f2d663d4cb6d575daeba245c48e8921123e3f9c48a890f25861b0c3d587332c1254f49ad8e3506461034c30994b172a4a9c583891d31862d4c58d8ef326865c046e98b67122a445c48f89211f9e5c7c9618cf70e6643e46418c7119ca328c90898bf33fa3fb461a9915285e5eecbaf94bb29ba48fcbd296b3204a57bccb99821280265fc7648ebf30ea5c32b8fcdd318e24d6c48e98c3123e10344878ce516a6328c48c8c1d0f565c7c7a38917172a5c249b5831d088e53848e692a721f253cc58395a30e923d2448a8b67247a3d3c7a691d516366294cc28f47122e247c9b5831d123a103422391cd334e33d41af95a3122a53843a494f312324a9c3d5935b121e1b0c446857b114a582499790132a7a4bc48df83a9304e40d4aad91fd323166169a1892119ee5c047e79427328264ecbaf86c30af64844a5d94dd2c1248fca9e97a5317e5acc48d8c3532b1475648b91d5330a5822cd3cca3123e3d1c48b936b1ba65c7c6388c1d172a2474c618b5312320c7422392a7160e3d2491e98a526865c04ca0975f29ba339487c95a316ce3d3c7a69427327652ec48a8559081a53843a491cd29e6320c9ad890f2bf2669ca80891f1e8e245c9b5891d063a111cad18915081a53843a487c10cae58aaa80c9110116569c71a953d317e682ca8083a507360ea4c13891b186a556c81a95492f7a4d74bd5900533ed58ae2bd984aab473d1c48b891f26d60c7448e840d088e24643d5890f283e568c3998fe712221f0449086c30af65824aba984aa6d7247c96193eb12413d1e47a891cae3f2a0c48e971f1e8e4dacb1589189e8f2c1c47a8f473186247c4878b53122e2e54b8499fd24222c6cad199af2e055c7e9b5971f26d6247447a8b6731862d4c5838f4725be24544878917172a66b4b588b1b15263d0c83c571f923258ae48e891f121e630c6e588f51bfe442cc6f962b063e5c7a953c91d0e661eac487891f3186245cb1586c32c114dae4878911152a41e4770921391ea2472770d8c316a63b8283cc91f25864fac4904ee1922e2e54a368f432429374e48e88f5123e374c96193eb1241374e48f890f00d2245c862840d063a538485982df20c54d6e48e890f040623d448b59fb96ce632c60e8b532d0667ec9ad59f7994667dc6e952ff888638348e6587fb1aa48f49a1987f25fe3b8287bd0f72bf14b6661a922ea1ef5d7ca6e59adb35a2d4c95859b796ce2d4cca592df122a2464adb99b721ee4b649b3598b91561c04249870533164c4a824d34d2485651e5b38b53328e4122921d24320f2484a729d6b324be5c6c931997ca7db24449f693b51ca64dac16092a6a9df38ac2a19288b2fb490c91a5267b342247c671904f2f2a499ccbe4dd3a9ba374cbd25215a42a244a824ca93122257bc97f98caa1d3246c487805d21d24122caccb5333fa6562a7fd833216550c6a6e9430b2375914c3398613236247ab81d2c3124162465838f4931225c24b815285960e3d245a9923d122662949a1911716364a12712ce2512265eb4a7f94ef27e95d7e87c975eb2776504cca5231990648c2917d35d2d8650bc91753ebb18624749f589112e9a64ec48a901d27e22c6c9f58a9331ea4f7c5b48b5325be4a3cc6d92231b6e307ca13891921fa328c93a995d258633d4487840d2daa244445288f5122e2e54101911b31a2656c6f9917b224a63b4672972119065a2c87c9231289e2a0ca5d975b2c1a4c2a6dbd27532ba4b0c9f5891127e2229448787ab0d8623d448b968b0e6636dc6ff9579309e582427c90230aaa55d42c395bf122240a42d98f911cf64e8cb3d595da4ea64ec48a88a5121e247ccae891d22f65d242c397e92e4a4e54c0795b91232243c489820d18e21044034980b2fe60bdcc6f96cd1e3d56e6c9d8b6927d6244448e968b15264fc458d891f22f62c24b9a8b5312262a0cadc8ce331ea4f7cc6d8915203a4b7c9479223298a53d4cae88a52e92161cb92891921fa320c60f98ed2462328ca5d90f9209e582c98794dd33d65accb6199e726ba57bc61a94cd17295d269f88b1b32764fac54998f527be636c48a901d16d2) (ReplayFast.packedGroup 6 0x37fcba592831f0555e648e8733123a377c48b983104022e549ad98c316a655e448e8ddf122e60c4c618dc727d604cccaf890f288a5422abcd7b30f5655e4bae92f5121e221c7eb8dff11da23bcba597e109f22a0caba94c12ea64accca590732686628c8a895c3211e5c04aef94f1316202ec06080bf27c20a3c7d758b1990630d4c588b1b27d633dc9618ce321f231c487e891d0f822e549ad98c3152650b4c79930329a2135c7fb8f0f2246122c9f68ec120b9534687e8c3529a248cc9618ce3122e5c245ca98c316a65c646418dcaaebb24746ef89173062080449093eb02663e0c6ff4fbb923654a44878ec31f765d742c8908f0e661eacabc90729d834d647bb58319bbe245cb848b9526b62474c618b5312262c1c4488f49247a60c46c58ec12a52243c8c28091163662949a198a32e02363c2c881452fd2248467b921121f24b0ccfe8ce329ea637ccca8ddf122e243cc188091280a377c48b891326b660c46c59529121e080c0488d8f028a224448e85912fd22484c6f9133318658a448a90cf172a2c1c7a49185314a5c245a98b1b242267f491e93432e02628c638903926fe22acb4d99a8a07358a448a90f9160e484464199c4b32b24445498dff1506501427c88ed11de31c4bd99073260657c48a899952bbe40e46418dca9b1f363c6c698df2a1160c648798df123a60c43d5873321f231c4c618b53160e3d2491e935b122622446ef89172e122e5471593eb0d86248467b960925864fe46718b1b32964a1490898a332c66414a7a8c832f763914641891d3186377c48b87ab0e661b0cb0493f932965c245a98b0716364844cb18b95320a3d2491e98a31f26433c94289130af643e4638935b25361f943f3974f1222087448a931933893916af899c52e32372ac01d35b123a34243fb9802a6334dfccd459c5a9ea5eec48d8c3521fa4fac49092c319c633dc58389172e122e549ad98c316a6328cce28ff71a0e3424a33838d10ca4c6472295ef1fda2d9cb148a931ba938ae48e98310e66244c6ef891726b65a547158921064641c4ccd8915208624447a195a7011660240a18f932a7a08641138eb91c5624846ef89170646247482189112b4e666c48a808b2a7a60247a1935b30621a143d58733122640d4ab587bd26fe60dc24794629d734e04cd4891b2ad609d49f280b711de3ae41e9913d0b8e170c2e293731eee583c80a87b52dc13ae648d82751bbe245c0458f43040616dca78913d04ba3ae402e90dcb3534d6c342891d0f561ccc35c87bd306e66a4a31cebf28c6397cc30556ba08624446ef891701163e4c11382191c562484ad3814320e25a54101891b04ea0f4c9f28faf1e0202e475c805d21b9410eccd89151c562484191891d30621ccc6ef89170406244cba593f91c6a646c3c087851cb221cc9b1599b9c562484191935b30621a1448e87ab0e66377c48b820312262244b14999b084a3f9c48891cd20ee397c851960f1cb2410cba58e352ad6122c7398f76aad721cc2db574ba21637fa821cddf122e080c48e90cf208637fa715d35b30621a1448e87ab0e665ecc6ef89170406244c4488e2b28ba01749f1974b2ad641748309077118e1e143bf8e591eb258a4ccd8911205e5fd4330864d2faa58247f5889d0db246ea7acc9130f0a39649ad8ddf123a01743d586850e664f8c83b8891122a3d6424196990ab24d6c48b952904ea630cb4a89131e86569c0458fb13012505c7c9953d0b7645346f192ff29e25e747755699aa0a24427acc91512261e1472c935b1bbe245c48e805d2a5209d40318f771d9a3d64b4c89151bbe245c9ad891d0e660174a9482031226195cc3993731e2a442c6ff4f15a7f238d49c08f151df15a664888f432b4e022cc0494172a7a3c54b4c8de322795d2eba592a89c5738ac6ef8917123a1eac39996090d862472715cddf122e244c9ad8891040660c4342952d123a1eac39993f920263e4c71a90cf1c5658a40da89112cde3a3cb07933329de3dda715c91511be15646ef891d31863e4c86789170406244c71a93f930621eac399935b2f662244715935b123a1eac399891320ee397c8518e59114a16ea715c1a51f565eb49448e2b1c52428c8d8955b118e1b84ab9502f923a1f04399962aaf3b5e7489e4e8fa0ee0e9c8e6552da6b6630c0d491052a59512e48a88df0ab24d6c48e944b0f561ccc489889131864a6c18e832320c23a3c76192891f5614f40d28ebb205e41dc72f95f3261a5c12944c91511be15649ad891311225eb4944990723d560c66ef89170406244cc6194fb30625dfcc6f8fd9122a3c649f590b51c0a3e6c6ef89170406630c03498df29f63c649f58fd9122a237c7d5977f26b6224419187df1b7642cc862808b1e1a2444a82900a9f373e6c7c990b31c1a0c74791925124053e6e46f94fb1f562474c6182032efe4d6c885808b122243243e084d709161ccc7cd94cb25113c6649098331d423c648094fd9b186245c101977f1fb224849f590b5036a51dc9a28143065e36ea6efc8f512394a9678e87ab20b1527e223821d21b16166361891ca15f0cc4c6f891d11ea42bacafc27d32bd658648c8c1f32c15d769ad89172c823bf26e5d35b1946246c61a90fd23b15ac65b392df2d6154b683b93f52a59402e8059288a4272294490535b923a630c48f890f26b6484c4898dcb2eba)))) (q (q (ReplayFast.packedGroup 6 0x80c8999709172a67f495893d32b6e5f64bc193f701823b6c05f962101763ebcbe18fa0b393341c6849087071254dca1a99c92f6a51626efd35b123a630c5a98ca31bbe245c5ca97093062307448782032982244c58388911e9248f49108f4d1b224fac36190f90e661eacc16892119ee2a0cb048ef1258645049a19701284e637c9fc8ec3163658a49088911152667f49db8c713282320c9034ec396ce24547618ddf172a60c460e891d31862d4ca608b071e9248f49108f4d26b6244c6c8914126865c04a13890f0d862244c168ef1122e1ccc3d5960927d633dc49092c121f2080cb8493f916364844cd699593062243c6ef8917123a1ccc36187ab2c1254f49fc8ec32982244c2bd935b210a660acaccc3532b24edc6385959a586338c9ad98c3194664ecca094bb32b261247a98d071a124d64a8e94dd071a43c4b4195f92a1641229dbd3b71d413b0e9ad8d910d0a24743d594c112262244c188ddf122e246ca9495f11d8643526c8cddf30622474a60935b1226224448b890f0406111c6c88ddf122e111ca608913121e080c9ad891d2e9638d47d29013219e050c0a2977f0e661a146e6892106460f4c86998a51fce10940d891cd22e237b483b8e4320a65a24b0758a59bbe245c2239831121e080ca6089132e9638d47d290cf2026050c0a2977f21f231c448e8b071e924fe4c528dcd12420c8c67b87331636245498c8c3533f6646c3c087851cb221cc9b159fb96ce2e5460e98c316a62c1c7a4923d24423d349a19701284e320cbdd8913121e245cb848ca312222a549d68ee12e6a6504baf94dd1dce6564cfd96b3302567ee583973516ce320c4898c1d2e12630c65199592d665c6c91a9263150667ec92f4d91923654a4b2086b91b1636449fc8e351f4a433cbbf97b323421c54bbb891d26b6245cb2093f9123658a448888ed11de3f42bbbc9152eee4dfc19199a8a1a7377c48b84473062243c10194c112265d2c71a8fa5219e404c0a181452efe2474c6193f91b9a248419183d326b61eac399889121a6377c48b8447121e080ca6089132e9638d47d290cf2026050c0a2977f123a4fe46e6892106464d6c34287ab0e662244b148fe7084a24448e690771cbe583c9f18e251ce63dda869c91521a641dc7ab93d11dd65174031805d2f5a4174a0b91191eee378c76685c10a9a4dfcc2c95b123424dec77b50d3a6b61a14a6089133062247444887ab21a61ccc6ef8917121e080cc6190a32c1e4a349f1933327a24fd48828e251bea560c75f92c527aa39a26e6d35b1bbe245c223890f04065304489974b1f4a433c80981450d0a24743d5873327f222446e6962912221f04a9698311bbe2474a608913121e245c223974b27f237341018fa5219e38d49ad88912026050c0a2977f0f561a1471c87331c4e06d47bb8e8f2c1d54b6a96805d27c6418483b962a9b9b377c48b9831121e080c7d290cf123a630c22393f92982244c71a935b1122404c0a181452efe1eac3428e390e665ecc48a88df1b9a4d6c6ef8917088e243c10194c1122638d47d290cf2026051434293f91122418402e944b2a5937366e685592982244cc18935b112224743d586851c721ccc487945d27c641744638f77290a56cc45699129b9b54b47138f772c1e41dc46381a51b9a646caad8fab1222558c944914d1d9e3daa713ce2729dd5dfe9ad94c1122622446ef8917121e080cc6194fb2efe3f646dd8f5b1f563c64cf2928925363c32ba5cddf121e245c045974b122153066ef89172982111cd098efd2e962442a60cddf27d65304c6f8dc6a98360c44878ddf122e247436187330f5658249ad8887305a4b043429983298222acaa6871331be55d471793f925664c4c761904b2a521bf483f54c1986a246c63893eb12424b0c6718ddf122e60c4487891d0d861ccc3d596092ea64d6c443982d258233dc87c9983040630745ca98c316a6328cc6f94c111da23bc9fc90cd2566652c0989343322a5c0492d8b95123a630c5a989170d861ccc3d596092ea64fe4ca593432e02645458d8a83186a246c63892c319c64d6c34290f9110e3f5c1018ca30fca1f9cba78c8312222a54bec97bb2c525e6c90c8b672e5248bcaa291d8a4b7496c83b8c831f925eec2cb81532976420cbb1943b1d3249f4cad99b7037e4732c18d8df1bbe245cc18820126b62474c618b531f76244454a946d243a635448793eb0b2204a491e93ad011658a44908cf71b8e2c6cca592c9122a2d9c6388c83268623bc96f935521fa423c7dd8a95123a630cc188ddf122251b448b8201243a164448793ad27d6371c0458129163658a448a8b6716a6635491e873332964d0c96f935521fa2e54b8089212586338c96490cf3146320c6388cf721f23fdc9ad87e70fca4a6c48e891511de1a143d58733210a22acaa6996b11da38bc7238ebb24da41747258e4f20ee4d04c3099cf331616da7fbcc35150654ec90c98031fed423e8a8908f11da2474c618b53152a635491e8b950e66652cc8a8c3526865c049618ce331462444487962916ce24543d590f9122e022cb84935b19462a0ca9d8f632432397ca2c8ff6a6ab320c9f58cf721f2247436198c316a6635491e92211bbe245cb848b9526b6328c48d9355306e4d9cadb8a83285a49027ddd8311bbe245c9ad891d1f76377c48b983104022474abc82730512) (q (ReplayFast.packedGroup 6 0x61246838d09210e4304aca83892a6e062cc985849923a23d45ca97531226243c81e994b122e5c24c618b5316122c6c90899fd1bbe307c7a4923d26865c04ca0891931b253d4045803727d624849618ce3040633dc39990f926b6328cc24922f33ce30d4b8c970d0f7a1b344559661092a135c32b9511301a42f2b14c91b18664d74c6f8c832c5256d45b39821248154ee6ef8919121e247447a8917011654eaba9c91d11ea245c9f597533066377c48c890f29f6080ca0298df1e315d4ec6f9752a1834d6c6838d092182519ca5a996d266e66f2787c9112cd63c3cc72575398e24fac49092c319c6247447a891719ee2e543998ddf183e243cc6c935b31862d4c65197532216022cb20891115261f04c6a9747247a1eb4809891d0e66442c48788f5122e022c48887c12e8e3c749f589210122023c93e8e0126b659046ef89192f0600dc86489151efe5bec8318fa11bc245548c38e97057a0554c46911ea02745049a19701284e404cb7388ef09ae30d47ef99611e1e65e4a5d90f72eb5404e6ef8c1f1232243cc6c891d11ea2e54c618b53122e022c54998d5247a2444541914126865c04a138b0727d62484048808f24fa4d6cb2092c319ee43e465196f532b62c6cca08c83240d5d4e6ef8c1f1232243cc6c891d11ea2e54c618b53122e5d4c9fc994b26865c04a138b1b18e24fac49092c32e1233dc87c8ca31506404c0198037160e4844cfe9941226658a44888a931906481a899c91d11ea2e54c618b53122e5d4c48793f932964d0cb808ddf183e5c2458d8b07242267f4ca098d9284e080c89990cf0af64fac49092c319c633dc87c935b122a2d9cc8699c530725aec9da95ef33ce6122ce2c91d11ea2e54c61890f122e4fe4ca5970916a62c6c583921133fa377c60f891931b25d4c9a1970121f2320cce25013923a26dc80950c9923a23d448b8ddf1232243cbc193eb12420244047927d1c024d6cb20808b22165b9c8649035225204a4bbd929707c259c4112943727ca3c02894c90f123a23d448b808b122223bc9ad873322161f04ba387ad09ae3f7c7878ddf2c825b9c61a9129219240d4c6189192f062d4c54998d5247a2a0c9f589210122023c93e90fd2586338c101970919ee2e5487c8c1f19462c6cca593432e0248bc9e998f325be2aa4a53971116ce025c07180e122065bec83499d8a0272a0c6ef8c1f1232243cc6c891d11ea2e54c618b53122e5d4c9fc994b26865c04a138203202644cc638857b27d624849618ce319ee1ccc87c935b19464abc78e87ad1b7a50d48c6918b2a5252b487e99bf2c52109448897af123a23d448b890f040644cc86793f90af64d6c44487332be24a6c886819b23995ebe61a97af122224749ad94590a4e1e74ca657afa45e656c90a98f311de04c40aa97af24fa460ca418f1b2b894abe541891d318623d4487891727f2652c58d8c712e124fac4908b951bbe24649ad8b53255e24545b3939f2d8667f495897d911565984a88963ead87377c48c891d11ea245c63892af273e54ec48793ad16ce2454b618a83183e63645ca98c316a65d4c9fc994b26865c04a1382032266433c58d857b26b622249f589212586338c67b873321f26504b2e891d11ea245c10c82271bbe307c48c890f31b22e54c618b532ea6652c9a19701284e15ec9ad888927d624849618ce3040633dc39990f919461f0405d93af32ee5d1c9f090fd09f20bcc17e9073202257c496c565d952a5974adb95f130724dfcc018f7730924174cf3945d2bde632ca1196bab37f243c48e88f51e3a4fe4ca5857b27d633dc49090f91bbe2454cdf8b67122a247447a8917121e080c899918b295a50d45418c1f123263645ca98c316a65d4c9a19701284e433c9fc92c319c64d6c9d6945324325974aca99412b6e6124c1c927733cd66fe48884d72b6e1e74cdf539f923a23d448793f9329624546ef935b11124fac4908cf70e6624449cf87c12e8e13e483995f12b6d4abeb618a831bbe307c48c890f31b2247447a8b9531862d4c48b975327f2652c9a19701284e080c809913318e215ec9ad888927d624849618ce319ee1ccc87c8ca32c524abc10f891115261f049d7974711de13e483991512be2246c61a90fd285248bc6838d09210e0e24a9b9435231a5164a2e97b4a853247439987c12e8e433cca5890f11ea245c1018b9526b6630c5a9995b285263cc0db815315562aa48d497af035a140c29696e128ba4e047b056c38af65b0c48e88f5122e243c1019133219e4fe42bd935b11121cccaf888ab2cc258fcc1c87e71c5e4ea47238ebb122241747279629267e3ddab61cddf183e246448798d9123a23d45ca98c316a65d4c9fc994b26865c04a138c7127d624849618ce319ee328c48d8c3521fa6584cbc94bb2d86377c48c891b21fa30d45418c1f121e636448e88f5172a630c5a989172ea64fe4ca593432e02509c101913318e24fac49092c319c633dc39990f926b6328cb1492af043e244454987c12e8e23b44778e2f09f241cc8a899c9245e656cc7991a92f5e6702b61c91516ce4ac49ae96c31ea65374afc92432d664d32adbd2c319c6328c60f8919121e636448e88f5172a630c5a9975326865c04a13891b186a6584cbc94bb21fa24545b392b126ba5b0c7a994dd2bf2490cb59934ca563630c5a992df12362a0c48b93f91636) (ReplayFast.packedGroup 6 0x1e7475890a31d7d63569ad96b121f2377c60f93eb123a593448884fd122e111c885890f23e6630c54993f930ca2d4cc6a923d24422e547a69427319e1044638993b19466504a6e8ee7081a338cbfa891304063e0cc0490772ad233dcafc97951242246439995e121fa2c6c58397091506320c9ae8eaf32fa5e94931993f21fe497aab4d68b2ad1633e48e98c316a6593454998d5247a48846ef8c1f122213f45ca8f4d27d6245c223910b121e47cc9fc9865284e2c6c48982031f065fd4541873321f2320c3e096b11946633c63899413276537477383a7239a53ccb15892119ee109448a99472a82679cb8b8e52b19f4fac48e964d122213f448b8447121e080cc678f82a7a301a420893eb122e111c10193d1268a3f64867891d2c9a244426b95270ab2237c0db91c1316a1cccc3a4fd9922a3f646c5809134215936487891d27d659347a188f5122d63b6a1398ed2461650663899412ebd5936b26890eb19f111c0a18145074e633ab26c91d27d6377c48c935b2d2a593488b891728da507c22382030116244c48a8f932fea38d410c8227018202fcad38d932a525e649f58ddf123209e41e9907104ba672abccc9212f32484cb3b55a7a22e245c9f584472b4e59340458f931bbe246405d8203282e017486e511791ea2472b26d64d172a23d448e564dac9a244c88b98c316362c1cb868a9532ca2a0c95b964d122665949f5935b0fbe3ec447a891c9f63245ca0f8447011624547d899b2a56f4adc9f58921064633dc87c8ddf183e5ac485d891d31862d4c58d8ef331ea4d0cb8098ed2c7a6364a1399e3222e4eb4651941f29fe24545b38c7133ce320cbaf96b3306e5374773971b2fe265f49b395e6b3671a6c457935b123a237c2ac99b32dc9593648e93eb11ea51b2cb2cb1b1bbe307cb5898c316a63bcc54a98f526865c04c76891931b2509c48d8c3521fa4d74cb299e32c9a4fac896946cac9b5ac46ef8c1f186a4d7448c891b21fa630c6518913160e445cb8697172c9a3d4ca6e8ee712262c1c6ef911731865c34b8b950b152a244c5838ddf222e630cb8697172d62307c61a935d1232246c87e964d27d62a0cc3b8323216623d448e50b3922e022c85958779bbe246417b891d3186104487c911727d6246c13a90fd186a4eb460f935b16a6328c4908cf5209e1f7c91f987719465acac3bd71b30ee48d41d98da904ae51e493195e92bfe320c9e6921b2c8e2d9c9b991e9244e5554940550b98e2542c47a891caa17328cb588ddf183e30d49ae8919123643f4b26950b21f24fac48b8447011651ccad38f9302860e6c10c82273342498c641925eb3436684cbe93eb088e377c48c82752d2a4d6c67a8cf720e2499c9f28e9d21cd5ac6b58949f123a4fac488891311ea51b2a4fc91d293e23d448b549fa7d6111c88b96b1152a24446ef891926b62474c618b53293e243c54182031e863b84045953d2b7a38d458d97d9203e658c5838e9b006e2d9ca62982125ea246ca9486cd21d14bd69f58ddf12324d6c97a892111be1f7c45296bea93f5ac454a891127d6630c5a98915293e2c1c7a2995b1dca2e52b58d3eb2d622474c618b53221613f448b8b95121e111cbf08efd21c95ac69f596b1121e66b4223939725565ac448799ad27d6111cc4c891516ce4eb49f58a8322c264aa955d2ab123a630c5498b53242a23d45ca5899921e4faca0f88f512394e5e48e93eb088e23d477e59ad9dca245ac95d8c3172a3bf4c9599ad15264e5c58d56b1ad62626448756b1ad621ccc48e56b1ad6244d44875899b1322454965808b20c16266c4c92cb121e022c8305899a46e4facc618b5332b6626448b84473296451c8a05237a46e2e5289ac08f122e23d448e56b192362474b58890f011623d448b56b1921e5ac489a8916a0c3245c47a891cad632a4cb5893eb0122418422392372776377c48c8275123a1f049ad98c316a64fcc54996b127d6024483084472776377c48c891d0f82630c5a992f512264854b7a994f2b9a541446f955aa7e74fcc86b87df2e8e63d478e8a8332b660bcc7988df270e5ba29f9d3eb088e080c6ef8919123a1f049ad98c316a6244c90a93f32dea22943ef95052e8e591c2ac88ef0cae56fc3d687a7253d5ac69f58447040648dc9dd8ddf1232630c5a9892125ea2c1c90a8f4527e62a0cb5853eb9bbe307c48e98c316a6243c47a93eb31b243e45ca892119ee4b0c671975312262c247a4923d2a762a4c7a293432e02509cc198c71240e5d6c48e87332a7624443e0920722165d1c3d387ad26b656346e097d511de3c3abadd75b32b6637c864575b994664eca5d99412eb657e4baf94dca40f243c48e88f52ea654ec54989111506481c5848f4512262e54c618b532d4e40ecb585207b1be60cc6388ddf183e247447a8b9531862d4cba98b091e9248f4a9d8a931e8a4d0cb809941121e6364a13891115064fac49092c319ee43e465193f91636320c9035833aea6244c9f5891d11ea377c48c983320a154ee48e9753122623d49f5953b2936371aa9dd53b1bbe307c48c890f31b2247447a8b9531862d4cba98b091e9248f4489903d32964d0cb8089172e122c6c90899fd29ea48849f589212586338c67b90f926b6328c6389941327652ecb148c712a76243c48e88f5122e022c6ef89192ea6244cbc1820327d624849ad90fd1db6))) (q (ReplayFast.packedGroup 4 0x3b9c87e8b1b2c9a2a4c5839735122615ec671891d0e6624443e098cf2e8e1eb43d396b127d6377c60f935b31862d4c651849525961b3445599f52e3221dc9bb998133ce51acb5997a519ee5a2c724945731fe4244a1250fd923630d487e935d1d5e668cbca9779160e244c58d964d12222a0c87c8c831526377c60f935b123a630c651968b1c921f7c8f1945724ce5414b9c93cd24c55de667b97792f4a498cc9f98fca09f248467a904f27a20b7c95e504fa6b6413c6518ddf183e5ac448e98c32c9a2a4cc3289191222243cc6c974d21fa63b4a5d923f16362c1cb9a89130af62d4c6389941325a50c2a93c91516ce195c965952711de61fc48d8c352cd643f49ae922b2f264fac6ef8919319e593448a92cb123609d448e89110f82135c7ef86572a4e243c10184470e665d1cc61840d0766619c6d48fbd2c8a61d4766854d0f0e4a9498b91c100c636d4c5a91ceaf27338cbc988df306a33dc6388eaf2f7652ec91f97a529ba650491b9700af272474b2689110f82633c48a84d71fbe23bc32b95270e665d1c3d687a726b63ef4b2298752f261534815874d0e9647044408e752271623615e988cb19f2474c67841120ee4facb26891109fa245c4878203088e3e0cc04910b23e6244c9fc97f50e661f049ad98d5186a1254b0f98390b82) (q (ReplayFast.packedGroup 3 0x4fac47a8916a7d7243c9f58ddf065e42ba6efd3eb088e377c60f89192c9a244448798d9123a1ccc3e098cf2e8e1eb454190f919062a4cb58935b31862d4c651952727d6111c48e87332c9a24443e098cf2e8e1ebc4878ddf31865b1448e93eb088e597c6ef89192c9a244448796950e661f04c6797470f5e4d6c1dc8037026636f4a94827521b249bc95a988cad8b5b1420698d11fce5b5482c974d12415b16b628ce327d6111c48793072e12633c5ca904f1bbe307c48c964d1222243cc6c93eb088e4c1cc618a9330ca509c5838ce316365c2454190f919065ac49ad8b5319461094c8791cd18e2650483b993b29ba) (ReplayFast.packedGroup 0 0x48e94b7123a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000a00000000080001000000000000000044000000024000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000a00000000080001000000000000000044000000024000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000a00000000080001000000000000000044000000024000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 86, 90, 156, 175, 213, 215, 235, 251] 0x800080000a00000000080001000000000000000044000000024000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
