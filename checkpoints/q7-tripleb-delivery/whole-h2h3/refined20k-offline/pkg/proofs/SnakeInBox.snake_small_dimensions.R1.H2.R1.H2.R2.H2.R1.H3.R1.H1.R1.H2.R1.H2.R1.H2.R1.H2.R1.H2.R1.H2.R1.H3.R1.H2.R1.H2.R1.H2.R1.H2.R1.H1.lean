import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427849) (leaf 0x109e0c416)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1418d2)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb8d6a236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122e3e272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x114621440)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe35bf37c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x148689510)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120810)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x134838)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12681c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a64d276)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf85e925a)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14b866)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb0d5a2b2)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14685c)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x103e00260)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdbdb024a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x126645274)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf3de0258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac668cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11762726c)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x145e84286)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf025c)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1626bd578)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd45a1246)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee62a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbbd702de)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124e42274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x11218f) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354668c5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x115623444)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcad8e240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e6027c)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xffdf825e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x168eca592)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdf5b736c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12c651278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12e8ac)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1616bb574)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x138840)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15069928c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd259d338)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140850)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x105603262)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x1736df2a0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14266)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdcdb224a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141e7c284)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xbfd782ee)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16228448889) (leaf 0x15e6b5294)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x144858)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d5254)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x10f18d) (leaf 0x148860)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x13a26c4681d) (leaf 0x152874)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10a60d418)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb9d6c236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a844)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x10d18f) (leaf 0x149862)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x114e22442)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc9d8c240)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13365f27c)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdedb624c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x143856)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13c8c8)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x160eba296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe95cb252)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14f69728c)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd1d9c244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x131832)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b284)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11d88a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b846)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf4de2258)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15deb4294)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c69128a)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xcdd94242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x146685286)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfc5f13e0)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb5d64234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11fe38270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e4da)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x132834)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbcd722e2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x125643484)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12c828)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15aeae292)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1368bc)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdfdb836e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x145683286)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xc4581300)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d653278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef25c)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11a804)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11de34270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14785e)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123816)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139e6c280)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x151872)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xdd5b324a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14267d284)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xf75e725a)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1378be)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe7dc8250)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x122814)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x1035ff260)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac578ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x147e88288)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc7d8830e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f8ae)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb7d68236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13be704de)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x10960b414)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x17a6ed2a4)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10a60d264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d673282)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb956b236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12363f272)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf05d9256)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114e2226a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x120890)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x132e5e27c)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfedf63ea)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e25c4781f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12689c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e4fa)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13c848)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xf8dea25a)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14b8e6)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1468dc)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd159b244)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x150870)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4d88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140e7a284)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x11d80a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x126e46274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf45e1258)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15d6b3294)) (leaf 0x2023fc7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11762744c)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14be9051e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcd593242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x145e84506)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb5563234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f637270)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x15369f28e)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbc5712e0)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x125643274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf25dd256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da394668c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x128820)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcb58f240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc3d802fe)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12ce52278)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfadee25c)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1388c0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeadce252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x150e9a28c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1408d0)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10de14426)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdcdb2362)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c4f6)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc05792f0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d82a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcf597242)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x14227c4e899) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1448d8)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f82e)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12163b272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b264)) (leaf 0x1aa34c62855)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x1528f4)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ae0e264)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba56d236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a8c4)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf15db256)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x11018f) (leaf 0x1498e2)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11562326a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xff5f73ec)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca29a)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4781f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdf5b724c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x144681286)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12e82c)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd1d9c336)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1318b2)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14167b4f4)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b8c6)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf55e3258)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15deb4566)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe6dc638a)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c691520)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xce595242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13666527e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12781e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x146685508)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc6d8623e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb6565234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x139842)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x10e18d) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xdb5af24a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x12c8a8)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15b6af292)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x116e2626c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1458da)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x121812)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x130830)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14e86c)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xc4d82302)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e635270)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a824)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1478de)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x123896)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13a66d280)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10e615428)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdd5b3364)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc157b2f4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x129e4c276)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf7de825a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15eeb656a)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac738e3)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x122894)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x16fed829e)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac5d8ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13e84c)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfe5f525e)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8569236)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12b826)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x141852)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c264)) (leaf 0x1ba3646a895)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe363fc812487171a9c352819c870716742e141ef83de1eca1bac9d513d50da62c083638c5a20a4313436189221eba1afc6130f690d765f181e317c90d6e33f831e86b30964408825486af2c3459041cd96f207345bd434f980a0d3a189c81306250d5628587ac86a71ebc1f387830a650d463d982f103dd0cc61988c0e869f0cc4606434d8dba1b6c3e2434b8da61eda1a3c46703410cd63d482f102450cce32187c4866330240f48c0a865f17e419743278cc20c9a197c5f7033904a609487a881db03b408c81a0865b16143db432b821a0682194c7a7106e12a2193c66d0cee1ed41078256861f125c3d341b3861e1ee20d6c1b3035a066a032c06507661ed20aec62302ba18a2191c5810c450c7e315884f0c51048e09187a8863b10243d243078cf219f43e2430386561dbc3d642ff8c660bfa180c26f04ae086610c821b03350bfe31b81a085f710343d240b7816e02e40cf42f58ae61b7c35a42f38bc217940ce42ed863a13d2108c7b10f4a0bb413b819b030e074a106c211041a066a176c7a504ee018405042eb8f4a09dc03280a0842b085c10a819a85d307dc0fe819e859f30ac61d428d851a2a0a166c28d15010b2e1468a7e85930a3453e42c7851a29ea100c20113310b161008996858708044ca42c18402264a15fc20113210886110898a857b08844c442bb8442261a15cc22113090ade1108982845308a44b642b5845225aa159c22912d10ac61148966855f08a44b242ad80162572155c24d120d0aa61268904854f093448142a5849a2402151c22511c9090e12188d4853b090c4694245848a231a127c2451189082645b824f041222a214dc24f11490a663d18382852f1e7c1ba429584ce095a149c44b089a1f12148c5710dbe1ada038c07103350a3e54a8585152d0a3653b800114f10a2628785110a2614540d085d50bb21f1208fc11f0f5109b639687a900921eca132c06100b9091e46e88df04630ec43d5422992c2069c4b1422192fe2604072c0e508f61eda072c7a901ca1eb423e87b6840725bc3fb8970840326340d5898e83eb0fa43d740c9929a252c49087f3124502ae05589368017002c4a3893703e6002c125824d128e032447b89071232002c1268225128e03244a4892f126224844918915120a099447a41f392161fc448640c9926e23b43f388ee801709b4064824d1212092c47d824711d6090c46d820103ea080c110822903e6002c61c8c3710d5002e005887883e707cc443422984522242110c221113d080e10188ae83eb07d445f420184622332064c24d049608941218245123a247c486890711ee23e447788e711aa231c14482090402229c45488a3112e032444a4289916e107c459426d849a092c1128933126a248449182511232241c47c826591ca23743f288de84a3248c490890b0fda2432127c24f1126068c44a424f8402225a126c8fd035223fa125c225048e23a2112c24b049a08941048201117222ec45988a71152228c44b80c11129093612288c88497090c46b4247848e091411888ca848f090c46c42459182000c4614243919e0694468423183ea089445e41f5840607d445642038442080c44e4221845208844474229845208c461b8c3510d108c60058876845307cc442422583ea082445541f5840607d444d42038442080c44642218442089461a8c3310cd08960058874844307cc441420983ea080444c41f5840607d44454203840608246198c3110c908260058872840707cc440420183ea22241008203185e30b44304203801621ba100c1f310f907d60fa8201186230bc4314201801621c20fac87f03e71e8443d400b8f3a21b2004c0091042002a0f6c009103e002a0f4c009103a002a0f1c0091036002a0e6c009102e002a003c009100e002a002c0050faa001a0d5c0050fa6001a0d4c0050fa2001a001c0050f9e001a000c0010f9a000a0d3c0010f96000a0d2c0010f92000a0d1c0010f8e000a0d0c7a30f3e1f020cfc7a10f3a1efa0cec79f0f461ef20cdc79d0f421eea0ccc00b0f3600220cbc00b0f3200220c9c00b0f2e00220c8c7930015063e3c6800a83071dcc005417f8d0e002a0bec685001505ce2ca800682cf164c00341638b1e001a0aec589000d054e2ae800a829b123400341498916001a08ec489000d04662438006822f1214003410f8906001a086c3d5000d03b61e9800681d70f4400340e9879e001a073c3cb000d038e1cd800681c30e6400340df872e001a06dc393000d035e1c8800681ab0e3c00340d1871a001a067c38b000d03361b1800281970d8400140c986be000a060c35d000502f6003835b000902ee0038359000902ce0038357000902c60038355000902be0038353000902b60038351000902a6001834f0001026e001834d00010266001834b0001025e1a3800880fb0694002407b8342001203cc19b000901de0cc800480eb05fc000407382fa0002038c0d1000101be066800080db01f4002405b80f6001202cc0790009015e03b800480ab01d4002405180e60012027c06f000901360368004807f01440024025809a0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xaae1558c28859f0b3c1cc8459183d0e661558c2686bb0d745f0845d17ad0d761ae8bea872f0e5c5ef845d17a90e5e1ae8be8859b0b3422f8b76859b07345c142cb8596117c5ba42cb839a2e02164c2c908be2dc2164c1cd16f90b0e16182c9051e2a82164c463155d0b0e2308abc85830b04161828f153d0b0e2318aac8583118455d42bb85760b041478a9c8583118c55542bb88c22ae215cc2b905760a3c54d42bb88c62aa215cc461156d0a3614682b9090a299a15cc46f14e90ac616682b1090a2992158c46f14e50a9616582a5090a298a152c46f14e10a76164829d090a298214ec46f14dd0a6e14d82c3010a25dc15d429b88ae2682127c24f05820ae41588974849f115c4cf4247854a1154123829d049e0a6c23c436f88da1eaa0d3c36f006e1e9207dcb6304e22d82069c1a701f60374069434984d612e203fc6830c96096a02ec1a500fe01ac02e42ef8db61b741cc839680130bbc0048283067a0d22203c7a5080e209c17d430b86161ee218ac3150f71142628487ac8a0b14143d644f989f21eaa27bc4f70f5513f627e87aa8a0f141c3d645038a061eb22b0c0070ac1089e11387b48acf00042b3459383c61cc22c8c6cf0f6d163e36b87b68b1b1b443db41e983d21dd22c5c0050b31162636687b6868b1b543db41ed83da0d12052c0a50f49101620287a48807100c3d24587880e1e92299c5330f5d161630687b488ff03943d1847e830300040c045838c1e1ed22b2c5cb0f61158e2e487b08abf069c069422b84561ed2117c22f0f6908b611687b4891f06ac247455d834a017204fc09f0f49028605087a48147028c3d240a7814e1e920e9c1d30f61156e0d18026824b04943d441d183a21ec2090c1210f51046e08d87a6822b04543d340538006014a088c1110f4d05660ac87ac82b7056c3d6417b800e05ea0edc1db0f6107660ec87b083ab07543d844a989521e9a2abc5c10f6115362e187b08a7f07b43c8452d8b8e1ec20f5c1eb0f6514ae39d87b889eb1cfc3dc44f380121e521cec7370f710dce27a87aa861b1d043dc42b38e7a1ee2153c7390f71091618687b883e706941ce403980120d2201bc039006e1ec41b987a6810b0acc042895512ae25344a580c903e602144aa894b088625320f9c7a5017e24dc49d8927048a242c045890c810b13cc153893703e60a9c49b852b09e602141228929121e0a9422a8247053a093c23c829b11421f6c451452b854e24dc27987a51246249c042824483e7248449381f304890216485808512190e3e59c838f1675071e3d7883b0a65044e08987a6837f06fc0e3819a8a4f023c046819a8a471e9429d83af0639146e139865b04b1142e3d480fb01ba047a280c7a901b204b409444b7939e12dc4e8447988f222d2153c2a7127d116e22d8bfe89f7116c5fe44f3854e2502123c24711c1115622a88f0897b04d425e87a889e31ec4019803f03a913563da85750cde182a25dc5c50f61129e25387b689731ed413782730f6215d430944a797b21cbc5ed449995d207fc575448d9442145c511448b967218e459d44898f62074c03d81d4890f00140cf448594ba094452d4483945e28c45108a23142a2014506447d8a021eb223dc2550fd6097a0ebc1d70f6110463d280a10fd2027a1fbc7b103b61f640eb437784320c5a093c1270f510ab631a86310f890aa6131828104bd0a8e17880f305b10a1e3c4837684a3155c3d7424d850a0a1c125c3c7085908a63d880db01c61702112c23b0c721ed20f8c1f10f65088625184a50339082e3d584fd106213e2101c46509e908062f685e9033902ae574820b15d5002e101847b04020884121897d04520aa4151800b044a092c126895d1296257c485825101562434485894d1296237446f809107ee1e92055c8e511f202ac486894d082223ba055c90711ea241448d892f0156250a151c2a3122a0ab4064892a85530ab406482a9125e2514005895e88f7115c4d24203937226dc23d89a7040626a223dc24312f20af416282b588ae268a121c2b508f60a9c4a28243055224c223dc95b054e24fc49b8959129a1fd44a542a7848624b44958251048b0824488424384120a8c48b4209854e11ec23e8243048a11e4104447d848e238a23dc45511e511e63d9847911660e0445844798f5222cc02588b088df29a40038a6a88c72a8c0028aa488c31ecc55881c51565117e5b6868316dd117622e8bd10e4a2f3a22ec7b108ba2f3c3938bd088bb1e9c5e782e717a1116e5fd83d517f1116660d81ed18390aae611800918490aa6151891b0556115412588f685470aa422c82470545116622a88f4848f23743d588df048e01943d244579336129c3d7428f851e1eda0abc1570f59115647683c911dd11363dc874709961cfa225c66b0cca1f1221cc3d50e660c521edc4fb0f550f661ec83db0339108635b884d0d71107e30487b4881b288451185270f55057e0af87ac86230c443dc440b87e2154c21644098f721d7c351873687d31a6c34e819c87af12643d743d58ea61eaa1e9c43101ce0f4621e81a0879f102c3d243cd806a1e9a1e5c2a1053e066a1d9c5d30bba06821d8c7b50c1e213430840e78862039c216439b8c161ed21ccc45b08ba1f121cbc6e10dba1b6c36f81a108aa115c3e2439597661b8c5da43938ebe1eda1c8c59b03390e3e32386410341)) (q (ReplayFast.packedGroup 6 0x110e4a6844312951f2e5dd8bbd072a2e8c5d346ef97661bbc5da47c9848e0b3c10a837504ca12dc4de47c783f207ec3e147c189322b7455f8ac88f7f2bcc57a8499157e16523dec33109f60d3c3d047bb8a06210423e407f8d0601fc12f8087039106f612f872f037a15e23cfc3410f721e043d746e38dc61eda3cac7190e21172e2b786b280170b3c2e5879513761dbc3cf800a8f2b0a6c005476f8f1e269a3abcb850d522e1a167c96f06de25c2123c757048e069c16747578f4e1d5c12387950f4a0dc416747578f620b3c01d824684fb1d5c3b787b081f72d8c5b087a301f609f43d847a384f21e923d0cc1905551e7e12180848f3b0fb41e081f28de32b5456e46ef8de21bbc0d040bf8ec21a8c3a14045929a02fc4a54029808a00a42ad46bf8866034421641738f62068435f857102e61592339c7a5087a0dac33986ff904a161a33bc43f08821f12339c6ff0f490ca63d3872308d60ca208cc373023213e213cc6730cee09e43d846738ce61ed2223c447088a1f12295c6910a551e6e1e3850c8f3308140cf405f80ce017a127cba7176d04e64e7813913a1082625b89bd08b9032610480c9049d1e5e03186468f2b0b3c01b82468f272bcc3c8cac915b91e3e4e7813513a11e365ca8ba68f170ad4162478993ee27fa3bac507021e11f23b9c35f01d60e6a3b8c1c3037a066a3b7ca850aee2a1a13ecb6104fa2d8a3b4ca210a42288a3aec50f0eb91d9623486e10d611b2e3d685110d95031e4a6894b018a031c0cf475d8a2a1f123adcb31168d017e02f855c8eaf2a140c58a868eab011c3454195832a06023a9c0db019e10ba3a0c26b04ad1cfe232819c8e7b2eac5dd473b850a11ea39cc225033d1cde2e2845f066213ec15a834f05891cce23584a88e63144c0d0472f84b6203c12b4629898212a225dc4bb109214b2195c3c70c52057419584328e4f0eb430a471f874607ca08ec6b3023a1aea284c14d022e142238ac437105210c2383c7b10e321c162ba80df8a9a037c2b246ff86d610f41e746f78e321a3c36946f388760ef421946eb8f6a15d43a8839a8dcb0f0c0f940ed887a03b236bc7ad08ee0f1c3b5847c8dab1e9421d83a906391b4e34f86be87770eec3d644d58f6a1d4426a4579810e02240cd418b8af2062c3da46d18cb2198c1a646cf80b2015405346cd8f620b7c01a81d282b305643fc815a8d9711cc28446c98e2a1c42362c7a5005e031c05146c18f4e12243238114892b1f141a6871f0d6d124e24a849303391aa635487b68abf03bc2af46bf8d761ae42b886ad88d20682355c6570cbe0d3234ac6930d2a0672353c56d0acd0f5e07983d70f4d0eee1dd85130d430d5441a85068d3f1b7c37081a0846308c43d2469784a214ca1c6c7a9071a048a0bbc1b7011200aa0b8c17102ee1f0a346c18703011a2e014808901e2156a344c30b0d0f050409f819a8d0b152c29a85328cfb05bc299411381ba157a088c1110ffa044a323c12d0262067a015c02b01fa156a321c3eb03e509f613e866f0f6907260e481cb0335174e24887ae8b93174c0ff87b085932e245b282c88b872cfc5a845c1962a2cba2cccb151651165e5778b048b2b2b1456c446f958a2b7a230c46f08c113165138a3a8973289c5204485857e2842240c9fb142111e64fd8a1684cb09944f542af855e271a236c9ad138d118e15789c088bb26b44e042c78572170c5a042b9853a1704595429d853a166458b429d851e165c583428f851e1214578428f851e118c56d428f851e0a7415c82c715190a3e1478ac6853b116c14e859514a5116e22c84b91479116622b84791451115e15f846d14250afe15f845d13f90afe132845913d9099610a845713ad085615782bf138500460d28011042a0992157c2b7055e26ba013c00f001a068c02281ad004d11563b88480870f1e2c1c343998f121312104c2090b91093e104893b049e11544a942b784120adc1cc893c86bb0d7422d45c58b8a116a31ccbb1178118ce5d78bc08c5b2ec45df462b975e2efa310cb8f173d184e5c78b9c8c232d74166460f966e2d32306cb351699182e59b8b4a8c132cd45a54607961a2c8a302cae515f518065738afc8bdf0b0c568428d948e0a322f5ca49051917a650f8a328bbb287451945d9943e28d22eac9f3140d002e00589e28b97002c4f045c992760ada104c5c90412244a2e4c90f12510aae60982aa858b304415542bd9826305a15acc11182d021604289ca853702144e4400b810a002c4e64243853626c2042c5c9056a0b1415e8085048625ea2e4c29b1369171e14d89b2855730541554331980e0cc222dcbf508b513ee5f884fa86bb2f341ae45c597960d721cbcbc9072d117e5e38396859b2dac16642cb96d20b2a0e6cb67039a117c5b941cd839a2dfa2e1cb270b832c4c2cccb030b2f2bb4242cad708c70a3c56142c395260b0a160ca9105810aee54782ba88c32a2c15c428f858e11842318a89051e2a62231c463154d11862308ab4851b296414642b194ae0ac2152ca55054911be528829c858f1654163846f149e121452f446f88de29b22caca390973289423cca0f08db27e422ec9e908b3274c22bc9bf057f0abc4d542b792a2093a157c45508ae0afc15b8973129e0aba22bc4571339115649c8399921e2492123c8a3048d0b3e450824685570b3c15584591841) (q (ReplayFast.packedGroup 6 0x159a43ac21d04a90ade330827904bd011643982b7008921ce485808b1219218e5008a1510c5134e26987ae90e309e418e486f8a862b82436c7b50cda0ebc20f484f84d6020c12d462f8b3a168c0ce46198e321aea30bc4cd099e067215bc443056d0d2e1e3862e868b0bfc30b86190d7d03e61a5884f068903de07c80f704311b5e3d685590dad071e3d7853b038d21ae1528a2b147d20ee4088b9485630eb40d04057844e015c11741cd8fa60734167827d048e0b1c5ab42a58fa60a92146c7d30bb2286c1468a2f0bde290c30282b106ae150c3048ae101f62bdc3158b0b10761842230c7d308c121a63e982b08bd71f4c2f548678fa60a32147c7d3051d21961ef86610ca9216e23483d08e4b1c9442d87b083ff07fc0ea4797811e010c2ad4789845e08ac0c487968c070c6418d813283db0c6c0f645ff8f721e0c2f9839c85ab28bc241848d0f1103ae07586030bfe037a0d9c31105aa06ca290c5210f5513064e784c113a11da63b487aa90c728b44fa848085c30b8439287b090b31edc2c488590b2121862ac84770a191e661ca8bb681572ba457580ab0f31132e57483b315d502fe26580be90b70b9c38d87a68fa729340b78a4a810b1f4c04288011389021604289dc9003273c4e889bd100226ea17cc2f90f6521561078740909b1ac442c86b28893112422781a0804b009408d484b878e1afa424c063013e016c11644118f4a09dc01a84108d6b1ad442586b889a7134c3d543eb87d60fbc0ce48478f66012414281ea826704cc09787c2874b0e940f948418c46214c31246518ca2071412b483b963a2eec5988bab168e20843f24827935211b43d389d913b61e3c4dd845c84e309c43d84805835e201240ec54f07ba10ca31ec48b16850cce31e8332903309b408f480584ce097a310cbb7072d17a63a581e88bb317a42ec8a211446286450688051415184e3a386b28bb72ba457584990bb61ec2166c2cd0c410aee1668612854b0a9415d429b853627723e9c08513bd18863e986208fab1f4c5cd42c3839a2cfc5ab42c1858209f41618ad28a8f0b04567454385822b320e6c1cd0fa90b2e5ad82ca85f31edc39682f90f5105be2a187ab0a8e05bc3d245438f4e150c3d5480f815e20722bec57d101d202e054880a8d0b19b44134643815220622c1c0af0b0500a604080288a570f742a5843f086106ee34287ae8057133c1d38642802306ec015400d801a0042051c5f501450ede29587b4874313241d083b703e512ee25d87b09073133c1da83a10c8511b62e3846c8fe313243f847bb8f761eb241bc5a70b4a0672186c75f061920d62ba87190a990ace3a482b290671d8c1594827875e209a417c3cb0301209e2ba87510c2920962ba87b083731ee42f1875f037120865ac82ca903f0b940f6481d8d3e11a435a481b8f6e1b7c2bf858c9033026c2f0858110151d3e3a7853e8fe30e9c3f841f5850a0982045c08b03ea1e9207dc0fb0c25205e2cf87b08703085413283750f1e26ea120c24109161ed2025c04b07021ea2409cb4310231f545aa81cc8f970d3421046e78dce2ed20acc1590f59090659c82411675007600f801d018e110c3d247a183161ada31ccb91172a2eb431c85c506621e841a784fb0f96117a407c6950ad2159a405c3e9101315bc2b3420795d62ba410387b28b87170c16445a18b4a08821c8c5a10721201e32e86548ff7141c419850487c70f8c1d184c90fe1029605287a48ff311ac38d86b2838b07143d9407d80fa067a3fbc7ad141612343faca15145501163d2892300891fce2f885f503391fc62fa83c503e5120e5188483141628523f6c69f06891fae510852114451fa63d881d710120752278c48909e2067a3f3cb4717762d645d582cb0fcb1f4c5cc472185e2047a2bbc53d0e4214fa1fac3f507e606720c5c18b0aee1ec223ec54f08f90d460248350846314ec1d7840480cb0194118474389a21d243a147e38b02159a3efc7470e851f6e3d882770d991a9e2cd86a68c4f15fc31343ed8d221d7c3a141678d221d7c1978742827b1ec401a82e303a5037e2b280df02ce0682051c3ed0dc901460508051014504ee4e789d1027604f40cf43d188760f423abc7b10312076a025c04b0f65011606482b7008a24da39bc6690cea1f12253c4a7175a18e43e5873684870b3c4de87a90f4e26a43c78243138a2762308c4a70e6d03ee07d861085931d5c07d82c8839b03ec0e645c7859e171a230c27d08c10aee13e82ba88b30b3c123845914810b0613e82c08bdf09f42f7429b859e0a6a3ecc2cf04850abe12382cf055d02161678084853b091c13e82cf053a2ca2242c2cf048e121222bc2cf048e115a15cc24704fa0b3c15c428f848e0b3c13e828f1609118e12382cf08c5116e167824708b51f5e12382cf08b228ea132c2cf048e099210ac2cf048e085215bc2cf048e0ada064c2cf048e032215fc2cf048e0afc50b45d5801617522e2c4a70b890d76253835c872f129c1cb445f894e117a310c7570c41184e3ab8612859703ec16542cd81f62d7c16647d58eae2e2a3e9c75717191f461f083e503391f3e24189f513fd1d1638987170f89160e058837d07a5148629285210341029605387d7014914ae2c288490b0506e63a2852a80631ec40fe803103b1019603287aa836b06d40dc819a8f9b1ee426c87630739) (ReplayFast.packedGroup 6 0x219e43382c08bdf17ac2f7433190ce17ba15ec33105790ad619882b48c0f225430348bf912a2c7a44cc89516390a6e14d8898810b021444c4869948a21a244bc9db112d0f661ec87a480fb01f43d7488991b21eba019c0330f61203e059880e9017026c405474f8a8a1d3a3e9c8e10f5d17b62f688be8533236c3d742298fa61ed207cc8890f49036e07c87b68173036c114403d80960a62017c02f017204c401e805288c3239c23048cf871623a2427c20f109d11d623a847c818f25344a588cf018d23ee107826b0e5d23e62a788da88fb1eb41e3847c830306340c0420384061eaa0dac13f028206d247bc54f0d7d23d607880ef03351f5e3eb846091832d1c59688c08fd306bc13787e9102a21ea321c64304411cc639887a48e9f19c43a747dd97762fbc3ee48f3946e2282398c73103ad237e10788a690c7237c43148f196861e2e5928b2c8b170bfc34f858b03411166058878a852b083c14a42a588b20a92118c2310f4922d638c85750d65214659888b48ac7158c428855691272c6c5928b2c8a3b2c9459844fb8cfe224a1e9c3d109f60f4a206ca211446103428e46278ed6023c17f862691df1824476cb3101f62d1c475c82101032e843db8b91072a0202474c62f0ad60672342c2ff0d090dd61ba847891cf27d43eb48e5841e201225ec65d07be12f2471c8c90b81162e2bf85730b1511de3d6876b078e156423b87ba8487090c44b4827904e225a44dcaf511350fa638c84a3094a18bc1f448e187ba153c03e48df91a228aa147c7a9137a1e3c14748a784ce09721ecc3d107b20f3a3c9c793114d07764a6894b03ba031a0e8c7b1006a09fc17281d091bb152c46d47078ea21c1a46dc83f0a65236641f807c91af0eec36581a091ab06ac05548d38cee2222468c48d1419233e00284488f7f2884511816582ca1efa356c6ad084105a65108a230fd605a40b28486919b2884511816902ca0ba2465c7d51755232656087b10f662b5424c8596905320a420248bb93521e9c3d489bd0f1e22ea463cadd11790fa61f488b88f3b0dd43ce48c5948621a203ec4c70a7614ca01fc03f00f9230e4ec889683a307440e9475783ee1d5a460c82116861f944088638917f0e9c26448bd95e6226a04ec09d016907760d5844883a307740e8429385261a7a45dc45d06e91e76500828c899313243ce48b9907e1c4245bc83f0f29123e23986e108d2144424748b5968e22ce07d88210101228e57b8609112a03ec58e862b1662228a458c375140122be3238128915b0dd424045d795d22bac2ed85d70f8922ae5658adc91532bcc453c89b16312296574820515d51a06340889a91471f9c30848a1947e0a9244fc9210f4a24dc22184848fbb117c3de46e38dc61ec23cac68f0f291cf63c9889a8dc7076c3ee81d888b7116c23040818c561f9439e861080872ecc3718bb48023010c0408010913b1d4437b4749870e0de205fc749017d224e32d859f0ca9135610c8254869315843e240eb84de1c643a884d506920e9c31780ea911b0674015c3c30055221e2ba87190ea21aca441c499157d1d0e35187810ebe1d0a2cbc5950b2d15ae2b587e2876f18dc1db45178ae61af2262c461098a0d3e510851714450b265d08b9705922e9c5de834e86c715fc1b1451d8a3a1f1226bc575083d0e9626b83a490e71d643e24841892e1eba414c0db0639080e3a882028f272b543d987b1158212643c947078e0e1bda1d2c3c507491f4e1d788928f7f145c0cf468195aa1ecc5658add0f7d13ce34084f28c432eec5d386210f791e662b988828f170f442c1837d09f720a421b44bd906e19fc32a438188e606821a7c39706ba13ec198834f0f150b3e1e3876b10810b263db8ba1174e1e62163c4fb069d09f625e85928427221c4398380839b084c44388730399091e1098873110e1f4c164827d048e0b3c1638b50851b084c446828c8c73223431c44a7911a129a3e4c88710e61f22308c88d0c21165e109859688b321cc44384588c0f084c303435784260d5a157c873055d0a761098873110e1f4c14e448590e6221c242445790e6221c22b42b98426221c43987d30571118e439846288b721cc443845a8faf21cc44387d684cb21cc4438264842b21cc10a40c990e603221bac88706e90afe4438873057d175644385d48017221c00589f314110cc64468330869f22341a7489b84262c2244cc88713e1225e44389ee912b084c5854731912a1ec439881da912b19b41b88404912719b437543158f720c54401824490ff0f741e8840e8fdf095c3f7825e8e6309e443f44718f6e11c437080f8811f14443984027805a023c01348918a4e0952366c7b104de1b32147c887042621cc56a828e8f7b22341ae87bc911f001c3e1461388ca184a25cc4b90549203640681d0911b1edc600876d1805084e57f821315fe179c58042138f6a084c58044839436120a1a8c3510f65222e3dc87810d4613d2444c31d10460bea28bc51702d21eb2114c7b10452038c42885628943128407a87a8910f279426989e68f9f1eb45068a190f9d172657485c915d520ee5d38b4310751fa6137887885cf0b9c4414033806607f43f448858fca2eaa441c6df0d75220632e8614834f1314230403b834e00ec3d3487f8076101243eca2102ca288a43dc2850106096243cc2850106097243bc19d0fe6)))) (q (q (ReplayFast.packedGroup 6 0xa6c4e780850fb226a44d387ff13a1130e3d487a7026a130a14bc7b100760a5a012c0250f4d037e13780de81d703ac3da439f8b420e7a284c5090f510a9615287aa8ff706bc4a044bd8bbe12f2132c26510c51d56132895a8e87231c3d742c5817a0b1239ac08b11f10c2e3dc820f067e0c2a03ac0750f4906360c687b28133026411046c992921ea21aac6930b85045e08b83548c4306c449345e585be247213dc27b10550d7e1af87b48ad717842b544f58bc61d0a189c7b906260c2a153c7b909ea215c15342178ff61eb202ec21700b9070e0e18754874b17941d2402b8bca00aa30fc61f16710c3618687b8826f0cfc0db855c8037006c00b8136873f129411084a3040220220abc2510a9e055a03ac43f122101c639486c880a30144323402380ea008c0384273873e09ca088c1110f4d10e626983d50e6a0912181c3030871138624b87ae868f06ac1c742058e360d1a0f8c7b3038a249c40b418d840a06340f844df97221882134c4e109be03e2131c26904c604ca39cc18b044d187e59d82410e711316120860901f618ac5a388210fca2eac5dd835d056a0b1c1cb8bb7174e2e544088b43165a2c642628680867b0cf4141825e8c37186c30f84348c432e54310497781e61e9a310c7b717420e5431049758082048a4b9c6730341208e411852c804b191c0cf8025024513ee2ef84fa923324643d74933850a24ca284c38d024e01042844971831608b24b7c4af12db1ff4090485d8a76161c18e836b07521a7a3e6c26b10f108be38d87190f4e00d43d842098412209a01fc057007e08ba26cc7b90f0617cc26c885d0f9920be417819a80bb018402e496b924a1eba4b4c7ad0eba131c35049679666183c07d862b0b8a0aac163845f12cb2eec5d587e51042258e3c58b4892c30f543a38314838f1ebc1ee81c6893f127c3d7495f8c7e19143e245c38ada1f8a123c29d0b86091c4aec48b1621256e43188a08fbf13443ef49598cfe0c8a398c3f70e61255e03180a492ab018405249538e8e17cc1f6493b8f5e14d42a485328f7705ac0bd4125824a03941c687ad0a9e1eea467c7a901e60bc44a445cf8f520bc4024893a8513233c2e7828881871e9403182750186027a104c5c70f5226f44e282088cdf27fc3e78a1b05a9096e341867f04b509c633782708d831e9c3d287b1006a01443604863808a171c4e288c314020afc43187aa92a32eec4a7c45f077123be5c888ee8f7b09ac0fa41f3899e07ca1d5c66d0755037e337826b01bd0a9622b82a48f4728343eb4381870214321dcc35d0f7a0b1c49282b484e70ee40f9413b84e61e8a09cc49701ea1e9a09bc9cf13a204ec3d384b70f5204e409b45ff8f721d7c2ff4949826201041c649478d060a14379480b8c5e202c0ce48cf8eba174414443c184f21fba19cc2f3119d07ae26387ad06720c941e0407983de01e40f544af84a212ba4a2c2191121119e38d868f08cd250e1ab8608928309bc10c81f486571afc195450981b2067a1aac14d06aa142249fc57904ad119e23386e1084124f61b78112927705d428546cd8d261b32228c94d08a2252a382c7050f61211e196884686c70bfc1b181a09273039406d43478d3e1ae43cc834681cf10c40738292926b175c45e4833886a20b421744d98f7213644194137826e067a499c52704b90ace3dc84d1056505860b087c68fe30fcc3f8488d85e62232257c0e5095e047a104c209108b1dbc46145038a06141442287ac8dcf1b9c5d9473b83821cea03dc785106e195203bc07700f607c2498c33f00e60c0615083008c470f0c31148e99662231447442938db61b74149492f80960124216492d8ea2241a111c32d03e1087e111821f048924ae4ff89298fea2282493c2df0545082623688c30412225a125c54f04952246142889082ef011c0bb43018af20c02482c9f513fe24143d5492586821e043dc491f945621a248ec7250d1e22e248dc0450fa6248a23ac7ad0ed611d2474c54311d10b160578469058908c63d283e5046124661ee88888d431a843d649179042122c5a3486d90a621b248acaf70c0d20960d3848d0f5516fe2df87108a9b20942a648d184de1fba463c7d11111214605581a909951fde4ff87f6857b1ecc56a8499118d0aae15e82aa89f71e141f884fa8ee70ebc3d244b98c1221421e0c4d309a20c2a08cc1190f550ede1e0842c86bf1d441af42a589722344152435f875a0eda06fc77301be0d7a22cc0af08b1244e5a182ca922314dc18e41f5810607d2487c7590bd124362a38ae0888b11140d0490b968a0b2a46ac8d5099501760a0805c82330ebc29d8118905705b40f647278c6e1c9a0bec17d08591c761a687c50e3a1ada1aac82b06a9242629381f487570eac31b861491df22fc30388ee91d703ec4754907833a1a5423286b2920b11e443146cd8ade1f8a27fc7b1036e1b32162c4c7011e13fa15ac2b50589240e3fb88a092032534224894a84631e943368367046123fe345830091fb032422e48e995c2239e57b889891c32c942cc455d841e099c3f7406b80d615720f2c7b1035e239413381e484071eac266820291b70b2c16648d9957e2252378c6f111792256237889b15aa1652424c59511350e961f083a4907720ec5db41e583ca1b8a3c4c7b504ee1e222f5c7a510921ed22bec09b015215f2160c5eb0581) (ReplayFast.packedGroup 6 0x22ee06485c6898328145008482890f1eb4505848d131d006e1a7801b0982121a451c3c70ed6218244dc00b140a176216aca0514320b52226c7b90d5211343db4883849a096243cc7af104b153c48c47fd94161eb400585dd0bb212344fb8a028f47125c4bb445788ae1e8a229c94d08a6252a136c1c110f5048613682f90f5204843fe881885171ea412880e512dd05e60d788de807305e414580388f4720943d14877838a1f343d945638ac61ec23efc32f0fbd18f62e0863c90cb12943d7483587d623da26bc75109ad0da62f08368903f062c2ba84fe8fdb1d442c647d7834e1f5c3b4897c8e672c442e088c68e431e942bc895488071ec41b580b908050eee3d684c70a9e0eea37fc7ed0f6d0eae17983aa8b2b226c56a85948d8309bc0fa427f84fe05b440f434b8ed60d2a2c9c6db0b2501fe09d866d00fe1e92253c56d033908e65c88b950c7224942534233847208cc099454180920cd21e7c6ff079d148602e83ca85c30b8416f87a70a821cca05ec0bd0a410ace3dc85e30565047e4b6811e8c472b543d981450c0a220c2a144df8fca254217ec7850cfe167c43284a30c45056e5d0862b09bd01b602b805505fa056a02ac06d00aa08b2348c8350f61192613781af10f5180624e87ae896f1ea44dd84b70b95156633788c487071c642b6838289ab04ec397440181e61c8206cc0d90f510e962c08876868f0d1c30f430992fe2ce213ac6910fbd05163008ad515c1005600a89370192209c18488bb093a1eba04ec9f50cdd00a6142808304e9005600a8923008a209c18488bb093a1eba00ac7b3013a090c18488bb008a248401487af002a1ea43d38145013a090c18488bb008a248401487af0a9e0f743d484d3053210041d287a70002070c36043a5814608820a2c1c30c920864009800104221ed41d28220813b00a42ac89190f5500a63d788a300521ebc1ee87ab0a76134c2a9829880531eb43d3824311761ecc269813f0f561ea4022892101ea28dc45089f513fe05140ba87af09aa01240148649000202744bd8220813b08640418285013a21e2451c309093a090a22ec04508b9135609f81410ee10b1629d83af0ea20b1200ac00f002a192213ac7710386135211ac7b500c608d413a822c90bf150c3028ae106ae228a23ac4750fe5089e04a8226900f15c436f898a8feb28344fa8a3712551b0632487af093a090a324c64911e51a4e2ef88068c931a1c32445cb938a230a1dbc3eb076e06722c8c26f127d052e51b88c4828b052c0a28a0d14421fd2184c905146e22820c7cbef06122fb20c1c18f02fe060c3e242118ee21f32078c7a70d8203bc07882108b1b1a4c2e5425584aa1a0c167451f8f6e163442f85908a331ebc2a78298829b11a40a6851f0a321d1435c45698af615a443b498f943228ba117c719045d25961e5862085ef070417b488f879607c2406c65d100b0ebc20747618eda235a1d4c3d1075111363b0844c8d7714ac3a2468d8bda128c41b44318b3e1e520abc431086a0f240ab41278d761eda06cc0d9025a1f82089c0dd02260404093422f845e1c9434687b0861b0c343dc43a98a760ea23cdc273034108de59c8b3b046e223c4af415d878e19fc0ae47758f5a153c1e387748d7711cc3db86e10d1e1632346c80d1319188e25287f2841b17d431141e18a9e1e6a0c2c7b1035e099c10681870d1a20140f086e2830306140c0447188e21eda25fc135097e1e9a22cc7b708b212c625a84b10d3e036a17bc1c5035e259201cc2f7007107660fb81d8888b1e6435d811d069a152c35f844508652636392822f03a523be3d9849915ee2d3c5f782bd11dd262e35d88310d6d23be59288ee8bff0f2c35485ff0f6d26264fa82a4930f180c01f498583121b8a279c7670aaa1cac2794983887610f433b874b0ded0a9e15387b893031f143a586d290330be440c497f92be2cea238c72d08e125f643e80c6890f21f424387ea87530ea407c43f7874610120edc5f90dc9075e5d089668077076c13c87b103ae00ec1fb858692eb1ea4098897492f70e8c0514363817602c405e876b06c525e61b3883492cb22dc3d8481d8d060f1c40e495b893a1ea431084970f4d1a263b6875f0d121ee24acc7b105be06c401943cd892e1eba050c7a502de14e41e680a088f327d43d58a1508f228344abc91b117525261a7894892a32eac316895083b306240ec44df9756137a3b9cb1911aa22f2398c3f70ee61cc24a4c48d0fd61eb4001887d033d1a9634787f88ad71a942b540938126024411347e18f52049c3f081289283125c3d74927892e1eba3fbc3c70ed62562374c3c70cfe153c1f884328d33096434182ce8c931eac4fa87f6854f1a6415341e98ea2145432486e903d124761c780030c3d1a161798684854f1d1c153491185420862244c7b105be00d4244454d8f62196c2a6483d89420be441e86c891d7083c19f89609087125c31087a68c232e44599860f12c623aa1cecb191666183c07d862b12ca1842027c04f02b10c363af830d10860e7247ccb1912cd238640888c791c22d12431c4930f4d215e10787bc90571e9405b8957033d208e1d180f8902f0e8c0ce45658f62208c2b2480985f603e43ffc03b0f611f263dc832f081106fe09f8141037d084e3e482130f4d1db63b687b6821b02ec059890081d3043407488328537)) (q (ReplayFast.packedGroup 6 0x226c39e85471662183c5c880fb073a245c04044058a9e1012368c7b70ed60d342c0858f0a3e0394090450b81ba0482202ca0d0a161e3c0e784b3137a22ec4e2896d009609441f387ad0f0a03d43d98841135223f43db895317de0e5456a800b10ba176456089290bde1ec424c86050a0206dc5e180cb094628dc09887f3118a2b2439e890d11ba27d4456840516220ebc3a8865d0232226417f88810ade15cc3cd82208a1721043d3440597422e443d887b309322c944738b310c1e2c644b18b2d08f20aec4648081034e0b2c3b489768783099c0d78908870f24343e0401b90d6006c44d43799592225a139c3c1080906de19f883f01fe2b043d88b25039e12cc4de88bb138a25b4128804b04e61ed458881b700960f9c3d982f1095e032c25187090e1e1c0c06d87b70aaa152c3688826836f2d3c09b81b7041e099c2a787ad141a24a451b83cd098223143d389a90196128c3db8ba10a861e3c16f850111fa0e544ce835717de2e440988ac9112e2cc43d982f112b625d43ab850b053e067c4cb889f098909ce3d884b3009609cc0db87b31086125c14f82a10f4e20b420b838706f109ce3d8804b07ce177c32e87b311320bc442184af0d521edc38787030d9a036c13982208c7b22c431e45bf89261e9a213c0d10b7d09ce139869e839f109c49b41238246073c0fc8986933b1d1c0b34809806a2022452c6db0dba0bbc39b8576867300ac19c45e3957e2b543d989f5162222b4434862310de0d5c44d8ac90f822b7402c839d034e22f4452894882b71f940ad40bf8f02178c05f43878af223fa1bcc53b075e101c07c80c1019e0a5c1bc83870079225e47b889691b7239c1ce48058cda201234ac62b0d2922be5068a150f5a247c434801b114327d4456439d96220e7244cc0d1019e2012447c33f111d1d2601e8749052d16fe06782fa8b6b16d42df433581e60cd22e9c0e5115d071e0e389230ba626a402240c9917603244e289a90ba626f244ac7a51242110c1574823964a122c5968b471686236a3f3c38f168d1dce5a3896304821dca3e0c8e70f82226234ac7e7129d18f650a889a89bf0b2c26f44798b8218f45a482cb0576137a054c09b0152074c0c586950fc504c651b87a90f4e1e3c12188b108f2226a02ccabf08de225444c839c809f016402740538a76208a020c1310082014a427cac91141201629d880482770a14041884f10f621d409d83b08d4f06743f985810d4d095e0458256801f003c34380d287530ea43d2499b8276099c1cd4999959611ba296c0cf0a59265e0db826f132918f631e8732932b0cfc49f41d983b21ec2425c67f07e214162a7884a89f3125c0e187a686e71e9427c837301da03e224fc0ff093e1ea210bc507042e0a2c28244cb89961ec424c87b2815702ac3d948dd9002181a29bc3dd0a6e237225bc045096e26a244bc89910032b5456e47ff922e1f92281c507095e140a1b8c3710ffd011602288c3112e200422e4993893a1eba08fc11f0f5126460d787b2913727d43d5886b1136123450688ac931b0f543a3831093131db42c7497f8dc21a7c17f83ad0b0925f619083250f8d145e0d0869f0a2d25de48e8b4292df24dc221846292db230c3b7855892af1f5431c48d391a61e924aac6570ca925460d38213915a1dbc10945858f6a1d442c2492b8cfe24ba494c7210f9d231e065842c90db285448f4491916224a2104c2090f0a12422acc0c91186225c40088fc892315644368801118e1ee43d987e9126e24ac43689bd092226a2495c0c9118521b646387b90f661fa449b88bb138a24ac2ac88c3112e1e3c4d388fc8ab328dc43689f50ab124ae4368a37118e1ee43d987e9126e24ac4fa8558925722ec4e28897096e246e4d488fc90db231c3dc87b30fd224dc45d89f5010908a63da85750ea221b411445d5904a248a2acc5d50ab1237e24087210bb2121c46f491989021c842ec87cf11bd11662598458855f22ec157489995f2226245fcaf9117d181e57c86068a8f2bdc45f41458a8e051247bc54715c5150e2a181449143150c5714869945a21a244dca2d11410a6e14d8a0290bb0a6c502400b8536002a042c08514051c860428a0489030214005421384261202236c21314010116022846c8b8f01142e340c9819211b2089c1130f51192e42e87a4804b00943d440eb84d603aa03fc64b00fd15a62b4819c84cb09944c446278a22189a009c0130e41100e20187a4854b0994152444d87961132090c72d024121de2cf887689af135c3da440188021ea22a0c5410f511b060d786c090cf1c644c648198e5a2062050c53b01411d5e3ab87b0903b0a1440e45778e9a15da1c1c3830f610f3e1e787a4841b19fc10644f38efa13ca2b5c59d0ad5026604d8098822f045c3d646cd8bc21b3205ec0af0179209e33f87f30ca9082647b8923008a219c10485d3104d219e47b8923008a171c0428a05146e226c43388c513ea19ba482c59b06ab17c41aa48f7920a28dc3e988f7010a0a6c3ec89bd092226a247bc89b11ed24161e6849d04851ff6323838c85ab28dc4de829b0f5a282c3fe891b10ce082416a48c78f5e125c48287af0f0213064de829b0486226c51b8867118a231c4ab84c0920b12743d745598bb2156247bc867118e2312479c901057d237e46288668ab3156443342d585aa2312463ca050f9d) (q (ReplayFast.packedGroup 6 0x24543db87ad0a760a64268868f072a2e44178844311ca251c141820f05520a545928bef09a628341338b4f17421a7c0e8878f01e60b7c310895901520e34150829f02d21824301857901f606cc490862b0642118c09988b103da28544fa8107113626a439e828f053a091c2a3851d11262d141618b97168e0b2c3ea8bad0591000e3d887b3035e019c2ae893711762394341853b036e0a642688bef099a28dc24c8ad5141a099c5a78ac10f6e07ec05880030b06034406a837b137a27440ce838b138a230c39087cf12322314302886f025208041d7848b0ea215bc40488ef0ff2076456489a9129204ba100c7b7072a2e443d887b309322b5445d89c5118624643028ac10e421f3c462886f122a2c9450687ad17422c444738b31073a183c39e80fb010220845a3861f10fa21ac50a89f513fd07ee3d887b3035e019c2ae8937117606dc4728947164a14ec14c84d117de28dc24c8ad5141a099c5a78ac10f6e07ec3c78b910d1e1a7c22c89bd138a230c39087cf12322314302886f122a02a44778609159203ec0408821168e2cc44738b110ea2040c42041fb892e1e9a0fcc7b7072a2e445608ad5092e26a43ec82430e421f3c462886f0f4e1e3c4de87b10f66126450687ad1742239c59889670c1e2c6407d873d047605d449b882c83a3125c3d3412f91fa1242094c4970f4d040e347820481531ec41a3838f006607f423487250f421b8a033c06707ce06dc444406784021ec43d9849915aa12b4065835317de1ee41f38ac10f6e06dc29d804b00ce249419f8337146e0a6424b84c10946133c30b87a71352090c30288370fb21c843e788c510de24543668ac115aa1f6439087cf118a21bc5e187b10f66126450687ad1622239c58887b7072a03d41c588370f62099c3d981af17422c941d28b310316183c3718677119a07e40fd8a1510d61cf458c8963165a2e4415d862b129e2eec5d587e505962d0c59c8b3b025208fc0b84067836e128c3c2835317de1ee41f3853b00ce133c299406781961fcc59287b10f66126456a84ad137a002c24b89a90fb2090c39085d915821f3c2f786050f4e03d43c28267041e06bc50687ad0f6e012c0ce883707160e942c0818b0dc60e7c46681f903f607dc5888a370a660d5c46284d310de239c598860f0cee2854435873d16322cb40e88bc312b60b7c17880a9071a00b4081812f0c8e0f2c0f6897d00ce01540ac41d19722258c15d87b7072a125c3d380f50f1e26a43d989bd174211e44648081034e0b2c5a18b3916760904094823f0c8e05d40b8838d03a2227a100c7b50cba12b406583e7036e14ec2518497040214844068299099e106403d467793ea27fa290c0cf0e91103e272874b0cee103a1a9c1b709a214ec1a940118022148239cc4d10f06254a376c587091a247a373c76d1319192e4c686b88b0f22c43cd4191832221ca00dca15003506de29781b68a63128c3e444b397662ed437386ed0e6d129e0e082a2882f22f445f43358aea24b20a9c153114906de41f81b6852f1a7c37b828b93160f5439c41cf8af223ea029c68f0e3214ec2c380530c9603044c584a3094d06de3db84b3092e1e9c02587b3039e0bc41458251066a1c0c38481b7052e1ee419f81c10946032c29885550a96105c2a785d306721eb43da820f01b60aa436e86db0e6e192c13581c30e82021c19e83cb0c060c520e7c1b70a62032c2518a37096626f40e788bb138a25b442e84970f4e1e3c4d488fd1162120c462854f0f5a04c402582510f6e0ce458884c10c460d5c14b8bc317de128c2e98b4f137a22ec4e2896d10ba125c3d3878f135223f44588483118a2b5448687b301ea1edc19c8b110f822c94598860f0f6a04a45a38821059a2e4411d45d38cc2101226fc0050ba6206a202c59f104d0cbe24b87a70946088431780010a4e03740908794852f1e0406584a3133a1eda0dbc1b70f721e041534287850a05e20dbc54f036d08ee07a839502522e8434a41b78f6e2e4456a84b3137a002c0e788bb138a25b442e85d9158224a42f787b10f6612643028405124a06dc5e18b25072a125c3d389a90f1e23f45d088b10f3621bc48a813115921cf456e88bf1662183c11d8bef065e101411d8bef15aa2b042598925137a073c24b89a911fa1e9c3c788bb138a25b4458813115922b74494879b10de1cf445f87b10f661264005885d0bb217bc3028915164a2cc43078ba1072a2e440db8bc309be1ec456a8ac10966101449289bd039e125c4d488fd0f4e1e3c45d89c512da22c43d6813115922b74494879b10de1cf445f87b30932002c42e85d90bde181448a8b251662183c025825117420e545c881b7178614ec1f3895301ea2fbc0658129168e0aec315894f17762eac3f282cb16862cb458c8b110cba226401e8385050e0a5c20b880c89bf2d3c07d862b12ce253c58c8bbb16221ffc5d5432f8f6a2c3c2458b19168e208c5968b4309bd08ee492874707da032c251832e825314043478b391676090448e861f0476191c370883d127204a2202c54f080909ce4688272908326a4416c8fd0c791e6e5068a15114221a2202c83f0f621ecc24c8ad5096626f400581cf117627144b6885d0bb22b0449485ef0c0a101451b88c510de24545068b4f036e2f0c59283cd0196128c3d389a90f1e23f43db8ba111620e544ce8a1517de) (ReplayFast.packedGroup 6 0x53c5a784d117de26f43c78bc30f6a083c0ba832f02420a1c06e8abf00ba248422e81b306f22cc45a38821059a2e4411d41eb926e23f40d9890d0f822cc45a38821059a18ac4a78bbb17562e443f241d18046249429d81b707ba14ca0d5c50b0ee102d603480b4824b165458c405d80ba0842011c02307c2133c0db853b0531014e3d6876b0d9500fe10788eb06061b2a011c7b7044e1ecc01181c105e21ed41ee8201098e1eb4269820f03a2000c3db81b700960c3c38c868f01e6201c27981eb053e0a840e7805304360f54271874d0e962634220843f07a210ec20a829313061db419283210e3a06ac23881250e52062c131858f007e088a113c7b909a21d1c3af888a83d71edc2798003061e03cc347820f03820aa417883dd098e1eb426884d3036e012c21c824503d6014c301873b08f60e344a3845880470f7412387b700061c6410084cd0c5e28dc45b87290e560be434784ad100e0c3c5e184d117de131c3d684d30f6a083c5c88ad50f660e540e88b25174206dc02580230f6e000c3da820f0f6614ec370806713160f543a6874b09ca062c2b686170182103c4698279044e1352011c3d1043623ec043802301ae0dec30b80010ada23d42b2838d11ca0a0c140860304fe00f2011c7b511f6020c49b89bd117627144b680870f5a083c5a78b1103420e3c4a388e508f62afc011812f071a04b442842478f6e000c38c8201099a18bc51b88b70e561a3c25689bd061e2f0c3da820f03a206dc21c824709a2134c3da89f505361edc107843900ce201c5f784c7141a1eb456a87b3169e2c4447d8087010624dc45d89c512da1f3c48c89ff118a28543118357040a0dec30b80010ada15e447a893d0d65091e1ee8052843714ec07c84e500a508165c88b250fd60e3c4358609025324343e088ec80a71a3c38c880700ce0f4429d83a900a609a407c86d30cea19a435a84dd01aa04a2100c1b707ba14ec14c41fb92be17a204dc7810442026c4ce41f98f020a9a05dc0bb075107b656a87b316222b241bc8add16621dcc30788b283a31edc001868f02aa08820a7c68f029d05562cd85f10b85053e06586a6826b053c0aa840080ef012c25581350719019e05780b30da5000e00187b50f6e019c27a87b880cf14ec03384cf036e0f8414c406780ee24943e987b700061ed427a8bef09162c9403b833f1786249458780670f621ecc24c8ad5146e2d3c56084ad092e26f43d389a9048613043c787d912521814462835710de18244738b31168e2084166895710222d0c5968b190e7a06cc47e845d126e1fa449041b3941a18f203bc0770006019c3d881b70f661ed41628751075e06bc0d9856f0bc216144cd82ff01a2207412c808b111106ce251874280ef0f7403b41a388da1dbc45840778f6e000c3da84f517de122c29d81b7075e2c3c0338b4f15821ec45d087b315aa126403b821b043a2c940d18077043a1ecc00187b5075e019c3d887b70a761fa4213868f0ea210a4211841b063e0bec18e863705fe03042fe869f08e211a4290871b0d79068e49b88bb072a2e4451b8299034606cc0e181d1025e2f0c488884283472e443db868f072a22ec24c87b509ea2fbc2458b0f1742109c44a896d025e2f0c42183cb0346185c366856f0df625fc4c541d1917615644b689a9138a0d844de41b38f4e1c6c23587ed0b7d041e45d89290b0e1e3c3d389a708da22ba03bc107146e000c3da848b161e1ec43d9849915aa24dc45d8481036e14ec03383af035e06cc37987b70d1e11644de89c512da1c842ec8ac1125217bc3028357118a21bc473860b072a110c27a8bef141a1eb45a78ba100962c945988b4710420b345c8808117860bc43d1849710860e343d389a905420a7c168812d0f1e265c490889f0eaa1314174864700ee1cc20d9c6830832097c23d8870825f24a448c88c510bd041e3d887b3035e000c3da853b036e0ebc03387ef04e609e40608299099a185c3a882f30ade0e6a001c53b0006133c1f081b70531000e00187b7025e000c08389250fa504be3dc8781098e032c29841298ac20d32083c20f0f62099c033810701161cbc3d94107800606dc444400387ba1edc00187b909a21e040658530807b180c09983210621000e29d81b70f62019c3d9829909a22fbc51b849915aa2d3c56087b700962c940018925067e2f0c06584ad092e08841c589a90982090c3ec86050e421f3c462886f122a00f406880d503f22c443a888990d9a15bc33386710df2262c2c686dd0db6136c2798348807b1ec43d9849915aa12b40338497098218145608a3713521f6412187210f9e231443789150f6e160406584d117de13345a781b70a76012c01e838507120e6422a81f916220ebc3a882f30d9a15bc40786f90e020bfc23f874f1316163430a88590dba1b6c26d86670ece1f1426182ef0ac1000e592853b036e1ec403387b3053213445f784cd146e12640d78ad5141a1eb41338b4f15822e843db804b052a23942ae8947126e110c45d800317860bc45c883950d1e11644de89c512da1c843e78919118a18144378915020e034406a80cf06f604a44e882e1033a03cc310875700020e3415086470af224842038463162222c44fa88e7142a22b4598889b0989041e3d887b309322b5451b81af0aba24dc45d89bd138a25b448c860515821c843e788c510de))))) (q (q (q (ReplayFast.packedGroup 6 0x2263f983c70ed61fdc0ae8089011e0e02096c7a50396264c3db80230f6a012c09687b283d703cc16b82d309121ff2096c7b105be03cc347803504ee0bc40d8838d0fb604b4278818b03521a7c37e898a83971edc3da80230f6204563d6876b0946131c34787a5006a0eec24b867f0eea1a7c0d080050afe027c39280cb0229060e10786c0822b262c3f98163069503162cb8732813f1e9c1f887850f4a09dc263854f027219f408a864700c6104404f80c50dd1008e011803f0f6d033e1bd8338807f1d4434788b508ca032c19c4023804600fc067813a829f1e043a384d10946059a09dc0ad015e132c3db87b30f4a1ed447d8a371246171c06a84971352011439080d1129a020c49b82150346120c4628ad513a20df44de8755121a12042ec82c10c4624541bd808b17422e445e18395026a2fbc5928b11015a02bc2658ad5126e1d5448688e7169e1ed43d9839d03da1a0455f846111ca28343418504819f008c3db87a500ef1ed4135820f07e21e1406584310e561a3c2cf80710946055433f8405029e1fcc30b865f0cae0f0c051831f00ca06ec061818312be25c430c403f80ee032c01f4077892e1e9a02bc4c70e6900fe3db8135007e12744de403f8f4a033c3da87b700461ecc47d808717de2f0c3c78b4f0e321a3c03b88f5041e00fc02b84e1135104d626887810946267202bc9230b8e12044e288c30e4217645f787b7100e2e443d28083126e1ecc51b87b504d6083c5888ad5072a2e8422e88b109062314160862306ae04ec0e580730166019c1ea89f50126015c1ba894b11aa226c22b890d0d02236a03bc7b700461ed406787b30f4a083c47d8083007e28dc03b8497135101de3db87190d1e201c49b8b4f0f1e2c445e18923026a171c24080450e4217645928b910f1e2b543d987b705f212d403b89bd0d9211741a388b109062314160862306ae182407d808110422d1c59881cb091e06cc1c34135917204d424e89bc826b171c24080450e42176459287b7100e2e445888ad50f660e545d0845d1162120c46282c10c460d5c0e580b308d21b8435b80db0b6211cc55f81348397171c022872108ba22c424188c511e6081209dcbef0f6e201c588896100ce27d41ba8204807f1a3c38c803e819f1edc06584a30f6a1e940a787f307e609ac26787b50d1e1c643728839041e019414b40798f5a1dac1e2875d042d008e3db87a5004601e403f87b280f31e9401181cb04d201e43d9407f819e035c2ba875100fe13e409d829f054224442bc899709aa158a09dc8430e322134123856b08ca07aa03fc5750cb607c203cc7b709f2070403f81c109f2012c47d820f04d60aa4043833d00f101fe03f85750ea21aa414f82a11222203c30c899505fe1a7c13883ad09ad01fe0e085750ea21c6442687650d1e1bdc2b584f306de119417f83ad06be0ef41f580d30276107c2f3866b0cca01fc22242698046196c2ba87510bbe1c9c44e87b684ab26f4146845d116102fe1cb83b9017e2fba0f8c0d7019e1c642cf85cc8397008c3d987a305e21eb426385750ea21edc3d2804b0ed604840f880d7019e072c27c81c104d21aa414f82a1122218642bc82550d8611f2134c57510861c6412384a30ad607ae066888c839715d43a8865b0fe2072c35481550e3207aa0f8c89d0f6d07ae48380cd0b99072e24b87a7108607c438c854c826b06cc0f64059957e21bc4fa8b1108ba0dd444d8ac906f22b7402c839d08ae22f42e4890082431eb426383bf0a26140a07fc4c70f02128c4ce40c38d5615dc1a640898fe607aa01fc7ad0776131c2a781208047008c3d687a50f6a083c3d981c104d6012c04480cb0f6e167c1aa87b50f66127439c80230f5a0bc4025861701fe0e3411081a501861e940e585ff007d030e24b87a6811323ec154833d010e022403cc3cb03820bc44c980c301e60a8c03c838c8187125c3d3407985ba0404301813301a60c841bb403f8f660704178820f05b20c4c122810502120c9430180c3050201e432340238f6a1e9410787b3044e153c26381c105e209ac3db804b078e1dac01187850f6e1e9410787b3044e19fc1f8804b007e0f1c2a788c6807f083c113803e804723ec154847b067a022c04380890d060f5c1e586bf0e321a3c28c85390f4e201c04788d710c20e3409a8022807f212c33f83f10ed60f1c2a784c70d1e128c24b86a70fe61e9c0d283a10656072c226803f0ded098e29a85490a1e1582123c0d70a5908ee225869082e71d442ba811d0cb6177c382872702e5089e0e087bc8397072c34542238f0a12f210dc991127d084624b87a68047180c18b40038006008c10887b707c20f9438c856b066907261e581c90d15084601180030cda22643db81b70a7615ac14c86170182201421d889c840315c435e41eb874206720e8c3751135048636988070ec22632011c7b70242008c49287b909a210242fc85f7044104860118925164a2c440018ba10f6e012c19f8bc3146e128c1ca830f093a1ecc56a878f137a074426384d1099e1eb45f7814f0c5e2d3c45b849705f220f44d48243098203d41c687d90e421f3c09688c50c3e188c1ab860903d6008c19f8003061e24943db84a303a2133c31784c70f5a1ecc45b883d093a03d402582f9071a04b430f8b251622125c2608a3713521f6412187210f9e231431183570c12) (ReplayFast.packedGroup 6 0x1e943d987ad0a9e1edc1dd868f0022134c04f87b50306040c3d287b300221edc04f87b503061eb44258114820723ec472808b00ae1a0c279876b078e14d429e850508660a4c46b86a10afe1454312863b02c6040a088c3f10a31040e3a2898a813f1eb42a783bb09461a3c26987510206027c3d6410383fe033c1e380530e3215ac350851707d6139c28c40d789a6005406a85390a310276390809d0295035651b89230b8e271446187a50fea06cc063c87d0ed2031c23140d191fa118c4d4894d0a72104c28c40a185ca09ea037c13f036a23fa011c0650141004606b87b70f4a008c3d8801103d607c449b8b4f04122b04491878f0f662b5424c81c3035e1814592848b09ea01bc5068a3701a202bc058837d1202125c4de89a9048611743aa8461020e2b2439e846f119221bc46e88bf0a3a224c58d8609168e2d0c411882110221f540818bc301aa210a081cbef047103463d281eb00de28dc00887b70f66008c3d884f517de122c592820915aa1264302878f0d1e0e540f88937169e1d4456089230b8e034408882a117222e840ae8bc312da24a409788c5161e21bc47288ef0d062b240d9812d1352119c08186a505fe0ef42fd831e822303443d281eb00de28dc00887b70f66008c3d881af09ea122c1048ad5093218140e1878f0d1e07c449b826f0ea22b0449185c7040a057414f807312da2f0c43386e312521e640fb88c503ba21bc4778ac90366118c10a89bd06c226a206bc4970f4d035649884fe81a31e940f5806f0f5a28dc50680110f6e1ecc01187b1035e13d45f7848b164a082456a84990c0a1a3c0f8893704de2d3c3a88ac11246171c02588431786034407780dd0abe2e444fa836f010a0bd43f5898f118a21bc48a860901f60354587820f05520c4c10f81e5048a0c84192813d0c060c6c0b8812a81ab2b0456a89230b8e02144c788c510de1ec43d9849911ce2cc45a38821010103463d28a3717de1ec459281c309320e545a78ac11246171c1028ba102ba06144b68b0f172204ba037c7b70f4a07ac3d980230f6206bc279826f0022128c3b5806f01a2035c06a837b04c6085a037c7a503d6008c00887b70f661ec40d781ff146e153c263848d09ea2fbc2458b250386126456a80350f1e1a3c1ca81f1126e09bc5a78ac11246171c240821b04aa03bc150806f17222e840ae8bc312da1c8408885c70e421dac1e3848d09162c94240820f043a2c3c1b18627051a228c28688b1137a11cc480846282231cbc12f805705060a040b785390222046c4d482e5007a04b4587879c84ab1dac1e3854f0946131c347826f0ea20864102825f00020a7c0398683111a219c16780cd0f3222e404786c70a19086e3d28023002207ac3db87b303fe1dac1e3854f098e1a3c3a8821b01ba157c1b782f5011e143427b84730561086e3d980230f6200444218bc30f4a07ac3db81af146e128c24684f517de122c59281c309322b543c7868f072a07c449b8b4f1582248c2e384810096081447f8ba102ba00040c2805712da223458785390e422e441bf89a904a907fe3b583c70a9e128c26384f30f6206bc01a868f04de0eec350850f03fe035c06a837b042f056c446858106d21a64156853d00ad07fe02987510f62235c2c5857305ce07fa102c26f0432086a0f8c7e90f6507ae3db8011005602220adc7290e26164a04fc09f0d1a1b3204fc5ed044102262d08642810f1ec40f588428023248c2e3808901aa125c4d480450e4227440f888b109061e9c0088b4f01a2253405680af09961edc58887b50f4a008c3d8820915821ecc56a87e911f6070c3028937146e021c4b2835706f60df44628bc3137a21bc3aa88e70e7a2c64308814f17dd00463db80890046035424b89a913a207c410280d1129a012c1be8395015a02bc265873917de00445e189bd16222b0456a89230b8e26a402287211162120c3d287b3146e231443788e70f62082430283570f6a2e445d08b251662183c04f87a50f661ec40c1884a813f28340d9873d163211e44648183126e1182008c9bd16222b0456a89230b8e26a402287211162120c3d287a70f6628dc462886f11ce1ec4104860506ae1ed45c880350f0a09dc16f8621036207ac3ab801104820d3c04f89370c1628340d984610e7a165c58c89f50e662ccc4b182b905960aec161815a840b008c04487a50f6a1ecc3d687b10306212a0f8c92308ba0df44de41cb924611743d288ad0fad022604481ca825b248c47e812d0429072e24b87a68113022401187b701532d3c34787a50f621e3c1ca87b504ee1ecc56a84990fd223ec0d781c3126e022c0438b2512ca2f0c0e5868f071e1b8405441cb82ba230c0e587810ebe09d42fb85f90441072e5c88b110f4a1ec4104860506ae182407d8ba1146e2b0449185c717de020409788210396248c2e384c70a3214e44d480450e4227d433741cb91d22d1a0aec9230b8e2714157812d937a04342584089932626f43db812d128226a45e1878f146e1ce45f7802302ba0fc43db84c70946153c065808882bb2c9458887b10f6612645608ad51246171c4e288c31252231443788e716621e943da8a0d08ba06cc39e8b19165a057410786c1126d05764b187a50f62082456a87b3093218141ab860f17421a3c1ca827712462e4423c82bb119202040d78461059604345a1869f0151)) (q (ReplayFast.packedGroup 6 0xa843fd41ad8f721d8c159418f8f5a1ed43d9813d0a9e061433f83f1029e2224020413d838209ac136885709b102fe3d684c7091a282c1a18785169e1edc1ca876b031e24dc36b83bb0eea22ec4de84cb090227142ee896d0e42121c05f87ad0f0a0d0c0c287b2817f1ed4587848b03721ecc56a84970f4e26a4592878f11fa2e44458813d0582188c1ab860901f62e8431581a9157e21bc4738b31168e20843f28bab177602fc5db8ba7172a20445a18b2d163222f456e8ac9146e240a0d4c4f90382210c14f8300834709ac107885504be022c126418f8f5a1edc3b587850686020c0c787b303820bc4324828500921e8c3d8851b02421c2c068418f8f0a0d0c3da826b04da1eca0c6c7b50f5a0f1c126847b0bce146427384ef0a0e0d142c24185807e09ac2a781c1041e215412f808b104a010412640e381c61d4c25d411788d2045c358412b829e0046001801080332bac00c85ab0b5204aa0bec7a706da18a20b1c1310f25058633f814e82bb0a2c35c401792ae2044399815d002e165a0aec7331686165c00c8346829f0fc4125414b969e2fbc1288553137a036446784610c3e1a043058b191666258c15d862b10421f945d58bbb07720e5c5db8ba7172a20445a18b251659051e0d788a6827b1eb4505848d10d904ee3d88267130900864de828f08c2288451180210b2e14942654139894a1c0441341358056128c25e41338f4a1bbc259867280730c9401c412d8cea15da095c69f131504a600180408237002c2ec89f5053504562db85b91315040e32382510a11035e3bd811481ab0b7413d40d18e0e1ec2067c4c70a9e19f2066c1c70485006e22b8062802b171c4e2801508c6068c00d40cb8ea21e6434f86ac818315cc20f40bd82c20ba205dc451129a252c0868453089e2602059c7a507ba02cc05d40ab88d22402054c801117d027e46a86f0805f07f4017409d83ba085204dcba108f1024e1f5851880ff10ec1da883280df25a40be843680c72b2c15e40538032165a010ca23017a288200fc021003e02aa00cc0ad015e132a00bc017003202aa020c011007f1ee426881f8806308cc3c44015908a0112008c011092e1e9a008c0110f4a012c3db87b300a6050409f801501e606fc17880310f6600541788053002206fc079813f02821edc34787a50096070c10c81c90d0e25944478961094e1ec439284ad071a042408281730f6a09ac0c08647035217ac369818b048d00c60e1821903921a1c4b2847b12c2129c14082830e4a0b7401887b100020bc4079804b103e01fc015809f120e22741c680cd018206a425d818d0c8d00c63da826b030200a44c9838c80531ed409986030c8e018c11e822a802b248c2e384810022014c4fa80850bb228dc09f81410f661edc34783950f1e1e945e1803100de2d3c0148937164a00fc3da88fb0116005404980110f1e014c0a087a5027e1ecc0378029126e00fc3da88fb0116005458881c304321a1c5928b4f0f6e00c456a871917861a3c49185c7041212640c38605172204ec02080cb026901061ab815d00822fbc4618609013a04a2049cabf0662024c065814e81272fbc09d807702ba230c04e407797422e44588862306f20d5c598860f01f602040f6882101661f9a00ac01501ae0d844de4041806a0d1c1c781fd0082019c1ea8092807f1edc01f803080df00c43db87a509f601da018cbc31246171c008805313ea021451b813f02821ecc3db83950f1e1e9402587b11582082401a8499035a00c43d9801100a604fc0a087b1035a1e9401a820915822f0c49185c713ea021451b87b70d1e0e543c784d300961e144a086011352005412189bd159219bc462854311ee237404d87b5162209dc0ec83791722060c49b8ba10e7a2c64599860f12a62fbc23c88c90396115c506801d03ba051c3b5813909bd00c65a787e900de070c13782190b2224dc04581bd0d062b5430280cf0f6a2c440ec8185030e0d5c5c8818f174202a4018837d0a0a1efc4de8a0d01aa263c39e88c506f20e72067c7b30f6212643d282090f6e0044029813f028206b40e1821915aa18142c88001164a012c037808b0fd224dc5a78ac11246171c4fa8085146e1e3c27a848b17de2e4404f89bd138a035c461873d0cde231443789150a8e182428e80fb168e2084040409f89360dfc446409b8f6e00ac04440538f661edc347801109a61e943d684a3013e1ec438c854f0236014c0e088070ed6235c06787b511f6083c113808b08f61a0c282405382362d3c3d6854f0f6e0eec04f8abf0f62248c2e38481141612342ee84a30f661e3c00884d30f4a2f0c56a812b0f6a2c4447d808b010628dc02b8937066214e44d48015008a2b2404e88f715ba225c2a186070dae0f1c02989bd0d42132c068810309d227d44568b19034e2ccc4b185970c1e208439982cd10221f5409681db013504b65f7823882571eb42a787b70776027c3d884a30022134c27980cf00561dac1e3833900a6162c31788d703d21a8406085d10a1e08ea08dc7ad0a9e1edc1dd809f0f621c643d9868f0022134c3d283f1023604ac3da81c1100e215c33f876b0a0a235a095c7b10ea201fc369411b813e1ec43c281150f5a1edc1f8868f0b3e153c2518431019601c439583c7104e195c4b441158cbe15da081c681117a040c00e88d48207121451b81a6813f) (q (ReplayFast.packedGroup 6 0x1dac3ba83bb099609ac2468a0b072a2f0c47d825d0682249c34184a5135203fc0098bef1162240c0a2835700b62b045648379172227d445681a708de22f458c89671741018601f80110345016e25184c70d1e1c642ce8093106a13ac273869f04020682027c7b7000a1ed4251803f00be013c1a080610f5a129426383c70a9e1a84279867f07e2044441384750a7a13a40f9875d044205fc02d40618f6e1eb40028ba10f66248c2e3800f0f1e11dc4de89c511861c84243803f0f6a013c51b88c51622249c4d480131162240c56a838706822d3c16a814506ae129407f8bef091a282c1ca8bc313ea22b40d3868116322e444b3405b8b020d2a027c0050f6e017c3d683c70a9e13cc01f801100b61edc002803f00221eb41e3854f0f66083c135800f11f6096c1f8814f125e013a02fc68f0e261ca445c405b8f5a020c04580570a7a01ba027c083007e083c13587ad0946131c34788fb03ea060c3c282f70f6201c417c872b120a035c25283f504421fcc03c867912a9013602786cf014a01340ac405185c60752020c86b018e226a01ec3570c1500de4bd8220805300a41c640318052180c01840138baa1172007c4970f4d003603188f8800b001419f803e801304240284005807e002400286a90f66125c3d3881f0ea2003438c86b308ca13e4015829f054208642bc87b7001e13ec0d4400f801e0e440b9400f91f6135409e862f01a1003600487b3092e1e9c27c81c100821ec427f826f05be00d4039803f03aa0a841e58687043215e402f8261093a079c0434005807e1ecc17881c10f6e1ed413580090d5202fc0208011053e0a8410781cf0af2096c13081210e720a04141800f01e6070c06a83cb0d0e00f402f800d079220cc205842d04a21f842848151000a12244c6871900ce0f442248012801f1ed43d981c100120a7c1508579039e1edc17886a900821e9c29c846b00b62414391829100c203f4023855b006e0ca42548863071a12fc2fa8839001d01863d383cb034a124a02dc0bf00120a7c15085790f6a09ac107825b0f6e00443d981cf0f4e11ac29c86a900821ec40bb83cb0d0e0694030800d079220cc38d815d0dbe1b841e88449014e00dc254886301c217c434f80e906b500961258395126e22ec36d86dd01ce152c2eb80ea801f05f40d0400981be002401587b70ad60882004c7b7001213443a3878107da17e42fb822080131edc0048581001e133c110400f82521edc0048ad50b0202fc3da826b0f72083c3d981c10242010407180f301be1c640e18ba10d1e201c47580671202188455f84a705e227d451b8b9117de2c443c7893711760a6428c82510aa628344de80d9138a247442888c313fe016c0c586b30ff20dbc4d488fd03a22b2456e88bd1632045c00780250335016e19681950d0e044c4178025834a0882004c7b504d61ee410787b3038201043db80df0e321a3c475800909a600941b780d3029600040aa8994804b133c426856d044100263da826b0f72083c3d981c102422b5409480bf01c601043dc87b303821c0c3db87b5041e03cc06f871903862e84347880711d6019c4808621157e0bc44fa8a3717222fbc1358b110f1e24dc45d82990a3209442a98a0d12ea03644de861f10a2271446189ff142a00241b7846b135223f444d8ac915ba22f458c81170d12003c4ca820d120a0882004c0f301b20bc44ba84a705b61ee43da820f062a035413582ed109a0f6c032818b045a00243b683251006162407287e102160414080803d046608d40124009838607043da87b90632083c18580090d0e06040cf8165046a016c30187bb0f85052e2678220825314ec4918539135202fc3da826b0f72083c3d981c1024201043db80df0d1e23ac094836f09de052c0008155001e26520a5c0e300821ee451b80bf126e22ec3da820f13ea02142ac866f118a12042ec87b30c422afc19880df01e61c643db868f100e23ac033890108da1e3c10a81d1028a2b544868ac911ba2c441bc826b038204845d08b9100220e540a580a30441052e23d8683049628340a5842d07860882094c68f0a7a14d427987b900221ad41a6867b0a52039a090c3f104ad045e1ca8b11126e22ec24080850bb20cc43028357138a230c33788c510de239c30587b51666258c15d862b11fa22b400081811292069c2cb873305961f945d58bbb07720e5c5db8ba7172a20441618b4f0572088449183c30bea1c7a075c309025d038e24b87a681bf1ec406f86210f65037e24b87a6817f00fc06f80bf0f6e15ac015822081bf1ec40da87b2817f1ed401f820f044e1eca020c041067e00fa020c7ad098e063c3a887b3092e1e9c40f81210a9e070405f81ad02521ec438c8117005613ec0c282290082037c3d6818f017e06b43d9812102521ec40e084fb030a08a402084c70ea2125c3d3881f0a9e1c6408b808b031a1c2435940df81d6221c232813d0c5e1ec4114804109f61eb42a783c70ea2131c075888708ca06341f783eb05e6159c06f857b04b2068434180e3085d04f631b83ad06be135c2f384d481d7153c34d869d07d60934441887501d504a60d4812902c104860c787b3092e1e9c40f87a305e207043d680bf035a1d440418285009204f43db876b108e04840da87b10a360d4438c884d0eca11941d9858b0aae0d9417986eb074e202a0dac4f91086) (ReplayFast.packedGroup 6 0x92c49b8009001e28dc491868f072a1e3c5e185b113161b6c07380730aa6152c15789bd0612230c231810703660032037cac103b201e45608499006a2e4458887b50b8e0e543c7846b009a0abc461812f16722cec12080070c8a08fc31f819703c61b6c24a81710f8605740c5816b012201bc37140799352011439087cf025e231459c8b3b10de190447381dd073a08540d9873c80df02f40bd404d929a252c086809105260572006c387097100263db80090d9a00ac1104009800a00fc0078013146e248c2e387b7072a1e3c5e187b5162209ac3d9800d0e721e1433f83f1093a2fbc24b89bd1352090c260845d0e4222c424188c500521ec456084990a862e441ab80090106094c49b801104962e8450681b306f22b2402c846f117a2c64599860f119211e2004c7b30f6a09ac00780050f6e004c01f81c3001a00a43d88035035e07643478785092e12741f880090e4a08bc01981d501e2062c0c3816f02d605b4067868712fa01340cf84a301ea129406c87f30d2e1f8c30b4009800a003c0098a371246171c3db868f001a12743c2849704861c843c789bd135211744588483118a1ed413587b300522b0458887b102620de44fa84c10a860d5c01a81af03b22e4439c8bef07e20e545e187110e7a0be407a883d16321efc599860f174211e446481a7115a28342a783c7019e24ac0788009071901664d489f5039500a61f8878509e600fc3da820f00be1a3c38c88b7120a035c2518139094a088430b8657014606ec06187c500ca1d644c5815d031613b40fd822c801b003c3d987b7000a13cc01f87b51622017c0098a371246171c24083950f1e2f0c5a7805d126e00a400787b3000a2c443db8a371246171c3c78209093220fc24e8497137a26a4121845d0e4222c424188c5001a2b042a18b9106ae2b5443788e700b212645888ac1000a003c51b89230b8e090c390878f137a26a422e88b10906231456a886f11ce08242a1835717221edc5a783951786129407f8bef00de26f44d4845d026101be39e8b1912ce2e8202cc1b30e7a2c6400d40298f622afc45b8ad50e5a26f44e288c30e4217641988029157e001401f800f002628dc49185c709021e3c3db872d137a271446187210bb20cc43d88ad50e321ed402e8937169e13cc588868f072a2f0c3cf87790f02004447d8bef172202ec23188b1090623142a1835700de2c4455f85c709021cb44de89c511861c842ec8331126e13cc3d887190d1e02ec23188b1090623142a183571722022c1ca84c70ed6153c1e38057049614e433d89a90eba14342398ba100b101be0d98b2500dd00a624b84a31352129422e805b11622fbc24188c50a860d5c5c880730eaa2e841c38ac912ce2b7458c884913ea115a00fcae9003e079c01440738e321a3c4a6894b021a02ec227874d0ded01c65748207003e077c014406f974201dc028c0ad03d9006e5a783951786128c252805b17de075a006c005007e003c0098a371246171c3db883f093a125c12187210f1e26f44d4845d1162120c462801b0f6608243da805d126e2d3c588805f072a2f0c2518ad50c4612941ab805b17de27d4098838700a2001401f800f13ea2fbc3db87191352004c3da805d126e2d3c2798b11146e248c34783950f1e2f0c02b853d172202ec5d084570019014650681cb00c62c645c881d6800f2ce459d8309047e001c11b87c700a1006e3d98499001e0824002803f0f6e004c3da805d126e2d3c5888a371246171c3c78bc311f627d41a08b25010a127424b89bd1352090c22e866f026223140a2835700de001401f800f0f6a09ac10787b311f605e404b8281066e00c45888013146e248c2e389f5010a1edc3478341093a125c121866f118a08244de89a908ba04c40a283570d06017449b8b4f072a1e3c5e18719116e128c56a82f901ea12941c3805b17de2e44403838d009601c402d8bef126e0e543b5854f076e16045d0812712ce240400d4071941a072c0318b1912ce2e82037cac106f22e44598860f01f62b5439e8b1912c620843f28061141a072c2cb8733102218e45f784d10e8e0fb42fc85f7044101865c88b4f0f6a001401f88fb06821edc1ca8bc3094a03fc5f789671741006e00d8b18806300c43da405d82ea083c02e87cd01de037440c82f680b713444ce40138f6e1a3c01f87ad098e1dac25180130ea200ac279854f078e1a8428a850f00b60714346862f0f621ecc3f4804f0116015c29e84e705ea235c282867b0e8a1f2a02dc7b700561b34110404f84de1edc251803f009e205412e84a50d0622342c082ce809f153c0088699110616041f540138f6e1eb425184c7001e1ed42a783c70d42013c009878507e2167c3278837019e1ec4264803509d21cd41754013800a003c3c787b70f6a2c4402787b3038a248c2e38477137a27144618721090e1eb4263854f0ed61dd41dd84cb007e083c2468a0b072a2f0c5a787cd146e237c462806f00ae14e44fa89a913fe004c48188ad028a069c1ab8acb112e01843d684c7078e1edc2a786a100ae139c275853d0a1e1dac3ba83bb09e61a3c38c805b0cf60d3435c4061958211bc5c888bd163201841a084a501fe2fbc0eb406f9246171c007878f0f6e11dc4de89c511861c842438005007e1ed4107804f038a28dc46288df16221ecc3e68b4f0f5a131c1e3854f0d42)))) (q (q (ReplayFast.packedGroup 6 0x171c3c789c511861c843e788c5141a126401a8ac1038a07644a481dd13ea2c942318ad50366084c4378ac90e7a069c48a80a90b2e18245988b1b01f6230200ecb0f06ae2e443f48937169e126443788e70c1603ec5988b4710421f9431c881116862cb458c873d092e246c0d9401980121be43db84a3098e00243d9800d107e005c3d881c50d1e13cc34684a5009e2234179808b00ae15bc2c081bb131614f41a686310cf60d2a00bc56b0b46128c4464013855e230a006c0090df22b543db800d00262fbc268874707da17e42fb82208027006456087b30f621264002800f002628dc3db849d137a005c0418937003a283424b80230b2e248c2e3878f138a230c39087cf118a2c444d4845d03660de4104854306ae2b2456e88bd16322ccc3078b91072a2f0c04d40238f1e016200ec7b30032002400787b104122b0400b80831246171c3c780050f6e003424e89bd138a230c390803f162228dc1ca84a501fe125c5f789a908ba22c424188c50a860d5c00e89bd13521174098401d9592007432682530255007656a8b4f146e248c2e3878f137a2714461872108ba22c424188c517221ec424c8ac116222f0c43788e715ba22f458c89671741006600b8083126e248c2e3800f0f1e00143db800d093a26f44e288c30e422c443d98009002628dc1ca8bc30b3e125c56a8b4f1352130422e88b1090623143118357003a2afc5c88025000a1edc3478807172200fc0078a371246171c3c7800d093a26f44e288c30e42125c4d4845d1162120c4628ad5003a2afc4378b110982188c1ab8017011600242ce85a30c2e06ec2cf8b4f010624dc27987b5041e09ac3d98bc301fe015c5f7853d003202ac026401980821dac57585db0032175c1448333004501063aa88e715922b7445e8b191666258c307882105761f9431c89f51022115c0624025941a06cc03783871592236458c80250b46128c02d402597de259c5d040238dba17a200ecb11000a003c00987b70d1e003424e8497098228dc49185c70f1e26f44e288c30e4226a422e88b1090623143118357002e022c004859d0b46185c0dd859f169e2b54041893709e61ecc5e185b30b6215dc4fa8131070e008c00680090b6615dc2d88017011616742d1861703761edc04184f30d1e153c1e3880713161b6c36e86e1069a19ec282801c804728340e580631632262c36d830900a22ccc4b1882117221f9430782cd0c7223c4408401d8866111c0d04017801e1e3c49185c7000a1edc24e89bd138a230c3da8b110f6600240e28013146e0e545e180170f622b041048499172227d4042866f13fe23142a18357003a2834011873912822fbc56a89a910de117447381d10e7a2c64599860f008209ac3d8803503b205d4024802f004a20aa020c9370396232423c8ba080471ed400780170f6227d43c789230b8e00143db800d093a26f44e288c313fe00745068a1516220824560803f002628dc042866f118a150c1ab87b304d600240e2803503b22e445e18b4f00ba24dc5928ad500820e1c39e8b311632183c596896301f620843f280610e662d0c4648b39167619040ee894900450186408863917de13443a383ed0bf217dc110402388c6254200ec7b10f6a09ac00484c7094600743278653022220dc01186e4803b2b543d987b109322c445608a371246171c4fa8085098e003424b80cd0cde231443788e70412150c1ab89a9137a018422e8162802f003400487b70b46005c5f784a300b5005e00b80090b4600343db868f0b6201445c88009000a167c5a787b50f6600fc107800f146e248c2e3878f001a21dc49b80c911861c843db868f093a26f424b89a908ba22c424188c516222b54098838713ea13cc2d8898b0db601cc22b8063163213043118357072a2f0c4b38ba0802f2afc5888005007e003c00687b70d1e127424b84c1146e248c2e3878f001216742d186170f6a083c43b89370192230c39089bd135211744588483118a188c1ab880717221ecc0e2826b0b3e09745928683169e2b545e18ba1003a2afc49b8b1112461dac251854f078e20d404783eb0cfa10cc28686c508e60d1c48086090eaa0e1c5648b3113ea115c00b401d941a06cc1c38ac91662183c24e89bd15aa2c441ca8bc3002e259c2308b19003a043404f406f93ea072a028cbef0c26016a00bcabf1622236458c8b2d12c620841668016804b03d4280400d800a00fc3da820f04d62c4400787b30012071451b89230b8e1edc34783950f1e2f0c3cf87790f021df43c286f50022194443d847b17de2d3c0458b25126e1a0c1258b91141a00343d88abf100e2b545d08025000a00fc3db80130f6a083c3d9800f0f3e1e04004826b0ca200343d88ba115aa2afc00881c50f0a21ec045847b0d06092c5068b91126e2c945a78bef0dea1df43bc8a3712461a3c1ca878f178611ac1b0804d137a0abc231811b002a230c08383311592051403b886f11ba0142012c9a9008a1c843e78919004a262c2d48aeb13ea04bc4ff8b3916762854112809d0bc50036002803f0f6a083c3cf8013001e1ecc3c0800904d619445c887b7002207143c2887b011611ec341824b050624dc5928b4f17de0aa437a877d0ef22c4451b89230b8e1a3c1ca878f1786082401a8499014200c45d08ad50c0a0d5c03782090f661264302835717221edc002803f0022) (q (ReplayFast.packedGroup 6 0x945dd82b508be007a01acb950069010615c8b45039900de3f2862c806b1f945d6403196662d22017cb310c1900a624085d88017002c2ec402597de1712011cbef06b9007e5f782c6803b1a6c368401b8842057200cc3df0ba5005e1d2819c802320fc298400f892e1eba003c007057d003625187ae801314dc3d74007808a11b2002c009000e00143c28134800b00343d887b3093208245608005007e003c51b87e9126e22ec3c78009093a26f44e288c30e4220943e788c50a861edc0038ad510de24545a78bc3174228dc49b88bb0f1e12744de89c511861c8441287cf118a2b0456a886f172213d45f7848b072a0f344d488fd03662b2439e80a90c1603ec315894f17762eac3f28821168e2c94598400d8f6e001c2b5802b0441001e0048007001a16942d38617006d003600381c5107e1ecc002803f0f6a083c58880090f6e0e54007878f17862d3c3e68a37126e127400b87d3117626f45f789c511861c843e78919118a0034560854317220d5c24b89a911fa06cc1bc873d1632259c5d0400d8012003404a883f000e071401f87b5041e1ecc3e683dd0f6e13cc135853b0d1e1c642d1859d0c2e088438085370a660f0c1d181b70e3e082c403812d07ba14ec008880702a603b40ae4011886a186c33d861d069a1b644c5810f0b5e16b443f400d800e0714002803f0f6a083c51b87b30f9a24dc45d800f0f1e002441f849d137a271446187210fa61f3c46289190f6e005c5f78b4f16220e545e180110f622b0424c854315aa0d5c43788e7092e26a447e81b30e7a2c6400640118f6600fc3da820f000e0714135825d0d0620fc00487cd0f6e0f74279853b0d1e1c6409685a30b3a185c110853307860e8c0db883300fe054c21e83fd07fe201c4c1898b0dee21fc2d4883102b6052427e40078012001c3d884a500220f743c284a30ba500460028009000e1edc347883f0f621c642518011094a016c5f7800f01ea22dc3958ad5025a2afc24b89a90fb212741218721137a017c3d98b110a760e543c78bc3169e00640418a3700ae130449b87ad0f9e23f446281b31722260c2a18ac906f22e84001835715ba259c38a8b1904a2152c45e80d90bae21443a5806680332d3c3db883f000a001c3d884a3094a016c5f7800f01ea22dc39582f915aa00240968abf092e26a43ec849d04861c844de805f0f6600fc3da820f04d62c443c78bc311f60cdc19d8a370982006c02e89370fa623f43e781b3118a0514564837906ae2b7400c800f0f661edc00280070f6222dc41f84a3094a016c5f780f505f2127401f87b5041e09ac5888395178601c445e8b191722075a00cc25d0d060a045928b310c1e007c45e8b1912c62cb441082cd0006255c29580188037002400384a30022008a00cc81106122d0a008c3f907f60e0c3e84007907e00143db868f092e26a43ec849d04861c844de800f0f6600fc3da826b1622002429d83950f1e2f0c10481af000e020c0458a3700ae24dc3d68a0d0f9e23f45c888c5036605141ab801717de006412984a30cfe00a40088ac117420de439e8b191666183c23c88c9094a209c1ff802f1065006600287b7001220fc0038083162228dc24b89a90fb2127412187210a76015c3e788c50412003c3c789bd126e23f40d9814506ae2e445a7801916221ecc0038a37107e00143db868f092e26a43ec849d04861c84004853b00ae1f3c4628209001e1e3c4de8083126e23f40d9814506ae00fc5c884f300be0e545e1812d09462b54252805b070e2fbc5d080030036026426784cd0d4e18bc45b872909e620943d683dd045204b4297801d02ea0cbc143401d93061c5200dc5370612182c07d862b129e2eec5d587e510422d1c5928b3080332b041bc873d1632006a003c7b3093206bc0078035041220fc00287b70d1e125c4d487d9093a090c39089bd0f6a09ac5888009072a1e3c5e180190e720f9c5f7801d158207645c8867f004628dc25187d3141a1f3c462854306ae001c1248ad510de239c012893711fa06cc39e8b191666183c252882707fe2e84001847910662324017c3c3106e1e3c25282210fe616042b3818b0dc623340d389f511590096024802f02ea128406c80b7016a067a003cb110412001400787b700121ecc41f81af00320074560803f0f6a0f9c51b849713521f6424e82430e421f4c3e788c50a860d5c25184f3172209ac01a873917de12644de805f041e1e3c5e18261030602841418937164a2b5447e886f0366239c39e8b311632183c4b18b2d057612944138663000e2d0c16580808047002429d87ad098e146200ec3e7116e1984251813880331ecc24c800f041220fc00287b7092e26a43ec849d04861c844de803f0f6a083c1358b1100120e543c78bc3169e23ec3f48147146e0cdc19d8937164a1a0c14080310fa623f456a87ad0f9e06cc30288c5070e0d5c598860f003200243db800509e620fc24e805f001e0e545e188b7025a128c17c80f5094a016c1c68bef00962e445d0852b01f60c2434a40198e7a2c640068bef002f2194251805a801b2e444b38ba08013002437c800d00561edc0448ad50f6e1ecc006883f000a002400b87b1164a0824560803f001e28dc49185c70f1e1a3c24e89bd138a230c39080190f9e23142a18bc30ea2122c27a8bef04de1e6400e8b910f621fa449b8b4f1246) (ReplayFast.packedGroup 6 0x94030801f056a1e1c155402f882e00bc04280fb162218ac245806e809f00c4410802f165a03ec043804e81232664092404b8eb62084025404f806e00d4027404b97220e540254085882e22a403380310109023e58888a8809b1d34026408d8f5e125c3d34083976e020a033cb2500cd012e315804a810b03ec410808481131294251801880df1d6c012882100de0aaa042c885006e013e0118061009d01be4428061003d00e60c98199007101162e3804500dd020e5de839680472eec01140619776018203ccacb11ed00965e18024805f245401740678c0e00ba032c8b10905018e2ca8b1a80bb22f458d40598026041a026c7770099015e3b5808480a70a14472404d8cc61c5c29f40419776017201dcb25008100e618386590ca900861ee87a4803706bc466813b0f7d004e009806e802300243d288cd0f7e05a40c4843d0075002600487b2801f2c9402940098f6200242ba87ab0ea21ebc11887a50a760ebc336805909a6100c08c82030d0900263d7849d0f5e0c3c3d480590f5e006c00487b7001e1ed4252820f028204fc3d287b10f5614ec02c84d307ba03d4049829909461074047400f89a6129400840098f521e3c3d2805909a61ebc3d58009124a24842e389bd008a1c840148abf146e0cc43d88039094a2c4449b807108861f4c04981b3020e2d3c1bc854306ae02243db808d060a2e843d587a913ea003c4d4878f072a2b54010404787ba1a5a00dc7a50f5621e43d640098f5e12743d7830f00b2013400d87a50f561ebc29d84d30f6a05043d8813f0ee20f7414c80090132083c023807900020a1415b87a50f5614ec20e831d0946205a00dc7ab0f4a21e43d6400980b21eac3d287af0f5221e43d6853b09a60f7414c87b701322c4449085c7137a01143908029157e28dc1988937088601c4083854306ae1e3c0d983790aaa2b240048ad515ba016c3da87a50f621ebc01c87ab0f52013410780590f6e1a3c09f81410ee20f740238b4f17862e4400d80570e9a1d2c49a405b8f021d1c2518166809b1ebc01f87aa808f1e943d887af094a024a01cc7af061e1e943d5809100b2011c3d887b50f5e14ec26983dd053209443d781c1067e083c43c85530f5a1ea42e7809900b603cc04980390a81011e3d287ab0f5e14ec02c84d30f6a02443d8833f07ba0a6412887090382083c51b8b11157e24842e38937088621e405980090aa615543d68a0d0f5226f446781410f1e03cc009807100c627d40d9858701b22e4448c809904262b241bc85430c3e04cc1ab808901262d3c07d8ba10c56006c3a389610796011c20081431442069c46c8b19006220844428bbb009a020c5ca8813164a2cb200dc7ab0f621c643db880700b21e9429d84d300ce0dcc0358065074609e433a866900360c9a049c7af001a1e1400c40918f5600fc3d740579622015a02cc7ab00b200fc3d7405b8f5201240ba82f103820f343d3811f07260394423805a811b0264008408b8f1e1e9a043c81312ba022a042c4c70a2211cc0f0406b816625ca02cc059107e1eba00dc7190f6e201c1878003013201ac1e9854b069a262c00d856d0e7d01ae0ba87ef011a06ac17b40578112015a02cc7b30f4a1eac3d7805907ba00ac035407f8aea1d443d2866d075e1c64347856b100e21343b2846507b20dac1b383ab0ded01ae3d885750ea21e9433683af0e3201ac04386b3023a119417f862f0c2a1a441b382f280d71ec43d2836b01720f3a02bc0fb1632015c018882080b3016424e87ae807300e415488910c060a7c18a40598f621e943d7809900b2003400c40598f4a1eac3d880590f6a1ebc19f820f01320f740e0806b0f5e1e943d48003013214ec24f87b709e60c3c38c868f04f219d433482b70fde1a0c295834d022a262c2b682210c2e1c0c1d1869701b603e4072898304fa1f82035c7ab0f621ebc05987a500b20cfc3da83dd0a76083c3db87190d1e201c33981a10d3e262c2b682210c2e1c0c1d1806b021e082a035c7b70d1e1bdc37386fe80b31ebc3d58059094a128c268874702ce1eda02cc06b00b20c3a035c49d0f5101663d287b10f6e0bf45a78443157e24842e389f500fe021424e89bd008a19bc2f789ff15aa0e54048878f16221eac24b89a908ba0dd4376854306ae2e8402c84a10f4a0bf405983dd094a1ed4107853b00d610f420e869f0a661a3c38c86170ada262a02cc937054a0de40448021957e24844de87a508860a945648bc3162228dc43c8457141a23640108b1901160162035c17509461e9429d80f900ca0e8c11083e90002206406e852700d6023a048c7ab0f5a1f4c3d2408f8ee21e9407c83a3033a00040cd89330f2e09e41b883ce80b300c402c408b8b822382018c78b00610226592802e80a7244c029890a810f1ec4336869b0d3a0674317897881071edc5d08395049d0206252801080ff02140144079850a149c1ac407791c6244a039cad510dd01c6490896f0f49015e3db8ba100ad017602e804c80a7014c1a3406f8b8e12da031c85d0f9d01463dc85f30efe1a8c186404b910a2f0c025404580a20112030cbc308bd01361cb804c80bb010c1a3883a809b008c0264057910a0e5402b405b8e121c0c2c4405380a6166202cc82111960b3431987dc80af18ac02540518ede172a027c01f0555013600f82b4802715643b780128097))) (q (ReplayFast.packedGroup 6 0x171c48c814500ce03ec315868f01222cb425284a300161d7c3ef400b800200a40068b4f0f520bc43d28023067e0f7400481370fa61eb44678ba11722000c0798921146e110c4de8071126e00545928499003a02bc058801307a6090408140078f6a2c3c24584f5092e210c3d3829f05422e840138b91126e0e541148ac1164a248400b89a908ba01143d3878f00ca002c2f787a50886001c3768543128603ec3158a370fa606cc037837901221d6c59688211026221400f40198dba1cdc035400f892e1e9a006c7a5001a1ed4251802b044500364c9802300020cfc000802f0f520024011862105420a7c007800100461ea401780090c420a8414f86a90f4a000c00680010e061bf438784a50f4a006c00482df07ce00a401181b10f6e19fc27988270032083c13380250cb214ac1a6898b01b6062c07281d3005a1a1c0cd81a5044215a42c08989010e216c0ab400f8f5a0094007402f879a1e9a013c009000206c4448894501ee009a009c7b7072a24842e3801312321c843e788c5028a250c07d862b06f21d6c410888500421e344098b2d11522b543c840298e1a0002012c20f0781008e3d787b909a202043db401f80461e3400f40218046007e041801e800b1ebc002849d0f51007e00f82b512d60aaa00ec0430081006e2a2804c8017002c00bc04510b900463ad80310916023a000c7ab0f6600dc3d487af0042000400780490f4a1e1426387b70d1e0f8c2518837092e1e9c07a805f0ed614ec02683e700fa24ec252822104a2154400b87f30b02004417c84af0a3e007436e80388023160434788b90d5e163a007c7a507c61edc25188370dd2015c11083d10be215f2000c08d005e1edc0108051041e002413387b3035e1ebc00884cd099e20dc26987ad006e1ea400781750d1e1e143d28089097a12942508221002e0364000818b0dc60ba4034805500da057c06e8908802300843d7800f0f4a0f9c29d829900421ebc25184a50fe61e9429d804d0f6e0f9c33f897b0a9601ec41b82210cb2017c0c88024801f1ebc25287a50f5e00843c287b70d1e02245608ad5006e1ea44de8071126e2484221805910de00bc00487b3093201142e389290e4200a416086050036133c26684bd1622239c41b84970f4e1e3c50689a904ca1e440338b91115200c415d80110e52099c0d784f30a7601341ca873907ce005c413818b0cb21b8c20681fd146e01bc46485c1001e00d44fa803a80371e943d780210f0a1edc0448ac115aa00dc3d489bd00e224dc490844300b221bc01780090f66126402285c712521c8401482c10c0a19fc1f380110e021a4c58888e7092e1e9c3c787ad141a26a4132879100ce2e44454803105760be407a86c90a76011c06c861f00361ce44fa8ba108b601dc0424011805e00243d981af09322b544908037137a01142e389290e4200a43d48071126e1e942218059058218143d780210f0a1edc0448ac110de28343d68b91072a1ce41f3853b092e1e9c4d4878f04ca1e4420b803d099a133c41b84bd0bca2c440198011146e019c454806f0062232415d85c1001e00d44fa803a807b1ebc01087850f6e1a3c3d2867f09e600dc3d483e712f600f43d2897b0b4100f625188b9094a088441380170b021964357858f00061d6435d4037893a1eba017c7af00421e941f387b50cba00da010c7af007e1e9443c8020804b1094215832280431ebc3d283dd0f5e014c51b89210b8e1ebc24e8497048624a44628021124a130401e878f137a26a422e81b3028a1eb402787b3174205d425080d9050a00940048049035e12643db804b072a2e4419d820f04ce2d3c56a890d005e1edc004807f00c20be409181ee805f2b043c88b25005d014e24b87a6809f00243d984990f6e1ebc3d28021124a012c01e8a37169e24842e389370886264c00989bd125224640388015118a051424b806f00f22b544558b250f6e0e545c8802f1741012e252804a8043002401287b300a62d3c01e8b2500422b5451b89210b8e24dc3d28443002624a446287b70e5a26f40388015121a246431187af00b60e5400484991722125c41f806f115600bc5d040218f5e20fc51b89210b8e002401287b300a624dc3d28443002624a44628919169e00f43d78021164a188c56a805b0f6e0e5424c8993092e26f4038801500de243445580611722013a030c7b70d1e1e943d7853b00121e542d985b507ee0fa2027c41715822324031804e80b71edc432804b89a2016a01ec7a9093a1eba012c7a510f2009201bc7b5007a214c3da87510f6e1a3c27987a5075e14ec29188290daa01d401b83d10882032c34f814d121e1d1201ec7b70d1e13cc3d287b5075e14ec29188290daa01d41d88441019618d43a2402580961ebc4928b4f00e61e941148ac1146e24842e389bd008a246449488c50a861ea43da87b7072a2e443d784f509162c3c270821113521e3c22e8ba103660de401e80fb0c560094155801f00c222144108b250eb501ce24e87ae80971e941148ac1146e24842e3808b137a011448c8929118a150c3da87b700121ecc24c87af09ea122c5878b4f17422c94025807311cd022e24e87ae80df28343d389a90f1e118200ac013141a1eb400a808b0365012e5c8803d009500de3da8751018100d601b803500dd021e4c4864a809703ec025408597220e5401b888500df) (q (ReplayFast.packedGroup 3 0xa400487b70f4a1ea44de80070f6e008c0048001001a04dc279833f11ca1a0c3d283dd0f5214ec34780030a56002c38c8807001e1edc3d286e10db60062007c98b0b7a15b42dd83f70441002e0008023001a1ea40078b9100122e8416f87b7072a24844de80450b8e28dc0d887a5005204dc3e9891900e2110c49b8059002a05145928267169e12645608757109e125c0378999082e019c00880fb104218ac442800b1622122c27a80210f1a204c59688c900b9002e00487a9001a00040118ba117222d3c5928921146e1e9409b8443137a01c401487d3126e005402c884f0932266420b8011104222143db8395008a) (ReplayFast.packedGroup 0 0x7ab000a1ecc3d789930002008c006833f169e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000008008000000000000050084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000008008000000000000050084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000008008000000000000050084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 102, 159, 171, 206, 215, 229, 235] 0x82000804000000008008000000000000050084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
