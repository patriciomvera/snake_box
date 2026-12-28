import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12781e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x14a8e4)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11462126a)) (leaf 0x19e334658c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xfbdf03de)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x188f0a2ac)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1376674cc)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x16f6d729e)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x125643274)) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744888d) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x107607262)) (leaf 0x1a631c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x148e8a288)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 54 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe6dc6250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1656c3298)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11be3026e)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x14622c41803) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x101dfc260)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433849) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x13f677282)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf4de2258)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17aeee2a4)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13d84a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14224447889) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d613424)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x14785e)) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 51 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe3dc037e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1616bb296)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11762726c)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xfedf63ea)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x2b7)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x13b66f280)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf0dda256)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1518f2)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x129e4c276)) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10a60d418)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14ce92522)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 50 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe95cb252)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1696cb594)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x139842)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15226444809) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x103e003fe)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b435863) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1438d6)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1422744d895) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf8dea25a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x181efc2a8)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x133e6027c)) (leaf 0x1ee35c69857)) (.fork (leaf 0x1a22c448889) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x110619430)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0xea1742a815) (leaf 0x1576a7290)) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 52 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 20 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 59 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe2dbe37a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15eeb6294)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11562326a)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12f82e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x18c7112ae)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1386694d0)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0xeedd63aa)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x10215d) (leaf 0x1508f0)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13b846)) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2744680d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10960b414)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xba16c2684b))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x149e8c516)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe7dc8250)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14d86a)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x18628c41803) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x102dfe3fa)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14267d284)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x12d8aa)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e6f52a6)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x130e5a27a)) (leaf 0x1be3646b857)) (.fork (leaf 0x16224446889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x134838)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x1546a128e)) (leaf 0x1d239464869)) (.fork (leaf 0x16a2a4528a3) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1288a0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1626bd578)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13783e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xffdf83ee)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2bf)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x141852)) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12c828)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1776e75cc)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10c611266)) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1468dc)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 50 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 56 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xeb5cf252)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x16c6d129c)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x13623445883) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x105e04262)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x146685286)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xfadee25c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1857032aa)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x134e6227c)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x111e1c436)) (leaf 0x1b234464889)) (.fork (leaf 0xee1cc33837) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15a6ad292)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b452825) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 42 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 48 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe25bd24e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x15e6b5294)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x114e2226a)) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xfcdf225c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1578fe)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x137e684ce)) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee5d5254)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1706d929e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x126645274)) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x108e0a264)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b42682d) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x14968b514)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4d897) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 49 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 25 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xe75c7250)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x165ec4298)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x138840)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x14624c41803) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433849) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1428d4)) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d81b) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf5de4258)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1538f6)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12fe5827a)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a224447889) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10de14426)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x15369f28e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227448821) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 51 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe45c1380)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x161ebc576)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11862926c)) (leaf 0x1da3346588d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xff5f73ec)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x2bb)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13be70280)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1422644a889) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xf1ddc256)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x176ee65ca)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13c848)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ae0e41a)) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbe16c2b853))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x14d693524)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(start h 5 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 18 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 56 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xea5cd252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14e8ec)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x121e3c272)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1922a444809) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1318b2)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x145e84286)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2744d895) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12e82c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1558fa)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13466127c)) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a625c49883) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x110e1a432)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc39857) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x149862)) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 32 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe35bf37c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14b866)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13683c)) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xfe5f525e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x2b3)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1408d0)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12b8a6)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1736df2a0)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x128e4a276)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x109e0c416)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf61ac2d84b))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x14c69128a)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x129822)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x168eca29a)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11f637270)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15224444809) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1035ff3fc)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21c434865) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x142e7e284)) (leaf 0x1d6394718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf7de825a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1548f8)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e84c)) (leaf 0x1b235c4b857)) (.fork (leaf 0x16228448889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10fe18268)) (leaf 0x1a232463889)) (.fork (leaf 0xfa1d439855) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xea1642a815) (leaf 0x1488e0)) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 52 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe65c5250)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14c8e8)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11ae2e26e)) (leaf 0x1ba3346288d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x130830)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x13e675282)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b22844c889) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf3de0258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1528f4)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10ce12422)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x15069928c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x12a8a4)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14f86e)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a844)) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2744688b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x106605262)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x144858)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1568fc)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13f84e)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x113e2026a)) (leaf 0x1d236464889)) (.fork (leaf 0xfe1dc33837) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15b6af292)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 48 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12789e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x15deb4294)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114621440)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xfc5f13e0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x15787e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x137e6827e)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xeddd4254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x16fed829e)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x125e44274)) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744888d) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x132834)) (leaf 0x1a632c61883)) (.fork (leaf 0xda1942682d) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x14968b288)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 49 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe6dc638a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1656c3584)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x18622c41803) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1025fd260)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x142854)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17627c4e89b) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xf55e3258)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x153876)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13d8ca)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x10de14266)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x1478de)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744c821) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 51 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe45c124e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x161ebc296)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x117e2826c)) (leaf 0x1ba3346584d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xff5f725e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x2b9)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x13b66f4dc)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644b889) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf15db256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x176ee62a2)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10ae0e264)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x14d69328a)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(start h 4 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe9dcc252)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14e86c)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1398c2)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19226444809) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x131832)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x145683286)) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf95eb25a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15587a)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x133e604be)) (leaf 0x1ae34c4b857)) (.fork (leaf 0x340580a012223846010) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x110e1a268)) (leaf 0x1a232462889)) (.fork (leaf 0x1ea1d432855) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x157ea8290)) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 47 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe35bf24e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15eeb656a)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x115623444)) (leaf 0x1d63346588b)) (.fork (leaf 0xf61cc3585b) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12f8ae)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x18ff1862e)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x140850)) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x12b826)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x10c15d) (leaf 0x172ede2a0)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13b8c6)) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2b44680d) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x109e0c264)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbe16c2784b))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1458da)) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 49 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 55 5 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xe7dc838e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1686c929a)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x11ee36270)) (leaf 0x1be3446784f)) (.fork (leaf 0x13224444809) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1035ff260)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14267d4f8)) (leaf 0x1d6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf75e725a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe619431843) (leaf 0x154878)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13165b27a)) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a224446889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1348b8)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439855) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xea1742c855) (leaf 0x148860)) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 52 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 36 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xe5dc4250)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14c868)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1378be)) (leaf 0x1a23344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1005f93f0)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x63e)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1418d2)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12c8a8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x152874)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12ce52278)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10ce12266)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x14fe9828c)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(finish h)⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12a824)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x16ced229c)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12363f272)) (leaf 0x1a233c668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x105e04406)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x146685508)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xfb5ef25c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x15687c)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x134e624c2)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1358ba)) (leaf 0x1d234464889)) (.fork (leaf 0xee1cc2b837) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15aeae292)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d452825) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 48 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe2dbe24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15e6b5568)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x114e22442)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xfcdf23e2)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x18bf102ae)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13866927e)) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a815) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xee5d53a8)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x150870)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x126e46274)) (leaf 0x1ae35469893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10960b264)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e2844f88f) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 17 6 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe75c738c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x165ec4586)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1388c0)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x18624c41803) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x102dfe260)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21e434867) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x141e7c284)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12d82a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17def42a6)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13065927a)) (leaf 0x1be3646b897)) (.fork (leaf 0x14224446889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10e615428)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x153ea028e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 51 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x128820)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1626bd296)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x118e2a26c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x102a03) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xffdf825e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2bd)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x13be704de)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf25dd256)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1776e72a2)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13c8c8)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1338b6)) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x14685c)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 29 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(start h 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xeadce252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x16bed029c)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12263d272)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x11e23445883) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x105603262)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x145e84506)) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12e8ac)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x184f022aa)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1346614c0)) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1a626c49883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11161b434)) (leaf 0x1d232462889)) (.fork (leaf 0xee1cc33857) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1498e2)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 60 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xe3dc024e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14b8e6)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1368bc)) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1f63ac5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xfedf625e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x2b5)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13ae6e280)) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf05d9256)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x173ee02a0)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12964b276)) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10a60d264)) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x14ce9228a)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(start h 2 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1298a2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1696cb29a)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11fe38270)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19224444809) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x103e00260)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x142e7e4fa)) (leaf 0x1d639471863)) (.fork (leaf 0x17627c4d81b) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf85e925a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1816fb2a8)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13365f27c)) (leaf 0x1be35c69857)) (.fork (leaf 0x1a228448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110619268)) (leaf 0x1b232463889)) (.fork (leaf 0xea1cc32855) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x156ea6290)) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 52 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 20 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 47 5 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xe65c5388)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x164ec2298)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x12622c41803) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1308b0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433865) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x13ee76282)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf45e1258)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17a6ed2a4)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12223c46889) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x10d613266)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x150e9a28c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4e821) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 51 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xecdd2254)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x14f8ee)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13a8c4)) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44688b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x106e06262)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1448d8)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xfbdf025c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1887092ac)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13766727e)) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x113e2043e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee19c2b837) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x14a864)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 28 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ea619c6650b1a165433181d1045130c65948b5716c530be297871d0a59301e60386629857196c2538425185530b6170866a9857196c1a3860f087930a602383890cc5309e32e80cb059e2e9a612c0cb052d308e32e840108a5308610b821316c1307e07f865c983b11ec60c4c1b8a621c6429a4c198a8214ec5b14c178a2218742964c15868a15042924c1384ce0ba2608c3bd0cad303e1378c0d85f20b72602c57b1809302e332823d045230260f181e516b9301e5a78559180b15fc5b14c038782195a600c66105f22ffe029812c97f309bc334826904f6199c31a8bf897fb18e41724bfb85f60b725fcc4d10bba16fa5fbc5450a8e2d7a5fac2dd17e707840ef8b5c97e308f432b4b4f8cc615545a7855897df074c0e78b5c97db19940d78bb697d72a2c54d4bab975624ea5f4cbab12712f9e5d5893697cb2eac49a4b7196e221925f1cb7110c52f865b8886097bf2dc442f4bdd96e221725c8cb9110ad2f6e5c8885497b32e444294bd7972221425eacb91109d2e0e5c1883897a72e0c41b4bd1970620d25e7cb8310652f365c1883097972e944144bc9971e1f425e3cb8f0f9d2f165c787cc97872e3c3e54bc197361eba5cacb950f3d2efe5ca879c972f2e5c3c84b8b972e1e3a5cfc781173e2e2c3b94bbd973e1dba5ddc653032d2ee627385cc976f08dc1144bb583b62d725d9c3ff08b52ec626785dd09fd2ebe0528658975b2524274894a975724c45b58932975320ec1fc883c974f03ec32e4ab18cb2028455880a696031e9c3d48b87870e197a5c0c05b0cc12e0e4168b69105d2e46425884d171b2e342018661019e19a25c6c65d019a19825c4c83b0d5a20f25c2c86710d22e4e07380f10cb6107432e4b7190b22dc442d4ba39032205c3f586a90fd92bfe400809910052e965d288131002200c5cc8ba5173a2e3c4098aff0f821f443f18ba5171e2e6c4098aff102a1fe43fd87eb0fda1f7c3e78ba30f7d2e663ea86a50fad2bfe40188010f6e1a543dc4ba5974a2bfc5c787d3173a1f145cc87b5172a1e945c98b8517122e345c88b8317022a6454b873497032e043a14b8397061d425c8cb910eb52e365c6876897132e243bc4b85970a1e225c9cb930f2d2bfe5c78b9d17362e545cb87e70fd21f543eb87d10f821f0c3db87b90f621e7c3c88aff17162e1c3b887730eda1d84580875e95ff1e043bd877d01362bfa5d2cb8f173a2e6c3fe87ff0fd61fb45d087e30fa21f0c5d1c7af0f4e1a3c3d44ba18fda1fac3ea869f0fad2e7e5cf875d16ca1d7a5cfcb870ec12bfe1e48658971f1f1c5b787c8973b2e6c5cc87b297372e6c5ce8b8f17162e1c3c187850efa1dc43b9876d0ec22bfc3af4b9d972e1e4a5cdcb950f412e665cc8b9717261e525cccb950f452e5e3c58b6d0f192e563cc8b670f352e4e5c28b8f0f0d2e165c48b850eed2e265c68b890ecd2e365c88b8d0eb12e465c88b93152e2a543994b9397021d025c8cb830e9d2e3e5c28b8b0ee92e165c48b850ec92e265c68b890ead2e365c68b8f152a2a4c3984b8f97021cfa5c6cb830e992e2e5c28b870ec52e165c48b850ea92e265c48b8b15262a443974b8b97021cf25c4cb830e952e1e5c28753170e2e245478a8d0e552e265c08738970f2e0c3a34b85970a2e1c5488a8f0e592e1e5c0873a970b1d245c1c6530e892e06327873696ff0024374800a96fb0024373800a96f70024372800a96f30024371800a96ef002436d800a96eb0024361800a96e70014343800696e30014342800696df0014341800696db0014340800696d7000433f800296d3000433e800296cf000433d800296cb000433c800296c71954328867296c3194c327867096bf194432a866e96bb193c329866c96b7192c0054b598c92002a5abc4fd000d2d5627d800696a713e40034b5189ee001a5a7c4f5000d2d362798006969713c40034b4989de001a5a3c4ed000d2d1627580069687130c0014b418982000a59fc4bf00052cf620b8006967710540034b398826001a59bc411000d2cd62078006966710340034b318816001a597c409000d2cb62038006965710140034b29873a001a593c39b000d2c961cc800696470e5c0034b21872a001a58fc393000d2c761c8800696370e3c0034b1986ee000a58bc37500052c561b8800696270dbc0034b1186da001a587c36b000d2c361b4800696170d9c0034b0986ca001a583c363000d2c161b0800696070d7c0034b018672000a57fc33700052bf6003833500092bee003833300092be6003833100092bde003832f00092bd6003832d00092bce003832b00092bc6001832900012bbe001832700012bb6001832500012bae001832300012ba6001832100012b9e001831f00012b9618c800895c7098c0044ae18346001256fc1a100092b760cf800495b706740024ad98336001256bc17b00012b560bc800095a705d40044ad181aa0012567c0d300092b360688004959702dc0004ac9816a0002563c0b300012b160588000958701940024ac180c6001255fc06100092af602f8004957701740024ab98082000255bc03f00012ad601e8000956700e40024ab1806e0012557c01f00012ab6002801d000d2aae002801b000d2aa60028019000d2a9e000801700052a96000801500052a8e000801300052a86000801100052a7e000800f00052a76000800d0005) (ReplayFast.packedGroup 6 0x4cc3304d838b82199a6c0c5c30ccd35fe21d865a9afb110432d4d7b887a196a6bcc5c50ccd35de5be864696ff2dfc3264d7588e2197a6b9c5bb0ccd35c605186589adf028432c4d6d85be19aa6b5c3d10cb135a65b383789acf0f5432c4d65879619626b1c3d30cb135861e686589abb0f3c32c4d5f96fe0c7268ec2a1054a19d25ccc6670c2e331c6554d4580520d2c32d4bd197a2351441088231032205c5d18b991a8a20845d188171032208c1ef86591006201c3f88d1d0faa020c3eb4b998cae02b440088070fe234745cac7d50fae01ec3324d459a8a2e54401880117322e544008d5f1a8a357468e87f30fb22f0c6808b01177e2e2c68c8bbd0ed61a243b64d5f972a20046a286570fda1fc46ae8d1c97331fac3f88b991a3935763ea806f0fad356e07b865a9ab301fc03e8b5c9aaf195c2528385182135561208c369aa7197406081091881354632c816d005e02826a7c89d08c2227a6a6c0a70cb12ece32e845d1765352e30f8d498c021c7c2fc4d199a321dfa5cacb95101534366868a609a8f343452f4d45972a2032580cb010f55340668087ba9a87198402c816d1a11350633184d30b1e155269fc4550cb934f616a82c90ce934ee331824109a6157269cca3d0c4228fa69bc46502322d8c69acb7316c134ce48d8aff123134c647b88d711bd34be4c58543131934b633282270d3a08c2695c0cb053532e665c835b0cb134a63068cfa9a4f040c32e4d25838e08b2691c22d0d92089a690c549181b30343354d1f85fe34225cfc2d301ba0aea5e5c421084e2d7a57fc1690cc12e860ac8148971f04a40938b5c973b2c2c589851e973708942c08662974b2d9419d4bc7886210ac5af4bc98a06182c2944b838cbe11dc381847297230fbc2384ad795962b5c5ae4b718c1616bc6694b89842a084433a4d1b9a362e245b88b9117a621245c18bc9178e2e945cd8b9d171e20a440b882b0faa2e8457f87d70faa206440b87a70f5202241d8865695ff1ebc3e18aff0fae1f5440c88170f6e1ee404b83c50cb12bfe3e887bf0f9e1f943fc8aff101d2f1e5e387df17962e8c3fa4bc997962e8c5e487f910222e944154b89970a21ca68dc887110a346c43a8b8910ed346e5e9884517b62f8c5cbcb8510e12f4e5e98b97172a204468d8bc90ff52e5e4138b9510162004401882510321aac40b4b959a361fdc3fa8ba11a3b2f143ed4d1b978a2f1c3f04bc5978a346c68e8b95172e34645cf4d1d96021eb268dcd010f79346668c86590ef60d6c3be4d198ef632e43be4d17924a2dd44934d1592aa2dcc4ab4d1392c2141c4b14d119a2219644f1826113c134464f085a313c5343e5198611146934363358a5d19a2296a5e0ca7b16fa29f2685ca8316fe2a125e4cbc70fca2f246808b9d0f812f1e5e38d0b16022f02685cd010f7d2c063d3865f0f522c046148656975b252c5d68669032a2522684c12d0cc1341e1fb84709a0b030c08481029a071974086802b183d34063db8b810f7133fe40b881907ca0f8c5b14cfd87fe116267dc6010e4217ea67cc4750cbd326e32b823f046e326c6084cf794360ab450e4cf58c1a17fa679c66716aa2d342df4cf1971a2e040964cef8cb23314676c39f07422d7a674c5030c1617fa59fc66307020e842ab8b3f16bd33ae32e8625184633ac2718ce899d732f42964ce998462d7a673c511189d339650d82a314392c5632e8457165a2c545b14ce38cce170438a85c29653196458f8b290799338666d847d1879337e2a9866299bb11bc32f4b2d8cba3294596845699b711fc2418c1899b307140e18b6099af01445b04bb583ae2ed266ac1350cc1334e2fd870d0c0533461788cc70ccd333e171866a999b16ac2d68b5e9997079c3324cc98cba2cac5998454998f18dc32f4cc58cb20f3c58e8cc387b22d8a660c3bf0cad32fe064812c997b14342878b5e997701b432c4cb986ba00d432e4cb780e201d45ae4cb584f209dc5ae4cb38b461962658c6630ab21c542ad4b1d8cb20f3c58e83ca995f15543314cad85de09a41744cab8b7a199a654ca1b0bc22872653c5850b0e2d8a652c4530cb9315e0e58c569947298c1808a6499431abc0804c9f8bc6179433b4c9d8b6616c45af4c9b8702198a64cc5090a41325e45188b8992b10646114c938de60f52648c0a90cb1323e2ae8662991b139c3148c2e9917099c6314c89855e19d2643c65d18821ac460f4c858ba21c642ea4b79948e2de45244c838d7a0522640c163188531fe4de8219137d31f6133866698f7072c1714c798cb21a440524c778cca08ac368822698eb106c2ff4c73934226b25bbc9eb16ee27b2634ca6718d131c633281d9044d31be13782dc98db1b4c1724c6b84d20b7a624cc4914e131a66248a6e98cf176c2ec867698cb12dc25e8c430cc1318e17782e698c3174c3344c5f87a21bc41e94c5b8cb6129c62d4c5d830e317262dc42518b5317626b866698b7196c21f8b330879314e629865a98b3168c1ac8c4698af0bbc1704c55861e1992629cb3b166e10ea628c3f316c5313e1148664989b11a41f34c4b8a421c7428f4c4994d62dec5364c478cb20f2c37e83cc987730ec32b4c458daa08a2621c11f028d3106082865c964f2c9c59a8b62987f089c3324c3d8a7a14fc33b4c3b87721bf41db4c3989d219a261bc22b0cc930d632d843d0e0e)) (q (ReplayFast.packedGroup 6 0x3a3e1a183d919813a36333860b0b4a326a745c65907ae0e2c6b54e898cc6134c31a8cae9d0f0e346b44e858cae16341a38657070a12ac6dc4e83883610cc5d0865a9d03199c26983f7173139fe33082ff0196350a73ec659010205946b74cc78c72331c3314b239aea2c8c67c4e7b8cae0f5c1bf8c109937199c7268e589a83198c31a8d4097e32fc411e83d7193539e66ed8e7785f6198273ac07300ee2d72739c6190c0e180a738c07300ee38fa737c125024638b2736c3f50bd635ca735c11f1c9d2e9619e8ba49cd32e0402c8d64990b32143344e678a5a14c45a38b149ccb108c20f8b5e9cc719ac13a85b50cd1398621786250bf138ee6ac8e3a9cbf199c31a84d31b99397632b838107ae304272dcb631832137429b4e598cce35e46c084cf1caf0fd45b14e559b022d446554e538b4e16a45af4e5189962daa727c0791c6539362ee85df16c52e1e5c3865699ab19846c2869719a9328632e8ca1183d392e0bf8db09c93008c03b80db1b392b160c88db09917322c3354ac7958e2b146ed4e478cd60bec6ed8e45824a048c5ae4e43830236c2720c109021a30826d5c0c51b5538fe139827116b9363e6c786b31ab538f6084810d16c138ee12a82329c7310943078cfa9c6f09b471ac2ef05d138ce0b1815901b2054a663ccc705e6199a694c4251a5138c61d58d689c5f09142c786629c5b06e40dd8b5c9c5713845b54e299386271463f89b31346269a713c66905fe03246eb4d1792de26025f2cbe51a2d343647788fc9783231c46d4b3f918e23825e6cbcd11712e165c28894960321ec44a4bbf970a223a5c5c87b111d2ef65e78bbd11fd2f3e5e78b8b11e12f3e5e78bbf11b92f3e5e78b0111912f3e5e68bcf11752d0657d8af916521964662839f19de2d0459f4bcd97aa2f344524bd5970a2f544484b8597ba2e1443e4d3788c6045c69b4c4d885216a45b4840107de3132687c17300952f1618b824897a72f4c5e24d0197a6201c6808d0f103d2f765e98bdd178220225bccb791a1937f65bc8dfc9a2334446fe4e25942e289a711ca191449388650b8a249c3f27f45054e1d93fa282270dc9d3175938664dc89c89c2f26ec4e34e159372271a709c9a1135d38464c389949c1f26244ca4e0d9312265a705cd1312f12eae4848baa9c13242c5d54e0791ce23e2702c8c111a5346e68d88b09c07346c4574bc5900e2f725e9cbd3178a1f725e9c7d90fe52fae53a8bea97a329cc5f54bdb94ea29e25f1ca7314f138067008898972f380444b4d1b9c02346c44d4bdf97be21fa700ce01172e2f8c5ed8bd117a6211a700cbdf110537fe5ef888097d729dc5f54c4994d23122686ca591a1937f652b8d0c9a8f29546a34d1994a6351a5bcca3116f134465178b7897af28b45eb4bd994562f625d6c9df175934564ee8d1496ef276c5bb8d1113c92dde5bb89ee9a27251c6894be1928a2f82699c9431a65345e4a08d169757245c5d54be9922a2fa25f3c91317cd2f964888be4977b23b45c5c8d9177f2314580c8b7179f22845e6c88d17ab2e1443c4bdd903a34025c2cd0f170a2f745ea883f10362f325c2cb8510d5343e4028bc18fb21fba5e1c76d1785342e3b58bc297d72fac6858bc11501342e6858a8897d72fac6878bc114fd343e6858a8696f32de45228d0f14752de65bc8a4e97af2f5c5218d0f14712f5e5bc8a4c97b32f645208d0f146d2f665bc8a4a975b2eb468889e8975b2ddc4f94d159a2a34444f34d1596ee27c2689cd131a2a2eb44a94d159a2a257a689cd1312d52f865f08bd9175a25425eccd1512b92f8668989689a6734cc5f08bad129d2f8668a895a9a67344c4b34d179a2e34cc5d6894c9a6734544ac4d179a2625925d5cbab1a2e34cc4914d179a2e24ba5f4cbe917c234cc4904be19a2e24b25f3cbe717c234cc48f4be19a2e24aa5f2cbe517c234cc48e4be19a2e24a25efcbdf17c22f444218bd897bf2e144374d019a022f7c5eb8bcf108134065c2886c97872f0c6808b01177e2e2c5de8d189bf70fec32f4df98b46098432c4bf58cd60bdc5fa4df796d203ac06280b89beb03945d04d3b847634ea67ec65d08ba33f26f9c665046e3492659c22d04b632ca6f8cb6700ce014c0214c5798ae19aa6f7cb6700ae010a6f6cb67008a07340214deb8cca16742cd8cbb045d37a65b480e9018e02e264acc950cb9379e2d18c7098b3316432c4bb196e62ec2607cc0f0cd5379623181171032205c1f083df1a6e02bc32b4de3841e1a4c1044de18cae0eec37b8c029bbf052435b814c9923197c23b86f908e931e663c8c909bbb115c32e4ddb85ba19aa6ecc2e70cd5375e14b86689bab11cc32f4dd388b219726e8c4430cb5373e0fa866296d72dac2624dcd8b7e199a6e5c5cf0cd137262eb86689b8f17443344b7b96f619026e2cb7309fd370e2e686689b8317543344b7d96fa0c6a6dfc2310cc936f611786649b7708b43324db98772195a6dbc3b70cad36d61dd86569b67155c3314db196d605f26d7c5590cc536b65b683729b572da405c4da983ee198a6d3c1f90cc536960fe86629b4707ec3314da196ce010a6cfc0950cad36765b280209b372dcc0d24d99853219a26cbc29d0cd1365614d86689b2703f432e4d9196da00ea6c7c0f50cb5363607c865a9b172da41f34d89826219826c3c12f0cc12dd65ba81769b0b) (ReplayFast.packedGroup 6 0x1a406d8f1c9f332f545e68c971dca22225bbc9c11ec33d844e68b769f2f39343344f958cae30443758cc096772cec5b14f9393161b3c4c64f9186b214c27c7c3110cc93e3621a85b30bf13e2e2738c169f1302b41f18656998f331c32f4bb98c3a2ee27c3c0e101c62d726e9c3f70c1a32aa6cac8df11e53cee32d83471e753c8e32b87ed1e453ac65eb8f5f1d613416682865c9baf375c56e8d949a7f19741ff86291a7e1c2c6e94efd83aa05fc0d38efc995b072c17d8cac9f0b053c34d814698bf317c32c4c89854e19d267bca1b143a33dc6444f8391d23d344754f6b9ed60fe432d4f8180aa36827bfcf5f1409369e3628da69efb0e045b14d71855217843344d6f9ade1a646b84dfb8cce37ec6b94f7b84161b1c1044f798cc636943468da89eeb3dd43334dc78cd237243828dc69eef01641054b87894a0e146dc4c2998522e1a7bacdcd0e0235e27b9cb6d043a2d827b8c02b16c12dae2728b6a9edf2c8c7954f6d8c163c6a55ec16d174d2ebe5d78abd1add3dae05f8dfb0ccd3d9e2948e911ecd3da6269860b0a523a4c7b3cb5316c53d9609086609ec719ac08f8bfa979f16342ca8663038e36fa6ffc89d113e045c08c8b609c37097402c820699870f5c6614ea786b23572725c1c90322392a68ec65b07ee18346bd4ded80ae37b2635c66b05de31aa566c657074a3042791cbd317ba3c8c4004ef78cba18a46118ef7185d2e6633384cb1731365e3348dd71b2e2b3468e4db38cc63c546d94d399a723a9a717ce2f1c352f6669c8bd896ef38bc5bb4ea99d5237fa5f2cecf17c934ce7678d3297873aa45e18bcf12052f867678be09c173b3c7054b979d522e5a5efcea917bd2e165e18ea9170938067548e00977f2f0c7548bbe977b3aa45e18bbc9c3f2f0c7548bcf11f92f367548bc317992f567548bc317a92f767548bc317b92f4e7548bc317a538167018e049a2334e46884b799a722de26fecd391bf92f5e69c8bd69e0f3c1c70f4e1d9e0e387268ace2f1a292eb671789d517593d8678389f89ebf3c1c4fd4f5d874e0ea45af4d778b2635da7a4c4a51e913d6e07480ed16b93d660658d849eaf053c35381509eab0e842188ba49ea734c446188ca9ea3181c30486769e9f196457b834d19893d36242848116c53d2e3348b631c9a13746304f49896e10bc24f4c39832a30e276dc4e31db536be6d987111b5d3d1e1ac86290a5930a6614865e9e8b06b40d88b5c9a4b199411d8d249e8703845d04d239a4619927a0c81907be205a5cac7d50fae2e541d286569747198c4d28c7f17453cfe0778f3d82c6053a79dc4ab1af53ce65e18ea917aa325c5e68d4f11153cde32e81630196349a62ec5010a0a2d7a685c5030bfd346e2f082ab0cd131166228c369e67182c3014ee99bf231da701cea91c063ba44448ba91e66346a774cb971a352ea677288749e0f27d473189f69d5320ec754883b107a3c1c5d4865e9e0f02fc32d4ea98cce37ec41e4d399a7219a451f8ea91e0d2f0e5e18ee90cae0d246854ecf9d9e31743314e2f93b2275c7178f358b2a195a799cbdf1c013cc607282cd05753cbe6a78876962f198c1c1858719bd2c6658c8b171ac93cb633582f719153cae2f585e916c53ca616d82cf0bf939b673686669e4f0b6c16786029e4b062c1098de29e47206405688169e43199c1fa84cb19553c7e0c98251041d3c760118d9c9d673acc3324f1b8cce2d8c72c84cf16aa14a2747c65707b20d0c7478f198dea36d278bc3db07ba19da747ce8f0cad3c5637b8c8e9e272d4c5a68db29e2319645b1834f19893c3e32e862506b22f1c7334ecb84a237e460c8ecb1cb53c36333865f15ea2be41fa8e59167a33e2785c2cf05753c2632b84ab068e30ea764c2510c4a3b22783c6250cb930d632d861707ee30d2782c667069e0d545b18b5f07de33ca781c62506b214b2780c65d0062197416c80cb01da2e9a77fc4b10956052c06c865a966b35d459a8dd49dfb063c6d84efb804a367277ccb13161e36da77bc4e316bd3bd65978d3e9de719940da8ef184a234b2777cc1916c6133c2944eed85f20ba275dc1631d7535860d881ad1dad2c6e2638b6a96432c8458d8d609a03227408a889e9747269c4d989c097a72f4c5d18d009dd70a046ca4ee99a1635145e14ee7943617ac50e4ee5913a044444f4ee3937a087c4df4ee18cb201646b74edf913a119444f4ca7937a329c4df4caf991e2c946574edd89a6182c74c4edb89922daa76cc2db0cb93b5e08d811d16b93b562dc8d749da714c438b85329da30d3c2984c5d927a317449f4e2f93ae38bc4ec4ecf927a135449f4ecd89a6171a765cdf904aa306c1a786589d9337e412a853106b21962763c3f50bbe35ca5e4c4d317913b161be8b5e9b3f30a41c28d9e9d872cdc67c4ebf9d7e1962760cccd19d13afe0b58d6e9d7b26d44e14ebb81de051a75cc0311c913ade0b28c429d6b30645b184db0a6d3ace11d8c4e961b35ec5868d7c9d632814757ca1314413ab612c8d2c9d57139c30e853697372e6c5b04ea9947a0b6c51f4ea79a222f5c6248d1917c631a45e84d1d9a3a2d82752c1b703662e3a751c6651b761b2c6274ea186b2323274fcc1916c6133c5e44e9d86f635a274dc66500f208ec6dd4e9999562cdc6bc4e97828e1ad40a64e95981a19a2749c60b09a63a462908b0f0a51))) (q (q (ReplayFast.packedGroup 6 0x329a709c66709a240b27becdb31ef92d2e5a58b949e9f330c7a7834d1a731bec6b34f0f997a3c3a6adc8e911e537766618c1096232c145888ddc9deb071c5f64cc99992337459c8ef49e1f19741ac859b163a3c3a7cacf9519820d246ad4f9982aa05840a74b958a661bcc29b4ba586aa2e9268ccd1918d1413682686649de70764779503da07a2e547cc4f39a07a2e5479c4ca3994634e25e1cb95207a2f0a7e6cfcd1c2531ce7e68c72970b2e545c24bbf972a2efa5decb95207a2ef270fcb95207a387a5e6cb95207a2f325e9cb9517a5325e81e8c969c0b40f47024e03a07a380c46088d49893328c6244c69994631a282ccfcd1339415e81e88be987b40f445e4d6b9f9a267a744c58d1d11324e6498d6a983b166c1aa852c99c3338460e8c3c9bb319ac6ec86bf1ad9415632c8259187d414e62786a31b7d2cae12c8081187d2cde33483ff0bbe3702597c669165e337459b8b2b1b8141462cd8f02a09f356461f504d84aa31c2630c6590746166c7458f10965f2cbc59e8c60a0973b5c7274d719ae22dbc795504980f21992823cf6b1b9a1c9c6fd4e6786b22c747334cd58cc2032c66a4f939f2625f2651cca30cc134c64728d30a08b197c29d854118320dfc821cb27208330443768c029d872cf4761503f827219825cecb9d16261c7c2934dd58866037c32e4b279aea2c9c6ea4dab817a36aa81ec8b31eca22d27a9c8d711c63d4a81dc66b05de07446b650398cd6076417d90118cd640446ed50379ab2196281ac4b70cb140ce12a8658a0633dfc5094c578cd60bec62b4c758c1e31d2817c42f1a9540b633385dd1af134366868be49eeb199c2ee8f74a057083434b820ea0532d1c5aa8dc6a04f23a409b88ea9b2b04e446188eb11963652812c16501023a5a811c16501ca0564035830d02a52d5e5a48b571b8d40863328dbd0d9a36ea665cccb187d350e17d8d429e4716546df4bd5972a19644008f4117a92f765ca8bdd1e452e563ea87d7172a020c32c501f919a237c6e54c7b85f631ea7f4c0591fd140767e38982a037198c2c6838519bd31ae177826918d61afc6ec501980da36ea80bc5090a162d7a80ac057040d404e333860b1af1404636e8ccea01f07ac107500d88d211ac5af4bdd97ba2f4c7a088029fef3eac1288ff6a017187c2d285fea01319946df86a71b7937a671f8de8a00f0dfc66e5005886a362a6e0cc610e363702801c0eb01e6302270dc19305fe386a800cf8317cf380447989009ec336b45b14ad195a22d82564cac91a112e8e5d18f609e4b3084792820b009e2d82700ce0117cd2f967008be497d338045f44e099c0238225d5ce0117553ffe21784b71bb93ff66548a209ff7058c0a34ff980fe00bc6ce4ab985d60bb47e94b7d85da2df279fc30d1e7d2ade55b8ab91a113fde11b81c704653fd61d184a5093d3fce5788aed0cba0d646524ff18b5a34a2592cb250aa2153c7b34d719ae2346c5b04f4d9e9a197a79fcf3f0d363aea7f7c89d08ce227a596c65d06b212dc5964dcb91ea230c5e04b3b961a2cec6be4dc38cd2370c3928dca9ba337443778d7c9ed73dac32f4f7d9efa198a567c66102ca36245678d089acb0e346b24fed9f862bfc0a74f7d9efa301a6d9c6630af636ca7f5ce4d09be37227f4c1651a113f9e0788c809fcb19a416c8c249a27195c68986eb1cb93f8e02c8255040d38064878fc312193c1e7838e011fc2224a700ce0111553f8644e889f11161aec4444fcd93363f344cc4ed99db218743344fdf87522e92759c30b03a23aca7eec66707ee134c56fcd730e4a32aa6d1c6570746196256ccad915b6368a570cae115be368a7edc46d0cc219ac17c81d1061631ba7ecc65b09463472612c66905f230927ebc6671b9a1c4c6c04fd587560eb45af4fd3821e042c33a4fd18c061c242fc4fcb8cca071c1288fca9f9f01e40ac8c839906052a7e5c66503523f2a652c65d178e32927e6c1dd0cc936ce2688db29f9708dc6df4d138cae0e041eb8cc09a670524350814e96f718b45bd4e079c0e235c4714f5f861a32d46ed4c958cba18a464a4b0996262c246b14e2f9c5e3d7a5d6cbad1ebd2f9e5f38d32972f2e5c4554f079c0222b27afcf5f1e0d3b3e7af8a0697c32f847678d1312f53f265f089769f8f2f844ba4d1593a234527d5c0851f553f1604183a50cb13b663158ed89f873f0c32f84b102be195a7e1c65b095a197a7e0c083075e19627d3caf51f4d3d261d18f4897732ee43344fbf83b219927a7caf51e9d3b6e2808eda9dff129477f4e83885e3a0a789c3a309660f6c6ae4e6b861e39aa73cc66b08da39e2718c46b06fa38c2631c66b0b4a16d463186669a5719a417c8d2a9eab142c7aa4f1d805e3c7277ec2711df9322650d8a1d19ca32226d7cdaf0cc53c565a6866316a63c547894fbd88d20fb420f8d8a99a33e3c6688cce9f7730a4327804896033aa45804fb99bf2166c32c86651f6f02046dd4fb5810e313a7d9c3430a4d3ec64e78d149f5f0d646524fad9cc635b27d3cfa70ccd3eae0438b5c9f531994335830f1d4635b40438fa09f4f39341fa8dcc9eab0d4c7aa4f0f8cba3c3c7814fa58cd60c3c6674f0f89c23c3a7d1caff1d2d3bb608f8eec9f4309ac1368b5c9c6b38d471b826b16b9374e6e986669f3f09641194f9d810a36827cdcccd19a538767178e1c9e3b) (ReplayFast.packedGroup 6 0xbe40658d089eb3198417c8f58973f0b045cf504f84b2413a884c0eb16b92c666fc8b1899ef08d467b4ac5958a2d7286bcfc721ad441e3058503213d441632b834307b236d286fc6570752437a881c3431b694406391901aa1ff26446b550fd849a36ea87dc66b04ce0bdc61650f989a6148287bc1411d4943d60a080871ebd36c60d98db0a1e719947e690f318e141fe808907f1bb543ce1398faa9b2b13848284f81976a3e02829cbef20a5378e0e381ef041e378c6ca8208995f35546574b35966a197a872cc1921c9323e8718e4c9eef07647bb4ea18b363a8283bc63520ed3d9e273859b1e8d2f0e46b8bc29fbf0d5c7ef4f7784aa3dda83bc38320ed32be6578f67191d41b683686649e9f2bd47a750998372426471650f19832396c1a78c1a9a2b270468a50ef9f563202876ccc3208143ae30985d91af143a62508c109f3f01b47cf4b7b8c762dea873cfc9130537c60928df0a1cb0d442994b35870a129459a50e3870215fc2af4f7785f63dda870cb5f1ca60fbc6554d8b87d6362a5e8cb39180931266248bd09ab7379c7d58664a02b0bec80a4edf9dbe356a588cb1116c5437e32b858d067a2e1a86ec2910516376a86dc6df1ad92e4632f8469094a2e4286ccbd31715435e4c190d59322415a829c23720a53f360ec8fcca1a7302460650d180a6368279ec0d91e793f3617b8dda97c325b45b94dcb936e270a6a8cd591aa12dce68b8d2f20b12de650f8b7898030494330816d18013b7e46b86611dbe2dcc6e54c718cca09446384ea58cca1b047524de9824e2a8c6f44bcf979e1992802c5b308d240125d2c50507422e92704ce0917c12eae5d58be09c1738247054be39756382a624cc4917c535ae6b58fcca19f35ac4d550579ad626a25cbcb9720ad3c1e783905697d3241c5f44c3d915230f2866c3010cc13e567ca8656a087410c32b5045a08a195a5eccbd90cad3fde0d48ff6a07740ec3354be583b242e282acfc120a93d7e7af866aa19343243324e019c02199280cd0190cc941c683886569deb3bd43324e2b8a8a38aa6a1cd430cc1408e08f902298d731ac3354c7b98f619aa759ceb30cc93ffe7ff865c9f4f2be47d34b9d84ca037415f8f0aa12342443324dab84da36aa744ce890cc5414e8298664a08f411c3335041a082195a6e0cdc10cd12c2e5858b9c9e273c4c32c4d91804e02ac086802b1b212f6e5ed8be4a1972c7460c50c983a208ec75150c7824604947a250c58cd237046e4863f19e131a65288c68a187036c06b8b5c9c3f387c5f250c19a122afc6c2501f91ae407a634c9b713863ec45d6903918d13d3e32c8af71e9d38060e88bb69fe710047f94bc3978638025c3cb870cad42fe333860b09a632aa60ec4e7183934e632c8cc31a7233125f5c54106a214e2634ca0d0cd2199c4ff8ca91d5d325e64b8b3e97b7230c70f4d47861e047c81250b18c1610d421b901721612c961878b24a123076418790909ec3330c7b04dbd8cca071c11b8dbc97b3330c6768cc09b2b2e0462c4b73992e2dcc6ca8dfe96f32de45ec8c491a8e2f6c6348bea99d7093433a4ea584a23a9463850b78cd60764808500b8c16402a652cca5216e33aa6d5c0d71b55395e72b8ce295af19ac0ec90391c8e049456b50bd8cd6047c18790109adf01640b68d6e9dbf235c4798dcb1dbe3e0a85dc8e911d63e0c09c81371a69406612a9018964b09440d48b24a1733f041d190331a4542468488664a0773e8481d50b7978e42d62718f469dbf3b7c64b5067a0ce36e2859c97f20b142be73190aea163333484f4b89838e2e241074b4b96aa2d2a857c2671e66199a856c6651ab24132855c90517d142a612a8081176a348a853c8a7187942962fe87270bf12b167a28ac4a02b078480a5059931e4162851cb8b192d428633281d91de33bc4332509f8bfe1c3c301509d8c161694651870f0bfd42062819080a1372d9c80b50999ab23e0284bcc9711992eee61c8bbaa12b12dc7d75093992e2f0266bcc2119ad424612a80811a45423e4b9897ea11b071c8044ca58a1a197465e84011949422e4c79059134d4226269901299af083c105818919ad421e4808e009b6306346d84ca38b4a3cca5decbbd17c93abe7108f7f1d5e328a842c5a519d1420e1a18522a1031694840861d0e1e3cca840c61d19d141fe7318ce90ccd3116622866499c34034591507da0fa199a802c3e907fa40126d5c1231b55336e66d8ce0a0fb18d47464b2583b208f403c82329a7718cc31786769a8308f430586351a8234ec1be9017164941ee5af8e31871a38c283cc6671acb134c305863519553c3e32c865d1e1e0d642cd8d649fab3f5458e4b6b89922daa83bc57f1b5d41d626885c6983b32f460e4d078cbe18d4683503f91d240fc4754ad3828e2b4c0a44d9d99723672831d0650daa418a64ac65d06b232527f4cfe90cc141ce2f38676a0e30d041ec8de09637136458d506f8cc219ac08f82b5056619ac33281d91bb60bec330506d810241325a6cb4d19bd2fee0ec8bfaa0d7134c66f50698c7619da75bc0811d6d4176444905d0cb9419e5858c1097230e1431a8b90a0cb1654627505d977e417282ac3a320a9418e2ca8c369c5713347154e89870a3a22830c5a10b32319a82fc60b0a06181282ecc971e5e40f25bfc59f16fd416e57b8f109ee726f44df8ee31ee6)) (q (ReplayFast.packedGroup 6 0x35ea8b4c1450cc219940a09038a2cf09446df4d738c2e35ca8b2c65f0946445a588cb2d16212cce5998b3908f1458e44f889d11d223ac81f84851a6d3db67b6866696431c4c291511fa23e1982594cb291642337a609c2f7182531be17b8c6ea24343348085019a0321992742c6571d0a12ac1c286fd224143e619f90f89f03196c1a38c34a043199c2d28dd296d716c45b54d278cba349c3458c40a287109420d8b931ff619725b0cf6518193f3e0718fce95a32b440618b60a2c3196c33383f70c1a454c5e591129dab16dc76a515da2be3f04247849b22ba19a48b0866522860c4c0e381bb036a3bdc69290210cae0e8c32c866b171e3e0417d86609def19746fc82550cb20eb41d583591ded458633281b9228545768ae91438cca0c4c6d1515d9a1e19925b4c65f1706336c31886151aed3c760dd8f1ca2bf457c3304d0f9a1e19aa6d1cfc10cca31dc62282550476368a8afd15f023e19aa8afc66b22be19a424a84871f820c3413782f91c66197c32b866516d207440f28663070a2ff46ba8f6b1bee38b48ae914296d3457c334830d181d457e24a84871f8219ac1868661023e38cc32b866522be141c0dd81af16d230248b08fc10cc219ac186811f1c66195c1d383a909361274729905ea2c3199c17d90109a030b1c168867496d30e9c1d4865f16d209e46fb8dab1eba3dac3338d010996394c0f38db516463e9c6ba8c1907660ed4293515f8cd60c347e08661023e38cc32b83a320da19628aec1e703a23a228adc5411835456613c8c08a2af19940da8c709a1f09bc18681b903762e3c7e64f819f4a3d7c0f88aa31f013eee5628fbb1a1e092a768c5411da1449e6ea8ed90e1a449a8aac1d1061636d28a9c66707ee183472a51238cd60bbc133912297433e1c5d05151a1422e7c32d514f8c3a17e28a6cffb0cc13e2e0d48f8a9fd70a3c5d350db8cd6436c6674b9b8cb639946bd503795422a7c65c8359206e3bea6c3c37b208145168a28528a0673f041d19033204131ae335830b18d540f606e8f0aa0bb2f7482e4f399e7240f432d4abb87460e042c683d71ff30d1c25383c29cbf199c32f863507ea337459e8e5ea03f3f0c2528148972f2e5c44e8f0717be21dc43a86b9113d2b16331858f048d35066a086629f3f06a47cf4bb5976a2b125e6cbcd203d44268848ff8a2772f3489d4d7d9afa196a872caf521c93e0654e8f80a29319ac0e8830b1bb543a6874865695e32bc48a44c1d95ce3072893d1270cb934062d38d009fbf10b47ef4b9f83562e7a875d0eb0ccd3b1e76386669f9b3f343355077a0ee198a7cacfab0cc92dae2a28b6a98db19ac6368dda9d7306dc75c4e318a8e38c26f4ca9f1bd132ce79a8cb29dc73b8c4de4b89823e3e62675cceb17112aa65558aa91bfd368633491111a553cde32e80d91e6d342657f8d089593015c5648da0a1d30f6c8744c1198223f0c7ca505f8c3a417a851cc2120552b260f6820a9b1f363c32d4acb95962b2282ed05d21452b466938ab315a131463068c50a1eb021487a4b158cb2311c1c58b1498b7196c307834718b5452632d8bcb0c1e45226d6c5411b592b065608abb1b0d32ee3328df90b3632ec8104ee3937e3b8c5cd4af795f62bdc334861f1fd5452e32c8cc316c60e2c6b14d038cba05ac6814d1d8cb612ac68e514987da3cea8a3cc190a06420c74f51458dda14928a1cb9d0ccd307630e8c1c9567349c5598ba69b5336a42fe4d938d66364a829d0530cc92b3e33581d921792d4e5a48b530a5d445e88b865e97e72a9c5508bf305f6081a6daccc71bb137866f08c031b6a30a479a8dce96572cac3324ab18cb2020412a81d90cc205947f18f7700b22ac456d8acf16c1334e3058cd2a147222432e865b10ea353c85151418cca01e4864513f9872139c104513d861619926e1c6690c52370a89dd01f210d36367b583f71b193b0e5918ec316c5448e891866a9b531ca42fd4db99f8605646dc4da78cc6369c6d45139971a3422807c1e9201d44de2838c76987f30fc6968fc50cad44d66fc8dbaa1134224333501f97ba3aa444990a7203d44ce1a386170889438e2c690e29d8b0fbc762513198ba38aa7d9c5411f6540660e390189c3f235c70f512f8b360e2c2bc4ff996ba38b47fc51119cc6099c85f50af84de42ba79ac2411e6934062718e509bff227444f8dff0cb6353c32e8d01222138ee0e38e3aa25b199473a823b038e313a895c5030c3a4492894c20b1bf214b2893c10d005a328276bcfab1dae3fea892c4e70b3614b2798c2c11e61428685081b50cc93f767ee8666a1f3185c87c512385f230b2850d0a10cd5448632b858d068e36da68fc6610196347a850c66506164284890865707463a1432f51218cb207643328259010230fa7bac66709a23dd26d8c1d71b61447e02b910a99c7199c30685a519c544766398e14a143199418590a09f3f08f46048f9ea237037488cce3d020d445e1be8d0699c7199c1f985df19c544567328b0c9fbb18d47ee4c91899a374a5f8cbf11bf236fa6bec65f07e235f459c8c9098a3199c7268d811c263142889cb3b1b013f7633386171fb9312e2c68347189544460898b6097ff05b45ff4bd1992235f45868bd0a0f72fdc83d510981e64422887c66102da442a886cba9214d413e82786649d5b19940da8eaca1c318d4870510b8cc2) (q (ReplayFast.packedGroup 6 0x2b5e0d68e75035e431c30e8ad70cce412c32e830f1d064212825c30f0a0e431c0d781ad036239d456b86670c3a4694825865a970b331c66751a5a28646ea56bc1b1035a0c3c56b50cda19a0be46e4507596c6393483a50a38cb220047a08bbe955709445558189214536f612881a91b79366e8498ba917813b3630b8ecc9fa7060c7e98d9aa21f1984722910e997f048c65f50d9976a3d4a7c0c4ab1f01394662e8e50a26344c45af4bd397a6429c61e8fe121b1440633184d30c6a44047444e059c0a46925d5cb3f176a381c7a98baa99af335c32e4aa995522e1282bc99320ad433e4c990ce9ad7264c6b54e0d9322433a7e4cfc91c192f0e7e489849f8f3f1c7064d759f8e26125f4c8f517d1421e47a9086972f2e5c4674e03972e380a783cf07119d2ed678388d0967f3c1c7014f399e722cfa5e0cf3917812c0679c88cc97bb2f745804ea997ba3aa25e9cbd316013bde1288ef69a8308ec6a050278c2e409a56ecadd0cc12a965528bb49eb33d6432e50f397ea43cc3354b0b9616195a7fac4691fe946868d0866a95cf2b9c6ba5171835645c281bc1b1206d2f365e68bc29abf097c6af506ba0d6198a8d6c1b523592a8e551866497f72fec335517da2fa195a609c1cb18252bc60ec8664a0bf169482f4c1d85f61982872caf321c9324e6498658985b30b43354b7d84862df26c5c5a91b152dfe3228b7e96d714245b54ae995d23072576caed15e13f7e2828fde95fb2bd457e4d6587ee35927cdd0171f35409e1fb8e4d09a618d42e34d6f84aa35ba8d2ce072349469e0ac91a6975742ac5d551a5a34a2eaa7f7c62519d13ebe7d7865c95532f4c754503d84de40f281fd03f15523fbc813511fa23e38fa566cf35159946e630e8ca29c37386c3344dd19ba2196a8a0c30f22813ace33281d91d6639bc8dc4d5f82e20bd41838d5ea387199418182391b75470633282551a492f965f28664a03308ec80c4bb79cc640a276dc2fd1abd364e32e82d901962af40b680331b2541ae31a906aa35f46bc3354b438b4e38ac5a18eda9b6f197c31a80bd1ed6134c3058ade96170d0c5858db6995b44f465650e397ee438a5f7c6450c86336a8c8c661056e06ec0dc9190953b19ac0ec8fa495472a8c54e8bef176d46fe5538a9f154619ac65a9190a37b16ac32f8ccd201a459255ec65d00660b6455e4ff588523fd278cc6571e322c0c6b14fe58cd2063c7f251bb8b4a33d28dcc1b91c5a39d40228dee9737132c5af4e5b9832306c31483511cb53f4e11182211fa533060d7830b05753c6678c8cc095d7196c5758ae70c2e0cfc5cd51b7a19a31b257ecafd1e9946d68408668a367187433486611db2189432e816d221e032c04e91b19b262e9a8d7c26f22f546b62838cd2a3571994335830b17f609dc13c82b7215932fe33082f9197d365665e8d94a35336a433451a781ca320a6a7c65d1112353c8cd51a59ea642aa693c65d01b2349a64cc60b09963262897c57f225d425684a865ca347199479a8ea2985b333c3708c2ca3433914606505da0ba2f026c4d0cd19a1335e69382fb19ad2afe3308051157e362266bc1cb19ad40b633384cf2059383e32b86670b1a134c72e91051d322d8a5facaa7154219ac1388bf49de73bcc3324add8cba19a46958c2515ba3d625bec15b060a0b145be514f8cd6436c6b686691cc609a48a74e0d9c1a383c7c989829d4f3a9c32c4bf384ba01640c68bf297172f745c54eb58a063ad27f1c1d91fc53bbe60c90831ddd2af632e80cb1579467e33384cf0bba35e2590c11f0cc13b7e76f90869f673ecc2a08343164146763328e2d1a59466e44990a69af335e433351999cc6313c15b8625213d465e33581d11f492fee1858bfaa32b047c79e51939cc63d8a56fcadf0ccd4646335830b1c8a2fea59ec66707ea2cf423f847b1ea236028c7c6650cd219ac04380851c7e1a9c8c68660a16725f469790b29e5b19ac0e58f2ca31b19ac08f917a958719a43328087010a38fc3354abf957e2b0c105518ba052198287ac087010a38fa7d7c6251f5d461e12782112055360e0da8d82a147071c851505b95e6416a8b4c66b22d2461c33290f505f619828c4c3850785461e33581d90cc945a68b48667210219a40a08145230e3f3433251878cd219ac13982711f56199282dcaf520b54616661917c979f06d45e74feb85163faa684c1831b3539de73b8d5d9aba358c5c08d0898df31bc33551839ec619828c0c66b05ee31b28bfc66b1ec61b5c6364d27818204246934ad18a0643c25dac17f176935d6253865f201a0fdc1bd8d74a0532fec335515b869e456a5abc66909be2d5c8148bb09eb319840658ab31eb2442c55f8ad09b4f19940a281411b4e19ac5fd8660a2fb12948b94b5596aa45128b5d16b0cb545ee33582f918d9434e869866a9a6b34d43344d8b87fa362a8bcc4cf16c545de2cd8eaa9b07141c84e4d799af21c0c6c1517587ee11126d3c665010e02146d38cb50cd5369e8b48665010a021c333866b1c7e42043344b7f8c7a12e430d8b7e9a6b187c59b4de187b20d0c6f05027a04e34d47c14c218cc630846d34faf9f5e19728b9c37f2081399632d8e651e77185c1fb8f3a98270bbc6094ba5886e2e928b7c2ef039645ba8b8c2bd05a60aea8b7c2fb05d136c60c08db0979f09445e7516d857a41bc15d516b868e) (ReplayFast.packedGroup 6 0xbec6569148960f19847358656a2932e14331865b0c2e0fdc56f91490996398c8068b069ce339c43324dc598323712583c65b0946185c1fb8b071fae39547614c6d9cc631b2650c65b09462bac8de50c38cb6128c1fb8b23222539c617b81d9202239c2670cfd71caa3b0a6f6c0dd198139260dd8e489ce30764281860b0cae32e47e68c6f21b6398c84f8ed908a2198473886631d0239ac32d4e7181963f3473882731cc6076486d8bf505ee2e146f68b5d16ca338411d81d92362430c0b78ca121fa2ae2670c65b09460fdc8898b9919c1401e08f90071856182c79680cb0cca058c67581d90a0640a46378e63213d401e3338f2d05f22b3c3324ceb99723b6422891b0a233430488c4ce5943633941428cea9a1307041108d08a227199c32d84250c1a0fdc8a991129e9b36047a690071675322e64583a31f82199465c8ee10cc1322e3328c8b1e5a16348c484a50cc2047c0658d430cb216346af866720fa30ac7358e5c9abf0bdc85b4c8b8cca322c6af86609917199465c8c8b1f820e8c77086609917198433184a51e5a0bdc0e58ac71916199c63186651972032c08f8163231a43745fa8f2f1f56182c61591030a0646648d84c8b8cc6072c79682f719152b1e5638de89abf3cb433181d116c2398c7ed846b08d2187465e91d09ddb099c7764f2d8cc23cb433283a31f8232e47704f2d8cc23cb46af83130cc9357e3358f2d1abe16348c4866919721874281811f0cca39f46b786f31c9e196c62d90a1157643c273ec4a5023e163473e8e5d207241f273ec65901023b826b7cd6f0cb13cb63358f2d061e1992796c669023e199484090390ccd357e3358d5f0cca3f041d18cb91dc219826afc6610cc6072c33482fb1abe3cb43338e7d0cca0c2c56c83550de6309c7b2846b1cf240345c291bf1ca609dc2658fa70c3a2b4415b912d2309309e6af8665061619a417d86630396318c08f8c2715b20d3c6af866506163cb417d866303962e143338669094a39ac3059042984f3cb4615866695b3199465c865901023b8264bcc9715b139f673e8d5e9e5b357c331811f1959357e6af830f0cc9357e33186692102199c177811f18f53b8632c82551dc135fe3338e650b4e35fa5e7cbcf0cc939f68b491c49aff196c73283f71731440e2ca823b2206410e8cf904306fe326a8c2cafb23092c0e57a8af919353b8632c816d1dc1472646b91c8966306a48b48c709b9319a4273861d1b922cc45dc509796022ea484b4db79b6e37da8e8c493092e17e2628c6670b4a31425c1cb851b0141a62d8900ca127425c8494b5b96b641a281fc8df207d2c862448b2099b7129466d8b8319f20dfc1fa8c189ddb07441778eec97d3416486750e18cce134c870509391ae237c8498be8a07f2f9c81f8ad8a0af25c482b51c9a12e4722582cb0523a12c1e5838b031afd2c863358b21061e1992590cb21089e39f46af83c70dfe12e457f8cb9069e0d5424586650cc619847968c2b0c16309c84085a5233e46748be8d871c9a2d8c6bc8d8b1735309e28186610cd630ac30584a50cd2309c06590c723623b646748ec106f62e0c76a519d8cca46fc06e866b038e3acc046807300ee022c8ce8cb5049a094c8148dd915720bb41758c41183e2dd46804ed59daa4512796c1c71e5a31ac8da4d5f8cce198461e86649643122c5908d5f0922417a6afccb915fe113c73e8663164230ac281860b092219ac33482f70cca196412a81c71e5246c46af80811d7e41b406c8d0f1a06030c8e18dbb175e321c67d8f25046a042c73182051b2d30ae32d83f718552c862458e7d0cce124433185030cd60bbc33281c71642453a6d8c26b1b61431e33086650cc608dc0e380cb218e2adc8d88c411b7e354c16b8e41049a2ae2720c10d0cc639046d28c2103062b0471e50c78cc206b40d890c7223e391a55bc66105f619940e38e01156e2abc71f8e4b234139f625283851cfa1bfc1e3858d20823fe4335865b0cc239ac3324b83894a2e0c5f78b689cfb32e4332865904aa198402c8e7c984f19842528669184e03748b550579786415a5bac12b16e947563668e6f22dd424e4619092a2d7196c1fb916aa3132c1458191889f133e248be5103960a440a8e9c3f51fad47465818c029583198417d8ac0964f2c145934dcf8cc606141778dcea39f0a4c14a91b0a39b398c6ea82b90bf1472e0ec913d1b7d3796444865d1002195c3f58f41177e37928e4c8df15b1471e0c281bc97ff2ffc3304d87894a361a8c4c4a52311434e1778dd89ae735cc333517184d245c28e2c6650616455a55fc30f1b312ac6330811f0cb22ac40b28255157d412e54f8e451bed46168c286569d73428475c865a9e5f331c86d4de5a12e227c44e8659100237947974cc18582330261bd0ff1f2635aa6a7cbdd1a9e21da6decdbd0cc9415e86a90571f273e4c4bf4c3b868230ea7f0caff096e051a61ec66b05f62b3a797d0971e5e2c028b5c65b0c2e45aa5eecbdd214e30f47f08b8a9bd719946fc8deb0db230da6ccc08102d6051a8d8d1b10cb92b66461908711ae424a570cae115b2366267ad0111bb6199c7318cf495af2b5c3348f45218e015c82581632215412e32e8ad70cd20be40d88c09218e0c3c825830f15ae19a40d890c7238a398c86951c5861e06b473a8507035e431c74186250c1617fa825d0110ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x3c747388db7181209546964b07a21e2c1c73886651f3e134c31a86610cd20b3c06582f90c162e746128d2b1bae30e47369007173a182c06582cf09a605b40368503199636446c98259006618945f58d5522362dbc74f4d91985e14d42f78d912025401e8038dee999737e47748ccb195d443e7cf86610cca39c478e816d00da41240da910f1916139c6db8e2d1812014c6f88cbb0c3a30ba65dcdf90b3632ec0478d4ca21f19940dc86611f3e3c7433482cf01960be46eb910e960f3e7c738866500da412411e81af160e3ae433491cb0a0618742738deb0a593e7e335865b0c2e39c426983f70c6a3e7c731826919553e7e73890491f3e2d0c88b4f9f9f3e196c1fb84a30c2e39c426986350cc219948248669059e36847378425161a35ec6a28b6103a215240f281e3200641dc8848f0b1e56412c13f9046a22f196c1fb84a315d6403430b911696c3196c30b84a307ee2c3433482cf184a30e431a8da109a641245b08b231afa2f447228f2b1b8939be1fb86350cd20b3c6d082f90196185c26985071cde06ec0dc8c151a4244640e88c0920ee412c7958eeb1bf5446660786689f3f39c432d90a107ee18d4332806d209208f40d78deb1f3e412464584e70c3a30ba7cfc66922224124332806d1ce2196c850823d035e37ac30b83f7094619843348f9f059e10948808c251af637bc61c851b0a2e14d2722cb0d164635f45b14e718cca40643314b07960e19aa7cfd0190cc945462bf838320ee41ac2a491a29d733ae48a882791f3d322e6458e70980319840658c00a21f19840b682f901960374167910f1c8a0134029911916ba3dc26dbc1231b6d2ad611b81d11c0244d47c54f598cc20be40658e4522162b747ac8e3f156a2b82869c66b03a2434a824d04923aa2efc137866a96a714bc5a98b4c97db45a45f64bbf8cd24754824866b0dc209e413482770cc2047c5df8cb71c66196c7598ace977f19ac33082fb023e41248ea86e10cd209a43338bbf1cc6195c8af866522ae076454e8ab1170a0e8c72f9049023e4754370866504d2199c17d81d9170a0fdc32b8e631c862e645738d7ea2bf19ac33082fb023e41248ea86e10cd209a43338bbf1cc6196c8af866522ae076454e8ab1170a390c72fc6570cc60e142528667230a16342698e5f208244145c3906b21d630646618c9b0a2a2d242c185330c2a189c78b4e43a092047c8ea86e104f209dc3328fab04d2199c17d81d9170a455c8af8657094a2efc73191851c86076417d8df91bce2b247164e439c86141c60d915b23a5390e32b8c33220a3a328e9c6671c9a474c60c512d8b4a430a8eac66523aa19ac0ec8f630cc1455e8b49156a3ab41241898664a27b44f48ea51cb9e5a37ba5d8c4dd0a762ec28eac6630476071c13482ef195a475409191cb225a390c0c081ff1ef1445e88b9115204d380e7018e0711862e5a86bc96d12fa34bc86b50b392e242ca8e0c66500da47026c8c5430a8236446b84bbf991637ba886cea9112644345df9097207d2fc632c866517e22c72709c6670c6a384c7268e569bef134466f4b5d96ba32d405d8df6a30b195c1d18af9230938a64d88e291c1a26d270cc9b11c3238544da8c7f1346415a706ce0d1f26433a567cfdd0cc54126330866b05f641243338acf0cc9412684090489fd3076433250498cd641241878664a0931984334866b023e412432b84a51fd2109433290292072398c33383f7220e30ac7f791331db2044479b4fe9a092195c3348fe907461294330866b023e032c0b182fb0cb6036467d86450c861c3c24b84910cca0764814903919a2398c56186671cd22fbc281860b220e336c7f786631e1a3b648a2918523622acc68284cf1dde3c946598f1099f7196c82486570cd23fa41d1866b0cc2401c252811f05f63efc6ed9011199e398c3338cc719f6412432d86610cd6047c17d86571f7e376c561816301b2054c0aa815b1cc6333c80886691fd20e8c80380cb0cca42446918df904a609347898e7707ae0f641ee8e610a06331c333865707461294739860b220e35dc72c8e0f0c4641ca730c66305d6140c55c86751cc238e267dc5030c16441c6bb8b7119f63c9c31184931e6e336c7868111228a461477784cf0a3a3d82734c163023e19940ec83a3200e348c6fc8e69221538e61658f369fd31984065866b023e0bec7f48658a0931984335811f05f6412471c84970cca0764814903919a2398c86186669c7319ac08f90490cb619948148e631c712fbe1d186670c16140c25283850c6a16345e48e5d1dde2fbc1fa8cdca14b10bc31290a49aa3196402c82551aa13ede12a8fb69cab25f487390d4a253014410b8f7a9ddb0c3c776513fa27e44a2775c27d1dd540ae6fc902a9e4b027c7924d8f861e2caa57ec8eb15fa23a26f7ce710cd5435669790d4a04f18d425183f722ca2c8c813510da21a2f7268bc96d17c2345c8674e719ce2047c3304e758b8e392676c829f1a553abe7d88a511d5d41268248e32960f0b3c583514985ae46c2583c26f1bd939c67388669210219845838e710cd232e433291490cca195c72490390cae19940ec86350cd23f745fd8e6304ee09e465a8e751bde42fc15b82b11ed6311404980911b1d452632d90391fb9409e7299026960f2c1c3324ce1970a3382583c6610cc607447388669160e196c25183f715d6) (ReplayFast.packedGroup 6 0x398c62b4da98cca36a43338c3d0cc136a66d486590cca182c6c985a50cc6074467f85071b1d36a63058d930cca36a432b8d9313960e8c7a0896d0fd63aa44618e291e0e182c575888b17523d4c70586611dca198c33281d11452269432f842510ee2e2c8498fc718e62f343058aeb1eaa198a5e6cf2d179a198c33281d1061e2cac30e8d82979b20045e6897120ae385c187916902c6349c249848b23463a3c46b909d224e3b8c85d8c69177a44f284ec3a3213a42c489b837b16323a1a6d4cda90a0e0c3c8b48c709b27198432b86650cbe19a46c9866905f20b647f2866303a23d240b180d91e023cdc8cb8edb1fea3d626c9c659214a364a7aac2f905b207440b1830f22d23cdc8cb8edb1d463fd611a8ab89e93182c7a48ff51eaa11ac7cd4aeb8b4a2baa67fc61d213d372e63f8dca9c2f31fc70b4afd8cca09dc13c82b71f5630ca63bc27704f23eac63b4e2fa0ae38ba58dcb5f197a2c6a685c60f1a1536761a48d9c9b371fac40090a31b3536b61ec834f1b59421e33080cb02c60be48604c77836a0c4c63b4efb81b206a401880871df5423611b908c97a72f4c46587eb0cae237c5f3908715fa33fa714cf07167d428e3f590a30cad466e3348a0d2335429628190a4a03b435c4b6897d203a26c469790b312e2386471489a7143628747738fb11366346c7b98e229d8310bc3128fdf1d81413633082fb0cca2bfc25b86591fc601648268ad5159635628a5c65916c6452c1c58fc51f46311a625c4d30c2e312a5f6c665038e0c4c5f64b139626300a733c65d1cce19627bfcf7f1c4a32a45074ddf8cca071c7db4cff99fe2f025bcc3d7208140ee042808720753b3e33281af1c0139ae273862906a2439464685071dd1353e7548d4e9f3f3e7c3354edb84ae0c2476d4dd38cce374c26691609fa30c4c18a8fd09f3f3e7c32d86611cd61992711d03116ef385c5bb8e1d140638945088a231c4544fe8188a29227d3cfe82b8eae9a3f37e46924f9f9f3e198468f860f023e3cfc332830f00f22edc8a18d0a97af40c45108bd71c2e2ddc70e8a031d9e28445bc4ba997522f7268fc6691a3e377c332830f03b20bdc6b28dda9bbf3e7c33288c3061e01e468f8ddf02b221d45ef8f0702ae057472889b103b2272c507866911f6198c4d28c7f2382450474d8c131002093412989ff17a632247028f53215638446398e151c3a388456b8ebd1f6240c45108dfd98de37f47c2ca2917ad2b5e7cf90d715ae198268fc11f0cc13946332830f1ca2347c0ec866905ee35946ed4e51823e19826b2ce6304ce35943334d1f8cca076418786690cc63a6c101866102c6047c68f4e819cc63a026fecdfd1ca12b5e0b18665061e01e456b8c811f0a03b4605519ba06232a48cd4ad7861e058c56b8f8581d2049c7c24e19a1ce25c470c897f1c3a41647108e291d61466e710913e97532ea48cd4e2f9d7a31cc7d88e17206238bc7bf913e9c4734447114e519a323122554cbd317522aa2757ce151d7a3874757513f9a222884711ce2318913ac66888fb11d623122711cbd71a313ac67588d189c2325f46978e109d9f3b3c7114e079d9e28527bfcf7f1c452cfe59f8e069a2329446884dfd94a237f268cca511a313cd679a83151b753d667ac8668956b2ad43325151a2a2198a7bdcf7b227d2cc61878b30958f2b1c3354aef95de3942553caa71549455e18691569aa32a846a84fb79f6e1992556caad15553fd625b8ff49bcb379432c4cbf997e198279ccf3916032f745804d0b8c3a342a7cfcf9f0cce198461e8664a28345043324aa99552429a575c61f085e1802586ce991e35472e6398e169f3f3e7c33586651cd619827f2c66904e23f928e3c2c3238d3e7e7cf90810cb6472c1fb866b0cd22c3431a9110961b3e7c33591cb0cd21b7c13386650cb6398c69483150c1a109425183f7161a198c0e8866115d6047c6708ccf173240328e5c65b1f3e10948e5861d0a0646ea8e5c66b0cca19848e58e451fe20c3c7b290289fe3196c7cf8ff11a5218d433484251fb2351430683f7094619ac3329165237a32f487c90a51e52058c08f8d9f02762b726cfcda71b3e11c2722c6610cca0c547228f65205139167cf8661239639142d686350cd2196c1fb84250cd6430c6748e491d9939167cf86612396391432d83f71941391631a86690cb6109430683f7094619ac8b28e45218632f42688e750bfd43e679a823d21f1472e33586690cc21994331830f023e45ea859c96d216544f65f089a69f3f19947cf830b0cd53e7e3358ef30cd641247cf8659227a09bc33491cb09ce1874850513d8cd619843328e6b227942862cd8c2ea27b3e7c32c86612092196c25183f715d644f431a8e312142166c6d08e531686139c76691311cca3ef46f785c9185d36863358669059e412471886350cb6128c1fb8aeb1b4232ac14f8ccd1d9932ae824865b09a638c431a84a307ee2bac30b8ccd195544f633586650cc244f43358fdb0cca198c32d84a307ee2bac30b866122aa2b7c265900d22593f6e33286611fb6434c3314fdb8cc61994330866b0cd23f6c32d861707ee128c8aa8cf9164610946e88b0d167245e433482cf07ee45546958f6f1ae53e7e33590490cca1984036816d1f3e2c1c78e915904de472c65a80531be219a465d8ead09ce18746174b078cca19845838f9f221e)) (q (ReplayFast.packedGroup 6 0x26cc5018e0716ee3dfc5078ffd1bf940be32b86590cd2169469a8cc30c3e03647fd8f3d1f8a3f0c817904120160dfc1bd8b63202e3a3c7a784010b26162c5ac84b518ce37025c9c60b1f1e2e4a87ad17b21ea32025c9cb930cc6440474483850b1a134c31a81e720d609440c98fcd05ee43cc1078e630a0e161c74c8f6895f72bcc57d914a9833195c29d8c19198645ca6d6c3431b592f26332830f179240e43304bc99792199c891905f189546de31484e7166e0ffc73191b71b85439631484e721ca31347ef8e5b16c6371c5d885a71ca6159c2b0900d1eba3a726e3c62909ce439472d8e4d16c6371c2b28bb09897195c32f8667189644040e88fbf18de19a2891c65d1896195c32f8fbf1792448c85291ab0cce44048d78660a3573cb4895865923561982852c65f1896195c333910103a23efc63786689f7f3efc81c86609f7f195c5e48fbf0a06312c32f84a50cce4294840860b0cba19a47e68f2f1cc617ec33386570936122c2498f0d208a45142678e7f18c1312e1878c4b20721982625c65f1792412432e8fbf0cce42941858c6f0cd2417e217905e979319945e48c3d0cc12e4e133830f1f992f263328657061e197c3338bc91f02197479d865b172636643308fe71f8a1964625866303a232648dc4bc99792198c0e8830f0cce448c3308d470cb246e407291af0cd2417c32f86670c1616948cf8503061e195c17d8f63237e2e1457e8277056e2c0c7d98f1b21de3eac6ad8cc306fe197480f90b5208210ac67651b98c16140c0e8830f237219a417c8c0d18da2dc413982710bf619747d58fe6a373140c8dc4bc98cc2351c32c91230cae16343338bc90a76182c28184d30cbe18d41c2830f03b23d8c731907921123a647b583ef1cba330c32e862519a642bc8e691bf04ee0adc15886691ab6304485a8ceca24719948918661061e40e2891c6652246199c32f91ad21be195c2528f4916d6199c32b865f224619848d68f49220207441878f9496d719a433384d30c6a195c2c683850c162dac58585a51af243842a38c8e9e9307648ab8f48a35b19948d6865b2246197c7428659061e198432b90390cb6199c7ee8f811e7619a45c98abca35b1994891865f0cc20c3c8d690391a8e196418786570cce44040e88f950cd22b7e33384d30c6a195c2c683850c1616945b5919f15be3b1c1f78bd906860cf48718e8c9f2b45ec13890db04e63e540f98ea2a35b1fac75488fb2246197c33086651a8e1964742887717ba2eac4b690d921563f1c46b88010cae3d0458088df061e40a47318c3d13fe199c17d8a9d198e076412889cb1362163485f860b21120fd472e865d235a31c48798c3f1b7e02140438669141a3a3c0f98f5f195240b47c18ca7134628a45f38e2e9f2f09dc7d54e5d89a6351c32c830f0cae163432f838501b23cf46408fc31f8a02140438e5d161638fc7cb4c7797262afa699c7eb1a9e235c47d86571f8612ac69988771bca2f5476fc8df1dbd325e64b916317cd448e891866497e706d41858f7717e646fc63d81eb1c75448e330866322462fec1288c769b6b195c5e782fb1d1e2e1464d4c998cbe303c33486670c1616948cf86570cb6326479d84ab07ee2bf46b68db517322c0c8768bca986b3f141d18eba9933196c32b8c991e753e067c0865a9a970c2c1288c772315448e331865f2246352c330866515db0c3c32d860f0cae0d1c2558aed187a31ec8148667198e398c61a916b07ee454c7eb865d1726450c2138b9918a62afc7e28b5f0cb243b61bd90ec9a9719946a58663233631fc0e589b1224623ec51489a512da1fac7548657061e328c3338a0105de36c46098669141a187c7d68d491baa106c43b8bdd176a2cfc5f18661204a0bec8948aad1f3219644008e371bfe3d0458090ef1f5634c44448e97190642ac89d816702b6230c7e3897120ae387c6398ebd17c2269c4d98d1513963a8c67b8bd69947352c187850319a62dc42d28fcd0cd1352e3328d4b0cce30f43304d4b9a9619a42d285030c3a3cca6a5c6632336197433281cb05ee064c1878251153a2b1c5fa900f1f563a8a8cdc6652336199c61e8660a3371994330919b1a96195c32f919b1e761984891830f0cc603647fd8085010e43ec82f86689a9719746a5830f0cc645ec2818b709a9719a42d28d4a9e773cec32d519ba246198c32f919b0cba1984332841b0cb610ac38684330c16195c0e8830f1a8e19646518d470cb20c3c8bd8e6304e209cc5b891ad1f56142489b9017186631940a48ced1bf22d9c1bd838d1b72311c6ce90fa994719a42d28ca31a6a142480b8ced06f60e347ab919f22422bda7abc6690cb2195c661904118be3f0c25484af0b3e165c7ab8c6715fe37042248d38a3371994891830f0cc2198c7f38085010e43ec28186690c3a328a70bc6631c2e3b9432b8f41134a197c4b687eb1c3a466c7d88dcb134e2dcc5ed8d0d10ee3e0c1a384391b5940be33485a5089a112c69a8d38a1f738fc8bd4c998cae0d1c7848c9906f62f2a891c6630cbe195c8919049039619747a4866705de43ec334902f1cc6315c3304f49a09219743058f4915d6198470d8658a247198c33281d12246198c32b865f1b52196c615866705de183c212866503a20c3c86d85032351448e32e86612246182c5758669061e45ec2818b70a247199c8918669205e) (q (ReplayFast.packedGroup 6 0x2f240ec866105f633445aa8f8f17f646fc6168277186230647f18f7704aa356456d8bbb03322f146dd81eb03da426471d4dbb9b762b945718ac49833398c32e8657094a19648c28c190bea420c15b8ec91e4530c617d81d9185a46fc32f8f97209219746268bc919a23e3c32b848d074612648198c311dee3d7432c8ae5187e132c7bb90992036086c10f8fba97e72f240ec866116aa3e3c6074c3183b20e8c819865903d63dda615c65f1f2e2f245aa866103b2195c61586691f1e06d482a8bcf05f633445fd8e6318622fcc32c91851d1e3a32618cf8f0cae41546184c2b9f1e303a5aacbc91f1e198481c8b549bc3378432b4b5596aa07443308bc91f1e199c6158e630b4a3a52615c65f17923e5c3308b551eda195c3338c2b03a21c3c7c78ec12102441c7f786691db2197417c8f2f01962c3428186670c16195c32f8f97185646142cd8e5907b20d3c8d98d5c961b19640b691b1005e300487d4ec18cce182c615870f1f1e0e8c1d386590a0617fc76c90811d8219a432e80cb180205b487d802f23613db6333870f1f1e4124814865d1cc63fba5aac66117923e3c81c86570cbe19847cb8bc90e1e3e3c3339101209240a432e8e631fdd30c63338657094a198c1c2858d2112355c835906718612de61bf8b789cb3199c72c8b63099e2d52841c6670c16420c7b64e919d222c327cbcf97179219947c78c1d983a42da7cbcf970cbe195c5698bc90cce17dc79d4f9795a603945e48f8f0cca3e5c75b86609f2f19945698bc91f1e3e5c13490290cc13e5e5e48ad30be217cc2fa85f70bda19940728f8f0cbe195c7cb91910cca074432c865d06b2195c6378d4b0cd2467c33091bf205231ec13b82b7198e3eac6ad8b031fc242d46118ceea323196432e83590cce17cc2fa85ed1f1e198c1c2858d2322134c31a8e9320d62c3458f8661237e40a413b8fab1ab63f846234f9795a619945e48f8f0cc23aec8df8f972051352e6a5866495a7195c32f8ad315da199463b866717923e3c81c866098ef3e0479d8c770cb92bb6569865b0cbe196474286630cca2bb43304ad395a62f247c78665204a1982569c66515a630f43304ad38cca2b4c32c859b0a062f247c7865f0cae199c305910103a2460430e84e70b4a467c5da865d06b22fac8a591b71e5e2c0a5dac8fb12da1fac75488010cae19647a08aa9176a2cfc5f191810cce18748428dd517923e3c772865f15a62b7c4d2860b0b4a467c33289ff139628a47a990ab1f8e31cc81786670cbe195c8808bc91f1e43d4330502f8cc2235c81788c31116428c6cd91c912e2415c70b51818cd22b4c32b865f0cce440433286590b362f247c782f717ea460463682731f563a5c57f8aef0cca2b4c32b865f0cce44045e48f8f0cd22fd48c082731f5603648a64aef8cba0d647f78c4708560e342ba857315de2f1a569cad317923e3c33290250cc12b4e32b86591e8220044d885031a5e28a447d8bc91f1e197c4b687eb1d5219944e581d915a619a4506861d1e7a19746a78de5176a34c459f8e0b21563f1c3308c3d05f62edc33389ff19a241fc63a860b19522c0c6ea8877233e329c32f8ad30cd219943308c3d17923e3c5db86670c16467c79e865d0c3a140c63a887703b20bec83f842b1baa33445818ca9153a27fc4b687eb1d52353c5da8b3f1bca34c470588fb21563f1c32c8359141a272c32b8f41100234bc5148fc519da3f848a384cb11862bcc8a28f391f062f9c4b88bc3186e38644be8251234631c4751852b037e403c5944ca7994e31fc4618f391d5e20043f586570cb23d0447d8ea91a9e2ed46f28d312156222432e865f12da235c5e9905d12e22f0c6868d169d5f3abc63990ff134a35d42c68e93200225c2653c6590cae199c30589ff12da1fac7548d4f176a2cfc6f28d311c1623ec8558fc70cba140c5148bc91f1e197c33189a30b1a3a4c7078ca718e634cc79f4d0d9a1a458c5ed4f3d95a619a430e8a0d0cca07644e586570cb23d0440089b10a0628a447d8bc91f1e197c4b687eb1d5203645548bb5167e2f8c3308c3d02c63cf47fd82fb176e199c4ff8fc31f8a334483f860b19522c0c7a9919f198630648558e0f208245147e38663134a0dfc1bd84cb18fe31cc64d8ecb178e3abc5b68cd721ad2b4e33281d91396195c32c8f41100226c42818a2911f62f247c7865f12da1fac75490db05ee2fd47e68cc7216e398c13986671f56182c74b8aff15a62f247c7866517ea3f341398fab1d2e058c3304ad38cba22246a78de50c4a31d47f7842b21462ed469888771baa2cfc70590ab203e3f1c4618f3915a6283c146919f1606330c8a38af306fe3e0c8208be70cc233b44b884cb09c62f0c61b8b9318fe381c6f190b31c1a2e8a5c9cf8f1f9a0a3417b90b70cce076486d8cc70cc62e4c80d858720563d1a569cbc91f1e19945fa8fcd04e63eac17b90b70cce398c32e8fef1baa05240ad88c312da1fac7548d4f176a2cfc6988e0b11f642ac7e38ad31d2e34bc32f86570cc2059c64b896d12e240745e18c36a28f18743058503228e3b2c79a501d8cca3e3c5fa8fcd04e63eac17b90b713fe076486d89cb145225b480e82eb1c0e25f46728e189c0f19941288ea30326403a80ecf8f0cca0bdc85b89ff0cce272c514866313462e4c80e4ba39d7a3ec44ff8e151c3a269433389a71746) (ReplayFast.packedGroup 6 0x330a7bec6570cc60e146d98cb11efa330c2b4856d1e313fbe3318e851fdd459e0d491669fdf199408f82fb0cb62ff46a38c3d153a331c5db835918aa199c32b86631fde195c331858d1d1d3fbe7f7860b211241f4219919f1c1e3fb425784a920c12ff608f8c552316195c1cf83a11f8a19940ec8d231bf209446524c7d8c6a31f45fe4ff38c3e3fcc7874ca586b2187c57d8e9702c6329262ac6650cd219ac3308c5504de047c5fd4c5598aa19945fa866b0cc2361478f842f023e440420d865b206e19648c78afb231640547a24bf58cbe19946c28f1f083640dc3358433085e19a432d830f0cc20be408f81d91bb62fd413990ef0cae3eac80f865915f63e946638663070a1c34215918b1a4637e412883591992140c6178ed11d922d1c5a08b629e3f19ac78f830f0cc9315662a866a9e3f199433581d90cc2361408f866905f2189483f50158cd2064c128901505f2076478f8efd16fa461c7fb82151f0e09cc7138b891a794406334866b0cc20be433291010cce047c18790b6a203195c32f91011f0219946c28661206e196433586690cae41443358ed30cd21984335866503a2047c17c8ddb04e6462c334866b1dfa06a47d58e00a0a34144217842b1b2a463c1cf811f061e3f9c57d8f0ea0a33b4c33081d1023e0be46ed827304e2198432c811f0c4a166c1ac8fab0a0641447c884db15f6311c58a8b8122152bee57f84b71d2d2f1e330811f2217058c8854d95885636545e34af995f22bea550c087010a38fc5508203197e3eaa7c0cd850cbe3e0432b50718cae12ac838508ba116472c6e58d109b0b19843328d85187a199a6c2c6650cba195c330866b0cd236140ec865f2092047c1878ac719a92fa66978be89b0b197c6c291010cad36166c286570cbe12943358661023e19a432e816322162e04332830f1b4e421c81b86590746032c17c918b18da074411b9135231a465c69484911d16311c8898cb901b22e9c62082d705120a0c71e8d09157134a633486650cd60c3c8c58d851b4e38040d88661023e0be40e88657206e196432f8237035a141c6368d29172238ac86f907a9a53198432e81631a52196c06c8f591db23cca6c2c6571b0a440432f4d858cd6199418786690cc20be408f865d0196058c6c286571a3a197a563cd1d0cc618d40b1811f05f2376c8088ac71cc609c477f4d1d82c6047c17c918d1dda31b40e8827304e22e1477fcfab1dfe3a5c7f3865b1a3a18341fb915306823d325a5cb4b19e637345a28b94a39731fc8e54d119c3a3442710ce21227d34467108d109e8b19ac18781cb0cd20bdc81b86592316195c5fa8a9d1f9a09cc7d585031c0237cc7a28df918b23c0c5c08c391f3a07b41044d119a223ec462490311f0a34625d4cea91752353a7c2ca211f0934465148d10a1ff43fc70a4d6b9ad638527accf590cb946de8db86689637327458d50a9a1521992798c30d1e61335666a8660a11b4234332503b8d4e40ea598cb310cc92a865508aa6953f2a7c6a84e099c123842689c6570cb6344c2559160a227436c79782ef22253b4e187866499eb31bc67a4f3184de3cc2660c0e5198140de33590912315414e312823720a6038c81b80250a063b4c2a191c6963b06b40d88ed6a2eb12ac8ba4aa38cca02145514aa99552353a798c1ab1e6145d622f834122e93b7e7b28d06960319946decfcb0d4e36f28c5d18b0cd6047c3304e1f8cb61974772888b0cae19647a0880110ee23ec3f588c31c3d3af64d88c7f1d792f063f586570cb220047a08bc097bb235c3f58bdd0cae20045ea8b011dbd3fb65bc8fed1639462e8c5866a9e7703c406c8f3a96f32de432b4cd582c633528c5d18b0cca2f247c790390cc1462e33386570cbe462c8808bf31f2e2f247c7866503a2420469a8af4a103199c32b865f2316440433281d117e62f247c78af50cce195c32f918b220219940e88bf307ea2f24731908104de19a42ef8fd719a20bec3304d358cce398c69a8e630cce09bc3878fee95eb2be457a8d6d198e3a34334917b0cc14206731865d0cce195c32f918b220219940e88bf31f2e12945e48f8f0c1642043348f2f0dbe3c84786900d0cc22d945d280cb21f62ffc32c518b979219948c5866503b2197c7cb90490cba2fcc33383f51792398c7b6826f0cd2177c1ff8fd71b1232128c5cf8f23153db67b6866097e719945e48bf31f1e40e43304bf38cc22f247c7902917e6199c82a866116aa2f247c786570cbe44040e88c0f21a219a47508f971b4638b4731827904ee356473582b71dd2323465c8fdf1f12095463c4fdf9fbe19a462690e516c6140462e8b57176240341bd85630ad635a2868cbc91f1e198481486610cbe2f247c78f9716aa2fcc33386572202074460790551c5a197413c82771ab24344796866909ce3ba42f88c2ea1a30adc5aa4e2d8cd2195c32c8ea10cba3cb48954da38cc22d545e48f8f17e640a45e48f970cce3e3c32b865f2202368c13c8bc91f2e195c1d186591f8a3e3c0e88e2d21a231ec0f89032a0ab19845e48f8f2052199c32f8b5517923e3c32b8bf3220207440da905504f209dc82750559f2e199c32b865f17e644040e88bc91f1e2d540da90550cc219648c286591f1e199c32b910103a2303c33482fb17f62f3c6688e631d1e36d4726871320252fce333865f1f2e41245f986691856)))) (q (q (ReplayFast.packedGroup 6 0x462c7f7909518aa19648028b3115d1401662a861d1fde315484a8e310cc62fdc8028547193a195c32c83a316fe462c6d38665061e15246918df90a8a1c8c65e866117ca19747c6864309223a2c64f9065234615347dc8f8b1e0a3aaa64fc6570746198c1c28c551aae43a41ee8cc309be37dc64f8d3f0ccd3ee68c586c9061e315432b8fb9217a3e2c17c8f2c9c6338c4848918a9c6332f45f2865d0cc2047c32b8663070a19941878fef212a129462a918b0cb20e8c71881a922ee2ba430e9069224a3cb45908bc705f22e0463e8c931e2a2c9a718cc550c3a19647f7909518aa462c7188b3115d138c65f2865d1fde42543328cbd18aa462c8348b310cc619647188c550cc2047c32b830f224a3fa47968b2116360be46308c7d166932f662a861d2316424465e4b05960a14bc5878b12997b19647f790950cca198c7188657074631545bf85070cc2047c1c2830f1b4e139c2878cbd193a40147f485490e4641946ab90e919860f746fb8667202243342f18b511a76337a6fbc6630c6a37da7f4cc55200a195c1d18661023e198c1c2830f1b4e12947f4865720ca2d3c66382fb199d41a683491d09a7f433485e4b33966634fa5f2cfef212a19941878da718aa462c32b81d9166242445f28d230cb2080c1ac8661096e2ad47f98bc718bd4256335866503b23fbc824865d085e315430f865723162cc4848830f0cb242e484a83591ffe12dc5968b8d0cc2047c61e8bb705f63e943338cc70a06427c8dd8e670c22196c6fc8d23028604f409f90c119e2359c66183d7169634dc6c64fef8cd63fbc3328c7f1c6a198462a811f03a20c3c79d82ef1f5a3f9c332830f18aa3fbc0e88661023e3cec1778fad18fe4484776918b030a08dc71a81630cae03648ca8e971b56351c7e18fc5163a19646f0900916f237e47d4861d1b923ad27f3c65b1fce196c332918b046e074462a8e851b9e30a478485130a3245dc0d4903a9fcf19640408fe71a153cee8c58665061e3fbc0e88661023e31fc71a816318aa195c3338f3b1902053c55f8fc51f8619645bc8ea907ee2c045c14ea9a3163fbc58088fb0fd63aa471a86650cc2047c32b86671e762afc40086591e822aa45d590d9215621dc5ea865b1dca47247e48c5518fe2b7c4d2830f02c6272c7f78ea12256387c65c917b0cce32a44ff897d1caa34bc847908a9707199c30585a522561874273834f1c9a2e0a6a9c66102c603646a9918b16fa047c62a80cb210e473c64391b119b238f41438fd2a2f728347f5917a970743345c14c7f9fde31fc4d88e3511ae198447d8c550fd63aa48c586570cca272c6de82371886071c4be861d18ea222c5d48e0321b242ac704850317163f446ef8a9f1f6a20047a08e85221a2694873911d21aa3af47d88bad18aa198462185030c3a3f4471a8d0b01e219ac62a86611c6a32040428e20971719ac63a888b1c061fac7548ba921b2462c3328fef1b7a23ec8558e091a5e26c463f897d10ee2e2c71a865b1dca472487390ff01b231540e38661046e272c848830f1902387c7da8085211e2fa475e8fb1175a388263ac66518ea0c3c3354c758cd63fbc3308c552316199430e8c430a0631d432d8fb7038e08dc7da8e35153e036432b811f05f646546408fc3010a2de47d08667210a2e142238dad1d1940ee332866b023e0744187903b189d38d632e8e350836198462a86651886342a7d0c11f1f4245ba71ace350cca196c32e8661182e19aa7dbc665038e462c6de86571f8a08dc62a8fb7188a37cc32c8d611bf20e7c1d08ca4982f0c3c6a38bfd0cb138d63328e35061e19aa71ace351fde462c32d8661182e3f2c6734fa99fde462c332823703522a8c08f81d105de3ea2673c6650cba462c6738659204a046c6b0905299cf3a8462a4c179c6a3fbc32d86672316199411b8c550cba187c6de81c71f6e3ee432c8ff309ce3d9c1ac8aff0a5e305c673908d0cd60804101865906b2462c11b81c71f7231542d2861f0cc2195c08f8aa115f244e48db8f4b177215dc5844e358cca38d4187866a9c6b462c3328fef0cba08dc0e38fb70cb20d6462a861f0cc219ac71a811f05f62a8c02b8f9d18f6141c0f68f7a9c6b462c7f78665046e071c7da8661023e0bec71a89ff11f61fac7548d4f21b242ac6de897d0cba196c7db88770cae19647a08bdd21ce20044448e031c1231fc4d889cb11ae31544618bc11a1a423c5f48d6b1d7a38747d88e209f6b19940d88fb4959b30f43304c71a31619940d481d918e22b348b34dd38cce18d462a85a50cae12ac6e98c51073e41c2710c11f061e30f471090289fdf19947f7830f0cd5310e2d28c3d0ccd3fbe8c58fef0cba19846218a9f8cca196454f8d99023642a2621cc431d0a198a6ccc6650cb22a7c6cc80e92151310e33586630cae163433286611fde197432d80d902c6310c32b8fc5232a3f0c8c590910cb2198c1c28c551cf6419c61e907c9c43388471f8a0c9fdf19ac7f786592122462a648cc910ccd3fbe7f7866a96a713745a94b4f8cae2d3c6ee4fef9fde19828b3d1670cc93fbe7f7830f0cc92ece61e866499fb33f43788bb29c43199c4ff8ca91c41317e32b86630cca047c62a861f05f62edc61e8a9d0cce331c59b8c5f1b663df466185890b22139c1ac859b1d4e358c57f84bb096a319c8624c5f8ade15cc2b88c5f15ee) (ReplayFast.packedGroup 6 0x134c58b8e90a34f199433581d90cc23e7c32e91a7085e19ac3128d25023e0bec57f8b2d0cb2408c83f4aff8cd60bec08f8f9f0cba469c217862520fe19ac17d811f0cca01e428191a71f3e19743128d2502b2039481181530cb22bfc8ae8663205240e46078a9d1cc60adc3338669198e42fc6f383ef21e1469e330866b1f3e19743128d250cca01e408f91a71f9e3a0c7a18c0905f641fa8aed15d219534967cf865d1a4a187c80c865b083619943308c430cd6183c2818ef30bfd349680c865b0cca01e4334866b03b20bdc69286631d4a42dc86d8e811bb53496332825100f2349280cc5030cc2406432d8d0b19ea19843328c3d1fb9406608f866a9a1733d4332866118863e7c32e865b0836198c3358d0b1f3e199432d8cf50cba01e480c86591a3e3d1c17d81c71886106c65686670c1a0fdc5c28d810b963ebc81482b918c933d633586691f3e1974312865b08361994330811f05f207642818cf4981b047c6064cdf8cc60e0c2bf8cdea19719641ac8d1f21963e42878c65906b218a487890b51fa9404633582fb023e40440ef8cb70cd6047c17d8ba103c2404284ad0951e620c4c3324f318cd61984798918b212a3b3c3328087010a32d408f917e9e6319ac332918b212a06bc798830d20d93cc6335865f1e62341c3328659173e19843318c170a8e15242a28c55212a03bc8c5830d22e2199c2d286350cae047c61a8d130cae4254186811f186a03bc8c59171035e2dfc60b4d138cb6344c2a59020973f197c7988d070cb2198484a80ef23160c348b886650cae198c1c28b9f0cb612ac6e983d718e12e7e32b9095061a047c61a80ef231645c40d78c17173e3bec13b827922b23b5c7d590651961341e3328f310cb2198c6838c170a9231545748bf70cc22e4461e86669723047c84a830d0cae2e4475d8087010a0bec7af4d078cca462c84a81af061a3cc40778d0704d245b2683cc55182e139c84a830d1e62196432b865f0cc60e1433386350b4a341c62a85a50cc6197c31a861d207a1982683c65b0956341c1fb860d1ba6338c61d86611eca33746c0838b07ae44bc2c88589186a11f42ec8b5b192540f684a8f3123160b04186903d18aa305c27386590b36195c32f8663070a047c61a8fc3160a2cbc3318c05182d3f0e7e184a523292dfe5cf8efb04ee09e476b8fab16fd3cc679886671766198261dcc170cae30ec6034f318cc6195c32f86591e62196c32e83850956315467e90950c3e19948ba831307ae31c43354c05980a36ba798c65f0cba33f433590950cca0c4c7984b7fa0ca2dfa798d18b212a3cc460b86590cc2455c5fe8c5e99fb19843328cfd187a199a67ec65f0cae33f432d84ab0cc60e1462a8c170cb2198476f86350cd6425433283130b362fe457891931eea2fec8df82771f56324267ec6650cc233f47b3865e99fb30f4333517587ee18d432e8c550cae1694306841b22ea33f483a4f6798aa305c32c865d0cc2198c335811f0c6a425407286570cca0c4c1ac859b0c52139c2978f670a0e0e145789193230646fc63782771f562cdc80f8afb20c63be45a98c612295305e3358c170cca42548e2830b03b202140438cb51ec6198260bcc1715463a1260bcc170cbe41248374c17982e330432f8657094a19940ec918b212a0c2c85c865d035e42445f684910cb20d645f8866105f646fc08f8f6319a209dc6ad4c178cca305c56686669983330473c90490cbd39e6660909522ae462c84a8cc117da330432b865f094a462c84a8665061607640d7865d1cf2413485c827704f242b432c835917e209a433386630c6a356e32b865f0cc60e1432e865906b2129462a862903b2462c84a830b217206bc7d58d5b20c6416c7538b5316222d8c2498b329cf3195c252866503b2462c84a830b217239e4217849f212240d2660ccc115474254332830b231606bc5518ef5010e32d484a830b03b23d8c3304cc199823a16331918b21221964742865e99833304837d0950cca0c2c077906f04ee09e48778660a0df42548c5865b0cca41bc6f64cc18cca33043338bf9a12a09a418581d91ec61982660d18b0cca076484a81af0616198408f82fb19823bd455180871ebd330632f90950cca0c2c8c590910cb2330433082fb03b2047c5c2919307ee06bc3318f63207246fc13b8bf91ab63eac648c6590cba0d6484a8c550cae0ae46718c9118ca32546774cc1a316199484a865b182e47140428087196a41bc6604c17a31619940ec9095035e0c2c60b8ef51546021c65a8f630cc1305e331865f0c6a462c84886650cb6198432b865f0cc60e1432c865d06b231548c59095035e0c2c30f80e5023e305c81491bf04ee356c7d5901f15f6418c6648b531989425632f90950cd52dfe3318cb10e46198c333863518aa16945bf8657070a12946ab90671cf643a46fb8cc307ba384c7268b3d16f63d42658cc550cce16945bf86570cc60e142528d5720ce39ec8748cb107ba384c2be8f50a12b199484a86571fde31548c58da7061e2f9432e8cbd046e07447008fb51d46348c28381ad171e37e430e84e70a5a3aac65c8f2d0cba0c3c62a866102c63bb40658667234a196c8a48d52997b198c5f2865d0cca0c3c7f790951b4e31548c586570cc2047c0b18cbd1c6215246918df9200a096430e84e70a5a32e47968d21180209c47ad8feaa00b)) (q (ReplayFast.packedGroup 3 0x2d947624c0da192198c33386350cca469c03c8ea30cd6303473191111dba0fbc6a0509b84a243dc281819305ee426c58b820ea19319ac8d3866500f24322752c66b234e199403c8ea50cc2199403c8d251e864044332866b234e01e475291a70cd61994592866703b2140c1288d2500f23e7c32e8e831bea402c334819305ee3cbc84d8cd31e6a3a44332866b03b2469c12880790cce2c947cf865d0a063a0c80586692136334c79a8f2f0c16337c33591a70cca01e48644cdf8cc6134c66f4e91841e432458b4cdf99be3a4284dce631f9938fe333860b09a618d46068e63222238fc74883ef21352c5e33186670c16) (q (ReplayFast.packedGroup 2 0x3e7e332866b03b23e7c32e8ea50cd6469c3328ea30c3e43dc7788d83183a199a751c665234e3a9433586691d46099c87b8fcc9d4719a433291a700f23a8c11e91a32192198c752866b0cce18d484d86690cc2199c3328079234e3a8c11e90c922a2198c31a91a30cd6047c60685450e46348471f906b2222) (ReplayFast.packedGroup 0 0x65f212a19947cf830f0cd5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408000400a000004000000000000000000000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408000400a000004000000000000000000000008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408000400a000004000000000000000000000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 182, 205, 207, 218, 235, 242] 0x408000400a000004000000000000000000000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
