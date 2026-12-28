import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23d4748b9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xcf597242)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf21a41c829)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10c177) (leaf 0xf75e73cc)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1c22844e899) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12789e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bd))) (.fork (.fork (leaf 0x14a25446885) (leaf 0x10be10266)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17626c4981b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd8daa352)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x1025fd260)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10a20c02803)) (.fork (leaf 0x15a29442825) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xeddd4254)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e80c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1368bc)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 20 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 26 2 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 11 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xd45a1340)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ce38c33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfc5f125c)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd70238)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15226444885) (leaf 0x110e1a268)) (leaf 0x3dc3c0778ea1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13a2544681d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdd5b324a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0559232)) (.fork (leaf 0x1ea2d459895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x10760740c)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22e4548a5) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12c8a8)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x11d633270)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 21 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 27 5 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(prev h 24 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 2 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd259d244)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf21a42c849)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x12e82c)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2023e4708c1)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1288a0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xb956b2d4)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x10de14426)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603404)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf0dda256)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc458123c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x1378be)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(prev h 26 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1fb)) (.fork (leaf 0x1b22e44c819) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x15a29446885)) (.fork (leaf 0x1822c4568a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x104a07) (leaf 0xfedf625e)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xeadce252)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11d88a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x113189) (leaf 0x113e2026a)) (leaf 0x1e23b4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x17e2844f88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdf5b736c)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11a884)) (.fork (leaf 0x1ea2d452895) (leaf 0x158900))) (.fork (.fork (leaf 0x108181) (leaf 0x109e0c264)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xcbd90240)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x139842)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 22 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(inc h 28 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(bitC h 63 0 3 (by decide)),(inc h 25 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23d45c879)) (.fork (leaf 0x10e195) (leaf 0x125643274))) (.fork (.fork (leaf 0x107147) (leaf 0xd0d9a244)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf85e93d0)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x2023f4788c1)) (.fork (leaf 0x1c230450899) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0xb7d68236)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x10ce12422)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x10d19b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd9dac356)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x2023e4608b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x131832)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd219424829) (leaf 0x12b8a6)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xc2d7e23c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x117e2826c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 20 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(prev h 26 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 11 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1722644a819) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3344)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12f82e)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x6604c)) (.fork (leaf 0x15a29451885) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe8dca252)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbcd722e2)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x19226448889) (leaf 0x1358ba)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xde5b524c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb255d2b8)) (.fork (leaf 0x1722d452835) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x108e0a264)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc216410819)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xf45e1258)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x11ee36270)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 16 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 25 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 19 4 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xfb5ef25c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe65c5250)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11c888)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1348b8)) (leaf 0x1e23bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdc5b124a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605408)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ce2a453827) (leaf 0x14785e))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xf1ddc256)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc6585308)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x11b62f26e)) (leaf 0x1161f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 24 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 18 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1161fb)) (.fork (leaf 0x1762744d88b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd7da834e)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1722d44c895)) (.fork (leaf 0x1822c456831) (leaf 0x151872))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x130830)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16a2b452885) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xec5d1254)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xbfd7823a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x114e2226a)) (leaf 0x400788ee1d834058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe05b9370)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0x14621441803) (leaf 0x10ae0e264)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x620b414825)) (.fork (leaf 0x15a2ac5182b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xcd593242)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 11 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x124e42274))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x122894)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfa1d41e835)) (.fork (leaf 0x1762ac5182b) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xf7de83ce)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1c23045089d) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe25bd24e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11b886)) (.fork (leaf 0x17e2e45b837) (leaf 0x63e))) (.fork (.fork (leaf 0x12a23442805) (leaf 0x10c611420)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd95ab354)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x1035ff260)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5209404805)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xeedd63aa)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc1d7c23c)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x116e2626c)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 20 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(finish h)⟩⟩,⟨⟨(up h 66 [70, 74, 2] (by decide)),(prev h 26 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 11 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd4da2342)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xfcdf225c)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc3)) (.fork (leaf 0x15229451885) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x129822)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc571238)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x15222442809) (leaf 0x111e1c268)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12681c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb155b2b4)) (.fork (leaf 0x1722d452895) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1328b4)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x720dc0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xf3de0258)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x120890)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x11de34466)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e244)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1f22043c839) (leaf 0xfadee25c)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x20238460881)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4250)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xba56d2d8)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x10e615428)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1762cc51893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04406)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ce2a453887) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf15db256)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x820fc1e839) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x11a62d26e)) (leaf 0x10f1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(prev h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(prev h 26 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 28] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 30 3 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1121fb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd75a7248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1722a44c889)) (.fork (leaf 0x1822c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xffdf825e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2a452885) (leaf 0x144858))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12a824)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbed7623a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x11462126a)) (leaf 0x400788ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdfdb836e)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (.fork (leaf 0x1ea2d452835) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x14624c42883) (leaf 0x10a60d264)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xf5de4258)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x121892)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)) (leaf 0x1111f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 11 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 22 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 4 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 28 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 25 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1f23645c879)) (.fork (leaf 0x115195) (leaf 0x126645274))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd1d9c244)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xa213424845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf8dea3d2)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023e4788e1)) (.fork (leaf 0x1c629c528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x10d613424)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1422744d88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12589a)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c2364688c9)) (.fork (leaf 0x1762d459833) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x104e02262)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb21240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xf05d9256)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc3d8023c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x11318d) (leaf 0x118e2a26c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 20 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(prev h 26 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(inc h 29 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10d1fb)) (.fork (leaf 0x1b22844c819) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19231444885)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xfddf425e)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x73)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xe9dcc252)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11361f26a)) (leaf 0x1e23bc748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdedb636a)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb355f2bc)) (.fork (leaf 0x1722d44a835) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1021e430841) (leaf 0x10960b264)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf21641c819)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xf4de2258)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xcad8e240)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 25 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd3da0246)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xfbdf025c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x5a034)) (.fork (leaf 0x1c62cc51883) (leaf 0x142854))) (.fork (.fork (leaf 0x10415f) (leaf 0xe75c7250)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xbb56f238)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226444887) (leaf 0x10fe18268)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdcdb224a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x119802)) (.fork (leaf 0x16a2cc52895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x106e0640a)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0xf25dd3b8)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0xc758730c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x11c63126e)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 24 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 18 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 30 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9350)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1622b4548a5)) (.fork (leaf 0x1e22c456831) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1015fb260)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xecdd23a2)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc0d7a2f2)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11562326a)) (leaf 0x400788ee1d83a068070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x2023fc788c1)) (.fork (leaf 0x1c23045089f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b9))) (.fork (.fork (leaf 0x18a23442883) (leaf 0x133836)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x720dc14827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a864))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf6de625a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xce595242)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x12363f272)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 11 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 17 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 20 2 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(inc h 32 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23d474879)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x124641274))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x122814)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b45582b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe1dbc24e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x11b806)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bf))) (.fork (.fork (leaf 0x18a25446885) (leaf 0x10c611266)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x17626c4581b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd95ab248)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x102dfe260)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3205404805)) (.fork (leaf 0x1ca2d452885) (leaf 0x1458da))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xee5d5254)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x11662526c)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 26 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 29 2 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422644a819) (leaf 0x12964b494))) (.fork (.fork (leaf 0x10614b) (leaf 0xd4da2246)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1d638c35863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfc5f13e0)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x43)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xe7dc838e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xbbd702de)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x11161b268)) (leaf 0x1131ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xdd5b3364)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ea2d459835) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x132834)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a444829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xf35df258)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x11de34270)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 21 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x13b846))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd259d338)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x19a32c2684b)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xfa5ed25c)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4708c1)) (.fork (leaf 0x1c629451883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe55c3250)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xb9d6c2d6)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x10e615266)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xdb5af35c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1762dc59833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105e04262)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12223c0880f)) (.fork (leaf 0x16e2a453827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf0dda3b2)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xc4581300)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x119e2c26e)) (leaf 0x3e83e07a8f21c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 9 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 21 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 15 2 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 26 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 12 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 18 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(inc h 30 2 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x110a1f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124898)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x16a2944a885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0xff5f725e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xeb5cf252)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xbe57523a)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x117189) (leaf 0x113e2043e)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x17e27c4d88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdfdb824c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb3d60234)) (.fork (leaf 0x16a2944a835) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x10e21441803) (leaf 0x109e0c416)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x820f41081d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xf55e33c4)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x121812)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x120e3a272)) (leaf 0x3ec3f87c0f71e43986b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 22 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 4 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(bitC h 3 1 5 (by decide)),(prev h 28 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 19 6 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 2 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23a45c879)) (.fork (leaf 0x114195) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd159b244)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x820fc1e83b)) (.fork (leaf 0x1131ab) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xf8dea25a)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb8569236)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x10d613266)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12581a)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x1318b2)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c51827) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xefdd8256)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x11218d) (leaf 0x11862926c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 18 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(inc h 29 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x15229444885)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x78070)) (.fork (leaf 0x16a29451885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xe95cb252)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x112e1e26a)) (leaf 0x1e23bc748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xdedb624c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021f430841) (leaf 0x108e0a412)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148860))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xf45e13c0)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xca58d240)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x11f637270)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 16 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 2 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 25 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 19 4 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e25c43817) (leaf 0x128649490))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x123896)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1021e430859)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x54028)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xe6dc6250)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbad6e238)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19222443885) (leaf 0x10f617268)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b1360)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1722d459835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x106e06262)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a624c29813)) (.fork (leaf 0x16e29c51827) (leaf 0x1478de))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xf1ddc3b6)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xc6d8630a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x11be3026e)) (leaf 0x1181f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 2 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 18 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd85a9248)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1822e450899)) (.fork (leaf 0x1e22c456891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x1308b0)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xecdd2254)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc057923a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x15a24446885) (leaf 0x114e22442)) (leaf 0x400788ee1d83a058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023fc788e1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe0dba24c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x12a23442883) (leaf 0x10ae0e41a)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12d8aa)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xcdd94242)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x122e3e272)) (leaf 0x1f23dc7a8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 17 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 70 [72, 66, 86] (by decide)),(prev h 28 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 66 [65, 70, 74] (by decide)),(prev h 25 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23d46c879)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x124e42482))) (.fork (.fork (leaf 0x105147) (leaf 0xd0599244)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xf21dc1c837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023f4788e1)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe2dbe24e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xb7567236)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12266)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x153876))) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x103e00260)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11221404805)) (.fork (leaf 0x1131a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12b826)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xc257d23c)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11762726c)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 9 2 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225444819) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd55a3246)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1021fc3c877)) (.fork (leaf 0x1622bc5588f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xfcdf23e2)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x64048)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1298a2)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbc5712e0)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x15226448889) (leaf 0x13583a)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12689c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x108609264)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xf3de03be)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xc958b240)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11e635270)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 21 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 25 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 19 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e25c49817) (leaf 0x127e48276))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd2d9e33a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfadee3da)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x42004)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe5dc4386)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x11c808)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x134838)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1422744a81d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdbdb035e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e4788e9)) (.fork (leaf 0x1722d459895) (leaf 0x15587a))) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x106605262)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x15e23c1780f)) (.fork (leaf 0x15229c43827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xf15db3b4)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xc5d84306)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x11ae2e26e)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 15 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 24 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 18 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1141fb)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd7da8248)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d232454889)) (.fork (leaf 0x1e2304588ad) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x1005f925e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12a8a4)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xbf57723a)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x114621440)) (leaf 0x400788ee1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe05b924c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2b3))) (.fork (.fork (leaf 0x12621441803) (leaf 0x10a60d418)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c628c31823)) (.fork (leaf 0x15a2ac5188b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xf5de43c6)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xccd92242)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x121e3c272)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(prev h 28 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 19 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x117195) (leaf 0x126e46274))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd1d9c336)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x19231c24847)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021e434859) (leaf 0xf95eb3d4)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023e4788c1)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x128820)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x10de14266)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdadae24a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16a2cc51893) (leaf 0x154878))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x105603262)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a453887) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf05d93b0)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x13e2444780f) (leaf 0x13783e)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 20 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 12 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 18 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10ea1b)) (.fork (leaf 0x1b226444819) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd65a5246)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13a25446885)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xfe5f525e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf3)) (.fork (leaf 0x15a2a452885) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xea5cd252)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11d80a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x11361f43c)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdf5b724c)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11a804)) (.fork (leaf 0x1ea2e45a835) (leaf 0x158880))) (.fork (.fork (leaf 0x3004004087e0f81c030040) (leaf 0x10960b414)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x156ea654a))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xf4de23c2)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcb58f240)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x11fe3846e)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 28 3 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 64 [63, 62, 56, 48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 19 5 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(prev h 31 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b22644b895) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd45a1246)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xfbdf03de)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5b036)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10815f) (leaf 0xe75c738c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbb56f2dc)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x110619268)) (leaf 0x3dc3f8778ea1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xc216424819) (leaf 0xdcdb2362)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x119882)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x107607262)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1322540c815)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c828)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x138840)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 27 4 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x17627c4d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd8daa248)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1822e4588a9)) (.fork (leaf 0x1e2304588a9) (leaf 0x152874))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x101dfc260)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ca2b452885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xed5d3254)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc157b2f4)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x115623444)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc708c1)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12781e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bb))) (.fork (.fork (leaf 0x12a23444885) (leaf 0x1338b6)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x15229c14827)) (.fork (leaf 0x1762b45582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x106a0b) (leaf 0xf75e725a)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xced96242)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844)) (leaf 0x1f23d4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 8 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276a769ceeb1da62722775c9c113863b9677283c711313b9601c83c3112d3b8676e8ee115653b765528eb1154d3b867708edf1db62a845478ee91dba290c5158a2d1432283403c8a029dbb3aa47708ed31dae3a9c76d8d8d15423ba45518a8b1dce29dc52e8edd1392276c77289eb13f6283a774ca91151e23ac5194ee795222a3c53288f514cd3b967698ed71d4e36345488a8f14ba297c5258a4d147e28a476e89c913b627ac4fd8a0b14062814056844b11313b765268a4b15222a3c4e089c3015e113444c4ee19d523b845464ea994fe3aa45404ee19dc23b6c76f8a7b14fa29945338edd141a28b46c58a5d1dc7292c4788a4c9b17362c5214edd94ce299450188e314093b7e76d8edf14253b6e76d8d8d13f93b6e76d8ea713d93b6e76b8edb13b93b867698ee09daf3b4c76b89ca9da73b4c75289b69da73b4c76c8ecf1342268c4cb8999131225d44b788c712e13b867708ed71db63b7c6c68ea714c6362c5218a61149a292c4e589dd13da27f45098a2d141a283c5018a0513f627ac4ed89c91382270c05984511131362e76f8ed31d4a3b5c76d8ea71b1a3b446c58ed51422268451589b7148a272c51389dd141a27b44fe4edf9dbe36344ff4edf9dbe3a9c4f74edf9db63b7c4ef4edb9dae3b6c4e74ed79dae3a944dc4ed79da63b5c4d34ed39db23b4c4c54ed993063a8c4c24ed59daa28ca770cee11b1a3a9c76f8edb1d4a3b5c5238a4914663b445158d8b142227fc4f789df139e26e44d28ed5932e233c4cc4d8b9466280c46f8a049da328cc50c88e714353b867708edb1dbe36347538ea51da628bc5188a1914363b444dc89cf13be27bc4ff8a111426280c4fe89ed13ba272c4db8d8b1316268403d89969b17260c6c589849da33b5c76989a5134e26644c58ded13093b867708d8d1d4e3b7c76d8ea51dae3b4c7678a15142e280c4ff89ef13be27344e789c1137226944d38997131a00444b789749db73a9476d89ba9d4b26bc75289b09dc336347708a009b1b27cc75789f49dc33a9c77089f09d4f278c75389e49dc33b7c77089e09dbf3b7c76d89d113a627044dd89af1b1a26c2770cee11dbe2752770cee11da226fa770cee11daa26b2770cee11db22652770cee11dba2602770cd831b0225b276fced11db626f2768ced51da226aa76aced91daa264a76ccedd1db225fa76ecd811afe25aa76dced11dae26a2768ced51da2264276aced91daa25f276ccd7f1afa25a276bced11da6263a768ced51da225ea76acd7d1af6259a769ced11d9e25e2768cd7b1af22592767cd791aee258a765cecb1a793b3669d8ecb915a34e275fcebf17f93b2675f8bfa9d8f3afc5fc4ec59d7e2fda761cebf17e93b065f98ebf91462fc275ec0091246002a75dc0091242002a75cc009123e002a75bc0051232001a75ac005122e001a759c005122a001a758c00911ee002a757c00511b6001a756c00111b2000a755c00111ae000a754c00111aa000a753c00111a6000a752c00111a2000a751c0011196000a750c8af114a22fa74fc8ad114622f274ec8a5115e22ea74dc8a3115a22e274cc77100153a5e3b7800a9d2b1db40054e938ed6002a748c76900153a3e3b3800a9d1b1cfc0054e8b8e7a002a744c73b00153a1e39c800a9d0b1cdc0054e838e6a002a740c733001539fe398800a9cfb1cb40054e7b8e56002a73cc729001539de393800a9ceb1c940054e738e46002a738c00b0e420022737c00b0e3e0022736c00b0e3a0022735c00b0e360022734c00b0e320022733c00b0e2e0022732c6c3000d398e36080069cc31afc0034e5f8d7a001a72ec6bb000d396e34880069cb31a3c0034e578d1a001a72ac68b000d394e34480069ca31a1c0034e4f8d0a001a726c683000d392e34080069c9319fc0034e478cfa001a722c67b000d390e33c80069c8319dc0034e3f8cea001a71ec0070ce6001271dc65d000538e632d80029c6f19640014e358cae000a719c52b000538c629480029c5f149c0014e2d893a002a715c49b001538a624c800a9c4f125c0054e25892a002a711c49300153886248800a9c3f123c0054e1d891a002a70dc4770005386623a80029c2f11cc0014e1588e2000a709c3e5000d38461f180069c1f0f840034e0d87be001a705c3dd000d38261ed80069c0f0f640034e0587ae001a701c3d5000d38061e980029bff0f440014dfd80060f3c0004dfb876e000a6fcc3b5000537de1ca80029beb0e4c0014df38722000a6f8c38f000537be1c680029bdb0e2c0014deb8712000a6f4c2d50011379e16980089bcb0b440044de3859e00226f0c2bd0011377e15d80089bbb0ae40044ddb856e00226ecc2b50011375e00482b30015375613c80049ba709dc0024dd184ea00126e7c2730009373613880049b9709bc0024dc984da00126e3c2490009371612380049b8709140024dc1848600126dfc241000936f611f80049b7708ec0024db9847200126dbc237000936d60028235000d36ce0028233000d36c611780009b5f04b40004dad81b200226d5c0d7001136a606a80089b4f03140004da5818600026d1c04f0009368602680049b3f012c0024d9d809200126cdc0470009366602280049b2f000402180029b2b000402080029b27000401f80029b2300cc0004d8f806200026c6c02f0001362e00f80009b1300740004d878036) (q (ReplayFast.packedGroup 6 0x227a85bc89d0f8a422285ac29105263a6a816c4b5205942ce04d809f1d3542c63c186690f7142be07e80f71d3d42b628f851b1d2e3e1a855c13502821602854c1cf0bde2282853c1d1214b17dc44f50a380d6014c04b50a180423e0c046889d1dde15ea84fc8b11102206281ec6310c6e40f284ec8890efe21127f9c0a51fe63a6a84dc70f1c921c2a84cc5ed0c2d425e1f7854b0af5425644d8ddb058e3fd283dd07b0fde227a849c89f028205ba848c6690ce2423e11288a8a11b1eec4a787b8a11716cc13188b0a11322742d78f06a10f041474f508588de2262841c823065e22ca840c773109940060fb81fd114e22a43af9000a0ff089c454507d902e22c283dcf8d05ea22c283cce651d3941de2428898a0eb227c835854d02822282839c8b10d6a4132838c80f116141be82090311ee141b604788c3012541ae0b6889ea0d317d42f6889f114205040b65067863a249418c50658ec61d6c831c31911614186256889aa0bf12b428d505d9dca00dc81588a8a0b7226c07880f3112e0e8427250598a6e186a82bc8a9046241560f88224a0a722cc0e382ed1ed1414634f86951d39413e44c846d125e11aa826c8b10eb2203a7d5c10d01ca3eaa825c05b00a23a6a824ceef084a3e9c0465047916620842f6887710d941163bf88aaa087083445350418f1e1e24750503f8f361e74750503d886a10e445b4f9589923e5281dc3b9077a22da81cc3c5206f1e1c28d5035912640ce29b8612a0631e443c68ea0a05f043c44d502d87f615e2815c7830a6e146a814c8b10f8a220c40750278d6a409613488a6a04705ac44f4fdf8eb63f7c44d50219136133429684eaa03f225c4648015112d3ef636b8fbca02b4054657501da02a32b2809d0131a11406e80a8cb0a03340546595017a026342a80acca91d6a32aa809cd051d76341a7dac4fd1f6940460e3889f038e07140e588a10a8216627e9cfd3198d403e7e98cc4a01b3f4c664500b9fa6332a804c5e70bda17bc44f88b305da05aa803c89908ce11ac7238e051d39401644c8ffb1d3a10dc23450038bda1862800c8ab0cce1df47ffc53f0f693ff62f088a09ff70fb41ff8e9c9ff305c444f4e938a36148c7498fb49fef084c4534ff58222226a7f9c43d014e22827f8c47f0c253fbe40788110f823a1c7504fed8b6a063c44e4feb890a22443094fe98cca1c2a7f3c4451d393f9610888a69fc709641278e9a9fc3179c30c4fdf8eb61d740884f639ec6203c740874d1d413f7612a824d1d353f6e43c8fd98bea18626dec8b31b7a36fc1a94eff9162221477f4f179142227c2a98f169faf134c081889e9fab1b143668e9c9fa7330475b8cc29fa312942764fcf891216f43094fcd85d23f2e3e8889c9f9322ac29f87450f693f1e166876311353f1640a88b09f871edc3da8e871d1e3a827e0c89700be03c40094fbf8d9e3ef63c388449f771b8474e4fb99136037407b8f029f6f21ac4594fb589ea3a827d9c89d1f6315042bf4faf9026256c4074fad8a8215fa7d5c89b021a043c6d48ddf1d3d3ea6351869b1d393e9e01283a5112d3e9644d82cb1f4700a40864fa18f6e22aa7cfc78f1155395672a8f9d9c063a727cdce551d393e6636d8e9c9f2f3bbc25e81570af13e562688ea09f27070c0e786189f2313dc2808ea09f1f1b6c36387109f1b1fac3f1889f05f622ca7c5c8ab0ec219ac3da4f89875613927c3c4bb094e3a827c2c7c510993e0e0108f8180be02327bfc2e105d221327bec26304d61c327bdc4b109423a827bcc79711553dde08c811b1d3d3dd64508827088a17827b9c6af0d5a1a9c0468029114d3dc61aa88b29edf094c1258e9a9edb22ac3c787410f753dae27c84a70a413da61a988b29ecf0fdc2bc4f65819e184a7b1c8b1102a255c4094f619aea36127afcd731b093ab67568c829ebb3ab46404f5b9d5a31fa7accead18f93d5e7568c7a9d573aac59b4f559d562cd27a9ceab16653d467558b309e9f3aac5974f4d9d562cb2770cee115893b7676e8ab09e973b745574f499dba2ab27a3cedd15553d1676e8aa89d533aa45454f439d522a227a0cea9150d3cfe7548a849e7b3aa45414edf9dbe29e279dcedf14ed3b6e76d8a5a9e733b6c52c4ed79dae289279bced714453bc67788a089e6b3bc45034d8d9b1a27e2799cd8d13ed3a9e75389e89e633a9c4f34ed39da62762775ceeb138d3cbe77589c49d4b3a944da4f2d9d4a26ca76cced913113cae76c89869d9f3b3c4bb4f299d9e25d2793cd7712c13c96457882a9e4722bc3f94f21915e1f4a78fc8a50c513c7645682fc9e37228c1104f199146081278bc8ad02853c56451800c9e271c2c3868e4512aa3a72788c019112d3c3e2a08f0d05da227a786c5410a9a3c2e0b7889e9e132274783c4ad0af13c1645885b30f8a205a781c11711353c0645885bb1dff1f144074efd82f201c402c825101253bee4528897115207fc3134ef9899613647504ef7914e07c4118820c9deb229c3348671115207c41064ef38da62112776c8ab0cd21e0c3da4d8b90422122756cc771d5a31e2755cb291d562caa76fcedb14be3b7c6c54edb9dae3b6c7764edf9db63b7c5164ed79de23b5c5054edb9dae3b6c5074ef194062814777c05d11320ff403188969ddb28a451f8a411da2288a76bced71b1a27ea76bced71d4e27aa76bced31dae) (ReplayFast.packedGroup 6 0x22c280fd01f1e21495675b827aa4a7066c4505251869e22ca927c5e5114149363de88aaa497177445052498bbe2282923c20f114d491618b88b0a487219c459524188da226291fc115113548f6089889aa477043444d5239902222c291bc819116148d62f188a0a467165444f52318b3a227a917c59b113d48b62cb889ea45715fc44e52298afa227278ecf8d1e39489e758849ea44b3abc1f352239d6a1a4a910c649114d487e7518396a43b0d44459521b869a22ca90cc3571165485e32788a6a42b3ae4397521382b22272791cf8d1e454846275889aa41f0c84458520d863622c2905c31f11613ebe7d788b0a413139c44d520789da226a902c4e51135480e2358898a403119c44c51ff8af622728fec579113947ee274889aa3f3030444c51f7845222a28faceb3047947ce11588a8a3e3005c44b51ef8026225a8f6c64d114d47ae32388a6a3d3192c45351e78c8a229a8a8ce9722a1479644c86d323c7121423651e18276154c44f51df9092215c38951dd8caa22a28edc05f23b3008c04651d78cd61efa6f9c8830f8a21126f5cdeb1be613a28eac7570e963a8285dc06b00e23a6a8a2c8ab10f61ed48a287b89b9f37246e790baa3a71e4c3ca88b6a3a322ac335875f0f69473e4588363239b0bb48b451519d16454283dc89b0b423e542754f8d9f1a41ea8e5c7c711063bca8e4c8871de5471e2a090749db33b644cf51c59db22672897d12f1679470e8978b3ea38344bc5a0512da25a2e728dfd12d173d46f68968b9aa3772f045e251b997822f1a8dbcbc1178544ae8958bd4a36b44ac5eb51b3a2562f4a894d129194546c68948ca0a24f449c66951afa24e3342892d1251a01448e8918d10a243448468c5105a20a350a879d0f31a95447688e8d5aa35b44bc5a151aba25e2d128d4d12d1741469e8968ba2a34b44b45d251a397822f228d0cbc11795467e5e08bcca33b44ac5ec519ba2562f6a8ccd1291949465e8948ca6a32b449c66a5193a24e335a8c8d1251a05463e8918d12a31b448468d518ba25e2d1a8c4d12b17b9461e88e8d5c9dbb3b745615185a20a35128c1d0f31a993b867708adca30322ac44790ea9f13226c2db8f88a2ff140c27c8ea09b7f371c6df80929f1b0bbc7c688b09fa3008c0168fd1112d45f616b82d91d3d45ee310877b0e5d45de44d807f22ed45e644d809722ef057408b51758d5625447e39160a2e722ac3bf85370f6945c677783fb011a45be0108896a2db12d444b516b91663924726886aa2d30c744585167898612ac7504fc79f8e22aa8b2c0570119458e44d84e71c3a13928b0c8b1032a0c5a7ffc75b1ffd457e44d875b22bb14fc272515b8f6a22aa8acc51b0a3e387c8a35157a08243aa8aac3a7073a22da816c89d0b7240b28a9ce8b1d4144fe827846b112e3b9489f51519c4a3a828a7c8050ffe13928a6c7cd0af1452e21d8ffca293150c2c051479d2e3a828a2c75120813c1e783889ca28738247fe4e0d9c1638347fe5141895e0efc28d513f8cd2424489ec1f1115144ee21b843b1d3944e625b84a3208144de1c38896a26b3b941df83c520ae225a899c1c90bfa227a898c8b103260b2c18b4f3b913a1f144584edf8d9e21d44244f29842a086445a4dcd9b9a37540604ecf9b9237440604fb3913622742d08fb309d61f347ca4ee9864e0d4a754c1b920693a9627a85209dd7028c74d4ee79f2a166a76aced514753b867708edd9dba3b9c76b8ef11b1a3a9c7698eeb1d4a3b644ce89971d522a745478f3700fe2862773cee71db63aa454e8ee914753b9e7548a9f1e862a747738a729dab3b547688f3714793b5676a8ed9133a3a947758ed31d4e36347788ed1143d3b6676c8ecf1e4e257c4ae8f2912de23044b84ea99d523b7c79c8a4d14963cec53288f114cd44be4558b3b0a7a2ce2896cb971fda2e62895cbd121522f3a894cc9d1d66327a893d12711521b3c6675127a24e2264667828f1999449e66786d91999449667e8eb919fd448e68788ab1f8e3432890cd151d7a345a88ecd571ab2447488fc829114144766ac90831aad441669f910511623f346a051059a7e1f1c6a050f39a8e3524879907ba0f622ca879d0f3220a22c288dcbff0c3e300288ccc13182a18ec31988b6a22f00840865115895a139287bc1a721ed3ea645888a71d3a3ea44088e570c8d444e857902ea2230c844838316a21f166444f510d8a963ff2885c53120bd43d645085e721e944260c0831f05da436a883c5470282227a881cee50a1a440a882cd4705de3522881c8990182069c77791018b02227287fcd671ad543f60c082ed063d43ee04e80a31edd43e60d090f789fa228287ac5411ff943ce6a38f8d1a9143c636b8848a1df1f4419e884ca1bb01640c490dca1db43044a087bca1d722ac3ad90d0a1d301a411e50e7958e134c56450e5899e22da871c8ab1f8e4342870c27f050a3a6a86fc25f21bb00a404650db916641ec86750d98eb6226a86bc89b0eb622c27e3c75d1f8e22c286acea51dd5434e4588263031a0c72868c7bb1155433e43688b2a19b2ffc3128c00a197304c60a8201040622d2846d08d11554326455908d114d431e20884151d39431643788b2a187227430c85c90b0143063dc88aaa14b21a445950a9a152429285fc893217b19ac38550bb915208a4464822ca17317b42fa88a1026a))) (q (ReplayFast.packedGroup 6 0x44866198c529e8f30cc626500b980a3062798cf31183d3b066028c1ea36746cc76051bf96d246fa8decb692379404e8098b4ea25f44bc5a7500da0262d5280dcae515fd448e8918b04a36b2b94582512b95762b327a2cabb15a53cf679e8f449eaf3d5c89591b5233b4674798cf312337466c80d900d201646be8d79013a026405e80b9123a246463e8c78f47220b4414890517b8e9e45ea8c2cfed0b85441676a91049db33b648c251c5a38a3b4a935d1c524d53b5e8e28ed6a53b47148c24f57a38a3d5a895d1c5225546d68e291b4a33b47148ce4f31a38a3cc28cdd1c52335406e8e2901aa01b4714806500ba38a402a8d7d1c5235d404e8e29012a02f471480b5123a38a448a8c7d1c5231d3d1e8e28f46a24347148905105a38a441286ad1c521a93b568e28ed4a4db47149364f37a38a3cda94dc6030fb54a66301862ea52f1bb437552958dda1032949c7a50f454a463d2862ca51f1e94285528d8f4a131a945c7a507614a263d283cca50f1fdc3fa52858fee18aa941c83310614a0641987d4a4ff074c180527d854201da93dc2df041149e616f8132a4ef0b7c084527585be003a939c2ff040d49c619880aaa4df20bc4164edb905e112276bced71db5461676b8a54a4db3b5c9364f379e6e4612935cf3724d5435686a8a509da73b4c528526da1aa295a8c2d18514ad49ae7698a569dab3b4c76a5187a30e358a765cd2b1d953d366968f4c9e6734ac7a65191a322348a8e1d1c31a45465e8cb8f32a4d3465c67351c1a382339a756cc5f1d5946b662f91aca4cf31748d652659856310a931cc291885447e6158c449d7f3afc608519f9d7e303a761cec3181d46968d2919ea31346948c45019a0324622793cb6116f13cb65af8b78a31b2d7c5bd4eab961e3aaa893cb0f224d3b867708af69e873b8457a4f399e723d0a76dcedb23193cbe79c918ca1ab435451b4ed39da628da8c2ced323093a9e6b28d6a9e5725bc795518392de460a79ac971230544968928d20a333466479a4f33a33233a28d8d19919c544a689491b09b1b44a466f4f35a25233928d8d1b119c13bc68d88cdc9da73b4c50f4ed79da63b5a86aced321a9461e6aa9186a23b354c88e4ecb9a6e3b2a7a6cd351d953b366998ecca32333dc8c851c399ea46428cbcc93232d470664891969d5b31d475651ad98e63ab27aecc711eb946ae6378f5c9eb731b47ad518b98d63d6a7accc691eb146de6338f589eaf3d5c8db8c64a25744ac62751b7a256312a8dad1b5186944ae8da8c30a33b467460d51b5a33a305a798cf31180d46767988c029d7f2fbc75f4ec397da3afa764cbeb1d913b1e5f48ec69d8b2f9c762519ba3363b0a760cbe31d853cc67988ec0a3373cc45f2519f977e467a8c4cbbd233d46865dd91a0a03b2ee48d051a3976e468a80acbb5234546e65d991b8a3772ec48dc501ba03646ea8d9cbad23753cc679891b2a0373cc45d751a5972a469280ccb932349469e5c891a6a01f2e3c8d351a9971a46a27e9cb8b235146fe5c491bea25b2e1c8df500da01a44b28decb8322593cc679891bca01b2e14798cf3116cd402e5b58f319e622d328d7cf3116a13aae5928eaaa24f2c9c7554f5596463d528cacb211ea93d4e58f8f52a3272c747a94f5196363d427a7cb191ea1404e8098f4ea25f2c547a74f319e6244ba809cb171e633cc457e501796023cc67988ae2a2472b9c798cf311595463e5678f319e622ae27a3cf3115793d2e54d8f4a9e932a647a45121a2423d1a7a2ca951e8d3cc67988f44a2433cc454b4f4394ea3d0a8c6ca731e853d065388f409e7f29bc7a05105a20a3cfa79eca6b1e7d3cc67988f3ca20b29b4798cf31149d3b567988a529daf3b5c76a4f379e6e3b52798cf311469461651c8f319e62287286acf3114413b6676c90d4a38b471486a4f5f9ade3d7a879cd711ebd3cae4ae8f2aa307257c7954ecb9d96460a766cecd21e53b2e76591849d9b3b348825191a3224632892d125224146468c8918ea24b44948915191a322405a892d1252025464667d9190a24b33e48925197a32e464a8ccd199232944a68949126a36346c48d75197a32e402a8ccd199201944a68948fd2a36346c48075197a32e32fa8ccd199197944a68948cbaa36346c465c5197a32e40628ccd199203544a68949014a36346c480e51979936465a8cccc99233144a664b9128a36332548d84ec197c23b028cfd19f231146868d0919aa347468c8ce51b9a37246d28ddd1bb225546ce8d98bab236d46f65c091bc9d573aac8c54f559eaa46aa7a9cf5323593d467a891c09e9f3d3c8e1512fa25e2c4c7a64f4595263d1279eca691e793b4e7698ef09e633cc479a4ed39da63632798cf311e653b4e7698ea69e633cc44eb8f2f13363cb2795cf2b1e4e25ca841d083223d498613090e98d56229a7b0cd6d1ec235a46b38d651ebe35c44948d6ea21344244584fef9fde22c27e8c0291fa145ee25f917aa2ef23948bb5001a00222aa7d5cfab11353f0e7e188aa9ec73d8c4584eb39d6643a28b8c3f322e1453e8a7889a9fff3ffc4555097a12e227282dc0e120b5417601a905ca16342c44555069a15241a27d6cfad11393bd63358ef4a4bf3bbc202525d9dde101a92dceef0805496677283c8a4af3bbc2004deb9bd6226a888d11111613b3e76788989b9b373444c5067a0ce) (q (ReplayFast.packedGroup 6 0x379c7948ddf20454f5e8cc919119e64cdc6c653d58052097c04c53d39cfe3a829e8cbff03f230029e7c26524894f36035906aa79742d49d553c98bce186a936c08d012e37046cf8e9a9da3406c8974f379e6e3b4493653c79b3641aa9e2c82111414f0e44b93c183e247ba77ccef9242141fe83f890d23ed4efe244870aa19f1e3c86753bd949a110452553bba492384491a4e139c1e384c7fe53b9a77222826dfc8b11b7e094483153b99f6a48d2813d02701193a4e3c28e9309524c829dbc75f26ba4e52899d0a722654ed606f93b3826e484a9d8c51d127a147a9d7c26522614eb61df84b90a3544367299010a6f70b1c9bd53898ef21b4c45988a110424c4c9c4910d1ffa42942a49040a7131b4c459882126261f3c9c453ab8e1e2534388536791364d9c90853a9a2a248429d3c899077e0fec90053a5a2fa3dc2998d3310d714e8e86088570e1d379e44f8de71e523a7c09b906aa743349c7bc8d24a71f33ac9c753698f9a4da29a3c283268d4e7e60a890f18254e765ff81ff18014e6e8de91b2a5e73e9c1d192f301194dd644e937511354e662dc91fca72f293421e8a4aa5ff46ec581912d25fe2db29cacfc70eb64582960d20723f6202c960539399b2336c9c8c299052e3a6a9c7d33725614e3650c80731435443645086d311661f3c9c4910d1f3143b687688aaa71731244898c46a71322cc21b913b1f3245ac85287a70e254e1e6c588b2a70b1d0c3a78ea0a3bb22a41e091dca7072ffc3118c00a7031d3c3109214a48f491c4868fe4a6ff3e648288712a6fb3124623821f042e22d29bdc2c11d3d4de60149354a6ef42947438fb6a6eb168483d91010a864dce3a287511d414dc65648ef9158d4dbe82087ed21894db644b936ba3b6229a9b4c89b0b4241ec7ca9367926e481a9b2d1bb191a3b148c58c0918ae307461b5363a3060de479553619136481c90287511f294d7e82090d0a6bb0994453535b9156226c7d3916d240a229c89c866b1f414d668e888a6a6af0e8c7d388a726ab0994046535385020a2c74d5351904a2074985528b875e4a2c205516d91363e9c011916d24094d3e624821d188d4d3685d8092a697227c85d906b05f23a6a9a4c82110954d1e13e8e9aa3bb22a433291dca68b3be475e8fd6a55b3b0461e8c5b2356402c61c8c57255947ce6e991f2a68700dc9a0c4b9112d4cfe75a8e9ca65b03ac073932d0a3545ee75c917aa67b1d043f3907ca22f039c88b533b80523f8c04653399042213299bccd90dc6336a82ad05503e2378e6f191f2a66b3b94094851aa66748448a88520a6634a0c792532ba656480a997c8991dde017c900932d877e225a995c50f24954ca67da855124694c9e3ef913aa64b00dc45453239f323eda990c7770f0a3a8298fc765114d44ce89988b2a633137498c531d9892086c623531b84b24b9a705c62323cd3e064508e8b22a23a842aa924ea60b226c9829209112e3e9c7c04e639cc6382a98cc4db1d41477630e91dca62f097c86e53159d3642ec09c906aa627208442553118d2e1a8489d530f827604d49254f2980de01b479490baa61b349c8be8d24a61722cc0e288a0a6131a9c85e53078126233404b4ffb913a226435086971d3a3fec9148e1124814c1644d9211125648227e0c897004607c401d8fc0a60722ac331870f1c764932980c7730ef23e5297fcf4f16a54bf67999186a4d322a4631926925f72ffc0f98c00a5f32bec08e8af8a5ef20943ba884ca5eb22742a184a324554bce02f8896a1cb13348725269981246ac6118c8f187649a462a91c3231633c464691b0a5e33c3484988a0a5df073c84952ed87e62262975c5ed217222840e78f0aa5d3141c2828ea0a5cf07b48fa52cfa40a458c96752e591320efc1f89200a5c7198c3854ef7804e3bda834d07520d2429c4594dc795f645fc57c5113918a03b48894d999b32371c74d52e183d2184a96fc8992276421296ecd271a4a0b7416d88b4a5b7265c0158998a5b32d248838b4aa5af349c8188d24a10f2b2407f8ac6a47b48ec47e923c9f331b7c7cc4fd79fae421a95cc5211d4a4ae296ac89b11621d2491c8e8d24214b4e52680a11495415682a88a8a5a3388470f9234a59f39f48204f9b895212fc8205157896212848ab4e0b9c163e6a966d0af20454b2e7ca9208a5933f8444f52c78c3a479a962c7470ea63a82961ce291d414b067e39110a56f336495b8cdaa07f349c81f8d24a55f226c8ea8f88a06f0f0481b4e81a0e23a047e2500d8f0e21428d7c8b10d664132793c3c120554ade37392b69e5f226c1d0915ea20b0b241618e9e9db3349c3cb8d24a31f463c76c8f3f1e922afc8828f4515d246d47a78f2f1e962b0456a8aef1dba3d0c56d8af11d562c2c8ca8f27235e2c1c8c98b5d16b240345ba8b7116da46248d391a9237e3b0c80e90152376498c7648ec71d8a30346058c09184a308460e8c3f187630dc8d68c5b18ae4aba95fc87d2082430295ed00311414aee7e1907ca57313f475052b78dca3a72958cc271846499c95852b58302227a959ceb11d3d4ac661f8c3b18b23154957d1ab255b462c6478c8d24d246c467891c2a55722ac3a090d11d0e48e2954c325065222cc953c5ed11413c0e44d923d12023c0a952c027112d4a8e1799168a54322c46df929f84a24832769c2670d5e22c27abcf571911) (ReplayFast.packedGroup 6 0x525644d80e11f45523ea4785371155524e777805927b948de9f383351f97420c4264fc5a7ce420ca4490a7060a3f129f3d3e71f9552162f38616a9233634679548f9116523aa0cc8b10eca16fc838548fa91e098c45887c706825064845889d04be229c93082a5055a524437f94851f1a48dc3ac88aaa90b52144555491a91e098c45887c70682097c4539261054a0ab44259491246e522430a870922e552463ac88aaa9133e34a4454199162498415282ad1f8a184c30c94190dfe5224425548f84be229c13188b10f8e4984a47904d1155523e13188b10f8e509c1a088450da622640d885b3113952362a48ea0a9171dfc4555489a106215485354878912170430954858a6e1dfc8e48615109a226484190a7288a069c45050a79166429c7b4548384ba229aa40cfd5108951fe44d8189222d51f65a491e1169548c60d388989b8302346e08096a59b4b3444f4db7811a025c6db8dc11b353e769178f9d246151ee7c28e5d108951e644e8eef00ae4d048fe545fa8be2262a0ccf8d06123f12a35c899035623bca35851ea58b2274359922b2452129c7c383eb07f24b14a0c8e9ca8ef1f1c3e293baa8eb30b49cf900aa8e7227c863922ca8e348844a591eaa78f488c31b8631116d36866d093c6a8df069c0dd88a10b9e1482a36cee5007a146a9f2c89d27ca05d49dd51439c0a450a924ce8923d54dde9bb8fb71f6a1f7c9244eeb813a3baaa35cee523f151a67ae91c3191a3d6e8c58f5b2716314296ad2d52571519e1768322a8cb039c07580e1206e225aa31c13902ea484a712c5cf0a3d387670e8e250a4151863648ee2a8bf23bc8fc545d904a50429f6c7df0d3a3f129ddc8e12425492692493bb27d9516e0d38898a8b322844109234a8af207c74e4f6789723d9a95ec1b1034e4af2a2ac89701ce00dc01381f100ce47baa29d3211d4220744265033911e40ca77bcef7114d4fa6458818b27d24912a28c89908fe4b92a27c8b104c649126cdcd9b1d353a0e7418e731d41396e5748aeb15be421c895522fa45e396c918544da3ce37c490b544b8da62122a24d237128a48e2a23c41b1bda47ac014825f011d4f7644c848527b93f8e85d8fe3011d511643b9338a8873b9401e80370a3612fc44b54419f4e023aa1fc77f11553f367e687c5241550f63698710a8771b4c44c53dd8da64802759c2e704a60a0c0fd8eb2a32f3234645919727b93b465268a4b272e3fcc45051b9a37646e45d491bd285a3b42a1ccced286f449469454359e924fda994d329114150ce44e84ad25e248aa705d1e71c1650c60ff8896a85f4d3c9be81011d3d50b657d84ff15f1470e64791972362470aa12d425182950ae1fa8e9ca8533fb40c2817b25ea227a994d3291d41509e3bf88aaa84b18e460952fb8fce227a9ced39d25f6225a8e1ccf12385508e0ce88a0a8432b2498c8ac6a64722cc4109322a83f12f425c916fa2de48ea8b2c02122c9507644e84b907f647faa0dc6ab0d4e418aa08c89d28223a82a0cc7e51035505e7cc88b2a82b1b4c242870aa5b32d245a592d90a9a2282a09c4ff024a2282a08cf87281f1524915540da5124962a05c89f0a8248c2a04c25d22613f5e7eb8ac6a80f22842a08f74a80b4f9c17088449e7306c40ce88991e722282a00c5e70bda5002a01c6711155500645991cf113d4ffe2f385ed113e4ff617688b2a7f7198445b53f9804642ec04c4f4b9f8e0c348384eab8b7e184a8c7c53711554f6681a88aaa7af1dfc44090410f824ce296dc08d1f4e457a9eed3dd25b64f5a956d2db27ba4ab29c7d3dd25b64e3a958d2db27ba4ac2934d2db27ba49a29edd3db27ba4f6496d918ea3334f748cc5129a7ba44a2778d3dd1de146769ed93d92339466e9ed93d92335405e9ec93db202d3d0e7a18eaaa24f3d0c89351c5a7b24712935d3d924d543569ec90d49dab4f6476a4f37a7b23cda891d3d927b6448a7abd3db27b23d5a7a2d3db1e893b5e76b8f4aa53b4f6494e4f31a7b64f647985197a7ba465a8c8d2db232144ae9ed912aa3874b6c8e15125a5b644928e0d3dd238146c69ee91b09b1b4f746c65013a7b24f6c80953f7a7b62afa9fad3db15813b7676e8adaa7e322ac0d8889d0f8a068445081b9036a22043bf884d27e2226c29984ad0b724fce91585d90a414fc64408fc70596229c3359172a7df16fc8af53ed9cbe3a729f5c2e91f1a1ff486953e984ce43a27f4c6cf1fd14f9e3e382e911614f9626080ef112d3e9e7d3802b11354aee85388b30bea17b444f8f9311414d7e455877f26bd39e67ff8e7925754f8e44c913b2481427e45887410fca427a9f0c4fb09e222da705c8a70746382a9efc8a12492250c92551dda3ba225a7a3c3251d3d3d668db8f5927163d1a976c1b303724bb444e4f398d963b8e41388489dc3226436992411cc61c428f0c13d23c222827a1cedd1e862b8456f8ee1158e23fc5644ed7a7b23b5c5338a651dc63ce29c5cc612716318a9eeccb527ba229c7698cb6a7bb32d43558cb6a5b722ac68f87811a393b7676e93dba7b6225c96d889b156e03bc55a53db956e130455a52db956a12cc55b53d993324f6445392db11360eb44cb53d9933200b44cb4ee195b23b8279cd29d1e714e0e56484db158d4bee97d9383114d408e05184411d363ad47ea4ddf8bda186a794c91124154f3609c93cc9bcf)))) (q (q (ReplayFast.packedGroup 6 0x97c45590711f8e43640468ef51ece225a989c66b11554fe69fc825f114e19ac455552f8cca229a9fcc8ab0efe4fe437e87090e0e1c0ca979313264e19ac338866911524f5498a87071162226c2d587090a7e186c2f3819d11414c5637e87090e0e1c0ca979313264e4fe433586710cd222a49ea889b116216fc993889f038e4fe445886fd0e121c1c381952f262619ac338866911524f5444d875b01a654e44538185247241c47c693e70a7e186c98a82b129120a1c4245315913e0a8c149931b26294f560699539114e22c40c2802927aa437c972889f21760a0c0f6931b208617047a552e58efe06cc42281b11162229c0c280d321be16b444c92e5112e3bdc0738f391f8e542c91c87e9200d54167bd92b8a7f34fe40d79505112e22ac29b866b114e54c4a9a91410596226a9fcc1b11131541638388ab01a64c4c99382630ce219a445495390cd6229ca9781850e1254140118eb31dea4fe41659537113d54e613e8291056154de29b889b0b7a4f240ce88a0aa6b1bf43839531280a22ac29b8263264e4c4c0c28709293e0c8c176889f0b524f240ce88a0aa674f9c1708844aa631dfc455532791661c1c37e81b3033a2284a138d8aa27f423c45553138dea1c1c38486fd06d60db41b282ab115622c4989819d11414c4e98981b111314c4e45988210cd6229c9898d8b0f86511c0d887a7227e4c9c862552f8e121bf4997552d8a7e169430d552b8fbe4f8a847c66b114d378e6f1908ea5cf096414592e6aa53227409b85a9113d549e73e8931257139f628f851b1cfa3ed2748c8451d22212aa92c84b12a6213298bc0cd262d3f760bb8fdca5b7226c25792daaa471d643ad88a70052226aa4ac89b025e5252a90cc1d231630f462a4ef99df2226aa8fcfc710064912a8ec5ed20b140963559024a6ab3bbc2139354aa37222c42255198a6e186a7d8c59f1f6136660468d99011d545e458826529d154560dc94271099544e36a846523f154465268a4b2a1f028c98f550da84e3bca97fc8a1174e50b497f550191423ed4a8093b89fbf1d644538f8709723af444b90af004e3f7aa85cee5077e4a9695293c2aa1352a444786690e15409ea54842b1f4e409aa83ce99249d541612f91daa27b225c89e91eeaa0752a40698612aa0339949274d9b8eb641f26e1cdd11b86366a7a3d07d0b264842970d4a90a724b8286cc8b120e200a486c5061804241847a34f679ece2272a5ac89b004e52d2a21c02101193a4e01b803d112e3b9474994431f6a147aa7fc0cb1ec94aee0ed8539257618627a4c3fb0042225a953d2a70c293afe5bf8ed715aa3b745768b0d232a2d6c5ba900f203a3d0c79690191d923afc606929d1e7e50d45688ae91612464c5ab8b711fa640547638c0b184e447c8e28f3d225646d47a78b5316da44b48dd8ec51812308c62091ad1e9153f644586cf1091519e1319466a9f716a47f054f99a9e461aa7bcff502ba025aa7ac5310b7e1862a79c903242553c62579036a3bb008401491dca9df0f1490051dda3ba229aa76c1891ee553ae23f861aa9d322c41659062a0ff00a40484de98efe213297ec8b31d4e3b6497e4de5915237946f4907ea9cf06c481a54e58a6e1dfc30d85210b9e2122a71d3e723f9538644386d32179537e9dc878f21b5537629b88aaa9b70da481a88aaa0570f1481554d99116184aa6bd4551151386670c88b6a9ab38cc45b52eba756218445954cf890a533a6eec5f5113e22c4178920d1bba4baaa69cc2f273e30b2a68c485299d52dea5b88a0a99f15d42b78899034e06c40df81bb11421f3445588870a6e1dfc30c92b928de212437d94cda2b6532e73f90c0a99314dca3654c78d8a207c42454c58df621227c8c8a11cda20949dc4e779156221c7c550e589a2133c872903b0a36148c73b8f90a98719848f554c18bda179c45994bfa39a227a8a5c8a1104e452aa5ec44f1b1552eea378848a97321dc95e54b7904217b47fe54b5859648eaa59c8a704ca4832a58c30f24753f76a57806500aa42ec7ee808ea95f023404b806b1fb94b6e79792da9e9b1d648ad531f812e37046cd4f478042008c7a3931f1135511e3c088aa9e8f00847d39204a4a3494490e82f71e8d4dde9bb88a09bcf379c44f4e798b7e39e26fbcdf7288d44fe89f8898a24b44947a64edd9dba2bca9facedd15e13b5e76b93f4a95b050409a91fea957130444b80f5097a2272a54c0cf090e22628abc93d22ad408e04e9022a65b038499652eb8bea4baa889d11311354aae95588b0a57f4afc455547980b251e29f6d3ed11613ce60d98f38a8c7518c44e53b5a76a227288bd11711354bce1d592f2a65f0164997516d805245b29abc3a126ad4ebe9d788b0a5df163c9774f2f8b823cba7a5c7c71e955126a2488b0a7774eec44e54a7833a227299ac539266948f691e889aa6c74d8c44b54a5911a22aaa51c77d108952860b4920ca8eb30dc61c9475185d3ebe3e288b0a4c3098c9308faea6cb17b485351cd9162098c8e653f785da060ca4e4f49a53a3cfc7a493f7113e2dfc9c68fd3238a405479e8ec71e8a396c6058b0318423d3c61d8b5318b62db48d5912d26ca470aa4fc8b106da0654a2751e9a3d2392c8f3549d8f8a4f9c8b4549ba43a242490c4fbb8dba3eeaa4cc53f0b5e184a88dd39d223622a2a4bc4850da21c2a931d2632561) (q (ReplayFast.packedGroup 6 0x122430952d99a5e44929f6c93927da122475453ed87f20fac44393eca32f22c40c989390d521ac420f88a729d23e34808510d838e227c74e90c72219417e299905ea237446c8cb5313a6264b64a96911b1d7d4bfe96c92fea8eb446ca3a5435aa5a50d2931d31324c5470e98991c2a3734b648dc52ada2364c4c956538fa6264e3a934d31324d14f6ea96911b26264f6a8ced2d92a5a446c8ce519ba5b254b48cd5017aa5a405a891d52d22453d5e989952d25b2446c7ab4f3daa5a3cf28cfd11b233d402e88d900a9e634b64a968f309d83446c76051c1a6264702761d11b1d85404ea9692d9202544be96c912ea24f449c96c8f2ca31b4b64893918caaaf4b645a95555a2363022aa9d31319153b7676e8b0a9daf3b5c56b55519dba2c32aa7d2d916ad553696c8b5aaa97446c6055549a2363032aa3d313191955169898c8eaa873b5c56a55419a5e4bf289ecc5b22793ca67949168a6b72934969935aaa7f122481953ed8cd21224a9886cf2a6d54f6860953d22b5515ea2b836d06ca1b2445893ed116554f673f90acaa77038c91d55378e1e426c7308e9caa6b3f1c8ae4f77a7fe3ddc45055318efa53f29f6c7c527da3a72a2bc36b06da0d9445888b30efa220c3e2884f27da515a7a5c6a90d6244c44535115a22a226a972d4ab01ce47fc49c922aa1bf22846fd84432495522644b81f701da47ba98ac4bf2a4312a475052b1a626309c6118c4118b246ac75691c325623234a699520a833506435388b0a2bb457444d53d58d4e4132993cceb266e51a27ebcfd71591436660e913d986e51a69899468a19b1214449861a9eb344847ac539d9dae54b496c911b26262b545768b0723262d5c5b88fd324d63cfca1a8ad115d22c0c7a78b5316da44b48d18ec7181622845d492d3237647147628f3d181244ac611901b187644bc62d91bd1d5a46cc7608c3728d3315ca34547da57220947bd52f9a5b24be29fac77f110e512a773cee7113d439e48e8358a5f344b48df8b7d225e421c7a1d12b2035491e92388a6a68343449a09040a24f3b748938f43285a22827a1cedd224e3d0c97c8b109dbb3b5c76e8ad521ce227c9fa908715bd439e76b8edd15aa4fd48738ae0a5b34b64a3e889ca237446c453939d219a22a2893cb0b224d39d625d902d8f9247f2872d23d1f724dea789c6df1e253b5e76b952d952252a454754c1a4d63cfc7a08a6525a647129e8c89d095a3eb2866d0cd27a2225a7b3c7771f3b20944245501913e39ac73784c92a023e72a95c89d09464522a24c8a10a8244ec7fe539599b23eec66d513981a20a24a2f535b888a2282967d1931ea62c4497c8b02a73f309c61f8c41185a4e7c6105439a36236346789438a617209c40f930a9f13226c3af8533095a3e228b9c8ab111245ca9c0c7cd09864e02930c8ab0cce44fe3be915a9e0f38e49f053a5a74a22caa18c623286140867e3935e9c470efc25f851aa9df226436b94ee9c5738ac7118520a32f4c4c8cb53418a36387c28f51979d82323c61e947518aa31448c591b7232d4c4e643940319094fe638193f9262606440ca889b1fda227445890290eb622aa989d313268222cc38386fd11561dfc8105313a6264fe444e93e70f8a22c41b68f07275e44fa783c5af11354c4e9a093f9113a1bd438380d326264f9c3e287cd1162527c1b682632a3e3c1c459889d115619ac45382cb113649843d79041259e4d6c9aa913927294986455853f21a14e569088e2722013c1ea4e8f8d107a43143d388aaa6274c4c455502190a2211441081a311414c4e37e870727f222749a088b32626408444d80d30cd61dfc453884504be3c1c1a093949e0f226c44e8f07095a14cc8b69260a0434084453866b11554c4e38187070dfa0dac1b6884511561ec481450218052097c9a088b327f2227438386fd01a6509c42287030e0e1c2437e81a30372408445093131f8e0b2c458907128921f2ca9552619dde48149308f66a0433bbc976808ca7e314cc28d4f67884e0232989c7090dfa4e9c44b80211dea22aa990c2cb227d4d06455836527f24d0499093131162098c069866b0ce219a445388a9059600a49d795172a723bdc82193e7112e07b47b38d98a68322ac337866311364c8498988b104c60d949fc889d0e0e1c2437e9341113e4fc49f3951f20422284a60952ca043226c0cf952d0a7e068425690210be622648729210a7e354b42f388a1034642729a0c36527f2227498988b104c61bf48e693f706824272990d3131162098c1b293f9113a034c455866b0ce219a44549539264216bc44d5321914e22c416580292a2e410c17681ed113e168c6cc5313a7f222742d99313114e19ac4555313a626098c9fc889d01a61bf4990934127e2225c1fb83fb12664de4046889911363e9c455875b240a06e43d98df2a7e34fe444e87c526264c849a093f104c6008c77a88aaa7e3098c44e80d305964fc444d8899205a0fcc8ec8896a6834c84989826327f222743e287090dfa47f4a559341096a225c0118e7527e222ac90086691dca44f2990d31304c64fe444e87c51dde47f425693409ceb3bd4455534191360b2c01488ab1dea4d02989d3f9113a1f1438187070dfa4c4c77785b320e23a0491491fd1cea38847508e912642214441281a311414c4e9fc889d0b664fe444e87c501a61c0c3839313114e) (ReplayFast.packedGroup 6 0x40447c690fb2456213425d945ca1f722843e6949d1f6a43ec9275447910e22aa9b7d36f2ac242a449c84230c2d4dbe44488aaa58b4b74799541786c6505aab3c7590cd645caab0d561115622043e283f7112e54b4454803712720fcc777956725da068447981b111421dfc426884528f6209436a92c5113612b4299936ea58b55841fb88972a5a22a401b893907e63bbc962853726dd4b1649c83f71dde52ac2ae92a5258a229aab3d561115624e4a9f5081904a4202713ce2724555586ab081b92acd389e44d9205240e389c9b95567aac223cc4559567288e53941fb88972a5a22a401b8eef07e6517c45089390a6e12249e454e5aac222ac3bf956712721b544228571034206d424494e51141559e44388aaa88f55841fb88972a5a22a4a23956711364a141b19045115622cc7c48887114e07c46ef88f3115614cc45984ad07ee225ca9688a9006e0fcc777945f21de22840da90911d4a4512942d567113612b4ab083f7112e54b4454803712720fcc77788ab1f121dfc29988a7250a23cc3bf88871bbe14cc256945f114206d499c8ea50a421f349af87451f694a164548887113e05f401b88b305da3ca49f38845109a1b54479936fa8be22840d881b527e543be1fc83eb110e22cca638e9d0d323e641fb88972a5a22a401b83f31dde517c8fc88a1036a208499c8d8b21de15c42b087cd26de492c290851d1bf2408c29d81fb23ea496412b83cb114e4a143358efb0e1a10848f491ed0f5a395c862536f916613d49b78fb49bbf1b546c581a11141559ea23956107ee54b4454893907f20fac77781e51116122444f817d112e00dc45585370efe546482b95671bbe4ffc7e6920b20c63d4442685cb1f8a4b947dd92a5211e1c326e8cdd11b423a6aab3c1a11141415e9908fb29b73482c6dc9062a88f0fdc44b952d115200dc144944720ae229cab38f891155559e1fb88972a5a3bbc1f99561127222a4455877f01a20db4ab38037051244e445091f911121224a8e544787ee225ca9688a9006e3bbc1f99561227222840da889f02fa24e4a2394e9113612b40d8836d0a62148475290f9255e229c12e84891116186c9ff949d27d953a61fb88972a5a22a4ab080d106da559ca2380371dde0fcc89c88a1051247e449c88ab11121224a8ec61b2a3a4ffca7488b2aacf14dc4555541aa8222aaab2c8932931557e44988aa9bbf12246ef534f891240d26ebcc631152375c9a7930d2abd3dbe9f687cd257153a66ea8361113e0604a748da1114e3dbc3358fb32a49558e43b9002aac324e4244888b0c2614dc4554d8d83fa47baa96d52d11554cfe80d8ec5225e55548de8c2323664cfa6efc87f1bbd449609f8e9aa64f552c7628c212aaa30ec60e8c5b264d3d4635886ad20c5448eaa18aed2aa249ac79f943515a22ba45848f552a9a2dd480792cf2a9e2dc47e991a11d92552489190171ea2555c5b6912d23463b1caa58c27187e46ec7629555184630ec62d91ab2a8a449c8d28ec324ca46b489791bd23664ab4760947518ae462caa391b119e244946768d8d2aa63d64805919d182a304c10191c2a64f30dc993555fa5623cca99fcc4128d33b0461e947518b63ab4a34535b94963a149ad933ea81746dcaa94e8da21e3a34a0554339d8e552a974cafb25d22be286cc8a7185a446486c54d989125362833c7c511620bb40c08fcca96b22c40cb944ea5ef220c7df4e85949a3bac52550d99876436289ec83b0b9e1862a69c8850912184a956d2ad1d82534c61e913ca8e71b3ca8d51c395f62be409191c2aab73d3caab511391360604889540f8946503a6eacdd11baa429aa92c2ed0302418aaaecec52aa9470e08f88b4a4cf550c5769551232a55349358f3f286a2b445748b092326553c5bb918d201e46947618c2f114e22845d492d3203a47147648f3d2a9244ac93291b524ce3d3caab8b731fa64054763954b184e4ac461f955518b23b148d591bb238644b4aa38b6f231644bc62a901b18762be461081232195515e80d912eaa5b2224a9692ed0a6e24e424486129f673f1c8ad53ed8a42172491554619136445425687510e8a4ae2a96c8892a595026a0488b0a9d322c412e94e8aa5b54b40d088a103621df449c83f907d6518474e93ed11623e143e2869d1e023a043a6945ca7db0fe41f5877d2a5a068445094611d3a1a6429b952d27da06840da8fb307d60fe449c94570efa2284a308e9d032655740d895251f7e15c42b087c50f9a556c28d852125723e3417685cf28e621247458e850ca21efaa92c19307f20fac3be94611d3a24e4a2b95250ae215843e287cd2ab64ae41769470aa4b064c1fc83eb0efa518474e89392a4a4bdc9f994ab095a52d47c35471913e431c3f8910ea96b0fdc44b893903be546421094b5114e1d0c31a9470aabb22843be88b310424ce42b087cd0bda433e45993b90fda433a7d9d52d036a068445081b127da1df449c83f907d6226c7c484ad0a66417c45385211d4a43e49b98fb3222a484444f84252aba21cc44088b311620d940e382ed04ba05f4a4e9067245650cc2ec9345108e194c90a555d8efa515c780825d02fa1b3c6c5884511660bb4a4e555b91624f9c7e68f291f8e498445355598cce229a796c5cb24553afe7608c3d28ea31547ad8c512a8e46dc96cd1b12aa633c46c68ced25b154b649c88890a6e))) (q (q (ReplayFast.packedGroup 6 0x381e455877f1c0d50c645391eb2862485a703c8ab22de032c06694b10ad6229c335859f0b6622c42b28fed2952226c29b90570c2a381c9e29481112e038c093923aa90342a4422884d1cba420c45383ef29024144789870d0a4a39441c1837f23d94f168548845109a397484188a700424f1444b852507de3c4a703d36f22de032ca5488ab0a6e185485494b10b66226c0668bdf0ada2d8c570859f113e421caa18aed2aa228cc9c6926b0ad621142318a671e7e50d45688ae916123d54aa68b75224e2dfc80791a51d86213472e908328e6229c3358c2d1aa215946758d5f21e62c4428d8521232637ec71885cf1d32553c4508ba916e24b4c80e8fd3238a3b2480a8f3d2a923b1c89592652a9646d49cf8f4f2aae2db489691bb1d8a55546118f1307de381c79a9017225e3eac66d91bd236634bc846946925fa216c7928fe7106e37f4a065471a05e48ec889941302ba3dbe05892529f573a642e78e311c3621747f34f139d32173c71890510e1a3c4c70d8fe6a78b229c7d38021112e0fbc1c1948120a247b4728870ca96345bc06594a9206a22aa6f9cd51116243cc69792fd124e21949068fc72499545641f885d27553b8e3628ee2a2df22ac3bf916ea6173adc773516fa2de22c445585b311621f14422884d11363bbc98581911ee641c4740874d2a294c2e36788a908c61b54777933528be228441288b10f8a40d429b86f90c323a0498553d5a7aa22c28b7c8ab0efe22ac8b785570ad6167c44f8df326de118c36788a90daa3bbc2b2884d266a517c45088251dde226c9bc88a70cd64e140cb853722e604ac09390570e861d3c91f94b11d423ed407f88970a4a0dec91353858a6e45cc75293849be722ac8b7856b213950c6496943123dd45be8b78df306c64f144594df391561dfc8b7884508c6213436a8eef26de226c9bc88a7115619aca3988a9266a517c45088250a6e45cc30c874326173e1ca37930aa66b00dc86794c8a2df07948b752a1a04a50528b7c8ab1dde4dbc44d9379114e19ac3e687c50ac215c42bb93e722de065c29b877f206a18647d984571c2a42a4950933511660d844939173218248343a18e33204a096c6f988490e263eac8418e951cc23f9c0938f6e9be71dfc29b86d50d9e20fca3688a9114253247da91f91dd6492a7d5d3e711363ecc0cb87c51166249c9069025218238cc1b087cd1c8e15c42bb8eef26f2212438990831d2a39847508fe71ede13d4a588525112e0e0c1f788b31d3a3eec728921b05ae3eac7d391ec9fcf17fc79292830c014cd630c85711dde4dbc9bc88a72ac62284a36884910b24232a36c6d50d9e517ca3688a8a2df0794777936f11364de445388ab22de14e4309861908ae17d42f388b311420d8449393350cd61dfc84e91731bd23efc86086d50e863a54454945f1f0e532299aceef26de4de445381970f9a1f14723857127ce19ac29c86190bce22842fa88b30be2184c70a84571dde1dfc99a8f8b2182517c90686d5204a096c424871321063a5471d8e6103563c947f388391c7a3abc94b93910dd145be8b787c51be545be777936f11364de44538197115614dc3bf909d1f7e39dc7f091c90daa22a48b788a12992517a6f9ceef26de226c9bc88a7032e22ac2b88df31166249ca388eaf07de0fb444b944700424174187825b04a240bc91d8e9b1b5203b429b877f1d9e3734846861922fa42a490d54719be622cc49383610f9a391c2b893e71dde4dbc44d9379114e065c45594710be617c42f388a103563f9e450866b26de3bbc29b877f206a45cc8468e772a7a148422b848b0e86454474b920d1dca37ec75090251fce38aca898713109238ec8418e61116e3a7479284191ca220e490f92950736497aa38c8ab0a6e18626f9c8ab0bea14dc30c54b19136065ca23802101c652c2773c17f260e01ac99d5327a36a3d3caab8b6d225a468c8dc8ec7264d43e6049830720d54c96992945eaa03048474f529f85e64a7aa2ec78729f94036367900caa2b06840d8951528ba22829e2c1a1278a54529e8d47f112d3f9e128825b21654c7e0cb94470042096c98f516f913652ac499916ea19f24cc44b4f139e261c32a03c8210dde3eda9cad3931d5e4e52a2bd45723653f5e450942d174e227c5bf92ff1d8a55546eb8c2328d23f5c8d9912b28af515c8de53979e7e3d045339397238954b68c59546a8233cf48955379832e4de284fc1832699511e0cb9442a6df4dbc976936f288e24e41fc83eb115622c444087c5034206c4450877f28f6213474e88250d3a427c7b18e6b28214dbe49c934f11554c2e2e58825261555860138ef4a88f22aca23956126de44cc1fb88972a5a22a401b83f307f20fac77781b91216075c450877f280e22cc41093391b1615843e686d51ffa433c7f391f8a80f22ac9b781b50efe558448588a1036207540ec9447226624e41fc81c7113e1504a038533095a4f44a8085210f9a43e47738ea11f1a3a1c8718fcca80f3bbc1f583f907e624e4a9688a907ee225c01b956126de511c0ec81b9121607540eb81b111561dfca0388a1038e227c2a09133113637cc3628fd528e24d44a8a87cd27714d469a8883f26173e1c9154df3838e227c49c83f907d621144248df32616465c88690c70e2640449908f8d1f99501e45081c7113e1504899828923f2501c74e90c728e2) (ReplayFast.packedGroup 6 0x6eca2b87c11c8e228445985ed1042450c5ef8b11110a2d94a5c90992662115c92d840b25264adc6c58f9926ed4ade53385371a6214d429788a711664adc45085ed10424e345198175210e22143bb93230d4e3e649d087f90fba1f7c3f090a51e663a745bf8f7921b23adc3d08ceb295e197c71c8fa723d5515e45088b30bda20848a188852672212c3c28e451f324ddaa06d4b1113a0794777889b1fbe05d44588885281a515c98d8da9112e515407388a928ee22ac44d802902ea14dc7b294f71f8e54426d4d31b29622274a0681e5034e06ec4508eef115644f644d88b10f82221429b877f1eca549ca7692aaa637226ca58889d28ae5034458888510024c6ca2a88a91156544629b8eeca63722c42d48b7f263622ac0f28bdf296222740d38ba716ca2b8444d8fdf210e550c576955103762c448ca954d16ea2284a168b072326553c5b891a7203a3b24aa4938d14664e5ca1a8ad115d22c0c7a7955716da46a480a8ec72a96309c97f8ec52aaa308c6209457262e33ac0148dd3116250343e0912723123b0c88f8eef02ea22148798d5f1a9e14dc3bf93d90c2a549c53394a91cde4c1c77392d700d636cc9c99511238a3cf4895901b225e46f48d994691a5e3db4799913ca63722ac6e98d5f1a9e22c444290f3296222740d388a10bda43fc8c3860503ca2f7c5d38b6515c2226c7ef90872a862bb4aa881bb16224654aa68b75285a2c1c8c9954f16e2469c80e8ec92a924e345199397286a2b445748b031e9e555c5b691a9202a3b1caa58c270b522dfc97f8ec52aaa308c6209457262e33aca0687c11c8e4f9c89391891d86447c777877f2a4e3d0ca408e6f0b9a4fd442494fd25ae293453386d51152471498d8f3d272a44ac80d912f237a46cca348d2f1e65515e45393c5116144f68c390fe9bfb19ac8eb8e89242e24b48f5540da96222740d388a10376079444d8dd311622214a068fbf115251546fe88ab0a6e1dfc84e8de9227a3d0a6fecdfd115549a698e92b09bfb07945ef94b1113a069c5d38b65224e2b8444d8fdf210e550c576955103762c448ca954d16ea462476188a1285a2c1c8c9954f16e2469c80e8ec92a924e345199397286a2b445748b031e9e555c5b691a9202a3b1caa58c27223e374c77788b1110a503498b8fbf18c616a45bf92ff1d8a55546118c41235a22a4a2a8ceb21e6357c6a785370efe42746f48dfd26723bcc7a19481185e43fc53385db0c2a30ec8c38a4d29521bbc62d91c51dce336c8d58f3d263a5514895926928ad50366fe88a6a9031814a404dfda78a22c2a40c5cf1e854f16ab388aaa72f49ac9cb4f6fa3c242e4a2c4f438a3e0e0429053838efa51ca8cfcc23224e406476e91952a9a2dd4807901d233e309c88f8d2f11564ac475f8f3323664b5c8de93831e8644ba96ed3912435542636795089fbf22c444f85a9110a52c444e8fdf1b2b069c0f28fe1114138167028e09249d3f7e29b88aa9ba752c40df889ca1b3229c5d3954315da5544450942d160e3d54aa68b75201e4074764954924d63cfca1a8ad115d22c0c7a9954f16e23f4c80a8ec72a964e7c89390191d8630b493292ff1d8a55546119469187646cc62d91bd1d5a44bc80d912b1e7a47145268a4b088610fc86c53b9914220843e093b8a7b3115c30a51f7a062486a754cdc5248d4b1e9638896a90b16a4a4254d7a9ae229a963c0291f4e548c96388a6a96322ac44394b0a66b2c0caad8b6c9e2716cc30951239fda06443095457a8ae3afaa58d4b10efe22aa8b7c5b30c3152c6777936f2962226c455916f22463c4c9bc88b10b6614dc0dc86189e2752a406585370c29448ea58916f11564dbc44d8eef224622c42d98f13280619a4454828d266a3aa48fb83fb08c2115c44b92a52956038c9ec860b0a3547dea2f91f9067222848fb85e71ba63b9c44f4ea98b6652a47544f13a24622c4a58916f1156226c78981c122dd3c4e29b8f13113e179c0d688a09e2754f4772915b0e9a1d040148eef02fe3c4ca55893329123f7a891d16f06b622cc2f681ad114154ee44d80212a754cc6a5480cb0c2d52c64558537114e19aca5888b10eb2456aa58c8a7115645bc29b866b296222cc9988369211a456c30c878f0e9e15940e08f13a57206b44505331915614dc453916f0cd652c445985ed22de06b445054a1a9420242703c89b205e23e47fa54b186b6456c3ac88b0a2df22ac3bf916f019652a445585370c2a52c47f685b31c0e4cc409388b102563e92998d4b126de45bc065860521522f7c2b68b6315c2226c2cf889f210e550c576955114664e34935856b108a118c5338f3f286a2b445748b091eaa55345ba912716fe403c8d28ec3019a51cc6318e45109a39748418fed0b6622c470382651dde00a4048806f059635442b28ceb018e0324a548d5f21e622ac588851b0a42464c2e78e991f56553c4508ba919b62dc4969901d1fa6471476490151e7a5524763912b2a9646d46138f4f223e555c5b6912d23723b14aaa8c23188246b469793311e2630bc937838506f6460c80b912f237a46cc95692fd10be43fc8c38f332246365496e526f912e497c77a8409218249bc42c8f249e2719ac7895331a10622c41328e3d07de225c77a870d22e64304321885926621ada6edc8b111360b2c13280291f4a40bc0b4815d241a376c85794131edd)) (q (ReplayFast.packedGroup 6 0x1dfc9ac88b106c6184c37c87011ece456c7e487512a094d669f2875b0efe14fc9ac8fff0f8a1c04a73889ca09322cc9f2835b06be22c429f85bf1eca18642f3889f0d4e229c29f85bf0eb641240df889ca0934094777911522da412496dc8e501293bfe19d8d5f21322b7c87990ff114222cc51993e51dde14fc77f8363124e3f0c6a8918725b62c443bf91d1114e099471294ff1fc2227c0c1938d011a3e9c0119461112e4e0c25795352419389658888a1285a3b748ca954d231a4f941b0853f0efe47444538265185e33ac697836317be249c5d38a331dde3fb42d285af113e2dfc44e8b65271a40645ba93971d86403ca1a901d1dae3b245769549160e49948c9954f16e23f4c80a8ec72a96309c61f9383241a3f1c16290e31dda45cc454940325ce5324a5480c90c2a42a471293cd14ce4e4ca408de91092391c36a93bd238a3cf47a28e5b1fae3ccc692930d068a0d2416e8de7026e02c492a934aa9033bbca4085cf112e1484011803729564f0aa64c8a904ca14fc8ed808d213e225c1058281095e4504a6491f323f14e0e9f283610a7e1dfc8e88c2f06c62f7c5d38b7f114250b476e91952a9a2d945ba900f203a3b24aa49397286a3b5c5768b072326553c5b88fd3202a3b1caa58c27187e463480c8ec324ca227444f8ceb1a5e4f9ca028f7f05ce0b949c18ef31c8a20949de939514ce471479e8f451cb63f5c7998d271a4a4c343c88eb11ef64dcca379081a2e64db637d8614a5b742644508eff11663f0c493836327ca14fc96d86190c2642a42f38457113e060c9b69081037652cc0c188a10a7e53fc777940f0f9a15c42b0915d24223e9c9ab9355011a370404b8897114e096c035905d24c247443358e9b115220f47d0828122a247e4a87924aa81f060c29f94ff2706503c454935b007a02346e0809704ca096c03588a71d3647443358dcd1d9e1de48fb8fa0a103060c9f2853f29fe3bbc9f3830b0376503c046935b21024dca9adcfa70a7e45748b69209096e229c8e8866b0ee6454c7d0536d83762272a59cfc70ebe52ca96dd3e50b5e06ec44e53cda79a227a7e1d3e50a7e3bbc18983150eb616fca7f808d1f4e457c8b18fc3113a559c96d936c9f871d6c3e2916d096e206c453866b1f853bfe84c81e511624f943ad85bf20e21f04450853f1d563bfc3bf92d509424c8e45885bf22e643ac37d8f671fdd3bfe45885bf0eb63bfc0dd889ca1330cec45093e5213252a4065853f2aca3aac7b291230c2a22c49ff932327ce4d6a9acc8450dee456a991c8b10efe474482b94b2a6b74f9444e853f26b64c8c3bf9358a13322849f28eef21323d0c9bc88a70a7e1dfc8e84f439dde22c47a181911ee53d0e9f288b11dde14fc2df86190bce227c0bf8f72a13322849f28eef21324de4453853f0efe474284cd3e511621d6c84c8f430f8a06c444e4f43916216fc8385099a7ca22c43ad853f0b7e3aac77f935b0efe426442486fb1ffd42663bf88b10eb641c43e092ab28f94d6e0dd889ca77b4ef49ad4dd390422142a91cfc72a4653da72ed26725f952c675c930ca7cb4f94a58889d1cba374c4598489034e079445084292131381630c893b0c29374e6e993e506c622ac214934e9c4b1dfc2308e2527e94efe3678669277d4f6635490bca7cb52c444e81bf27c9432e08f812321964c9a9f2ce5d27c94df64548c6326fa4ac272ec88711554f969f28e5d113e52c444e8d950a6e22aa9f2ce5d113e226c6e98eef128e07949f288a726f252a48c78614a7cb52c444e81a7114207949f28e5d113e251c44d8dd303163bbc45585370efe19ac30a93d9211a3b8c8b994a908fa1d0c3a78fb522b24ae47028f432956225c92e94470042102412d830b1db6484c8f0924f2a1e37e422354b98e86475a9f2d4b10376227272ec8ab2962227472e93e5116614dca5c53e59cba374c44d8eef06c622ac9f29379295240d29f2cdd31156221c1b18e5d2962227444d88a70cd640d429b877f22e652a482b87430e9e4a549f281a711414f96a58889d1136062c7778fb525723d0ca558897288e008418594f727c94a560dd889c9cbb52c444e81bf296222740d394b11136374c72e8eef04ca4a549bc94a903d622544509257116617b48c78614a4af22546e9889b059652c444e818b124e22ac29b861526464f9c404920ca6471dfc9c18de911525204a2a52958376227272ed4b1113a06fc72e540d8e863e8272ed4b1113a069c72e8dd3101252c4a0681e5115622cc45085ed1042450c72388770a6e4f6492d92950b8e46142c493229cbb52c444e8e5d034e228272ed40d116621dc4108de9115550364538dd3296222741b1835b1156221c33585370efe559c8b9908d0e861d3ca06915908c239749f38e471e421f6494a92572a4e069c4504e5d8efe14dc8ac84611dca227444d8eef1bd242748418e5d10b63a5436a8e451d424a0c30a94a928b647e44508fb525723d0c7108897249e028c98f52838b0a46142e385c5252a4a0c92b94811e495036a5881bb1139374e45881e51ba61704a9f88aa9fbf3cfca1a4dd3a96222740d388a103ca3bbc44d8dd31fbe22c444290f31abe353c570940d11663a9c41085ed230e450ca2b8e47256e4c8c3fd87df26624c2c74e52b7913a069ca2b8e47114222cc2f688212286221495b87fb26454ade777889d034e) (ReplayFast.packedGroup 6 0x96460a8ceb00d64c749c99262a1ef3ebca3d90f7227a22aaa90c9310a3d44f64708f651162226ca7681bf0c32069c450877f227a37a48388e8128de20943a69520a1ef3ebc30986191eca22c40d388a129f6227c0bb947b095e22ac0df81a711422384458877f0eb61484752946f21ee37a44248f730df63fbc3df4fafa8f622c4722889d0b6612e47d791fca64740948b2547b915651ec0d388a11a9e43cc87f81bf1abe461c4599323112e22c42df85c11a5e2f7c0d38ba7114253ec5bf8b11285a3b748ca954d29a22d945ba900f203a3b24aa48ae1113e226c843954315da2c1c8c9954f16e23f4c80a8ec72a96309c9c68a33272e50d45688ae925fe3b14aaa8c231882463480c8ec3223e00840738fed037e019ca3b95290272548c05d82af017202c45338ceb23de292c8e28f3d2256406c89791bd23663b0461e8c5b1d5a559c45381f1291207d4630930d27264ab47995477912e226c07388b128ee4bdc4549455278a229a991c8b129f640cc7b294d3113e05dc44b88b126d64c8c44d80e72a4651dc9ea92f729ad548e44b889b0042039c0bb877f00ce53dca918e771dda535a9b5d0250d4e4daa991c8b10eb61dfc45890710f824aac99184a1257153460df877f1162069c45094fb113e019c2d98f1329a245bc7c28f6529a651bc41284a71ec6418481292daa8f7225c4588e45113a16cc789916f1eca39d43e29229115622c419d80570f8a42a470a877f1bd24274a3d905f0b961b5422e88a111de441ca3592531d3213cc8bf8fe70e821f9c7824e459c8a4dbc44e81b120914ba64508ba725d246ec99f5049a0924f9472285bd1156122429f86129c8b453c72281a1213222748a781a71c89491e30a893f0c2d42668a793e52132440e2d7853129fd42668a78e450356426282fd0830666213284cceef27ca453c7229099115606b4477877f20be427477fcee52a2542668a78e452132069c44e5099a13252a48a793e5293222aa84cd14f1c8a426477f81a711393bfe22b914f27ca52644555099a29e391484c81a711393e4e2988618a13342648a793e50ad63e4c44f85f50a6218627c9cf931155450e0c1806b027e43e27c9d099229e15ac9f2853f0c3239147c99563228622c477f87cd0ae215849f38eef035623bc3bf946d20be14844248e992206420c42c91d12162491c4544effa29e06b47225143a29e39148a181a71139450e8a78e4503424f942dc90992286227c2988fdaa2874f942dc914f228614c47b251439156450c3e293e50b7242648a78eef0eb614fc30c8eff06264b6c8b688a70f8a1a9c40d88551bd13bfe29f8efea287453c0d68e449dff506483888a7204a3bfa8abc1a71139453e44388aa9c8b39140da88a1213217b472293e5229e14fc455514f8c3216bc0dd889caa5f4094132952f0e25409e2df853f2ac53dce7b99027229d3916455877f110e228484c8821067621349f3884908c639149f291570a6617b48a190eb24b6103c94d8f210ea245cc0f285ed0df61852875d3e50a6642642d781e52ac5455e455877f0a66455c8758ea527ad42669f288b32092426481488b106c60d841ad8927035655940d3889caacb22c4455853f0efe47444538265185e2c4487990ff1aa2357c8c38ceb1a5e2f7c969929d116628cc77785af2aca12b4885861929fe115c23e848b1f861484a368ee521524de453393e71c8e15dc3e685610ba238c46fd884928be2b7c79f8b631752420c74c9435224e4dc476b8ad115da2ba4aa88b09259e4654aa7954d16ee2dc48c491a71d864074764954924ca491c4548c610cd23bb485894f124de3f247e3937322a2225c3788dc7241a3ac47158fd1240e336c58181831e6a02547a7889f16fa4354aab8fd31e7a2db480a912b225a3b1c80d91b92a9644bc7628c27237a555461f91b3184646b49568c3b1e66316c7ae8d25261a551416b82d905b61e64800919f116e3f948f88c471d4637c46e28d911b963c6c78c92730445491e4539379095a09949738281248e42cc84f889f20f64d847e38fa71d520252937ce99210622c4455853f0efe474445382650cd23bb485894f10e263f247e3937322a239849068fd11caa3c949378183245a20d471e92871e45491e4539379095a09949738281213e227c83d93611f8e1d147d3917f012a491c9298dc51b3e4d4a814d0492132069c8144e039c0638249164e79a5ce4e5297ad2db113d40a681486a7114e409444e93e50b7e412477788ab0eb614fc8b687c529fe02340f383150b7e22ac3ad907d113a14fc35388a722da4094ab294ff0c321c0496d889f25ea163473c922aa05340a444e4fc3a8da2112814d3e50b7e412477788ab0eb614fc81494ff1f864de4ab388a6a093221c4555099a13222aa7aed1ab1eba4e2c62a4effa2da4b6aa7ec51b276212bc2e7945529fa22a29e0c0232781426645090991dfe41249f28d5f15be43cc87f88b326b216fc2d788b11aa222748c381bb1c494d669f2853f204a3bbca7f93592a0a22c41b189270c32184c2f386f90e02227c96d81831f4e458c7e387450ebe1d4490688a727ce008c74888971d4212940dd8e26a2c7456c7d0916324123a3c3bc9152aa0b4f9429f94ff1dde07943ad853f204a3aac30c87010bce3ffc7d0889f1d1e1de496d8fa722c6454c90452dba5b602329acd3e50a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x12249f3877f1166225ca2a806701ce229c90981a7211a4f6433594e1114238cc41f8e430d8a45cc38685eb1ce639fc71d8f211cfa4ae47da87d70fb24c3c948928925264a3494b8df91df6131492c8e7107521e7c8f683491ca21ba288bc8091fda4f9c455877f222e53c482b920d204a0994453908d0cd645cca0a8e731cfe549ca2d88a0a9e301642b788091fda4f9c455877f113612bca7891d10b4a3bb4290851b1152229c44f83bb25ce09940d3920d11423f1c87191732806198ca6494a90c2a17ac9f083991bd647ec89b8e7b22a1445e02c856f10123fb49f388ab0efe225c776889b20ae039c010920d222e484c7fa902504ca4784453908d0cd645cc7398e7f230a251c0b081a71b5e36ac455877f114239f47728f111b0e368c7c88f171d420514715927524f23c546c98130a30b3fb49f39213113e4614a7b85c529524a0485f8e431e413bb67f688ab0efe47442d288a7113e099401193b501224834038806b1f8e0afc16291731dda3a7ca0188a926a600dc82a54719eca0164a3881a7114151c6455934f031a184ca6793e70efe3f8444f8f8b112e4d5c9bc8ebb914e423433591731ce639fca935357a72e226c25793570a42481427e93729f170634a9e88a71f16474444d80e7004253dc909553d831a09948ed50d9916651ec1ad88ab0efe34bc1b08ceb1abe249c87990ff17be2c44722889d16c6449c86c90891f7e4724a8d8de920be226c57088a918c6299c36a86c50d9a415ca9e8fed0b6216cc2cf8a331aa2227c5bf9187271a421c93595431e7e2bb4a1a955115a24654574954d16122dd48c9900f2a9e46945b88ec31fa6468476495491d764b4c0e691c51e7a44ac8da8f4f2aae2db489691a323723b1c762954b2aaa309c88f94710972148428d91ff231237ec74c8e29212641d479280f701f603e4038806d106e4a3c9be8fc300b6412c9ca931d25623ccca5892d6a6fb3a6444f81cd2952032430a8e311f56142466d812326fa4b12a38cbdf16c62c448448ae11136227c843954315da55448ca954d16ea449c5bf900f234a3b0c613911f20ae22a444b8057004200dca2f94a90c2a1754a3894ab1baf3fd407e8dd6a8e3226c44b8021113e073444e852123fe424c83a80fd28e2042c6eb4ebb96c6227458888a1174e4bfc41290151d8a3b1caaa954b184e447c8c494ab1f0e3aec25c8dd79152226c44b8057004200dc80f8ff523de36b40fd81fd272a375c74f51898a4217648ff553d8daa227430986191eca47f491486fb0b9651e4a9e88a10a1a51aa86ccb63224e2274459947b06b622ac3bf8d2f06c233ac6af892721e643fc5ef8b111c8a4f9c3e787c50f9a35448c390d909724eb481b852114ce22a463192ef1fda16c42d7859f1466226c570889f16fe415c9c69087253e4834935954304ca096c79f8aed114e30b49ca8e85286a5544846866b238a2b448ca8e9722e63cf4574954d270a39fc8958b0916ea22845d48dc722fe46d480d91932312403c0e690b31e9e44bcaa78ec3203a555c8de8b6f237e2dc476491b32352468c8dd95491d8e3b14932954b2aaa308c9cf8c3b273a316c7ae8f332a8a349475f8345263a449492952ef91561dfc29086130c32440487b8e2911424bbc82b8197241a0994453908d0cd63a5c9e99172a5df4404455889b23a2229c13292ef113e4dd474b8e99298a43b2977c18325de48347e390e31d2e3be286ccd5f21e643fc44e87c51aa2461c3e687cf27ce2d8c89388ab0efe33ac4598bdf1622225c86c8fed0b6216bc2b3859f1466226c5708521113e2dfc82b938d210e483494f926b2a864094132825b1d0a2bb44538c2d272a4714aa8908d0cd63d048ca8e9722e65054a1a954d270a39fc5338ad116ea22845d48dc71d422ba48c4900f160e38ac9678b031d86407479a954f1e9e3b248ce901323362dc4aab954916de46fc7e99265234646ec7638ec52a965554611939f1e6230ec9ce947518b63d7462b8f5b1eb25514aa392d8a1b3357c87990ff113a1f146a891870f9a22ac3bf8d2f19d622cc9a786130c323d9470a848b090a42a402b8a6721b24e4c9bc9447114e4094846866b22e654f473f8ee51c66227447790a32a26212438990831d2a39847508f8722923f9a9c9c057090a2274455877f1136474425688a70a4251b4132802310924b6c74c9375113d428e2ea85d110921b54a3550d9946618645b1889d17be2c444508fe10bd2227c5bf938d030643dc25684a711362b8496b9379288e00848438f3321b2096c8519392a1ef430c2904faf913a12e43e291fca8f7353c87990ff116651ec7d781bf1abe461c87b88ab037e069c45088b10efe53ec6f4909d104a548430a86fb22e64c5e3a0874d2acf4c5495c5521834e2284a3785cf2a414e5e2548ea4a9f71dfc5ef81a7174e2284a7d8b7f162250b476e91952a9a16cc5b28b75201e407476495490b7e2b8444f889b210e550c5768b072326553c5b88fd3202a3b1caa58c270b824e345199397286a2b4457492ff1d8a55546118c41231a4064761911f1fda23849f387c3100a1f0440095271cde4b5c6fe9567262e02ec0588ceb14ce292c8e28f3d2256406c89791bd236634bc7768f33115239e4a345567aace226a6fecdfd114d559e3bf8d2f2ace3bb48688f33114e30bc4548c631d124c5c98390dd1dce) (q (ReplayFast.packedGroup 6 0x550c44e8fd9113e4e349358057112e4eb45338f3f286a2b445779551232a55345ba912716fe403c8d28ec3238a3cf472d8b092326553c5b88fd323423b24aa490151d8e552c613911f225646d47a7955716da44b48dc8ec52aaa308c62091ad1156060c9f387cf253e48348258f8d263a31648d5911b236646f4897901b202e2be46e391831e564d8c27985030f1e0dcc1bb92bf26be3a0c74e8f990cc61c0c9118e1924853d865ef947b113a3f6444f90f7210e4c9c8a18057112e4eb45338a33271a544c96991c51e7a44ac7228fdb067642dc5708b6316222dfc9358f3f286a2b4472d91b51e9e555c5b6912d23723b14aaa90571a5e550c5778b092326553c5b88fd300a2016c7758ba9202a3b1caa5903718c622a428d83bb0a4237ec7d78d511abe060c8798ceb1ec24f9c8ff8845109a38a4a2992bf284a1bec8c3861510be3a9a7b0cbdf16fe550c44f938d24d6299c79f943515a22bbcaa891952a9a2dd480792d3238a3cf472d8b092326553c5b88fd323423b24aa490151d8e552c6138c2318824cdc4558ed91a5e449c8d28ec3223e015c6a8818321e64a7c825931d18b24ac48d595411e6655141a58347230e48347b0826500fa35844538c2d20d64474846866b18760664766879510c641047be8c5515f24d8c23e918b2336467479891192a8e51d47ac8f572362554c778912919e233bca1b4eeba88a362c2f68ea50f9a185437d92beaa2751ec44e932706762284a228d8b0bda3a943e686150df64afa8a1d327113a146c7728fdb21ee0cec7d78d511abe51ec7ec889f210e550c9c68b7f16c6449c5198bdf16224de44538c2d228616bc5708aed2aa24654aa68b75201e46947619513298250d45688ae91612464caa78b711fa64684764954924ca3dd46c5884510922ea43e690151d8e552c9cf8eeb0c2a116c533945f263e43cc58888ab211a1e3c42d88571b8e550466d939ca63f0aac6754eeb90b242327bacee50daa1194a2f5513a6f2229c28d8ee50a42060c4508821288a362c2f68ea509fa4f9c2ac87cf0f9a1b54a8990211d4252dc7ba8441253e028c74e8eeb263e18d412d889725b648348fa8fa7124e436c311916b1cfe48828a1cee5113a3f6444f81831c8a184cab186192202116c45090a9220e517c8a190f90daa01c442490e126a6217445491dd2a5e4b6a87bce45113a4c9c44d85af095a43dc95e889b1c8a4c9ca3d8fdb216f227484487cd216e12b429085af220238a430993e711564d7c95f92ef20824dcc3798f8d124e207486252bd835a22827edd3271fb64af4458833b28f6069c4508821288a17b43e088011ce24b449af4e71834e22843e08ea526bd4af67ed92bd28f53f6e458947b1c8a2274789916f0b6639d4a5485ed0f8a3f6c7388e6d21b2514a991c4890b6240d2993c77f115540fe2f681a71141509658890872a862bb4aa891952a9a2dd4893900f234a3b0c58491932a9e2dc47e991a11d925524613911f184631048d6933719d639bca12903f00523ccc9348fe29fb3167c7ec5425985a229c5888e6f284a40fc9938f329f5f065c44e8e45062616cc8b28faf112d3f6e458889d216e1f142d9889b23fa3f6c7d78f87113e225c740817f26455036455866b281943660d688a0a8f722cca3d835b11561dfc86c94711bd23654702952117be445c6ca85b116ca2c442de8ae11136169c44f90872a862bb4aa891952a9a2dd48938b7f201e469476188b328f60d6c6af90f321fe17046a8918706c222ac3bf90571c0a42a42448fed28e2546c36686c52392299c7df88a920be37a486c8d2f19d6225ca2a80e7114e30b4354908d0cd61c3474a8e331c363eac7f38afb0baa174c5838ba7149a464c80e929d2a9e3b2479f8b712a9250d47e9926515a240545748ec725fe552c7629555112e226c0108dd69b2b22cca3d835b28e222ac3bf8de92a36436402c8d952102226c9c281a711414e16455877f27b23a649c285cf262a185437d94cb22e5420684081a711414206455877f27b23a649cb85cf26e642026cad0d91b2a069c4504d9597be22cca3d835b06c24364455877f28e24724a8d8de91f7e22a488b8d9516ca2c44776889b28aa229c846866b22e639fc3a78dc71dba4654aa68b75224e2b8474a8ea11c3a2b24aa18aed160e464caa78b71234e46947618c2d14ce38ac79a8f371e7e50d45688ae916063d3caab8b6d23524684764954924ca45646978d5f21e643fc9e28d51230e225c01b805901ce00848f781fd203e3fb482b8ff51b5a4c3479986cd03f64e545198ceb1d4a13d49de8e2121aa3cf489592f923463b1caa58c2725d2251c30a94a9034e544ca87924ea5d32d945bf81a725d13bb644b803700b222ac3bf89270b7e474477688a7004605449e14d9580b216bc2b4889b270a069c450538591561dfc2908e990b9e1854a5486fb26f24e144535117916651ec1ad88ab0efe51c4a8d8de921b24d3c30986191eca1bec8b990c11cfe3a5488b8d952a42225a6cac18d00b23654a37889f1ef63e2c44d830b1f05445e8608e951f0e51baa38d0d9116651ec455877f06c2249c72293e728e23fb4404856f222e16f470285a71136227c82b920d0d624efc455877f28e220249f38fed0b7a226c82b8ebb24194f6628f89310a413aee455877f034e099475d88a0a77f22ac9df88a91136) (ReplayFast.packedGroup 6 0x213437c946f104a3a047bd51c1a7ce3f1c401920aa92352448e09190aaa355447aa4edd9dba46527a2d55123293b5e76b8aecaa87550c5764f3d9e7a3d127aacf552a9946568ca954c9ea73d4caa75193a326553a7e1cfc311314dde9bb88b2a8db1b4ca365341a68222aa889d0bd115537de2098df6a2c7458c4554f73a9523dca928d251116552ce3ad94b2a1cb0604872552183765482a8ac8532a293eae7308faaa53f060c94f536b8d5a4daaa9ed4a92a795496a9288b09ceb39d444e50e7a1ce3dc2a4ac18529293e467348f90a7df4fbc44d53818ef24e02794cf291161526ea4d88b2aa3f4f9ca8f52e780b64b9a865d3192459528e36b94a2a25722740dd9102a73b179c30c52d38bce381296ec8ab0cd6423438682d725b9552e2f68e049d8f121430955498a7e4332a7ccf3329f155160dd889ca35746acaa24ec99d925522a1ac8ab0cd63d32a60cba911425304a1a8ed715da55448ca954d231a40647618c2f15a22ba458491932a9e2ddc807901d1d9255249328b711fa64054763954b184e30fc8d692d3238a229c99b8ceb1e7a4e748958afb21962be2872cfb921ca4dec8894fe39b8e406a773c6a909025382952c897006e4a929ccc89d095a4e62881c1e5220536ce6d980291dce01447f15103a29e440c29b88aaa35b46b4756938b18b149a64548c6324d136ce6d98db500b64cea881d10328f638142f688a1034e440c45593231139440e8818fdb21ee4c9ca3d8f0711363e6ca54903f0c293e6e45594ab031a01649bc88a7211a1e243c78f9b1f0e225c7c1830b2776450c0d391e12172410470f94589e0f22ac0c684b1094212bc82091b7112e434445384e104ca3d948ed5217a42e51347835143915619ac3a7915aa20743dca3d9103295218542f681a71141440e99388ab1fb643dc02c947b22064de4453908d0f1e069c45092b90e9e19ac8ad5103a64e148445590f728f6226c0d388a10bda3a9427e861526e6456c0df86fb1b1543de7ed932728f6227487b91031136415c8a184a7097212ec44b802111564afc8db935d1de9450e993889d0a422f7ca3d8fd916fe2d8c89390f7295218542f68ba920323b0c588910315c2227c44d90872a862bb4aa891952a9a2dd4807901d1d925524519938d11425304a1a8ad115d22c248c9954f16e23f4c80a8ec72a96309c88f80cd266e42a47898d5119d6031c06488dd1fb6060c87988ab1a5e450c6af95310f9a417c4268ef310be2164533836f25fa42341b888a7185e49e4132907f1bb630fc9ce806f0262365c8e15531a8f64c9c44e90f7295203348a1953118c622a46af8d2f1156146c2908fd9113e440c44d9087266e18542f690a91e2635445708ceb018e03247ed8183271a2dfc51990f317be2c44722936327b64f9c18191ff109a3bcc83492f11c52217c53390bb01f246dc97e931d24cd4f6ea3d9327113a43dca5480cd2a62318c4548d5f1a5e22ac5ef8fd916fe2d8c89386150bda2ea480c8ec31622440c570889f1136421caa18aed2aa24654aa68b75201e4074764954914664e3445094c1286a2b445748b092326553c5b88fd3202a3b1caa58c27223e3f6c82b93371e26354467580c7019223740c190f327b6229c132802920fe4834a50806f2176249c817931d06de4bf495883712aaa49e476281312376365c89691c326694f6e4558bdf28f622747ec8b7f16c6449c87b94a90c2a17b45d490191d862c448818ae1113e226c843954315da55448ca954d16ea403c80e8ec92a9228cc9c688a1298250d45688ae91612464caa78b711fa64054763954b184e447c066933719d63c4c7ed8183264e46dc9cf908d0cd64f6c737886122e63df46f984651b8e1c345338643185a4e729b1d47b264e227487b94a9019a450ca988c631152357c69788ab0a4218542f688a125a62ea47ec889f2206226c8438fdb20ae4cdc2fc85fb21523c4c6a88ae119d6031c06488dd03064e345bf8b63146643cc5ef8b111c8a4d8c9f3830305c647fc4268ef320d24bc4714885f14ce01bc07c80fd285e46dc72e536384b63544879920d26c6249caa05531915654c4367866927454d8e145936323e9450ea3d90f7295218542f681ad11414f6e846886127554d8e28d85211bf628cc58892e703f6229c6168897236e4eb41e083bb1cde4d8c5338c632232371c9ed50f79fb651ec44e8fd9113e060c99390f72286129c25c84bb112e459413288a7236f22ac820908c9eb73b04a3a8c3d18ae31447ad91b72a8e554ca1c514391562f7c5b18b1128f622747ec889f21ee421caa18a33271a49ac993914300ae225c9d68a671e7e50d45688aef2aa24654aa68b75224e2dfc80791a51d86544c96991c51e7a396c58491932a9e2dc47e991a11d9255247ed833b00a2016c7758ba9202a3b1caa58c27223e44ac81b8c63115214847d78d511abe060c8798e45216e2b848da8f4f2aae2db489691b91d8a55547b08eb90f9a4e0482f91ff108a2134a5688a7185e00a47f1931d013e42bcaa0938f0dfe1bf430a8859218142be44f834b068e4bc49298125215d3d86722947b264e3f6c19d90b715c243dc82b889d298e450c7758ba92a264b4c02b8897206e318c454851b077614846fd8faf1aa2357c7ec889f210e28cc8798f6112360d84aa0911b23fe211471486fd257d446e5ef8b631622))) (q (ReplayFast.packedGroup 6 0x54849ca884d28d21f0440492d729f14eee9e288a6a6db552c9b694870a6e22aa9b6d36d11554dde7569376a6db5534aa594751d5a14dc8ab936d26ef22cc2f68821288a362c30a87c126ed4db6aa78f73113a0164aa6954b2a8a14dc9b6889f276653b4a3a912b277652ac07380e9265a148428d8ea5112e13f4772931722f636cc7678dcd21a245f49eb949aa2f7148427e8dfd22f61f0495c53bb9ee65534aa5954f0a6e4db444f9157113a01649d9947522564eec8f090a7278a229c6d9930705924414871832b02c6056c9d285ed288a3db49dc50a7913a3dcc9dd954f2a9a552caa2853726da227c02c94ed28ea44ac85388a726f200a46d9930729ee058c75594f5204e3754a7e94071dfe52ea853d3c52a954a562988eaaa8eb1dfc4554ec19d8251d29d9c89d01b64eca9b6c5a927393dce7b9853711554dde37793769ee73dcc3bf88aa9ee74f9c7b988ab113a553caa6954b109a2094a8d8fbf11524f14453945503764c5c9ec915b0b9e4db27b9c1b11139552eaa5877f1155552eaa788b11d02552ca548f732a9e2274458818b2a9a44ac94a920b27fe185429b88aaa52b4a5429b88aaa52b22c444e82e72a9a48dc172912b252a22ccaa594a91ee6553c0c586151eca251c9ff90a9214e418c1538ed304ca4b7294ad54b29523dccaa685ed0c2a14dc455554baa9614dc455554baa9644ac44e80592a9e22c40c5954d252a3a047bf920b27fe4fa49bc88a71b7e3dcc30c861508fa122c76f88b305da227c2d2947f112e4f6427e88ab0cd6549a76fc8b12a9a553c44e954b00b23a04895818b1efe482c9ff8f73232a1854245847d0c32491412d8f8d27d24de46df88211dbe362c45486d50dde48c44388fb71f3e0bb4749889f115647e42d28789204651fc99493df112e39ac8e94f7faa96227402c954f11624de46df8f731efe14dc4554f7f913a5534aa793e7267222cc91b82e5114e062c895814d1efe184c30a894727fe42a444f8f711e1603dcab34f7faa9a4f9c44e8f7f2a66553c94a88251d021be497088ab22f63f3c9e852e18df222749ce85a528fe225c8bd88aaaa97552c29b88aa9b7f3dccaa7889d1162062caa6912b0a72415c6df94a925c218544a385ed27fe42a4459920b1b72418c17292371da6523ca8b92dda79a020445392dd259936feaa788b10a72415c7b9889d03165534895954b00b24de494a8dbf114e4e149f4920b248a52d49ff825b0c32513444b80e70042069c9dd809723c249b40b18d9f1f22227c2d28ff51b5e36ac6f08d891e2e05140a4814724ee49fc93e81071e3a13742c3931900ea3ae46d28da7052a3a7cab3832b243a362c99c8eff1cf9513629c88b127fe1854245847d114e4f6427e944d0df622aca93cdfd22f6549c7398e7b242e475a8e9c6150dde1bec45384fb1f1a208499c8871115641048e98e731cf60e6c8f3544d914e14e49ec8845115619ac6fe87132a4e39cc73d91d7289a38ec9f05385aa9a22c4aa7889d0a72552c02c9379114e44ac82b818b1ee64f9c17282e72a663dfc91b944528e63bcc36a8825116622a40a89385112e3e0c01080371da60c1404b901f23de47e46db8dc31baa486430c86150df6559c7588dad1fea138c8ea8e0aaacf45f484653858a72553c44e80592a9a4a54a9993851efd45ee4538dfd22f6559a6fec8a70e8637f2aa5d54f1162415c7b9889d0316553489592d32a96381444f88b327fe42a4a92920b1b7254cc7bf92370b9e429c6de8dd10376238477f851e9ee706c444e4e81a31e415a756c6cd0f862112aa7c89b2a9e22c42df8ead1d023d9429f88aa9d0306c444e4ead913a06ec756954f1162226c2df954d113a14c4a7a8fe11d563fac2f585e9113e22ac245805902ee1d6c3bf8ee3034e3a049f387c10f863dcca5584a1095e4eec44b91e126d648e47ce86d50d9e20fc37d88a90f7e00dc7438fef278247e47da8e7d0f16229c92590df088222dc1cf8fa89f3b22c42df877f0a623e749558f7aa80f22c43bf94070df63ffaa03c8b10b7e1dfc2988f9d25563dea756c1b11139553e44e81bb113a226caa788ab0a7e5534756889f02f244ac3bf9407280a1b3c4548efd295202e4a7f86151d5617b4854946f1e524744453546f8efe227402c912b1efe48dc0a8952128de3dc49e084b1094213844539387a062475a77ed4052a9a226caa7889f1d5a22ac3bf9407113a14fc0bc912b1f9e52cc8e8915b114e1bec7558f289f9f227c44e853f2a9a3f3c77e877f280e01640bc912b05ce3dfc91b8825270e42a42e793652762374477f5387913a14fc7e78619248e1be437d9387095e3dec26f84e1112e1efca9e9248a70f3a949b9915aa80b553444d954f113e3ab4455877f280e14fc44e8179225650147ce8d8b1092420c9c394a90c2a3aac854946f1e523dc425884a11ef6229c818940ca70f553c455877f2a9a2274a02889b113e3ab4a03853f1f9e01640bc912b270e16fc9ab8f8b112d4e1e0bc8f2923a2229aa03c2ed280e4e1a756c1b11139501e7c693ff05da491ca0388b2aa9f226c298889b2a9a22742d285e703621862965d2cb1135553644e81a7114146562428614a1d33f1c3ad9244a5974dcc9654ed39da643a27aad3911d5e3eea8c8cf9d1d414b569fc8714a7834f0444b4f7391623dcc96a4e81916206c4a7a8eab108a) (q (ReplayFast.packedGroup 6 0x41f40bf92faa647553ca9288b10f8a1dfc4449376aa4b1dfc29b88892a9e549444d85af095a4c8c8818e4503ca0cec0dd81ab29c64404a4c8f93114215042e593ff113e21240c194b30df6456a991d54f2a4a226c25685af0efe222499181bb038206d40d58f93114217b42f388b3113e4fdc91585cb10994c8e991954f2a4a226c25685af1eca1dfc29b88890a4237fca308ea509fa3e9c9b994d91f5a51e497a54d9aa9e226c25694d9242137feaa79525113612b429b877f0a364c8c2d78f65111222840d388ef034206b47c990a91bfe51e47ba88449bff553c44d84ad0efe14843e68dff1f8e48448a890d09bff553c3e287cf0f9a4f9c44d84ad0efe146ca4c8dff08b62284290920f22223e3444f8fd911660bac9b491071dde15847ba88491d324d847ca837f1f4e380c916925f1bda4a2a883c8a12a9e226c256877f22024dd48838e990a06494c4248e2d28d94da644d954f26d21d7c3358e970f7d4c8eaa79525113616bc99181b5269d4c8ea92954f26de226c25685af0efe14dc44485212646228475284fd26e64844a6c91fd0b0606c42e48f92a9b31f348a890d0a647553ca92889b0b5e06849a755259eca1dfc29b88892a9e549445382cb2646440c72281e5037604ac09381ab114253647d78197005248ec2d784ad25694c8ea9288a705963d943bf85371112553c991937921ba065c0148eef00ae02d405e80bf226e023c44b9479211216cc2cf9063248a227c0b3816305da0bc479e9237068205a445993d91e4e4254a2288a124a63794a805323a646549445382cb0a6e2224aa7913129a6064c969513185964f9c3e2920f22623812991d54f114206849914f2789723c9aa92cf650efe14dc444954f2a4a440c72281e5067606ec095812703562284a6c8faf032e459444b84b927024ad42d78fa520ae3b8c81b884d23fe425c412854920a237f47505037914222249f38559241a249ca6fd3ff11662084a6f52b58c32538c9ff8e81241953662d894d8a5a74b4c95a55258cd6549481b54d3aa9e16c49b7877f0a6e2224a6981b90362213491485cb0912186aa92d54f111214dc3bf8fb3032e44dc9bb54d39c0a534c8315377aa9e16c49b79323091206e40d081b12a3221349bb88a0a06f222429b877f1eca19ac7d9954f032e44dc8b28897097240dc0dd81c1036a06ac42688a110423ec4459889f2a4a16cc8b7942d245540de29b954f1eca065c8b28897097240dc454877f0a363b9429093ad270222243358fb3226e51d4a3c93790126506c44f8fad114206b47e14fad9f5a06c49ce541b8a363b94aa793ad00e201ac9a9945f11423a9495c87431bfa1efca0d904127f951d689b877f0a6e22242d9859f248a418c44f947502aa0d0417688b3288a2284a2f8eef23fe38a4a29904129713d963bf85371112553ca5480b111e602ec7b28a4b17be3c4ca4c861514ce3fb42d8859f253a22c46a8889b15c23f7c519889f16fe3b5c066938d210e33ac8e28ad120ae504457491b5161255447a9918d16ee403c8d28ec3238e3dac12d8265204a09444538c2d1fd242fc33586cd0e1a53043e688430ade3f348338d5f16c64ffc4598ea711422ea476c8861266e3e648c391d71d5e1d0c74d8dc720364c740d58b10a63b22a498e8c632ab62dcc7e991a11d9249945b6912d202a46e4a19955d273e49a46118c591d9646ac897939aa98342a445894c1241648dc1a0884d10ba22cc7aa8f68a9834ffc17688a1116606b442e884c9ed7553c44494a90a6e23cc78994990c2a3d947f685b11162226c3bf80cd20ae471c2cf889f210e4e3406480c716fe28cc8548ae11aa202ec5338bdf016202dc9229063226e549491b815506824ffc422884d11662d8c6af88a10d8a207442c885d03562c447b594c12a813dae33591d70e1a1d3c3a1905128a63e1c2a78f6b23fe494c1f78163112e008404851c7a15222c4aa791031c8a06ec0958127035654ec91d88a1112e022c03f93ff238e12e490693e723fd44de9f387c5248938b6196904aa2cf225c31e86410e863a848b391ff1c5a44da97fc89700463bd279ec5af0b3e381c0b4889ea23f121438a501d911219aca0a4edda20e2282a16d54f038206ac7c285cb11413d1e4588f4722dd55168128f62a6ef172c91454758daa0cfc42251b7915621cc8db533990e64ce26f4c8891bd1455e44d875f22b93d6e458818d289d520e3af948321d13ede7db88b2a69b05dc9a64fff9156223c7ff504d911e4132879cf8d27fe48e2aa0d54121e53a9e75390f29f6f20842f68fb69e5f52ac07080f11e5e225a9cdd39b1eb5534e2e094d2a1e7453c879536d831a2244458554f911622740df954ea90f22ac3bf91d09c0b4ffc702500d904a4032aa6d485113d552e9e088a8a58f0084963554f913a06c4aa7889d0312552caa694870a6e22aaaa6d54d0a6e22aaaa6d54b2a9a4db4a54948517be455c94a94751eca4ddc30a954d113e4e34519926b16ca553caa2942d16223b745ba8b7f201e455c5d3901d1d92449c8d28ec315c2421caa18b0723262dc47e990152866309c88f80b10176292c53391c51fbe3cf4a088ae920364bfc897955d237a308c8d98c411156553c7b9889d22563d7caa685ed21fe033467595452a9651d49dd9473115234bc7565473a8e62014a844ead9d5a357ca2a92e7272e) (ReplayFast.packedGroup 6 0x552445983631d8d55262d285f52a914dde9bb8898a6c3226c2d2853f26c2226c25084b125954d8644d853f0b4a4d82771c4790bf618526fecfed0b664f3e45882cb279d4fc63bf93f0a44b152c9124f4d8cce3d327bbc2f11eed42269f38905211148fe9bb88aa9b1b225c0768d8ca1574ddc455541fa83e226a8ecc26523b140268048ff9215622827b8d3ff1ee1422e769908b217d4bae1b3835b25d554ee9d5885d10953f86860885928953d9643090c0a85b249c459516f9f8e500c8ad534b913e05fc9a555258b6622c42d7889b0b623fb41658029241a3cf4047533da67a22c283fc5af113616c47f680291e7a41fa8a3ce951f0d38a671491469c8b3ecca5a53778efe14dc444954f26ee440c72281e50376549445887c50b6645bca169228aa4b4ddc88181ab1142049c09581bb0676079472295251eca1dfc29b88892a9e246c18783111da60994453866b1fc216bc2cf889b2a7648ec91f889f112e00ac04380ff1bfa3b8c25c9381109a47fc412948c9dc7099412d88a12a9e3b8c76987cd0f9e159c2ac8fb50a4a492c750922706ea0df474e91ed1ca23df43898607107e48d2925c8a1104a3d9c92590231dfd3f8613288a7060e0c4418786191fc242a444f94872a7648f444b8083097241d48805377aa4a3d943bf85371112553c9bb88b10f8a16cc74294ab094e12b425c889b1e262284aa788b10f8a41cc453902528f23d8c952900d11513c4eaa78e85094e22c40d081ad1e263e14422845d0daa4094a3c8f631d3251aa742c8b12a9e3a144509545037607040da8f2d1f0955162908ea509fa5512742c1a7035623bc0d691fd0a3621147778efea6ef1dfc29b88892a9e4ddc0da81270356228474284bb094e12b425c889b112e400c7e58fb11fda415ca9d4fb1913614dc7f08619113e42a49ff818120de438ca9d5003aa9e3a14256889b0ace400a742d3770356228409381b5038204ac0dd95250efe14dc444954f1d0a21347d88825113e3cb47f685af113609948129057114e48fca9d80ff112e37f49c08fb51d4214942a4922706f647fa796cf2d0c313a169bb81ab11421dfc29b88892a9e1f347428fed0b5e167c2ac889b113e415c7e6906729bd3a16a928537111209944539003290e226a801c88926ee06d4aa78537035622847f0889f200622cc3bf8e8120cd4ddea928f650efe14dc444954f26ee099447688a71d0a51b48a194ab0976129c25684b91136225c82b802100ae48ec04b8ff503be3f2c95d859f113e05a40b28fbea57714dc95d861927fe3efa7e5c3371f953efe837908ca287549413288a70efe14dc44491431f7d51b6742952511da1dfc29b88892a9e1f347df94ab095a159c25c889b112e415c0108fcd24764ffc0ef86189f7f3a14a928265114e19ac3bf853725721d0c8b94e85aa4a40941318265114e40747b2877f0a6e2224aa788a1034e06b47428fbf109a2114454946d1dde015c44b84b927b237f49c091ff1d324b0aa36c6d52a9e51b49a1945e9d0b549413288a70efe14dc444954f0f9a3a1444d85af095a1d7c9b3852122a2475a742d54f0f8a35443e688a1034e2d8c89381ad1abe06845ef88ef175254949bb825b04a23a1494e902504c60994453901d14ce3f7c6168ceb11da28cc5888f650efe14dc44490571f9a38542d7859f0ace2b8444f8b7f0a423b5c843938d20ce40647a28ad1238a22cc7538ec316ea2ba4a088ed9266e461c8078b09236a464ca63884928ba51b402b904b112e4c746fe8fe2a98f2c44742929d203a299c7ef8ed7210e2b445748b09232628cc9c691c5282246d47a28b75201e4cdc444877f2a9e531c76c91271752406476187cf0f9a19ac6758537210620fc8ef937f23ae3abc3a18e9b1b8e45fc80d931d1e4e225c0108057012e059c0b192529c2b3e340d681a1034e5494812901d1eca1dfc29b88892a9e184c30c90a91c2a52ac25384ad0abe12e444b802100ae025c7fa8169113e17d49c3884928ba1b5499253879166553c3e787cd0cd61dfc841883f0e264e1c28f946b1dca3c446ce939126a64874454903121614e1e44f93871d32105c8654e15aa9e1f3c3e6866b0efe14dc444851b0a4237ec70a91011dde3dd442487131d32398442e8e551166419c9168e1d22a252e47504e158f9a1dfc29b88891c52385444f9067116641048eb87431d42207442486ef218938567148e312152122c70a87cf0f9a1dfc29b88890bea162c2a2938710923f5437793c6a70f19ac841883f1d321c4c7508fbb0e864e1c90e5377aa4a553c9bb8f8904ca229a9bbc77f11124ddc3bf85371112553c9f387cd0f9e1f149a790c3094e157c74690c7116620842f69020a18f553c3bf88891d02419a746d54f0b62227c7f085e7037206847c88ea11d1a431c41390f51cbe2122861d34f2a9e16c49b7877f0a6e222429090c3036244042e484890c35408682090212211430e30994cf21854d3eaa785b1114206849a75525aa9e549445885b30f8a3d943bf853711124c8ca3c915f25f606ec0e081b503563e1430c88a10b964b24914922b22ca433a8afc8b10b6614dc44d84ad0eb6457c7d3808d25b607747a3889ea5f7553c45885b328f214dc97d88a12592023401493d5114d4b260bf819125914beea3c88b12a9e06b47c288451eea147c28d8e9909723e1c44b874122ca)))) (q (q (ReplayFast.packedGroup 6 0x4c047f6943b231e181499b85af0ade226c87e8dfd1166229c953953aa66f227c4589103287648fc44c84851fda4c0499b88b305da45a47949025114e42f4455533796ca463c30288b1220650ec831923f113212149808bdf1fda4a9c2f685fb0bf222845d481a516224cbca7994ab2072318c9508adf266e3f1c45593f50efe216486853379abe4cdc5328899113e4e349518a3319d63544458920b248a0bb4812826504b63a9c7c7870b0e22229c6168ed1230e19ac336885d10c21b7c698944b1096349c3bb8785200e3ccca1083b90a1e446457d9312a5432264996877f115543f645890fd05da4c849509168a31f418c91f8899090a463c30a50639fda18443069063113a553c44c93e9113616fc2d2889f26e2521c4535371833a2284458930104ca473c455937111654a8e458825125454fa6831954f1132227430693e9284e4cb29f4d3e9116217042d485bf20c6183c30686111fda509c44f88b12a9e226444e94a70366472aa53d4a71142553c44e943b265e484c0f181df036606bc8bc88490042225c82785db27b14fa6831954f11322274307860d0c223fb4881930103ca077c0d9819d114250eca139057108a4cb46c593e9101222cc87e889f0b4a48ec01488a7217e22aa9f4c80d27d138364508e1327c61b2c74e4e139142384c7069224a0c716cc45885af1136418c7e3932122e5418e2d988b10c1e18448318263204a0994453943b2225418e0ef81e303ca16bc44d85b10b3e227c2d988b10c1e18347f6924520c641949f39301005200844538897205e06dc0dc81a31132228425c83fb077e4214a0e5225a2764892a95cef5274550ee91f943aa05f18447f6902f04c64094a95502f83ca48fc44c91372a194196832902eaa5748fc44c901d11554d1e2e688a0a8cb2274a32878729e64d1c45050858a46175c8424ee985223ba29b6d36d2a56062444d8185252a22c2a95d23f090a2262a4bc669292d50ae1f4942aa9bb0db48a794dd0c254d1e8a685cf21e142ae29f90aa9bb3226ca41915ca207440c0a9954f113237649a3853711554d1e822932c9bb34c0444d85bf1fda440ca558dd9029e23ec0a9954f113216f42d2889f268e513ca95814b127e52fc4598fc71156227c9a3889b04c61b5481588a9050e09f4141909f21764fc43bf94a901a602441df83bd077221249238ee31f4e225c85485f910b24b040118ff90f7e229c26b93faa68f098c15488ab012640ac0358071268e22a26ecd10311f63762a5fc361297d37668819301247e22646ec913506c222ac3bf932d297e226a89ad103247e22646ec952b226a229c455877f265a474444d552daa5a4484a059199266e52426ecc537115544d689a8537115544d645991350efe22aa89ad103295648fc44c9039115208c412e952b1fda4c0428d932d1dca0efc89a889b112e37642de85bf2a7a037c0f891db1bc6034c74f8ddd0c2952fe7f685a50b7e52fa83dc77f26594a9e0d481b3254d54ae44488aaa207440c44488aaa207440c4554f4d8f063d32881d1032a563fb4980877f20f622cca5b921323c2240ca5e81b30c123e447e58f5b239a227c74093729f9748fc44c88090da62112a5ed3012a563fb4881907b116652dc909890311421dfc29b8263297a20242df85a91f96226c44f82ed27660c8c9bd90e305ae3dc48ca54bda60254ac7f6910320f622cca5b92131206228429b90d327fe53aaa5bcfed296d41ee8818fed260241eca5e90a1296f16cc2cf94bea14341ec29b952b1fda4c0490990b929d541ee91f889920f61dfc29b91032a56098c7f6930101a64284909819d0366478445094b71ede4ce46c584f508a6547c73e8e6726bd42867f685af0b6215a42ad856f275a226c8508896a97b41ec3bf91032a563fb4a5e937527d615bc6e981a911414fae91f88990efe14dc98092130352478485c88a1296e18546e9844d27d639f43c79046a6eb48fc3698898a97b48fc44c877f0a6e54ac7f69301297a15bc9ba5103aa5641ec7f69301229e0d841b68367220622cc45588990a6e1dfca5e85af0ad215bc44d902b0a3642746f484590c2a2164454950b219152f690991e1120642e4a5b88a1297a1852a95c05900be225c7778899077e4f72832c169011d41ee8c7907b06c20db445981a5114217b4a75507ba0f64c040d288a121a64ffc0d791959156222491f8899231e465283dc1bd101241ec84e88aaa0f748fc3698898a6e320840d993f4a83f12b4a0f5421a8424dc444f908711354c06170923f11324f9c45586d321394dd63bf91c89ee342a47b8514d8f0e0f1428f4e499c92393443854eba47e22644459194aa9318544a38612a15722243095377a6ee4d8444d85a50a7e42ac44c954926e6121486685f10bce17cc450819f11361dfc77993e7276e53ac256819d113953ae3bf86d3113648449f88def260640ea6fcd3dd1bf247929b9c89b0a7e1694855889926e653ac2f388a12a92067444c889b0a7e169444e83f3229a12b49ba5373a6c2226c13188b321562264aa493770b4a14fc7d39503011a3bbc9b99301113a4534256907aa603226c1319503260a4c049fc915aa6e7098c7d385a50a7e540c0468eef126e4dcc9db951f20ca229ca9582e72946366445482312a71552644d85a50a7e1214309514d913a12dc8a653779136169429f914f26ee) (q (ReplayFast.packedGroup 6 0x1d6c8c0d333230152563ac9495114d421e33588a6aac312b425c889b112e0b2cab04e0d9c1a22627fed1771ff94f26a1693c89f7b1b4c42251e3a47e226436991e29ecb3e9c1d74f1f9152225c0ff8f1e9dd33ba445951efa3de225a99bc1a91139413682688b09e971ab47a550e5a1ca226a9e4d177279154667799518a9e753cc44e4f839c9a3e0a6fcd23f1bf14f7691f93dca85b16a481250bd929240927f0c5bf20493e8e7e38fa321af06440ca90d6aa5722c413291609fab034c8b8533d9de6121481a4e4d83164db2a61d4c3114d48ae369922aa16b3acc85a522ba47e2262a4acfc70eb65252710d1fd1c4248a26cdd4a91da610b40464fed9e763fb2a14cfed1e7706540c28f3a9fdb06547f6536f87e64dbc44c4fed9fda06440c2817b1136227444f94291b3612b49154d9b9162220444d875b20e2366c726933d1d4222742a0854511423f540d188449d431dcc7505079a482214470890789d431de475051fb913647ec49a92109ffb48347f85507aa0e3ff2aa6c8891155388e3c28e22a2ef14dc4554dfd911637f2a21c89d11360084a2180e70122034ca799213114245dcaa6520d8b824092a4fd43b1116212491f9025293e225c9d3904f241a14dc455520d913a186c30985d32845527e44d8021111622c474090252876546c9f38849293e229c9e7826529ba483449388b3115614dca95549f9136222c4588e81204a22c4a1d951b27ce48fc44c888b115614dc82c90350cd6527c38591731fc242f4a169174a39320248124ef38b6640926cdc8b10b56366a812c8ab204a48fc44c88890efe3bcc8e48c2d114e48fc44c9337113a40947b288890a6e3ef4631877f1abe16bc570889b0b6228cc2cf8b7f113e2d8c53290630ace15ac2909087090a4fd4a7591e52106545474c90a91c623f9a843c77f0a360ef41dc87cd17be421caa1938d24d63f7c5688ae9161255445ba900f1622464c5b88fd323423b2489391a51d8649949d68d5111624fdc459908d2a8246dc77187950f1e3a9471591191b8e2ea479a8c251606405476a8c3f2ab650cca0891ad16da308480d912d187644bc8dc8c5b237a55748d591b31d82402ca9651c9a39248fc44c902511121dfc77951c99eca14dc99b889d247e2264812877f275a225c44485af113622c416582652392167c44f906327ee22cca7595611fc13ef67de8567207147264589337113a09942d7889b05963d9429b923f113240943bf93ad112e22242cf9063090a50ec9fa91c929d65584841856721521c3c7d58520a3df07ec03091ee9c7b38f445085ed1042384aa96cc572a594fde131836127ed3d968129337113a16bc44d859f113e48fc44c8485111650ec7b288a1211622ac9a488b3213a22c41768fed27ce15ac3e793f7241a0d84990909aa6932284812943b111648fc44c8485266e227483185ed269220846c594b70ad61f3c70687a90f661b7c7248714a117422c4554f6591564cdc44e859f113e4094a1d88b11fda422c7b290fd11660bb490693e7213943f6812943b21fa4f9c84e50fda1fa4bac2f68f6521161814a1d888b266e22742d7889b0b62167c44f923f113222c47f6920d253e49148a79083103a21749d582af2a4a45c4453866b211a447c7d08779107a459c0108f3d20d94eae7b2908b25d642a4a1d888b247e22642429337113a16bc44d859f113e22c47f6870f2756500c33488a7115200a483f8e0720863bbc6dd815f03de49047f98f7724a5453e812923f27ea226287ed23f25d6409444c885927e93d9699b889d0b5e226c4588fc7264245ca845d43b247e22642429337113a22c4132908b114d4bae83194eb287648fc44c8485266e2274975856b0a264802975d0252876222c28a8844a04b0d04812509ba1364f8aa5bc5ed10fa1852812d337113a16bc44d88b11fda40941b3944f1f8e4c848b95025a04a4cdc44e85af113622c47f694b7248a3f1c9909172a96f52dc4599337113a16bc44d955f20c648fc44c8485116222ac29b8615204a4bac165943b0efe4e9c44b95611eca1c3a975c899090a229c455853728761dfc975908ca04b48fc44c88b104c64092a5bd337113a16bc44d859f113e48fc44c88b11fda557c1ad94b721f940964558265204a40744535337a8764cdc8a788b1220648fc44c84852602418c7f6932f115614dcaa48615113e42a485c88b306b60bb49fa909d0efe420c2b790bd114e09949068fc7059645bc87182bf058a44fc44d8e951c6622a473b94ab1fce16f482793cc9fcf385c73285d31fcd4f3645488a721064f34459889f1132225c7e093b503e2008c290851b22fa3a7c7fb80910b9e3eac772921b282637146d8806f00da2284a1e8de323e204d47208dc924a60a6c6c7829f053a49d493d92711e2a3c640548e0f1c9641e273bd4f31142174c82792031dca4f0285ec8ab217a39dc769920ca173226424288ab0a6e42e42b792a7213942e68318485115614dc30a90b9265e3fb490992a711f652ac9fa909d0efe4e8c42e88592a2a146ca1e90e3114e0efc76992fea27f22ac334913ea66f557c7f688b126024cdc2de889b0862169c44f85b1220648fc44c90fd1166463ca0a86050bda4c84450924501124a84a795337a47e22642429063266e22ac44985372a9137f691f941511314cde44588b1220648fc44c8485113e) (ReplayFast.packedGroup 6 0x48ec9908fb29dcf39a4906847f1fda1f144588ee71e0253747fe917727ce22ac3bf942911364fe472254299cd2483423f8fed0f8a22c4a6e8ffd115650a49f38df527f245ca780d23f1cd23c0423f936f1ffa45dc7f687c511621f3c72091af241a50f46fe8ee11bf24f7470d8e011e7610cc1df85191f4e225ca4f88ab073a535471b942a9dcf39a491f8f0108fe4dbc7fe91771fda1f143e78e41235e4834773943d1bfa3b846fc8e1b1c6a3cec21988ab0efe1484a4f8e3122a93b9e7738f0111561dfc42486d31cd13b9e91f8e69241a11fc7f6936f1ffa45dc3e68e41107a20fc29092410b9a22840ce910127f238a27f6d43b1e0242744554e419cd2483423f91770c3546be734920d08fe46bc8bb861a9c1b48fc45093e3107e38328d7ce691da63c047fe91af1142390435688b09c8339a42f688b30bce227c9ff943f02fa0d8ca4e8fbca35f39a47fe91771da63c049b7920d11561dfc8d787c51c8222c47f68ee70d32478ca2588a71cca3a7470894cd033a4402a66c8ab2ac253348a390c09fdb39a43e288b108fe22ac7fe8ed3241a53747f6951f27f245ca8d7ce691e0222ac3bf8fbc9e0339a478081e51ff93c067348f01095a46bc45081a31ff946be734889b235e48ac78094ab2a3222c4906932b08fe12e49e48897113e00847dc923d1f8e441475e8f870d5a39a491f917711624dbc906847f20e248e495587cb0fca145c96f51afaa3222c4455920d114e1f148d7522b9cd207747fe4f01a2ee39a49069519116222ac7f881b71e021d043a6877f2572068c4504f0191561dfc734923f241a11fca8c88b126de3c043e2922b0d4a1a7483c8582a2674ccc87155199cd23ff4a8c81a311415466734847f115654642f3889f27fe44cc8bb94991136065c906932b036641d425c941f0976129c44b8fc7264200848728fa1255241ba83ac5e727fe226c0cb936f241a44048fe9075010a5272a4cce6911564dbc906847f293214fc0db81950c3644cc256908920564edc454900907560e842178fa7114e225c1328ef723f6410c45085e727fe500444f8323058a06cc734853f26de483423f9101205a4d1478750439cd211fc45581a329313bde73488a703e20b2c77b904328061b4c38550099cd24dbc84484ad22660654906847f222a13bc8048f4b086540269b7920d11ce164444f80ff20114cae734853903be3fc28f0c3690d4e22c2a9fc89b20c6077c79c904d2a7d3f56734819104c63f5279cc8b1112241c2909c18726d93d6e9808f5a9ec74c041914e69a47e2262816c5b9096e40b2735c8b11cd639a43e48f62a857438c77a4f03a7f2098c1b6923f1132456c7e3951f248a0d047de5319a6323e54781554f9142553c44c889d22764f8ca158eef104e484c79c91e1265554fe7d188a6a90b1f14aa78899113a39349f3917728764cbca4294f3265a1dfc455548592b222843e29485287654fc45494350efe22aaa1ac89d2a9e226499791772766212499685d32406542ca1a88a6a7671854831861aa90b1f14aa78899113a210c99788412a7e22a472687c312b24f9c0d981a906760d0c4509177254e52143098615265a22cc44f8801100a42a42f493b328c63ad4901904f1dca3634a858897114e0084ab391ef24a24e449e54eb59166553c44c889d265a22a489d85cd1d6a147c9ec8ee5077a3634a858897114e008481e956723de50c49288e9b2806373aa9fc8ab0f8a25649f3953f20b21df491f88990dae1f1444e8e4d12b24f9c831942d22ee4cb41e2932f0c2a453490194f3268d50b691f8899100a525ca16889f1fc2418c3be86d70f8a22744ac93e7034a06f445090f123223bbca218897209e174c8bb8614a88722740708e4d0042049ca219212a32348fc44c86d712b249042e991770c2941669f389590f8a54fc44e9059034a06bc45094852322227a82cd23f11321b5c44e8e4d22ee40cc82c932f03665192a9fd23f11322274726920d29de3bbca9f8ffd22ee41649769464aa7f227490681af2a7d464691f889923224c448bc5191a32200a4aac92c6a32348fc44c94970efa1f1444e895922f2464485485ed0ba6173445990f106ba385c7ee91771dd2184c8a6949521e5385e0699032a32325648bb861aa2f348fc44c86d7078a480aa21d44311d245e2750cea1232141ee91f8899295641ec70b505ba41a416c74c90e89b1b553c44c889d1dca0efc44b805f00423632a4bc893292d3f9e77788b305da06bc8bb81b11132067445081b303ca078c83181730c3650fc2f485eb1fce52ac2b992130272512c84188250b9e414c8a6851f27b222a4772845f112e211472391c1216a3c346fe943d1c6a3eec9c8903b07d247bc12d802111364c1426a8f7a9fcf148428d85cf08be212294cc77f110248ac4224f1f910e50f27b2cf651e3e4a641d94f4d9e9a22aa6fac75b290622c274cc75b11623b4c74c4edd8a9a3b72903c89b22aa22dc9038df5086541de02c9077265d3c36769936b22d1385e44d92f322ad4c0e91f8899090a50ec444889b20c64edc8ae9303084e455470b91e2a3b753548ed4e298a424304a668e28a10f099484354d59da63a6271bce3729a945c691f889922e23b4c74c4f0f9e1e3c3445993ff10fa186aa8ac8ab0ee6434474a95149d3348fc44c826504c6407445355158da621228f2c8ab1136))) (q (q (ReplayFast.packedGroup 6 0x6a402f88a10bda4ffc2f390d31dd2227c819888f29523f54a9e934d114e3acc7a688a89ec7552c9a090a903660d9caa6826322064c040d488a122ee17b49ff85e71ec6434c774889f1f8e48147d388ab206652a47ea8fdca68345dc88190cd11555536aa688ab268222cc1b091772206552c980877f2ac2438ca338f5b113e54dc90690ccaac3098c7fe956122ee440ca81877f1f06225c7118f9922b23a1c73f9333287e524ca76948510354cce3bf934111660d847408f5aa68355841318ffd22ee440ca818f83112e3e64455877f275a4cb4aa5930126822084450949329e54d06455956122ee098c7fe91032a063e0c44b8e231f32552c3bf93f506ce50ec428951f268155869fb954d22ee440ca1f8612a5e714e40ef8612a22b226c8bb91152a064bca843c7ab0cd6229c77a908720ae558499954cfa99e1f144584e698eb222aaa85cf99112e017c073950aa99f4e9ca67856f1cd2426c0c391770f8a22ac3bf8f02a74f533c2bb93a7279e49029d3d3cf299e15bc734909b03661f343e787c5299e4e9c44b8577240241142b78e692136061c2b193e7033a054c450923f1ece3dec29c85112896362c84185d320a6227c9178f952632008444d50539166414c8e786e11da61c427bdce6911423dec2ba94272896176c2905045a99e15bc734909b29b60d8c82288b3279e362c0ce88a09ef7533c2b78e69035e426e8bb86129cd3221c4555515aa2a39a278fcf1f1cd14cf699e8e689c47388c7344fbd9f7a39a27f5cfeb1cd1407680e8e68a9c33fac73453f5a7ea39a2a25d44b1cd143368668e68aa17542c73453e3a89639a291fd23f27c54cb69968e68a75b4eb47344ffba47e3fea8a0d1411cd1413e91f904eaa6f3fac7344d9b877a39a2920d23f24814cae1e28e689e931b5c73453cf8da639a27ccc3bf1cd1511e22f8e68a87f1214734538988aa39a27eac47f1cd14dbe1fd8e68a40748fc9015201a47e48029fbce6927ee3bbc36981af113a4dbc1f683ff07f6225c7ea9389287e0d8c0f088ab1166511c7cc8ed3210e1c4aa1fce6927ee06bc44e943f27ce06dc3e28193279e229c455866b27123f547a483ff07da1b4c777932b1b3654dc9fa532b9cd2064c0d7889d27ee3f54a1f88ab27ce1f149e788a7265653829c4c887115550fe73481b71156221c3bf8fbca7ef4fdc0cf88a0a2c3221c0f5860b20ae53548b053f7a7ee06bc44e53f7915606dc9fb943f1cd21b4c44388b31b1617b40cf9388a87f39a4a1f88ab27ee1214734923f06c61f3c3e293e7110e1b4c84d866b264254ac453543f9cd206dc45588870efe3ef29fbce6927ee06dc369943f2a354fde0cf93f7035e22729fbc8a127ee418c7bd826327ce22ac0c987c52802098c1b68193226e4c84a4e8f8d27ce1f14a04889f11421504a8f80d3221e52d47278e59083a51048f554b5a47e39a444386d327ce0db4a5a932122961f343e7819304c645a47c69409113e547c06988a122763834a248e9d200a493ca83848308f61c1441e8dfb1e0649347178f81246637dc20b88b7288238e4a6153f79cd2098c450836d1156064c0d78889113a1f3ca4e93f71f1a22cc7db8e3d1f313dee45588891ef54cae2428e68a74f48fc9d34ef5a10e3bd2aa5c18d26d93b967348ee5078a552a906c5e7033a22827fece691ffa3dee7348f7b1da648349958fed113a11fc90988ab0a7e186c35688b1260250040ce88a09ef739a47fe8fed113a3dec9808f2e9ef739a491f8f2f1ef652ac7f6889d2426483494c932b08fe22ac29f861b2876416c1b681b31bb2067421388a124821dfc2e98848a0b739a47f6889d241a3cbc82d847f265622ac29f861b282e3dec90994d520f6229ca1d94ab253250f46fe949725c6386c4548df9240e45543d8915c9bf339a46fc930307e23f049f854178bd206744505303877239a2903ce69115637f43378e1b241a11fc903930307ea0fa4a0b505b9cd23cbc7bd94ab1fda2274909920d25324cac23f81eb115614fc82d861b27e21dfc1dc85211c6222ac0f580d326053cbe4588f7b2956483494c932b1fda2274455853f0eb63cbc838877f0f8246027bdce691ef64f7477291e308fe4b549e48fed241a4cac45893c10866398c3e190710eb622aa9e0d23f113a0e841d58897114e017c9e094ef11513dee734847f25aa4f2445886d31fda2274909920d26560fd40ce88a11ef606bc9768f6722ee553c72992390e921d54a454f7b9162483499593e720e21d6c455548ba9163dec95c52d59cd21b4c96a53c99cd21b4c23f93c91fce4b5696a943ca7933fb444e91e32792067445053c99cd23fb444e920d08fe45dc30d943f0ba606cca254fe79cd23fb444e9301242611fc77783f507d253cc7cc88a11fce4f2444f5299a53222c4a118dfd264239a47fe8fed1156227445893011c9a53540f29244a84739a47f6889d11624c04726932b241a11fc13188ab0a7e42ac30d940128454a66734847f25325214734932b115614fc7f6889d241a06bc7f852999cd23fb444e8ffd03664a64455532b9cd211fc44d932b11625144a428e692a1a39a47f6889d03663ff2a28ce691fda22740d78ffca65748fc7348fed113a226c906932b0da645dca13945120ae51fc44b4fed9cd23fb43e288b1241a4cac8bb8ffd1dce52ac25c84ad112e226ca1380210326) (ReplayFast.packedGroup 5 0x442ca0f8fa31d0d533e8bb9485275a225c7f0954b299e366c44d932d2876017ca1f8e6925e6229ca3f8ee51f8e3a1e871907d1d0e42b2734d54b11621a9c7348f389b37552ca4294cf22164cac4548d9b2876542ca0c88a69b373f84a429177275a442c9958d9b095a552c45894cf115647947ff875b111e39ac9f7921524223ff431f8def1c7e3d92a42c89d2a9622c44489484a877552c458888f1155521644e954b11623f848bb94e103665214450889d2a9622c47f0917729c250ec44d9141112e4db47de93e30f8251f40f1936b2555521644e8fe122ee552c458819d29c150ee8bb889d2a9622c47f094e1287e2274aa588b1036650eca4288449fc33f8444d902522ee3bcc44e932d217a418c9e7943f29d64dbc83b9485266e47f4450536fa79e50fca42951aa3fb4f3c45593c50efe229c42885d32406413c77250d1a2ee50fc9d94e81aa962274256941f1d02226a8e4d177239206dcaa5889d1de6222ca1f8612a7534ea486851c9aa96227445588890efe53548e491fd0f8a1f349b788a727ce22ac8bb954b113a3bcca1f933d29b606549d7952b2a3e44ca9b7d54b113a47248fe87cd0f8a4f9c8bb8ef326de22ac3bf85211112225c846915126ce0084722901d267a421c8f0917522e539160cb83671c8a4c84a2751c9aa9622748bb88ab11121dfc8e484ad1136065c82b941ea3fb552c44e8ef322ee22ac444877f23fa146ca23938910a2426c9f981a311414dbe44e936f275a12e442091fca393552c44e8ef3287e222c979554ba2ee22acaa58893287e079430991c9206a0d6c95388b2a06b4f3c84e554ba79e552c81a9083290650fc455889327664c049ff920b06464c249ae53ffa7fe06a445050359156224c841943f0efe415c44d8fe1036640d2841d483287e22ac44993b32152552c98093f5279e1dfca6a9083265e4274a8f917321a219ac42c8e95114e22cc9d38323057e0b148b487c1100e3c7c873906f05ae4aca9d3c8b329064f3c84e93a70efe50fc44993b326020bb49ff889f11424ddc99694f2a907520c8bb93411ec6553444d954b04c6440c98088ab1112434c3bf8ffd2a06225c04691db1f4e229c83d91570ebe445484684a10962458c98294f31d161bf475088a0a907553444d9103290652a406990ab1155520e455954d113614fc8819483116606940d795631141520e9a082632a963d8c45588891ffa02347d3954d113614fc881930106c2520ca8a9361113e06bca9b91cca683017c44b954d1136440c455853f1112434c0d79340a1a71dfc8a05341a87e184a7b1d17711563d8c9a090a903660d9caa6889b04c6440c98084af112e)) (q (ReplayFast.packedGroup 4 0x3bcc85454a5a94a22749018f4926795296a5290d1287e06f49fa93cf0ba64cac82788a91f824f144534fe1835e06dc44e92038f8a42727a4c1b729094cae9958f49240542769e7909d115542a6a1f8612a90b52143bf88aaa90b222c8bb9485215250fc7f092f3299e12b444d91231d021f1445854cf91563f848bb948521521f34a6793ad112e3ff48808e2923ca415c3e288b0a0af19ac453802320ae3bd28f2d177290a4eb444b88ab21521f347f094cf1ffa4404714866b114e008c29091e5275222c47e38ef49ffb45dc29088ab1ffa3f84a1f8613290a42a43e693e7275a225c7779161113647949d491d111624edc86b88a703d647628b0c8ab22ee50fc30990d127ce448c3e288b122c245c2854d4852152226c8859177299e3f842568f09288e4e24a8d955f116222447f593b327da068c450555faabe3ef2854d0a929c23f8445888ab0d4e4132854c88b1f795386a70888b1f7b47247de54e1916245dca4293ad112e229c01394cf1fc250fca70889121a24bcc85491231dca3bbc02980611f2e48a49cc8e211cea3b7491d88ab1f8e438ca9f907d22b6410437b8ffb0b1a22cc75b934a9dcb229c8bb88b1112243447f08fbd29c2533c77294ab27da068c4504ee5915645dca1f88b11122448c7f092f329c252149d68ee50a36) (ReplayFast.packedGroup 2 0x4459177290a3bcc44e9025034a52944505177915645dca4290a927ee3f8445853f7a15252149fb909d113614fc8548f3b219a5214a6a93e72a9650040cf88a0a13b521484e81bd113a3d2499e554baa9622748e49202a94b5294455533da2ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000200000002100020000000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000200000002100020000000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000200000002100020000000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 173, 188, 193, 225, 253] 0x2000000200000002100020000000000000010000000000002000000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
