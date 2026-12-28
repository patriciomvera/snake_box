import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac738af)) (.fork (leaf 0x102a03) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x140850))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10d18f) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215429845) (leaf 0xeadce252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f23c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12e8ac)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x103163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846c8d1)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c738c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1131a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x109159) (leaf 0x12d82a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc6d8623e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf45e1258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c177) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb4561234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x5)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xecdd2254)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10813f) (leaf 0xc4d82302)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1298a2)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1161ef)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11218d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10c17b) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12581a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c8a8)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x108177) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb355f2bc)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023e460881)) (.fork (leaf 0x11518f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101ef)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb2362)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da39471865)) (.fork (leaf 0xde1ac3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434831) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb5563234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12789e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11f88e)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768b1)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1288a0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c828)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x106a0b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023fc60881)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfadee25c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a163) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2022043f861) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb224a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b452825) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x420740c815)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12f82e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x116a2b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf4de2258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb4d62234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe95cb252)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722c454889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x16625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120810)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf3de0258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10a177) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11a804)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238460881)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12a8a4)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10413f) (leaf 0xc4581300)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0xda19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc39833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xea1942a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x102159) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x87)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea15422815) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc658523e)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf225c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xea1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0x18628c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc31833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26f43f4893f10051676435886513a916061a183368af726e428e8091048915d60818105069515ce4128829067115c640489bc8adf26c42b683d9066e0c141ac456d93620f6403e80c88ad70e7c1ce83368ad3208c4e145679046270a2b2c37b07020d2a2b1ce5f1cdd11de23b8cba8ac311dc65c455f88ee32da2aec4771969156e23b8cb287530ea45e7455987522f322abc3a9179515561d48bc88aa70ea45e3415f82be2f022a7c15f177d15360af8bbc8a97057c5dd454782be2ee20b0c161174515160b08ba08a8705845cf453f82c22e72298c161173514be22f8b408a5b117c59f452b88be2cf2292c45f1675148e2098b1e8847108c587450d88462c3221ac435160111ce21a8afe881f2bc4239840f15c514262398ade89c726bc3de44df935e193a26dc9af0b3d135e4d7859c899b26ac2c0414193520502265c86d13850c5618a87a51389131e3db88d4896320cc4e144a3936e1b4452b86ce893326c402080c8892b18ec36744918daa18ac34d448b8c1e18444ea4485938a1e8c47388bc89071e8c47387cc81fb03f44d9447d999a333c23cc7bb138111de65780011961119e0e889b6886f26e416a82d9136e1914390441b928224fc4db80511379105e03e8072882322bc458833880630d64018836087a317344e04161972e0e245cc415f976a2edc0aec15d0c8e19244dc8161138d05764db815d02be26e432589c6875f2e945068ba6875b2f445e9818b8316065c4da866b136d0ea65e1838d178903a65b580d716d9002e0058b7d16d62db41d4800b08b2117c5be80e916622d045a9800b16fe2d6c5b243a9968a28145a340e996da2dac59389fd1651002e23b80e908be2d0c22c8b35086e2c942118b15075e0eb41e88411082e0ea40058e6d1cd62a92005c00b15650ea61d48ac0882f105c565441188222b621e8c3d115d10eb61d68af8875f106c58340e988be11642098423086a2d5c5ac8b45168e2d045988b33164e2ca45908b0f160203a420783af15c22b8c56e8ad103622b3a074caf115d62bb4074846688ef2d6c5b4447388e62b341c28ace88e70ebc56844678bea26ca22fcb3707162ce222cc413086e2c8a209c45908be104c20783af15e62bd45768ae115c62b7456881ab159d117e21a8b0288b3108c5884437886e10d420d8b04886f108c589443595f6000c57e442396120e1c585441b875a104c57b43ad87a20eb457343d188220f4456b4411882e10445644417882e106c7358e691545106e0058ab0882f0ea455f4413875a103c57243ad87a20eb456a43d188220f4456344118822104c7348e671541104e0058aae88230ea455e440f875a0ebc56943ad87a20eb456243d187a2103c7338e65153d103e0058aac87a30ea455d43af875a2b0c1d783d11cc6398454d43d180162aa21d7c3a9156d0eb61d683af1cca398c54e43af80162aaa1d6cab9075326b455a400b93522a9a004c00914a2002a1d3c009149e002a1ccc009149a002a1c8c0091496002a1c7c0091486002a003c0091462002a002c00513ca001a1c6c00513c6001a1c5c00513c2001a001c00513be001a000c00113ba000a1c4c00113b6000a1c3c00113b2000a1c2c00113ae000a1b7c9af135627421a5c9ad1352273a19cc9ab135e273219bc9a9135a272a19ac00b13460022199c99f00150cc64cc800a865f265c005432d931e002a195c98d00150ca64af800a864f2574005432592b6002a191c89100150c5e447800a85fb223400542fb8f96001a17cc7c9000d0bde3e3800685eb1f1400342f38f86001a178c7c1000d0bbe3cf800285d71e7400542e98f36002a173c65f000d0b9632e800685c7196c00342e18cb2001a16fc657000d0b2e32a8006858b186c00142c38c32000a15ec5d7000d09de2ea800684eb174c003426b8ba2001a130c5b7000d09762da8006848f16cc00342418b62001a11ec5af000d08a62d68006840716ac00341f58b52001a0f5c5a7000d07a62ba8002837315cc00141b78ae2000a0d8c56f000506ae2b680028353001c2b58004834f001c2b48004834b001c2b380048347001c2b280048343001c2b180048337001c2b08004830b000c2af800082ef000c2ad800082eb000c2ac800082e7000c2ab800082e3000c2aa800082df00242a9800a82db153c004416b8a5a00220b4c52b0011059e19c800482cb0cdc0024163866a00120a4c33300090516198800482870cbc0024125865a0012091c32b000904861948004823f0c9c002411d85fa000207ac2fb000103ce17b800081e30bc400440ef82ea0012076c173000903ae0b8800481cf05bc00240db82da0012056c16b000902ae0b280048153058c00240a7824a0002052c1230001028e08f800081430474000409f815a001204ec0ab0009026e054800480e3029c002406f814a0012036c0a3000901ae050800480cf027c0024065813a0012031c09b00090186038800080bf01bc000405d80da000202dc0670009016603280048087018c002403180c20012016c05d000900ae02d800480530164002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x205e1a38349066d20564db819102aa119a3e9cc070db630221fcc3f9066d03fe07f89b28aef0e143e985930aed12564db86d50929204e42d885d13a9204648a8a8912191e763ce8aee8a5714ac5ba41ff83fe38ca404c1ff1c6120062958b768113022458d41d183a22caa370c1e70dc226da3fec9351229016e01e805b06b51b2636489b68feb383470787e90986271a119c22f141e08ca256c4bf095a274a3f4ce0d1286383a3f3cd210706348a3f0cc570e6a31623eacd71109235ca3e5c87913651f261ac814306b51f1e36f81f906de00141a547c5992a0b4c64947c398ca319c62b8c59189628bc62147c19a422064691471f8e3e26e225ec9b1019227fc06344b7897a26f44a784b7138d1efe0ad84448f7b0d844f4835c8b33014c2cc89b28f77248c3c241d983b226da3d5c9c50622143c213442b938a0c34227842a8f4b26c406889e901991e7e4e2831109fa109a3cac18905520a722f6c4bb02fe121a16cc66f0cee0ce2169c2d305b226e43ca89b28a470abc14b447d855e0a5c22fc21d04360cda22cc5cb0bf511064db86450d8d104e0c48296875f0f1442489be86eb0dd44de43a98d0e1a2419c4161938a0fd4247842682bf11044e3413f870a15da09ec6830cf60ce2074c13d027e26d206ac9b90c7a1cbc39140c393862a3c431400b875e1e7c1d4815f08462ecc0b0852308fa002c209845908be2e4c5c08b95168a2d6c06a8b4517022c5c06189b081ab2c7c59980e9168e2d145c18b81164e2ca406a85ed136503a65a08b2f167e2d545b280e916f111f623e8b4f16b62d8a291cb5b0a462d945bd800b17291e7e1d68bdc875f2fc45f7879f17be0ebc5f0479f88462ebc2a785590a8b0eb45ed44238a8a1e7c2958b7b0846148c5b3479f972214ac5ba8b6b16da2e3c5c18a07170114ae2118b5b16c510d62078b4a8847103c23e8b50881f14ac3cf87a5084610d43ce840e8f4b022458e479f83a22cb23cec79f0f3a26cc575859915d91e7e4de879f0f3a26cc576859715d51e7e4db8aed00ae2baa3cecaeb00a62bb23cdcca1000e328a3ccccdb000a3372359c9c319d21fbc6754511938636843598d9e8a03144428089c51c0624cc7024511936a380c2558e048a03380c2538e0483ff140471781ff1c5914064e285111c5e140471645118a222722297ce4f074e3942296ce5700123962291c47d16aa14bc0e88459166111f6296847d0112148a23ec1d1165d022658b89b101122c62122c9c1048a333c666847d0642271a122c9bd199a1ee466741d5848a26e20e8cb2701262ca2055c9b703a202ac0ea479786de0e2c1a547919392258c37c89608f1718ec36647878e621cbc2d34785922a2a2c48742cb91161efa130c9b70d960b2c130836e8e8f271445e8a7f117d1d063a187410c090b2e4db86c705961b2a3a1c7430e8e169a3bac39b07260d2a3b6c9b70f1a18fc363424f849e26e23b5c90f14ea245a280c5010ed307fc4e244eb89d627223b1c9b30bc61d763c185fa8eb726d40c4849703811a5e44e889f0671141634b89b483ff259428289c883fb07f40ff833680630d8401889c5085e109c0b280e706951d66244849313a51d5e3b28769136226d401f80ca846327e41184755936a05fc4da813503be07123a9c255026a08ca3a2c575069600ec069473f82b20912198c1ff00e501563f087e70671014e02a8053136d0c5e227845106950bae18b82eb0662275239ec0b901760cda39bc40d08160cda135c9b30bfe09ac2fd47298aca0d6a38ec8b913891c6e12b834a8e2f249c4918929138a0c441ac4715810e0322384cde711d637a21f9c90d0e121c541f9890c8e2b243445689c68e1322844e246d792421f5c48746d1845a27d411846c78d8e26da360c9c508a204dc21646bf85aa1ade0bd85b28b37111c509844080ab01542cd89bc820304041b780050ae917c641d85f08d6b1f5419c45119c5a38bc2888969137d1ace43d89c08d632164429836e8d5728440eb46a5915622a419c437386e626f2345cc0d18451a0662b825b18b117d63db894d0be919d64db81db142616c2313c6270c3919ae70b83911c31197e51482968cbb0fd4277465b9bce37a447688ef06dd196608089b281fb1e343c880fc8caf0fb44e243d18cd2244a049c09307a226ca32acd431aad19466d5838f1b59192671c86488c9f2904276464d8e5226e2325c3f509cd186e30d8e428c93186c720464791ca238c4ea42ef910e2702161c2ef058518de3008a550c0518ce37d861c8c33260430c46238dae1b3a310cde708a637a2288ce2d0a2238ba30dce3d073238fa30cc6450e3d184633989148c1f085414a460b8cd224620edc1db136d18263638a6d0d911816409881513a911e623c89c68bf326d434a8a6d0d250b0e16183388bef0bd41b745f5937a201454388028be320e419c45ef924e19a44a487d11221173e3ec891086ef0ddc4de413f827e18cc4e24093812626e42e789c08bd70b5414f45d789d227222eac341067a0cda2e9c9c5084e10bc073844f069517464db815b096a119a2c0c3450b0117360ad843c8b7b26c4155807b019916ee1558209053516de1c486250cde18722dac1fb053d16ce14f8a2d053116c60ea89b68b5f1cfc2d345ad8ede1dc44ea45ab92ce25ac1d945a99362021c15580cc8b4f205c408836e8b3f) (ReplayFast.packedGroup 6 0x1bbe6188c4c8a8f151c611439b87362ffa335cbe517fd156e1cd8bf88a1b2f945fc4473848a1f146944245848a1e646894245848a11cc286855b198909161228cfc88e718cc23988bd191518ce2d288bb18e916962d188b918bd168e2a988831891154e2a9879d1865154e2a3866b1849151e20b8553181d105e1cd854717f50eb61c380130ad6105a1cdc501075a2f9a017c00f001a0e1402685d5005d01ce1c380b900fa084c03943938736206c40e83930f2d158e36e81f70f8d158633c88990712190431486328a83222c2d2453193121ea2207c9950de10f9e4ca85a285db264c377414785da051a04cc3e701310f3e2a083ce83a3103c5b881d10ac62e22280c40f0a6215845b941ff8a0207fa463c501118d22fe45f88c69297378c6fa49439bca37ca49dcde31be524de6e08dd2925737046e849299b1e155a489cd6f1b05242e6b68d82921335bc6c049059ada3602481cd431ab123fe68e8d3291f3347c69948f59a3e34d246fc54b1a0d11de63f847691bb320423b48db98aa31a246ccc5318d1235e62a8c6a91ab30ac61e400b8016306a469c00b1831103e469840f1699234e5a48b608a5b391c29645599c8a14b22a7ce471c9515167228e4a8847108c601443588463002005c423001630121f2c3e517d1108e46985450ab2153c21a84231761234e1f28bec919b0f945f5452d9c9214b230dce3b0c3507fe71581fe918f38a40ff48099c4e2022460ce25101114067008500917f37fc280455f9bfa157a328cdfb0abd15766fc855c8aaf36742ab45559b361552288cd990ca214446d246518ca236c23e2cd0f0f33091467c454b9996152a29fccc90a7d149666385248d67330c28642458ab61acc3cc8cc1048a33423ccc79919bd1ace3598cec88ef324423b4509991e1422265cc8d09951e6e64484728ab722f42ad879b190e1f1464b479b8f36329245ecc711177316c45ccc45110730bc3cecc210cd7302c2a9cbf70a8f0eb45f14531970e07421d6c563075a154c2a38ba9170a14c21d6c3ad17a9158e5b7856196922d72044cadd011114be56d80888a5b1584296852f1ca914b62968e5c8ac3158c2b0852f1ca515862968e5a8a03158470a85011c1515863358e1e8abf157c70985011c11157e3358e1c8abb157470885011c0d15763358e1a8aaf155c2888da88aaf19446da45558aaa14446d345558ca236ca2a6c54d0a22368a2a6c6511b5d152e2a5854d048a33622a6c79919cd152e3598cf48a7f14fc2a5824519ad152e3cc8ce48a7f1acc67945258a4a14fc1228cd48a7f1e6467145258d6633c2286c50d0a4a091466945258f323382286c6b319dd11de23b850d0f8a327a286c79b195914262b085090f8a3272284c79b1955132e2af84cb0f8a326a265c79b195111ce2ae84730f8a3262239c79b194d0f961f28557086a2eb42a643e5875a2f620e8c1d10aaa152c29f8baa83a30eb45eb40898a4a0744044850d08e614243ce4331808226c2177cd951b260bbc6c983db1b290bbe26589be81970bbc4d983e5137a220c4e040c9936200fc06580c906ae27cc3ba41018b9626cc04985c3020102461c380910661049e1c4819102aa049a45bc1890a451e2e4db86d50f150fc61c483f10262049a3a9c38701620244039423184aa04d411887528cbb272427e865c8c4f0e2431348a18712063c0ab81268beb17d44de4491892226d221bc2cf086d16d615585b48907001424144ef8dba07dc5c18b810c1a1f1c08889b083870a5c50d829a838326d40e08a09038513a64e484ef145a13a2057c38b015d1b2e36589b689db13b44e444e589ca2722448c4ef139110f621e89c68e4f1c9c4dc47238e4626e2392c72513711c8639089b88d9b1b344db46cf8d9e26da34ec69d13690ece1d989be911f235c4e3488d91be271a443c8d9138d21ee1cc89908f9b00143e6487191aa271a401c8dd138d152640189bc874f0e9c2a440cd819a26c22ecc38b0bb1211642289c089bf057426f4095812626b404a42ff80020bfa2dcc0030b71203640689bc9017202c4de4805900a26f2403c8071379218e43189c2884f109c4e2486b8712049a1d8c3b1137d0ed61da89be876f0edc4df43bb877626fa1f4c38f07d10ee61dc89be8cc30e343304865870e01ca063c0c71361034606889b090bb03244d8485b819626c2067c0cf136121361c2802e83af075c4db433b800a0cea217c42f1389109621289c4885310a44e2442d885a2712267c43f138d111e22389c6888b11144e344438886271a1c8c391099d074e0e989b6838f071c4da484b838226d2034c00300d106f60de89b49093070c4da41c5838a26d230ec3890c39092612489b88497092c4dc424d849a26e21b8c3711379211e45e89c4907b22fc4e246998d3226d2349c69313691a6e34d89b48d2b1a544da483991822712415c3a713350de61bc89bc8c0725844e4400980122682300c8b7138903ee07d89b281f303e44d944e789ce27222ffc601136517ee2fd89b28bfb180c4d945518bfa26ca2a1c5ff1365116e004855088ab115422d89d28a5726d433489270d3110d62a1852b17162e345c18b8116b626c408589b316d62dc45af8435104b2d145a388018bca270a295c52b16d620044d88b5b16be10d45a280b7168d20860fd881f859e0a8240ccd710d6235ca0dfc1bf1369))) (q (q (ReplayFast.packedGroup 6 0x14bc2af46518a5e194249bc7f5126d24ae3fa892a8aab0bbc2aa455785de36442ab4b178fea36f258ac7f51b7d2c4e0ac886a96230b3c2da4b0f831e064c19b4b0d82b60932585c19d033e0cda584c68118c92c1e3f189bc960b033c4f380cc960705141a54a63936a1a74531850492c326d401f82bb12c12c0601a885c95ff00d44cc4afd937a16544a6854895f7315c1398c5895f30e0401d835e95ef25044e34af58556070a579c1830a452bc60ca8aef859a0a72576c2cf016a0a6a575c0890fd2105c34585470fa62fd2574c37d06fe274a4fac9b110b627d406745798b0e15e409f4ae582762b9238ac9b1007e0f6438a4ae7936e0b340ad81d895cb00fc25281c895c726f43f38d2e95bb186c460864915b91b4627f82090da129de3908a770e3d2b864758463138d17962f280d095bf12ec26487d915b7248448b48d3810e26c2005c7e911a62b7c5f989ed15b6002a56fc435001527b65398bde8feb36dc2048db88fd32e940748ba68a5f1fd44de87e9138e383c4f68ab081130224198852e95bb39342964adb87ca108a032c06500c6033256cc18915af12cc2434ad58bc2163c4564ad3936202ec157803310b92b463e98be09573061c55c43a587560e9442e48fd91fa23ec1b744c5898a12d44884acf832a065c48746bf816a1afa566c339027a2b2e2f0858f027d2b2626284b5122d2b1e5c1810b17010bce1798802958b26cc561c5dd0bc20ce217cc2f905e22112502ca05136d14ae4da86d90cd214aa560c3390d4a190c2db49dd93ba26e255fc04d15712af64a48548957720cc4e44ab98066213255bc203048e15420d8c1b1035617ea55ac5ff03ea17ea559c4b5090d2ac64a489b6955f249c3054aad8f6e23822fcc9b5126218c42fc4aab894e2712554c30915492a9e4de89490b2a1522552c31d05fd2a8e01b884c8c1318244db42f385e621c2550c2af03120a62251c9b70daa18e42514a9f811a01d2508c2cd14212a7636a836e9537301c0f88c08951f315c39c8c5895171f4c5fa850c9513128428583a683a32d6c0e84a8781062572542c52f00820222541cd2b150333fc68a4a7f980e1b9c6044a7d9bce23f46f44a79819a00b442e4a73980e079c60449f993f226f2537c9b70c76200c17286ce82bf271c0af8a39088929b64da862b0dce1a6a535cdc91bb5298639d836e946328c44db4a5f940e1a62514c9b7088219145144a5b980e1b7c6044a59985a30d2171c9b7137218e436782e30c99295e4db89b90c721c9c17186ce94a30b5414c461f85b2187a527cc570e76316216fc72505be1c7a526c927121d292e26289b6856b0b2416b89e884270ad415789b5124e1242108c21104260cda103c205040e0cda522c08f015d15c64de8807150215c2521cc070dba3022520c04503a527a622689e8946f0acc15389d28c3f187c30e4a318c8a25042208a2984061b3a50ec72d1439289e2ca89b2937726e439789ba822f2e0c5c08111022e0d2a512c61d0671287639989d4943335a46be407580ea2192509ccbd062632fa508c19505290c7e18f82fe847b08f40f585508d2726d450386928c1f0b3c30742418d2a090434d4a0f85b2243a506c57f124e1b64295c52b140f29842824a05928211024fecdcd1bbe37ba4fcc7b7127e20324f9c3af069527b670684c51c1d27a622589d293cb08a412e85508d7f0abc35f49e38e620dba4f0c9270cd2250448846638cc6199c19c49df986a312a349c6930d320ad40c585b28beb16542fa49dd8e62170c39249db936622044d985cb0b2a17ea4ecc29514320a6a173c9b90c721cbc39342e185ce0b8439349d7938a2484449899293a3272410489cf8a06139a4e6c2a7058e0a6a3b4c9b90c8a172c4c0871e8a27144c3b44993938a262c4c9498d931a26e218ac7650ce21d7a189c315062626fa25bc4b7097615224e5c497007e0d624ddc63d0e4d26be48d8916935b1d944d4c6650ebd269e4da884b1416071a4d2c9b50f92257442549a38126037c2fd4119823604644e949a1936e2534220467d8cfa19e419c48b3859a0a82130c549100e0bc413046718ce219b419c48ad8afa04fa0fec33703fa2672204c8b31392102445689c6933f055c435499d825e05e4435499b8cfe2524486499986b628d41af499784ea09dc2ff49958cda189a4c9c9c5107220f43d1862f06dd0bde41e82f70e392646433886f0c8d225e44b88990671263e3b286730ebd26362df87310c9a29ac392498b91ce23a41b746ab936e1aac2d843f98ce6248c48c43f787ee0fe238ac9b105761c52212c9c50276129418887ab148a10924c4c9c90a06083c27549778ebe08543bf89b892e7086410b833692d70c2417f4969860e0cdc09883fd042e259e0aa886a92cb101c202833692c326d4252813b12bf06f450b81be92bb077c0f1834a92b7021c1d94957862212941ac4955859a0abc0bd82a08b37166c4e347bb8ce61eea452c9b5057604bc0df4059936a1f241ad81bf00b204a41a548a3806a0664426486d9146229419c43db90da0f6c4df40d1936203444fb885a929f26c408888bd8106033245dcdc71bb922e66e38dd88a9b36ec6cb854c911735d46c348839a96359a3e3cd4b1ac11f166938d3a8f5333ec688479b99f6345a359c79b0d651e7662e8c728f33317463c47978aa6311a378cc31188d) (ReplayFast.packedGroup 6 0x19144a088709713106c2334b5d810e08aa220c9b70f1a110259bc833138528be62b826f18b1283e14b8a030539236e4918a0e91af236c46b8c5718b2313c6218a2f18812c563f6890e958b0aac10482a094970854576482593662dac41281d0926f2e8c4e2492b8fb22e222abc557126d14962ab892a8997132c2924435886a3052509c423182d24de58a89368a972c546e7453f8a7e284c2a58d08930f14fc68249518a7e340a264c4c3138e250426489b68a3f27044c3851f1371130e26189bd12a2292a160c2c1136125de5af89c2817b03ec05e829905aa2b12380c7010ce61d944bb4ae58d2e2ec256ac015175d2b060ba81710fda2da2522c021148929be53789c6898f131c4e3495b937e143c4ad4929892e24a255fc66715a92ae615d8ae4955302cc55f43ef87de2aa2451c34511451efe4e3851d0f7d0eb600683ac954b0d1c5524a89830a2b024d5c40516b9156e40d8775103a156a2bbc57d0aed267e2368b368807100c4cf443f81762ae20b2c3d7151104864e3812102ca10fa336c6fb0c4a19b430e47a7862626ac3d3466b8d6619aa5e2c2d30efe16ca45ec8bd1361112e4e284a708952f0e16982cf14ef29dc4dc4bc18fda1fac19c4bbf8942126c4e944018802100c19b4bbd93921cdc2734bbb939214f42734bb98e6e0bfa552c401154915566c58554976f01544de4bb58812229c2734bb383262136027884c97630ce409e863f0dea2eaa067c9b1006a033a5cdcb9b13852ebe4b28aa4893b271424e844b889610ba4b5c96b066d2eb619880ce975718a430e4ba9938e239c3d78886974f1b643664ba58f5e28c41b74ba3885210bc07484a70d292e861048b9f855608ba5cecac106712e6e41189c097330fec1fe833693d327a44e24ac182ee05cc37a8ac0972f02fc0608336816f02dc4d84b958d2e1daa177c2ef12552e4e38489c68cb3105c58c868b14e62fca2cbc49715d20d721e5c3cb13821f544df405780ae165c4db40ff936603fc4f7865880c7018c033822e972326c404087a4971f224c49f83f8962f35e4288cb171b1214425c6cc0703e630225c5c071013e08ba036c06d013608ba54ec6d915392e263f787e306c22ba44de4b878e0a1c0c19c42e585ca0dba1e5cd71079635ca5c2c021003e045c4d84a3f96fa270a32dc6210cb6271a445cd21147e348a2a6c88b0a992dfe4e18b7d906e270235ac7db0d692dee02889b6900f26f443e8595100d2de64db819516912dde2f485e70d492dd64d9887d0bf52dce34388ab1219167e4de87b70b3d071e4da81c713d607125b8c72514ce1c8a0a9c9c708a2054c0af450193622d6c05b8b470a01131e49f84c696df060c0c38336960b2c144d84b69928204f448649e98c62248c38e411593d2043c08a831696cf26e462087e116cb312c6304b638a1e021c11a4b6193622d6c28049fd8ca22c544fe4b41861a2572522c57514891c6e12a871a888b2ba45a0443d887a049422246198c3226e25afc831106a0ce25aec39d16b30c1419e8aa481cb26c405a80e501a12d5e0cf800d068a00d45474b55806a0d6222ac107021211542ba47c398ce1f0c6208c4a852b0a74500829496a720cc4e146378c6e26ca5a8c82d13852a3e19b873d109928ce5478a4f06dd15de333857688f326d4157884a86430c8423c435d86ba28cc1ad4b4f891e1ca25a6c0b101660cda59bc45308d6271c1a588ed166d016e3e4805b06952d2e58a8dcc969312ec233492d8ece24b44154b4386160d2a5a0c4890eb228f41ea83e107d127fe51983b691d705640af446188c223ac4e340fb8bd2179c19c40f981f227fc07d499f8322267a4fbc9bf077627dc1da4b3f8efe1c7a534c9c7111a29a44434b3d936a125c59c4b3b91fa000c1a54b39807e06fa394c33f0e512cde001836e966b2714188803093f726e412689fb049104be09782bb04552cce1ec89ca966304cc2134b2f936200ec1ec80ce965b0f645914aaf92821f6455748f187b20eca3e6c8f10f992cae16d84669653199434d4801860a0cda05bc0b7100226ca593cd0b137a34ac69687c119ee1ea2592c85d00da216a0fccc07181207dc0fc834a8b57258c2d5831113892c8e188848f06b12c860df80ad1095036e11580db045d2a161858360947b041c08489d2825704ac0a6886a9313059c1a54929936a123c4e2863112661a52466c9b50c62248c34a464b8f0626b22ccc9c909fa192a02bc0570b3226f23dcc9c9119a10343dc8736919b272428184ed112208342b547b98ad62622190c7b9064226f2280c1d10a022b1c5b547f58b2222b23f4c357147a0d7a2aec5030765156e1c6836e8a8f1fa45f989b1150a2d6c2ad89b70d162b442a343e58fd22fd44db89b517c229cc1f28bfd18210bbe17789288a9b1fd4177854c8a5f14bc2ae451185de1442359c7e91199169650986b28a4b284c29240898fd202242d28c788a7f284c29f48df9426237a21ac7e908692c7e3f483e4873702243f4839a88471fa421142458fd2284c04482448f2f1fa404487968b471fa404485a288e702243f48a1308e634ea58ec0890fd2156a319c7e9011218ca58dc0890fd216946394b198fd202242a344178fd2022420b45018fd2022428041d18fd202240e845538fd202242a98c4c91ab002c46a48bf8a5e22fa0ffc52f03fd231e29788c68abf)) (q (ReplayFast.packedGroup 6 0x26ca302c7d91231015602a860484cb315c1328c588b6f19042db48ed938e1ebc4764caf81d21a6a30ec63f0c39329e32a8ca691db23b44474cad8efa1d7a655c2d3052932a644983f8994f24141774a839a1a26f467b87e71505131e26389c6994319ec31f8bfe987f117c2724c2b8f6e3282442c9210fa2246236fc88500111b7636e86df06dd307662b826f18b1131e4c084c6968b0e2c1b742a5854a0b1c14e4871938e21c419c4b1d9942271a575c8ed06dd206e40d836e9183230432444f189e213dc4e94659983a2d1432c4547968a30742a347c5983a2d1457547358e6a1f12044cb45183a0222481c7351205195639a865487372d141cd4797968a30743cb45a3968a30742d14b1b968a2c72319cb45183a18ca58ccb45183a2c6a46acb45183a2c620e8cb4503a11a2e60e868a8aa730745a285528f87307446a400b983a002c6158c3e8c371f0c30d46498f861922652c7351a7d30a660e8c28984f30746134ca38e6a3502348c3310d2206fa515c3a9123121c6352864310e11d062d385708c0b26f444085910a9116be3a085af0c0922464e488911456139a4f1c72f13c500de01b802e994326045d1486b827613fc213447391022a9a0a5c14b10d5091660e8735168a09143e28c1f08e52b763e188c715b9327e3408c4091fb11841c588fc800f001c4e94c9d98c630b43784c9b924619cc4874b399426248c59c89b4993321f464bc7e310c532564db859512921b2a649c041027d1e663cc84ca826326d401f81309923284c4874c8f80a6119a646ca3b06ad322e05081be86030d2c2b2830106bd04c64da8131191312940df48b5826622d2643c923122903be077834a80871dfc379898e805300a40218674990b17146394c838afe0dba60bc26b182d05360a6812910d532062528356983f342c4458d0c8f8727043e189c71c6a260c71b47c39c6a147c71b47359a6e2df44e1427398a21f0a132c73504ca26e2137c27304de0d2a0c0c685030226da60ecc1d0416307a584c9b91886313c5844bb782e626f42c98bb698ff010c1a54c79807a0e041ae4729807a1ca263acb4b1bbd31ce3ef87e50671317e0d381a3131623b44e2848f18bd3176198835896ab0f645aa470d8e1a3172638c92707a1319e1ec8c6682c32714188816098db1e742d24b4f869600ec5a74c6b938a0c4427e842e98d30c441b04c6780760d8a62fc4fd06220fd42174c5d985a1a0461a8b6498b726c404183d9160931561678189055e02d429e82a0882f2d144d98b6d158e105a629c9c1152221125dbcbb70ae12d8638d824e968f2d845a2cb45016e2d1a5fdcc3718962fea626c5951102203a624c8231381311e4a88d1893fb13f41fa8599145622423eec55513f91f5e3eb87dd0671311637d86fd067130f62b2826915d12afe1058bba8fb71f6c55f4c33832a22ca450c96511411da64dc878d0ed1104e15482090825302e4d88105181530c669087751a4530be2658c6118ed156e690855b1a4503ae075834a984b27141f6879e933f04c42134071876601c41dd43f182b20fc2265c99f099516964cf85a48a13267c28448dd933e237223bc99f08ed09164cf824488e7267c2394c23938a13f41f6842e984319fc3c186ca98370f644df4c19927e245a543c3bb076e0c2c54344f989e613e45e84c17937a21f41304c1584120aac5074c0f89f20e9a606c53d1401302e4d8803901a1301602f806103a9300e15488b2980320b44e44bcb830a05dc4db859517952ffe44f8baa974f271409c845108592bc63ea8d5c94b331943e187e114b1295e44f87ba916b143c115446188c22b841a544a7894e22d4204842694230f6441689be8b1b26dc2c68ba694032bc45008a1085c726e41718a5d14ad1bae60386eb18112076690881d1a452fee3408c6096772b8459d42e584820b9434d49db93b61e344d944fb89f60e9a5fcc7e50b26152254ac9c710e22a544474a538f1a191439544c99bce37a447784c88d3b1a74529869a97ef163436c86ca97e300141b74bef8dfe192a59dc46116752e460368b9097db02d44d94beb938a058424780e781ce10ba5f4c5c70bf52f9e2c7844084b3262c3d7888c84a7096412989d293df270441b89c286f3130c49f85cc81ff023c07f4375937a0de44f7837497cb18ac39786d50cc12f8e4d882ab144b26c40818b909447288c4e3446f898611bc48a4a2389821732509c4a70956271449189b4933f32141608c828847284c211886d17f9108e2118c1490db301c6048bf514462fca264cde7133e37a2261c4c9098626f449f89c68e3b21b451246018c022a5438e460d8c1a184c1b74bdd913627125edc9b105562c9218cc5cb1569048e08f81230771059e0b3814907710bfe18c82fe813b020c063809d07712f664da8765119917364e3851d0b992f5e3ec88931282248448c49cf939215ac4e74aa9831a2aa25eac9b107b200fc25e4bd3969a0eb22edc5db0bbe0ce25e8c1e503c2274a546c9c1151a2112538c91714e224325e7c0290086074a5e6cbe10cd626d46088c1314e62fcc286465f8cbe0a625e5c9b7027a1b1a5e4c9b70b2a1102459c1fb11652f1e16982cd0e492ec66bc8d7b0faa35743e3460b9292182a5d7c2ab0e7a0a5a369c941153a19a43694057936a1b54316869a80a7015c02989b286430c844e04ba3938e) (ReplayFast.packedGroup 6 0x321460b49dd800a278a43bc84113b9200e52c880314b63042401cc65197e28ca3c7c9bd1a1a1f9c66d400990ee25fc3c7800885e7114c61142e190060bcc170836e96eb081c5d74a27944e2dd2519cc6514b22bec693454f9466000c60e44ef93662dac277452d8a9e14b269fc7d9122112de02984b69a7b117c3644d3b816e02d44ed42e793721df437982e68beb26f444085f495fb26f43db888115f933a63cc8ce9011134e6284853e9a6f16541354d3584121b2605a86c8982f26f44db89b30f0621f460b4d33930e34623a9c0390381086610c875285cf26e431c872f05cd29761c3873694072974326429d8312104c501829c9a5b117c15782a09a572c841a545598c8a0bca2a2c5450ab134464e386451a2134a631d888e9a4f07e46084c85936632145ba42e78c9a29741734b6796ce31da692cb830c1a2e023a1c9b30b9622040d887429a47291c2734d21806e26ac22f46c9855e05ec3644d1f83a2143268ecd2f184d345e6ad87c695df05ec5774d138a06021c11744f58a2a13d2688c9c713021edc54a4cd786422a52023c04700d11bbe6168c350dde335a687c97f0dbd2c6661685a318da327c58c4cfb8432328a278c103020e04142784c3d811e03e2133cc3d04ce2ba2651c9b905b615ea2b1c563180d31f65b785b29677379c59d8de897a726ac2b683368dbb301c36e8c088d9716243654a87937e0f64543409d936202744df48a18436004c4504b57802600545e948dd8022003c5ab453f91ba14fa23bc4770a7d237e46e88de8c3711dc46f454f8c36153a2a2c61b0a89240e65189029853328c6aa4c279946354a21ac4351851108e2118c288a1331f42844c139826309a222c493088933be05a8cee926f030449b4cb59a1e272262accfb13912b365e08acc8dab1b544da4691842a3152255c4ab0d212ede0b88bb693fb27f44e44c21984226da5fccbf913792fbe2f18bee95ab004456a4a45803e2912650c89919692fee37a8ca089f702cc27d446f942611ba381c7031132190c4ca414181d2050226bc05309ad138e19084e297972f2c64e4b1397f6327201bc187006d26ee1f889bb1625343e281856b09d11e7608281e3008a01a22d2c79d0b491c165cc8cfa8b9326e438285c90efa1862677c2af19dd33963218b3e822f2e0c5c08ce5022d29be4e3898114dd2cfe4dc85cb167d024603f8090898f271c32184c680ef022c03b4c0382f6300a684c17d02f20cda58ccb190b4911ae2358de69a0f1f8c4864d058de61d7a681c1d500ce0932615cc2b138d33f6630879897972f2c5fd44cb9ab63592044c089099533ee27e856b112133e64dc86430dea1c8a67acb9909cd33ce43a89f880ab26f43db805499ab26e453b85fb0c862e960dc8338853b0aa4104829c94df29bc5d2413d827a16cc2e48bc2979b2e644484ba38d161bba3cec7970d021e72239c9bd0fc611ca4f3ca13094a11bc3dac893138918de4e389810f6a22a45d145c78b8e18da239c9bd0f6e11ca424c9b91302172c3c6864514ed1f5e3eb8a96838b07144f3884887cb0f946134813979a309a2ecc8130bb132966968ca48faf248434386890fae3352678c9b1007e216c1574cef96de207a278c10909e104c64da82af030604c2676ca9719d7179c5e044f1938a0fb427885d2995b19fc6564bcb99d23182553c9bd10fa2a9a572c9b70f1a2f2a277c68b09de3022505c7ed0fd62b924ddc0e9107903064e2842f141610a201bc0c1006d1b2616a82a0848f26344dd836e83eb091c0fa86c899d31f846214ce79242224c48a44ef97c213bc4da4ce5800a18323d6c9c711ce1eb4446405d80ba217215cc7e3152d07860f082b899c7152c6ef44db80a6136a65ac6f51969207667b89bd1a1a1f9c658481b9a42348c40e881a99c32f844da8cdf936e2fd45398cc899bb26d41578c88964f1cf4291488b994a222c5934cdb9a2a333a66cc2c9040e0a8266bcc9d0d02318266ac697122d2f2e31f8bca991326d401f8c8899a7044c08a4cd1871a0d2a277c68b0cb213bc6034c7b98f61422230cde708c237a2608cc11184d2a5e4888a9712192f7650984a517ba2452542c37b1509158e2b18c08999f34ac6524ccd807e11e2665c0810ac9122e245898a999314343454cb7841a083c19b47ef8fde270a588c0b516210cee1bd833a94131f4465b446b88d637a2317c63d11d218bc3978660845b08b4504822e90131a2c61b44a7894e244239ac68b0de1192640486488ab71ea42ad8734998f340468a4cc58a2233fc6bc8d151aca330e6958ca51a9d33064da82a902f6071a65fc0051465327661b8c9c95bb2d2c7118adc993b31045b38c4b193931de63b84ca997b1a2c61b8c4a80ef01dc432444180a611044d942358e3608d256ecddf1bde194456e4cbb9426245256dc89315b52a0e5418ca493d70d844f5835e9973271427f813b094a2e6421346338c661692235c46b08da0d2a65bc893127e2b6a251c9b70efa128a47ecde711fa37a236ac6d50c5a1a625fbcbf7136d0ae615c884a996b190c5d548a3809602cc45147438bb60ce42c8813e8b5f1d0c2d74cb387ce160a27dc035005d0afe15f83df09f5208605a82ab10412cc64e284ff166121ae43589c489eb13d42764cb18f521cd2415c77110552e964e38981136e2e945d146f78dea1bdc19c40f981f2)))) (q (q (ReplayFast.packedGroup 6 0xd245544d0f8f26343a450c00f114127ce4f98d709bb3376453d4a8b9516204a152c2150549387e00e801902913876011801f02911d0e3a18338914b00fc4524e1b942636b24d7c935135d3866020885c945724fc51547ab938a04ec25287aa92bf257c4da4421884226fa70bc38d103138564918da6974b2ad41b740eb83b200ac0754a15942a1fbc2494a158fc626f2223c9c7088e285422142c5858a2e92187c30f0181368618983b293e735cc1e589f28ebb2d6c4d88b6b13661a2c3e28c07181229fc6d0811684b3069c0d189c7128209622efc9b30b1e177c3ae4cd3953a1a624adc9bf0622256a3a0cb8b0e89108618283b2883f01242d84115884204dc20f89f700e22622086c11519a6043418b4635820622f230fc9bd12921d02181c6350c3d0bfe18182fe80ab26f449f80549c27125c1ae4df59bea271a708c37b06be0d5c3f78341142636b46fc4d638d5607640248d629c1f24fc4498a709c1b00ec1ab402b83b200ac2334e0b9386178c43e80c29b5b36b44884e09942e074a703c15d08cd3816491803f1369380e05b87149c0317ec08586069bff26d424b8aa094f729ec4094dfd936a199402b4b6196c226e26fdc83313911d6628d875897732ee419b421980fa0862634c48f18d137e64e389651beb0c6c511422d810a08b2526c673149937ce6b5891305de24ec45f852d118219446f78ddf169615542658d7e955724fc3f18a70926724cc5554de58a26258c4484de383f6063c09989669bbb24843b54dd998221f4c4094cc997e626dc4da8bdf0fa633225aec2ab0a0608245ae4dd39ae635c43b787711b9d3746104850301b5373e427885713a923ae4e3851d11d5369e4498da6989b253462645678ace2702697c9bd1a5e0dec3de4dcd8faa351a6c1c9c71b060d2a54ac9c7129a2a526e3c9c506960c342e94bcb936200ec082885a8ddf2f2c3774dc19b3a31da6dfc087136136f66bd851091a70b04469822a965f26c4182830b169a0d2c2ba8b2e9b7727141888bea9b73270c41989c09b4702146d1822c8e53125c00c801b0e511d4e3a9834a9b6f0aec5ae425182b60b6c128406f80de368a582c083160935765ab88171ab936d60ef814f03b101d60458074933f267c4e24db380e200c26d8c9b90efe29da6c3cd87139120564db84bb00a220526d7c5cf1b5b2a6448743d39362020c1e9810f018d36ae4d883d9164936a60bd8181136e369e4a0891493b31cf44ec821d18f91ade15786b693ff0cdc2ea884c8caf10245388a751282366c32b89c6909b2c3c42643b5937e27fc1da4da3937e027c4ff8da294f71acc4db8bf517fa29ea628cc351612314452c4c7d855e31f2688c9c7129a34426d2c9bd10ea1f8c3db85489b47027c03783b4990f062c6434da18db607b44db4d9f86722b0c4564d539aa6270a6cecb470d662ff46088c370aa62f2c04441e183c226d26cdc923121d366641189c299d32d6c2d245a38b4633a20e2c1c513692c6e4d98b6d158e2c6a54dc04302f626d20fcc00d0ad601fc4324149980e30240fc89b50fa626dc54d81489b2f269c5908c7e9b2b0b6448c4d9383c601243554d91904e27026c7c9c90a7a27426c6c2ab03f62bb264fc9b1010e0aec5ea4b1996b626c44d98b6d158e2c62044cb470d662ff4608850d0d161bbc61685a30112327c3cc4ad9892e2b626c5cb0b1041298e2bf8a629b13178c6824d878a3a175a6c1c3170636111a6c0c8231381109e23284691479039e073842680ef0cdc65b8b4d00ed29b62488a6d0b61112618d844884e30b4c1384ccb8272332a682c77f1a0935de2f180429aeb19544824d6f9baa10ec6eb453389120dfc3de42bf8a660afa065c0cb018535b64e088231385099e1bd838104cd359e65b89ce9ac7053c1a54d6182fe357e4ae81dc9abb2aa419b426d8eca18c434d426784da099a3e5c0510f95205616d881486ab146c1f1845a86a70d4c1aa84bc8c2b2e0c30a8b809ab31b6434c4d5793722e1c59f4d558b9626e2336c6430cd90b96172883c89172f0465442b78a8609ac245414983da0d2a08fc149023d095612a8257169d047e08f84ce84a724f44ea422f93a6094c15b822e9aa721f463980c28ba30b6c2e846b9913a03ea0c8c199032109c60ae86b908cd09b6138826d069530f639b848694f72a2c4f68c1086cf26cc1b38c3d0ac90fa608483e88e471c843918a7b13711d6628b87589a9b07b46a5c15103a535264e2862d11d2211a6a2c23d156e1a625c7c579067129763f18b8e91c72974639448b91c623942454b6580a601442fd41d5937214740ad81d4961b26e428e8b0c8bdb30d45b28c768927125c2f642bf89260afa545c66b18222a2c6094d438efe11626a0c2c1018d349e29e80b51a4d03fe4d9810301fd050e08f814306e134be08f814306e906460c883369a4f065416a8ac494571f44490889314553186630850884df1ce45f8826e99cb10244864cdb937226046724cb39966136a5f3cb4717cd333616080d08e8726cc3bf8742993332644e14cbf97160d2a20bc9b116b6105a642cd2f1205305e58c8797182d1f063e08cf6982f1f8463641c783be071a5f3c66b18212a8666689b4894f129c4864a3397ce26da13ac9b71372271c3228a290e3e09d439342e1816a2a8213ac27505c11db64de89b70efa26cc2f185950eda) (q (ReplayFast.packedGroup 6 0x29c4918b151385029e29882870516009c37986ff13920e1402f89c7036e0a3c49f89bd0dfa1bec3a7874d081202dc13f81cf050e0a2c01386f30dfe27241c2805f00a607a405389c2839f270c5e08b1508ae284c19884ab1096029c02881cf136621e42fd80930446093a07ac90d1782270a053c531138e2504013874f1b5a130c147828708ce029c05b85730b0a03d439e89b08b0b0f6c20c89c51242284c4d8873d1c0a25f222eccff08b915ce54888628a63009c37f89c9081a102c39e89b0883f18c434f41b7804e1bfc4e481b7081a102c39e89b0836f10644e289b5004e1bf437d840919362f044e14027881210644e2828f050e26c405d80b50172270c4d988290c0625944e389711a0e26f404e841f0e961e0c4db8027106a270a013c027136a2f6431889231c7606dc120869b122a1fac5e084cd09860e245d585851c0e1cf40ae88c90a62012408e80f313e215cc423883d0f4e07b44df8513000a0d2c1ec80708c530c2c708441f938602dc4c789b5106a009e4d88419138a270c05d80b91052180c4b289c7051e25c404e827f083e2ce4052873d023a208c013441f883227144d889c3017602e4414860312ca271c2048971013a243c48a8bc107122eac314873d11921d1c08e8026813b1f644908dac804f26fc4d880b908322714147827f07b200fc04e8a13004e2ce204ec9b1007e26fc1ec84091386341c4de80b5136610644e2828f050e09fc559890f122a1fbc5e084c30712336c20f8b710e7a0c04079809c804f0294013873d12fb03cc1ac497193861a1c3448b5e90531cdc41989c88f1315943c447998f2e1a043cc47a18d0e32823c4c30b13d515ce4e2897110521d1c41c86290f4215cc1d481b7121d1b7e4be8789127a1b7a703cbab0ac2381a301c6031391394e4ea896d13252e262618b8888bb1e3c6a7405f92ca017c0ea441988ba10644e483fb07fa1cf44d8441d9b9e35ca20cc9c11066270a115c419083a08aa683c93f1a0d36763f18d9c804f03d40138336991326d409d8c889ca319fc4a0890c9c8b249c7224e4f96fe030c2cc89be9c9b123c56b4e1b86220d846348e1a88bb11744df8293051639344e484fd13862df42734e4d966e2702725c1110106031a4abc3d9007e255a283c9bf0a0e0f1c1d840a9815a02a44f8441f936e078c20f45b78df622ac2db445d9386208c4e0414b93861f8c705412d825a052a22bc7ed027d115622a845708ba28f2331c9b30f06178c5134559892e0cfc63c45438696257401c847884d715644e3425d84d6150c12e836e8c3b198c30e4e4985660a822e8c30b06bd06664db8199009617426d8c9c315861ad443148a5914a26d214ec53d05392a8e0108023137a0cfc2b2831b09660dd20c6c18d068a2a8a012c3a5004a197a641c9b5190628a2694c8ef1a5132ae6d88cab14ed391e10582150ed139163ec8e3a98ff03b463f4e439046270a720ca7b0cd2204a71fc9c713021edc4474e3d817600d442649f1936e07644f881da9c7719cc6d64e399c760b6471c87ed1b5938ee45487eb122d38e616c86a5122938de4e4851b139214ec10a84ec9c6b26cc2e588790efe178c2ff4b4594fe2d140a4455193661654440878d0b961542719c7e30cd2252425343a785660e9a1e8c4a514260f444da4e318d2e0fe2301c89b0c05316e4d8810318b538be4da817b15411eb64e3893f0f59297e4db894917ed28a64da8669153a297a001c819000627ca4bdc0eb02a20d2a14cc2d30efa0a62470c8231381186628f897b09c90b8e4dc89b70c32170c4c0864505c628a41b7898b0f5e238213ac9b9130209d2045c949011538b60438dd0910b272422f85988c07258c301408b8d2e221203cc07901162192569cad30ad538ae4e189c10bc620cc4d989b11a4e2722714c9c908be2c12713c1fb1c4e27244e188331381389e05b853d12aa26c23e4c7ef0f9e125c01f87c89c4b37544658dd694eb06042618a7517b90bde4e2863112460bda710c9c909fa0fb46c34dc193620aac0664db5938e14741f681529b5326dc4a084949b3f2dbc29147b5942636b448c848f0f6935564d982d3059a35542fd4d9d914e364e49f890c9af70aac103829e93430b4c16a89a09ac705743228b789a47144468bcd171af5317610582948363172c0d84b059392348c275430f938a0fb44e2834b062e0c3a38fc15d02b61c7a559c67f1b4d293e3348da68ce326d4338869494430b6c02881dc8e3b26c42ba8b05069505de0c2817701d204ec38e89c4838b26d409b81df0389260e0bf8ab28f8b1f1432c89b48a3f147c4e38983138126160d381a5158e34944d948898d02293c4dc45af867e317221ac435180e108c58f8be117be28846044521938e26e44c28520899b26c402084cc8b4f26cc2d785a71112265a66ccd63136d168e35a8d9e86d3168c044436786d20d9a151c2a319b10c0e0bb830291ab23546ce484d802221326a1c8d51b8101560b8805495ef0fd420483ed15ee31c22e8c5d1136d2f766c989b683f3083c0fc4b719b6a26da55fc1891b512aa637c8abe91a71d944694533867e14ca549c8231385280e6a189b289270cfc24944f589ea27224a9c49717b9193e261895289cb272432784e48c07272454986028e772dc44dc4219873e086203ac0b100e91c9e4dc8a030e4d09be39d826e8693) (ReplayFast.packedGroup 6 0x26c405a8b7086f30de45584a41936e07c45204d97936e0b3410a81951b2d362e4db84c102b6177416d80511c1129064db82db148135f64da830b092e34aa68bc041007e1a5261fcd7d139114162bf850496c730fc4e4413982721c6c5b149f19a8e220c68b47738de61d843b9422984521522445c9f113711e3e4dc86f30efe2632312c78f1116333a30ec3390c4a187268cc5031b72175a652c53d1b151ea66678ca5183e1ea225fc08701b5116e2b089a887c70f8c25f845a983734644df495b937e0f644ad4a27937e346465b4a23983610822eec9b700a21304403431d938e0c7451145c5936617742e28a269bbb26cc43c8458860f271400a83071971373e35889c097ef0f0c1de8bd09603108c5a386b2896f26dc0ed84b703b1299e4d8808707b20aac58045c78b8e26ca1f8c21107e20cda2c6cbf714ce1632338c2190e6d05d64da817502e224c42be86709b2f26dc4dc89c7096a049205fc2c10eca0a6a048c0bf0121246e49a891b12311ce639c825b13712de64db805116f1364e26184b5152d330654b8cc11219119e70484669afb0ffc1984d639a1a26f43f388fe98331f8c60c473f9372147439f4d1987b2093a426cda7138d00ce39e8337102e00cc4264cc188121eaa01cc03901a5181e4e085950f1a181a65dc17b0bd5328644d878495971a0c3f68aca992f2d340694c918312197a583c45f0a7a22da553cb07154d0bc64de87e305e132364db8bf30fa60caa63ccc5118f52d265848a59189e208462041df936e05ec0ef4837904620dc4df85030baf13ac52485d68be305fc5a441c7951217c2054c9b50152071a639cc45135931362ac867f0442170463c445d88ba26d2607c67f128224625fcc67f17ad2f9670b89f28a8f2db44d989b1158e151a2e6c9bd0f6e25345fc4125936e271c3df85cd024a019a20ec41d1ae1111e4e3831b089e111a254c8131c823852158c2b10a6a12a46074b1d93922c1427389c708120fd46c948f989fe0fb427648f591ea23e460f8d1895ab2b5418f89c71382224c58e48f78c7e355a3d9c8f70cc119f63db8c4c8cf326f42ca894d0cf219f44de887d0f6631cc2a44bc9929a2f225d2cb470a192e5641189be8c0f172c44086069657056c1ac4a21898625044a4843d137a257451048e7992e270a403c9b702b62caa197ccdb16bd08864a0867f1975087e4e287a311ce03d20dfc21f044206fa178c9bd154e2524178880686572ff460840f581ea271217ec32f05fa0cac4ea4a69936200fc1ec8dab00b526a65e086a51ca1257e20483ff14d121963be89a8868b0d145aa430f80fa21920fbc021004600744e284fd061d06f64da895f037a07dc64a4b7b842a2bba168c9b11c020332163c2c705a2274a300c60113892dc6155829a9533216c5928d96910f271c4438a99111d2d164a487e312212b8e5058b9495b71f8c5e089bd071226ac19b4a91867e39320d8c17513661e34566887903610dde18d837694cb252415c49f18f1a172c53b49eb989e319247bc8f311ee27524e5c6971b3526764e18573106a2f024cdc7d91bb925e64bc89b1016a271c05d80b91392270405b89651392140c10d83891366270c4e38879106e2d7c6c3858f08b226e24bec7ef18f109fe490827e92f718e45f249799362271c4e480b9017625944bc89b10e7a02ec05b80b5136602e44bd85cb138125ee4e389c912ca15ac4d9878d1386289c5ac89bc92f326e428e8cb492e3272410a833088b326cc3c6845886ef26f41bb837109861702489c02713811dce3b9875e91e31bac5a24839860a272a416c50d0eb920a64e183d9105a26fa406c51f048d1e464bc8790900b270c3ec899110c51e9e64d870317811d363ec8ada8c23248c30842b7856e26ca302c9210c0917063f7833f152d135e26b89c683bf053c0ef89f084bb26f44d981a30b16097440242bd936617042ff82bd10891926411874d137d009e4e1802705260a2c4198837104627242738503137d09fe7028a1304fd14be02481e303b9019e4dc815b00562c340ea806712f5117601e81e3109507fe68689871a3223d45718655184e35a448982ef127635f42aa8b4b1bbe37bc32881ff0a8a19242978deb1bb637242888d7908ba3592394ca13092e2452118c231092e1ca4542834a8e9b20cc41b89d0800f35c46b983c1000e373a34fc69f137e208c4e1435986b226da3a5c45716bd1a7e1498027138620cc41b89d08ba319145bd8d6284ef26cc2e5877f04ed08a6114880c8b0b0dbc4f185c30e5509de71a887904ee2e92298c94109150b7e4dc877f0b960b7a26bc63d138e23a44498886895726dc02883e7936e055c1acc4c108cd09fe646827e8663272428e84e4851f0c741ba428782aa26720e7cd71078235ca057c40908e23242042c023003e26d409a895d198101be4df8b8b010a01bc057411d87ce135a079c37b0ba1009e01389b11386073c07980a516ba208c4df40f3936202ec05c81cf13860cdc08e80f3104626fc043850311e109fe5098e0506b1093e4df80870a0610820e7c9c310662722053c7e31335009e20480270dfe1bec37e89c90a62029c4db81cf080e101439e89b0839f271c7288bc1138506de02984c30d8a119a053c0270df6029c4bb40f59072299442340a78a62009c37e86fb0e9e102407a80270a621d3c2048419138a))) (q (q (ReplayFast.packedGroup 6 0x1df43328195007e125c7158b5b03fa0e6c5c28ac7122620a42e28715137e382c6a987e50f9218fc0bb81c88d1f2d1c3398707151629ec5ef80a7168a22bc458868f01f632b20e4c95d03911c465178afb138631bc1558b6d16d6052c2f18c99016a26fc5bf83db010e140c270874484a3187412846f983a21aca210c9c30ce626e40fd8b6d16d6052c2f18c99059e26fc5bf83db010e140c10c895b0842271415c8a650f76297426189b708122c3c09246e18d66376453d86e116b607f2370cbef13850fde5a387650d66376453d83f71385196641989c08c3b0654155853d122622ca2f9c9c30c3a270c4db85f317de30ec37c461d939235dc4d98b6d0c3a1a440e88c3b19921b82128cc8d0c3a2094359421198761b82022cc2d060e186c6378713060e186c637867303f6237c6168085059e19644e48211138635dc3f18b6d0eba0a440228b7d1385011602289c31b02256a022c9c514ba248c64d8a650e22271c2628409008a056c28e81d90f7e361c21e80ed044a09441a5475d83a202d45638c0317be2a2c61d8273186e2d6c3e24211938635dc1088c3b0df11c4e4d98d771385094604782508e231f8c3398a5d124629944e384c5100d1be62a386e1986e09ca32cc659138a1b8441389c08dc327bc4ad465991361eea183c2ab185a02142b38db903f6196418389c28cb31b8405a865919762f7c5a38a8a8dc307ec15589b316d607443598a8b14f632345ef8595059a05ec14f89c3016e37744e04659991a2d1c359461d9a4e1a446468bdf163d0c1e3f08d7716da07443598dd914f6108c00588d711b230e46218c2d0efa1bcc5ad8307135917ce379876504222d1c5458a7b17be389c4324211991a2d1c3594085810a270a0e3c9b918861a044f5412196d607445ad8a8b0a1a30dc3ae84ee810b071c0908b1f084602140908b1f084617cc0908b1f0846002c1088c2d1872235c46f8c51168e2a2a2f9c9b918861c5c34088df18ca313c61d8b47151502164d98b6b03a22a2c2b38c3b11be31441398b09185a30dc2ec85f30c3a244c042461d9aee33822f9cabb138102163798b6b03a226cc2f18d77195a19fc4da8b5b0e2a1c443b0870f0ece196427789bf0c2e14344178bf312c2021460189c5022e14f45058a970c72251c35787b28bb326e462087e113d51406081808301a5138618583b2887f349c4db8bf3191a2ff44da88030d22310462742878b9626045294211842226d40e38ac702422c7c2118d7716da074454585671876237c1398c3716b61f12108c2ab158e26f40e3891302422c7c2118b471516159c61d88df04e630dc66f867f16b61c545128659137e2db441785e31aee34143b9870f0ece1c4c108882f12c2271450580c310f22702108cbf30a1a1a2c6038c091c3a158c0a486e10aca16fc108887f0be61762108c0c30fde1f6450589c5094a0c343de41c782422c7c2118c6f0c36159c5a38a8a824326f421f8bdf17c20abc0e387ef067e0cf44e1812117c22f7c1088bdf1386244c3f78b470d6637645ad871503fa26fc2f180c310f22702108c2110df2270c61d856711be09cc6288c37185a35dc14389c30eca13844df882313810a1e4db8bf514e61a2c5ad8b1a842318742118b470d650486637861b0a021e4400585671b72235c1088c39185a0484637861b087e36e4108856717be0abc5f080b5197632345a386b282432dac0e886b314f63904646817b059a0a7c05c873d050e102432b8d9b139204844e283f1138d1e462118b470d6514064dc82110e2e108c21a86b317e607442808cbb16d51c5e62189b900161a0446c46f988462d1c359461d9876159c58488de8acf002c61d88d689c31bcc7018cac88031c545ef41c7838e244c2008567137d12a661d8c4f14b110465a08ab888031c545ef43f78de632b45ad83078bc607f64d98b6d158e0e6a0e3cb470d66108c0058bdf055e2f844de843f18de186c6dc88d7187230ec6168c8d14f61a040fd817b059a2364577861d053e310c4e180b9038e05ec0fd82af059a0a7c05c8c0d13921be41fb81fd0c0627020fec7ab16a226fa0e3c1fd03f629ec3598be1191a2f7c4de81c709c20a1c39e830709520c720e3c6f9038e20ec20841fd9392100425489c702b6259418e81fc880327144b48cb8838f05cc0b881b11381048609081c687ef2724204840107ee271c3c889c48c3b31bc30e861a8da71624369461d816a36e416785b4882327245ef803f17c21044600861d137e1fac1ec87170ed51876208861c887f270c1a08b471bbe2d1c359842300160d04453800d18de38f421f8037136e2fcc02989b317fa178c6ec8c3b11ae237c5848ddd1381377e30d86b30846002c00688d71876204c6468e3c9b7331044dc800b11b2235c3f08c2d1871229e3598423001600345ef8a8b1876235c46f82731c7a332461b4121914e2b0208fc121023e0d5a0edc17902aa076a30bcb830c2e2e0234ec69d13691dd63ba8c8083f3004c0fc4b8980f20d2a50bc41b098626dc0e98a17171136de1c5846a96ab093c19b412f810e140c106812e96630ff4598413586222d5201ccdb7057604d41a58575007116ae4df83d90b560ecc189831113d11ff648e87fc9763220c5d8423380420064155871b010207ec1194bc9936602d416780fe96e32c2c14a4ab1979226da4d0c5931342) (ReplayFast.packedGroup 6 0x178c3bf8318900724c44b7886f10551fe605a8a508f970a7c50f829a8f93206c3f389bc8f8b10ac6468be084af1f4c68f8734845b095c116465997e619623ddc8f10e6917ce68e85f3183e3452392cd9b13891c8e15883368c03062415482a084e32714318896f125e18020e0c72504e21c8a0b0c0e90c62271427e8160805b25741a5802d03810c0e4e3888f06062baa215c42b1822304c4368ba48d831b046e3446788ce26da091c1670246133a3d9cbf712b91eae289896309d51e6628b851b15d11e4634086b48f1314440018d788ee726dc02882d501551d9e60889ed03a11d861ec87888ebb130c25d8914815b37fc0568b3c8d8f01443634757936e0b545bc473f842e1cfa3a8c7cb16c909b613689b48e2f14345844713939214f44b8471190f62154428836e8e1b14741008d188bf315f42fc4707974a1cd2378c87513811bbe41a89c08dc320d44e146618e72198235acc410e691ace4a687b7101d12d625a8d60885b10b451a84288d3f31ac07389888d1f26e462186810d17312c63040618fc62af202ec06100b919ae5ca89c083a307446088c1310da347a32cc6f917fa304c6468be11a3d18d64da8bdf0fa62f9a042c7c30109029e277850d11ae1764053461d89de143446b8b09014d186e44c8e068be734c461345f19a6230a22ebcd31120516364c388f48ae7261c68d456792a223d22a9c9511a35142663185088a8f318c63b4435886a30e22a1c4351875002e21a800a8847108c61c450d884630ea277c423001512a63e286f0887f1f1461b442b968e19aa210cb470d6507460e8866a824b04944dc406780ce26da20cc17b0a85104646a879884eb09d44e343f196de0fc2200c837139102a605489b684bb068412e42bd857a27021b4c8d506d10fde4a08a1687e7365c4dc43d78b1a26da1e8c5f1136d0e6e47c89c8868318d44d8430792de24b2181cd29138d0b0e16a8d5485630d0471e4251891e0f42119c185060508462eb89c8839b0f5c15841c9906a27020dec573138501560b9805482ef244c0bb8715137e2a4c4e0417783922d6c5a386b3084606f44e4804519ee2f7c5458567042226d40228cf70eca05dc3798c43168e2f7c54589b90d66108c2b38c3b161234e4386874f0dfa1bec3a881cd046508464d98b6d158e02d43e282111a72327458986ef1886349c5f189c3136a19cc49386f316b62d1c5ef8a8b158e1f1461b87651c8a1f6469f89c7149a130c28e815b081210f40a4855317ea1df44d686af0bd2179c161869c8467270c35a8573138107363fd87f90d2905de4da81770f0626b42f189c282ef2d6c5a386b308462f7c5458c3b0ace26d40e481bd1392011467b8bf50a1a05dc4da8d77138505de4dc8c43161234e458981770d162b1c05a8c070f8a349c5f18149039a0a444e184211c8a08cc4de41cd9a4e19cc49388211386072c0e687d91c8a243c4e384090a3a10f2119c5dd138d07260e4891313861c544df8823138107265ad8b470d66108c5f98bfd1bb2159c4db89b517be33243b287d30cca084461b8d3916261bbc62181c91b12270a0e4c9b316da2b1c2a941bf87ca2fd421a8211168e33820decb53138105de5a3882c810b235c042414b855e3242090cb0118de159c61d847718f636342ec40a798f611da042cc7908ed01160228be1163e108c1cd804517c22c7c211817711be0fdc02289b502ee186c46f803f010a08cc0538189092e06fc1288121168e204a090c9b503120abc1198c6f17c22c7c2118c3b042217645a48b4716b613bc2868bf318661a7c4e040a7810a01140bb861b11be31bc37989b5055e2f8458f8423007e052c4e187e303921df44a4867f014e254c1f982b91b3a2d1c45888af138a271c40980fb0832258409d842b187608446568a1117e6151c0de82730eae15d409041c9936e25840e489c48297021402281770c36237c1198c6f13920c1c4e187e317c22c7c21189b5129219fc5a38a971982204c4e289bf042225840a5854687ef30b461c8c51168e204a1cdc71711be2c245f08b1f084630ec5a3881284a32f8458f8423136a26dc1f286c904a10c1e5f08b1f084626d44db83e51a6a09461088b6b03a2337a119c9b5055e31bc1488c89138a270c11989c30a7a272441989c0846707f44da8be1163e108c1f28211168e337a0fec67f14c907264e18be1163e108c4da889b014e0f941088b4719bd05de0228be1163e108c2b38b47102501160228423168e1aca022c085001605dc0428c2d039230b4183861b11be31bc0fe8c2d060e186c637804511be17cc4e1861d0cb227220fecc4107ee12a20e4c9b90e2e186c46f8c6f038e30ec0e48b470dc107264e4825113861f8c339842103a21acc5458a7b191a2f7c4a48b4514ca195c0bd8cc11266271443589bf08322ae4186814b12ba2f8c4d941779872235c30d88df18a2270c63781c702ee071c63781c904a231046278c650e2207443598a8b087e2f7c4d9814b137e244c38a41c993861f8c6378673038e07244e187e30ce60fdc5a386b3151629ec6468bdf168a299432b817b126627144358233082107266208c4f18ca2bec38881d10d662a2c53d8c8d17be2d14532865702f624cc4e2841110d505de4e4868f1386272438382ab02ee27245b580b5168e2a2c2008d91137d05de0e886b31516376453d8c8d17be)) (q (ReplayFast.packedGroup 6 0x56c16684c102f6014401b857b1bf20bda1fec3fd13890de62608bdd02f50c864de857110160c841bc434586220d121eec48d0a160f741d34403996e100c19b45878f7631b2094c21907b2160441c8336824f0cdc39b8129024d047653f86eb023912d630a89c517062e044c286170c26394a1adc9c310e6219c43140c58aca26d401f8893069625740348cd9096a130c4f380c50b820d6a2a0c89d0dad09ae4a0826a880f101c0a643c7938a13fc1e38dc689b7342c4de8d33051511be5ee84c308de2434408897c896b2f74237845c856f03d415b87770c8d01a62b28069069503263f980c8883f340468a8624878f271427f8ba6866b316439c8c568667008c0108c3085db069c0d487c88033006400d8c30851734743e085f2850701744e18dfb1381083602e89c103d7272437f860283572fdc543411d97e20522080c9bf041a15ac513405d823a12d402e89b5020235dc4e14101938601744da89230ce61d94318824117b206ac35684db0a8225642d082ed136607ac20f833313621a6c08e80530fb20f1c14589c1106a1a5c38f8e31138e12ec4da876504160c9432783350f0225fc46a8195050604043ab41eb80ba26d40f58d77138512d610089b886670474100833300ba26d44dc8d7713850cce08e82151372270c02e89b5124619cc3b2863104822f640d586ad09b615044ac81eb023a082c1e38332883f047410089bd1372270c1e3c05d136a35dc4d989b11a4e01744da867303d62f640d5896113810c1e4df8bd109f2257404183c7076d017608e820100b90446437830680bb26e420f89c300ba1e8425a89bf138204442c38976896b270c41189c0883f107c4e188231381107e4d98c9f137d017602e89c283c7054425a405d823a107c4df81e3136226f44e389ab07b200fc157805d1226086c4ff41e3883e26fc4e3811d00a61f8c335858b0b2a20342f189b107b200fc1058d93055e0a0c233815d02b605444dc877f153616c414581e3164a0d2c00289e30e4e270247cce4b13612036343866b0b222d7c4e0466b883e26fc64f89b2883f208c4e0420393561c8a0bec17d09f5047608e89c283d726d43b28631124619cc12081ea823b312408e41eb8d5a23e434a411d938604740f58203083e26c433589b512a919ae08e81eb0406107c4da89c1137e26e464f8806883f248c20f42df99e626f208ec9c30cd60b7c40689b50eca18c44da892314ba19cc35686950356047426642df85be270a4aac91312a91e3e01f83d90622255c51d8c8085bf26c44c389c1101a26fc0888c9f136504464dc89810f421bcc44989b1007e1e3c6bb82df06de00140888a13092e06e45af495187fe124a47cc1ab196613321e9c3d312b920364e089bf138e2cdc5bf8503160906e60dc8b14822326d42f189b107b22a6c157884b12ba020c5ea80c7022238d2364c82116bd19ae4e189c10d9219ac4e388930fb2248441088f88d9335b440689b50cd6271c4e18a5d1382065433589c7101a26d43b2863102ea1b2402989bd138612ec4188950930f244c4aa4951938620d44b4480d936205fc15086c98d9219ac4e089c71386224c49f89510c091b264e089b9138619ac4e38989104e26c43648987081a102c1fa8409138619ac4e389b9130226f437989bf13622cfc1e8880d100e03dc6ae480d92422032364c9b30d9126264da87650c621c0c0ba8b5e838326e437985c30e6207024c3c49313790c563bb8314901b26e43c786f30efe20324b4cc4507520ce4166861a92c72d7c4e1466b8cd627024b0c9c30f9e19cc370888e8e3f19b45af410194da040438f4333936a18c43b2817512621f64339826d111e0ccc4a9c5e7131d107e3b28673083d19ae25889c316fa2c14281866a92a3270c0dc868716bd24be204889b09c91aee02984c30d8a119a17bcd031abd0b964e289b50ce6248c31882f705c90a8616682af1226085415043d180a6057435d83d08ee71dcc5c4480d938a264c10f880d0f5524b63d48d4e8ecf2ff43b34903943a1c9a47cc09d03722d7a47ac215004e255246fc21511bd20b6621882d13711d3e3a7890c8ce3228c33848df859a009c15046ad936a1ab459448d991523112347c8090d1d23561c681ed0dd922ce6a38d1c9163333c2f8471192da1c421f7c34707dd22be07a85131b41229e4e484fd1799223e4908697121d0cce6d689110666193a345c68b1031193e192864e90ff0c4427e807090f71c8c42ac9bf07b201f442a482f9a6620ba3cfcd71079235ca2f9ccff0be506d64e2879f036a2c8a3d9c9bf062213f41dd80710f6520b6404882c8dcb20245d1468b8dca1072294cc350d15051e0a3852890db056c26084668be715cc2f9462b8c561a721fec3fd133d047608e8582877726fc18884fd077521564df831109fa0eca428cc6f122520ee27e8b7f09d120de4e28b99085d022e33f808a830310240c0847f12191e263c48dc8905f1f9c68e45ed8d0217b2416cc4b0a231a0461744cf899e1442295c57f0a5520ae28c851513a520a6188836280af26d44988057153a298c1b7455d810e1572413cb7d1385209649f8da490431a1c487406983c60124034481b928217022a9ccff0aa51b1e02986c6902714d472444a38cca128a3cdcd010f35133e5d889f08887271c2678a470885203e0ab856b1bf62702403c9b310f2) (ReplayFast.packedGroup 6 0x27040f5851d02b62a5c26189b51246326c1368dad081229043df843d042a27ec68180ee805f270c4e0811b005e20d4505402f8156046c33f89c313822a5c36281e50156046c4e1867f023200bc4e081dd104626fa0f2c9b310f215c20eec67f152e25040fe89bd122627040f583d919e2041c08489ab02fa0144260803f055e05ec16a81cd1a5a15b45e9853b12ca055c22a815f03ba0794415411b9382046c4e186870d122d7a08dc11903de046a08cc9c70f42270c4e08119106a2f0208cc9c30156271c44987a1005e00fc4e081eb152e36b46cd8935127a284c08c80ab138636b44498d9b1a0e26f44e0802f041a284c01f89c107b207cc13f830b060a2574157884b17aa01f4684420d904626fa08cc9b31c6a21e42f18a9b1b120abc2b8899d0186212c1758913041a26fc0f2839901a214ec29a811883df270c41189c080d315d4034411b83de00bc01f89c3138207ac4df811b005e327c4df411b936638d443c82af0ae2009c0e68dab00a60174068853b0512046c33a895d09f22fdc5bf8a8683e7316c01341ef82f600be37989c3015626d43b28673124609b40178bfb10ca1abc676402f938602ac4da89c1071e0b944da89230ce609b44e18d771366089c02884c106860b542d881f109560d6431887651a2e2704013802f03d60f644d5830f138202ac0f5822713560f644da86310eca248c3398d17138635dc4d98027068600bc260805104da2334419878508120b5422f85b10956204c5bf81f303de2f4c140827116c60424415430f88be203c391877300fa0c3c1bd831b1b8203741b842e585ca26fa1c7c9c7112620d43d34343844e26d43b289230c6219cc68b89c31382009c0f582b7104626fa172c9c31046270215bc27b0326063c5e94227938602ac4da8d7713661d944e08673004e248c3188d1703d626f43c28a570dc21a5c16a85e90ad226744df83db044e0a0404384bc844f089c5624271810e2eb2113c27b010e12f2055c9c103d602aa0e0c9bf087a0c2c5fb84d109aa27da055c53d044e02ac4e381c111460ffc24b89830686072a0b1c03f137e0f6462d856b00fa1c74597835702c60ee2113c53d1382089c41189c2844f26fc11383d9073a093a113c9c30156271c0e089bf04e226d4339801307b227040138bd91146100c0438227093109c64df89c110660ffc4518d66838327040f58127032a26e429e89c1059a009c562412993722cac033804f12e5049e4e089c3136621e42b8853d00b902ae4e189c11066272409380ab0252254429e4129824e04a402888a30156224c19f84bb1382270c41989c9136a1d943188d6d137e0f644d5827113722604336867312462f6468b8241165a06540e082e51316144c07a83130b5e11d415b85e916bd0ade3798d6d137e1d9443282d516f2203c7144271938220cc4e48d6d137e0ffc38941299386270441989c901560ffc6b689bf025227044e189b310f220cc4e485710a7a0172094c9b90e2502ae4e089c31066272409380ab025209c4451833f16660c140e54271904626fa0e5c53d1a7904a64e189c1106627244d98879025227044e18833139214f44e089c310662724055817f054104a64dc85710a7a0172055c127067e12ec4e089c3106627244da87650c6235b44df83d9025201440ca81cb1302248c3398d1701e62cb413881c10a7a228c6b689bf138220cc4e48671015509c64da8765124618c43398241112627044c0805109760b542e88a6d17520dba0f3c8af1079072e45189b51ada26fc1ec86310eca0cfc4e08833139226e433889230ce6345c0798b2d0a7a02ae4da87650c62248c339869b1126270441989c9015615844a086a9181e122c67586fd135902ae4da87650c62248c339869b05b601446b689bf0976205405586ab0ad607c46f2834b07160b92094c9c1138620cc4e489b310f204a429e820d0ae104a64dc81951386270441989c90a7a049c4da8d6d137e0cfc3188765124619cc68b8b2d1366270436f89c30bc620cc4e48701119a224c43c83d909760834166802711be204c5d982a702520cfc20684710ad616bc1ae83130f321eac4f4412989ca121c3cc87590fd20e3c1898271056d02364dc882d0af6301c70f8149039602345b041279382270c41989c90b1626d4093853d1382270c41989c907fe125c4de8875130608342cf41278c0626fc2c589b502fe27044de87b7138621d441989c9098e168468889810c2a152409389bd13861f945af412788f626d4451803f02fe26f43db82db043204a40aa8217096e005c09381e70c5e12041c989f888f724fc449847b104a135c3d6822900a607041b74549938626f42c584c70b421854451854913690e4e1c98e128c2b270443a89b30ae216445af45a1898e180c4df858b136a27044e18833139226e42d088a3025205542a48b5f13720b6c4da817f138226f44e188750b9a11ec64788248b43131c4e089c3136601545af4549938226f43db89c310ea20cc4e4820d0b4224fc2a444c78c0626fc2c589b5138226f44e1883313920e2444c8615114604a426389b88c2b162c4da86fb138226cc66d89c3137a05fc30a868708f6209416680530c3518564e089c3137a083441246038ad227022d0c8e31429162e4e18a5d137915ee4df83d90ad62d522b8c9b30bc6280a285c69f077512364dc8215138e))))) (q (q (q (ReplayFast.packedGroup 6 0x223c2618409138e0e143df8df5063a056c28e837912e60b3407fc9b310f21aec2b88d0301de0932057c9c1138600bc02589b3106a20c45a989c910f2013c4de87cf01fe00bc4e089bd138620c441a804f145602ba07fc9210752243c44784090b2203fc19041038a7a23d2057c9c1152626fc5a989c9138e0ffc389404b809e01a401789c3138202bc49087d903d6012c6c589c7013a224c34486c88097270c3ec82db137a21d46cc86e1141226fc3eb89c70432130c0ad84670d76012c4b2832101fe1a1c3448b5e81ff270c3ec8921121e223c44f85e908ae1fc44ce40af80d2013c4e081eb0d21013e034802f138627044dc8dfb0de602bc02780f9193e01a2027c9b31c6a201c43c85e31526172c3bf82af0ae220c441a89bf0ea205ec02e853d01fe1f641d489c7037a009c1448d9307b6253c1ac85b112ba057402740ff93861f64490809d11261a2436440f99386270441189be819726fc1ec831106c6159457480830a0d02be4dc86f3138627046fd8069005e26f443a87cf0dc2032c4e080691b3202ba065c9b30ae2178c1ad805300ba1644418832f138e032c0ae82c51b260a2423340cb937226cc3bf85cb0bc61bcc0888b3f0c9a25fc420883f0e5e09dc2d38a1d0f461f32057cc9f137d01a601789c3136a1d9431881750fb219cc34e80690d5e1aa471886fd12a501a64da87650c6200bc4e0817501f226d43398765119a270c01787d90c6205d44988111138201a444988311952246c622893d0206270c4da8765019600bc3188175138201a44188c45059a19cc07f80af16bd040e4d988790bc60d6c0de88350fee0c54449880513aa25b44614069936a032c07f8d6d137e27040f589c700d20ffc09383f281ff270c4e081eb137a366452e89bf138e0ffc4198712819726d43b28631005e05d44e080f9019626d44e189b91aee26cc4e087650ce61bcc318802f02ea1d5c0ae8bff16bd03e64e186730fb220d444740cb936a270c4dc8d77136627043b28027005e18c40f58175137a25840ca853d05aa2b12057c0510976186c0ca40ab83ae16c40ae82d314ed024e4d9887917d101a64e38199102a0864033404f93ba1c9a017c9c3138202ac0f5802f009e07f44de80690126178c2f485e7136605f422d80ae8127270c055804f005e27040498823137d02be02889b905b6271c05780c59372056c67d40af9bf202ba049c069007e07f44de867f138207ac1ec80cb10f21e0c157817b004e024c449881b128236ac11086111349024e4dc8215059a05ec4e3815b0a3a13040ea848d1a06024c3b18b650d8a0bdc2e080c481970f64034803f03fa26f433f89b9138207ac4d982db00a205f410c8629015e224c6d3881b0442248c13f83051a120abc4d2802701fd03160118760815f26e44e3806702b614742608179042e0bda034c67f136a248c13686af0d52245454b889d113e1fb46758c72809f270c4e0804f0d0e1a245af404f93862704411804e80cf271c4b2831d066d013e4e180ab00ce01a4157803f005e26e416687e3137a1fbc4e081eb137e0f6407980af1372056c28e84c110da26ac094804f02f234246028bd2815f271c44989bd055e00fc4dc89c1059a009c0bd8dab03be11bc1a540699386270441180691366270c2f180ab00ce1fac3f68c45136a263c3bb87ef0fc626f44e08765004e2f64020863112460904136802f13720b344df83d901e602bc4e388930ffa26f44df804107b203cc2668583081e235406289bf07b22f6a062c56506960d7c4cc81f10626352437640af938207ac26089ab056e04a2034c0ab005e26e44e180670fc626f403487ef13820abc0578823137d02be01f89c103d60f6405781030106009c06940af807e0f6407982191b16271c449817d00a20b6c4ae81db023e0cdc13f8af9060224540a783f680d3270c0338861138602ac4e0802f00ce208c4da892304da1d943f587ed188a1d7c17487ef0fc626f44e0802717b201040f58069138e224c3ae87fd0c6209044dc89bf07b2086431480410fc626f402887eb0fda27042668583081e23542ba80d104f620d44b44069937a01444dc82db02b613042ee81d303da26f426089b90a3a056c16d8215031e064c6518d03066e1594147406797ea00bc4dc89c3015627040f58df719ee01146c28a9700d202ac4e18a97098600bc4dc89c103d6019c01780ab023227042b48c9f137d019e4d988790bc62cdc0de8b7f01860f6c4df811b007e02bc4de8067112636b46cd827f06160abc0bd8027059a077c6d580c480cf00fc0334069938e37543848833112636b449f8e231b36284c70289bd1a1a26d45f083e5037e1f9c53988ff021e270c05588931b3626d454b893f137a36b47028a13098600bc4dc89c103d60b6c20d817d07ee05540a780690bc602dc07f85650f3a0d2c69785d51046058a034c9bd02fa0b6c70289c3037a0f6c13f811f137e030c065887901f2050c034410f93662dac43c85e31a3e2dfc06181bd0d1e26fc6a383db188e1e3c32a8d1d04fe370c6f9830b1a9e2a0c416820910a20abc0bd82cd0542077c409853b1c5e10641838083021e034a034c08f00d1047e10c8800815f046c01f8a97098627040f5893f00cf26e428e815b02f60b3410a812500ce02bc08f411b937e26e44e081eb136a326c10084090a06361a08cc9b905b6) (q (ReplayFast.packedGroup 6 0xb344e3851d02b6340c5868c0d137a270c3f189bf1382049417b8923138e14740ad8215059a1f8c1ec8197159e0c3c6c9892f01de0a3413c803b179e216a092c1250cee19bc5af4125938e0c3c0928a96809726f44e187e3137e270403c88810b960c8409580550f6e24fc4fc8afd1302012c377831516be08a417c883310622df462980530d4a26d437a864313c621c41918aad0e5633e45e3832d06521dec10a815b1c42275423389c5123e2b22095c079138226f41a180bb017204ac2c88977071215ea095c307025626d44df89c3138220cc1a1897907b20cbc0bd82af007e01e44de8881016e2dfc4e380b901760a1451685cb0bfa23e40144343825626d401f82af137e0f64043885c863b26d43d989a6825704ac4e28b7f12b504ae197853d00f227044de89c30fc61b8451689c70b9626fc1ec830711020bdc09580b704fa0a1414680bb01722dfc41882d91396164422b85fd008223e4014412b865e00bc29e89c3137a270403c87e30dc226fc1a182ab0b660c744e5866f16bd00a64b289bf07b205f4043857b0616031c095802906950d0e3f183d9032e09e44e585e10b22115c0438498865f209c4e089bf138e270c419832f017602e44b289d0865f08240178af486432514687431d910217842c882c2862b27045448b5e824b130c4a48124860f27042b4802f05aa02d418382ab0b650c1e4df8307016a01e40c7819304f215ec04381f901be1e92187c40907da1c92183c02f05aa02d42dd42ff95862e3a174c18f04360a52129c9270fb236ba062c9b50c62224c12089150ffa1dbc3b8825280cf271c4dc80c500cd01e603c89c11046270a077c9c702b614743df843d01dd01e603c89b31a4d01e64e180791066270203cc02f00f226cc58889b3137e01e410c818f032615ea136cbc111b501e64d9802f05aa02d403c82ab0b6501e601789b30d7e26d44dc807915120ba44e289231386065c0c781931b5a2f041c3857a80f300bc17f8a2d138626cc13689c705d227144df82d5016a0aac2d9818f032615ac4d58b0f16ae01e4028c9bf005e0b5405a85b313562c3c03e83d90326063c2b581970d7e26d4318817d06161d140a884c100a226d449182d517a616f424c834d069e037434c837303da0bdc0e942b1937e064c0c7856b17a60d44158430185d60cea17fc02f136602d416a85ba84db00bc4d982d5016a09b415585b285ef19a4532426d9bae356c17b853b0a6a09e46c2826c85ef00bc4d982d5016a16ea136cd47005e31bc5b686f913661afc5ef81d10a1a176463d8d0b158e2d6c08d8b67023e0ba44e289c3137a065c5328bf5136a248c3c28409137e064c0c7856b014e083432a8c411372370c6fb80b507b22f2c1a0846104e2353c20f8c170a0632d404385a9171a09b41da42eb877a0f0c4e942e9937e00bc4d982d5016a256c1ce839f161e0aac2d942e59ae235cc1e083c9146d0b6e6eb89c71bde37c46f38de914fa376c2318788805f270c4e08823005d0b164e284a50d810a0e5418282856f048c4df856b10f50ac64df83d907662d6403e8b0e85430dac1b283e8851f071429642839a9e09c60ee8d6505de0784138427b80760e041ab4277906a2f02017c9c316fa00bc4ad89c484e324ec2aa8adc84db05a451e423583aa37bc2a286510389089e0ea8a190a5a1f740e24217929607943108dd483c737240f1420d9a1626f447f87c10acd07ce68f89db17e9013e4da8819009e18aa0f7c8b91bd907ae2a5894283cf152c6f041e59696250a0f1cb4b1bc107866b58d7e83bb35a448541db89de235a005c00b11ad075e3e188d683ab388c45f41cb9c46231a0e2ce23118106fe41d89c88363199c4d041398e8e079a016c02d1369006e00d813881571aac055406f9ace2722036c4191369018e031806d00dd06ae43f89be83332cac4db417d8aba26fa0bcc833080105c60b88173036105d61f58a9082c714dc1ee414f894626da0a1cb31138904a621689c4824f1cfc4dc4123801a0ac208fc82f09b5046e215843e80f701ec3a24119840213fc11a411186fa01a2087c92111262e0c5c08985096a184c4b789d68207259446589bb0a26361a07fc30504fd01a603489be815f00fc05740f9938e056c28e84c1137e37e403e81228197271c202831c815f12940e281e1019501a618384f903550186252882880bb13841a5404f90321b8c345404b904a26f2017c9c1138600bc08880690096013c4cd89210fb207ac5fc867f0812227444f8b45138e2a5c07d89bd098a1b0c35e8939128e06f40bd886910ce0f6c1578027137e01743df8df502b6147416682150a5e03fc1a08a2080bb26e43798902809f270c017804f17f2012a027c069009e270408189c3138220cc4e4404f809601a44e189c1137237ec3be804f10f2178c2e582af152620c441a89bf0a7a009c02e8e0101a22fec0208acc809f270c02785e9009626e44e08bfb16bd013e02789b300a201a41a489c7138627046fd83ff005e0abc01382d50fb2072c07c81bd068e0e7460583db05fe0d040f1871c809f270403484b11392013c4e08102809f00bc4e089bd13861f3c25889c910ea012c4dc82e70de61df429e828300c221dc30f404b80d200bc4e189c1009e012c5a989c9106220d4057810f00d227045a989c9009e040a087c9210fb20ea43eb890f013a) (ReplayFast.packedGroup 6 0xa44e389b9059a14740ad8d03161a012c06589bf0a7a0c844e289b5124601e44e089c30982065c13c8b0f070e01f401587ed0d2e0f6464380510d5e12643494051860e00bc29e89b5032626fc0c7856b009600a44dc80cb161e01f44e180791382271c2608321138a28b41668b0d0a3a056c6818279070e00ac3ec87ed0d2e01441ec80f90fce351c67b8c6f17be2c7c215871718f61f8c6868c471a3a18746b1865500ce2dac6e18d851bee375c6ad8bf51a3e02345418d4f04e229e4230405189a616aa015c197136a248c4e38acf061e272c44f80ef0bc226741ed8a78805326fc4da830700f227044e188790096271c26085cb106600a416680cb02b6014405b827d016a0a3405d80b912f21cf46fc896503322b9c01583890f7e014c076834b133a17f41ed81c910622d7c42f88f905b2324a028c029005e0b342da89bf0052014467b804507b2012c3f3802f0246271c0ad80cb059a270c183853d13820c844e2883300f2172c6a38bdf163e26d449186311b8636146fb8a2d10f213046eb8d5b18de065c0c78279161e15ac1c383ad00fa086421580f9153e2dac286814900ba1f8c3f587ed1782282c68686970dee2eac1198bf511fe1c6468f86551a8a202440c8273120a31ec1778c471a3a28642aa8c751296075429681c50ca237bc47e803b00a901760cb89b51246271c567830f113a03343df4055979e034a028c02f059a26d419089c5060e14f451680791382270c02580510a7a1f644e3815b01960b344918a2d0982065c0c7819304f22c3c567830f0ad60e1c03e8219153e1a5c3df8df502e2178445680530f4a31fc0e94051853e0b0441a87d9138a26d418e86770cde2d7a014c9c3060e14f44e08321138a20cc03c85cb137e26d44918a2d10f2012c4e3883510622df416c8051016e09f414280b5051a02ec05c897915b6272c48881bd07b626ac3918157036e04fc2fe804111f200a2028c9c316fa27044188835005e0c1c29e8321138a20cc6a389bf17be2c7c4da89230c62370c6c28df7145a375c4e3804b1ab631bc02a8cf702461f9c1ec804500a2037c02e87e30fda2b6c5e08a0b1a1a1a5c37b807d04662fd447f813902ce195447d8ae111e2000c19589050a1a0bbc2ec8c7b188e347450c855518ea252c0ea852d038a194416d8d651a9e2a0c5b388091a3e0aac2f58b6a81bf26fc02a83d900961f9c09189c3138220c44da83070a7a20d416c8321138a20cc03c8d471b8636146fb8a2d138e13046eb8de700ba1f8c3f6886115b62f0450586970dee0eb403e8bab02ba110c18d8cf7008a343447f865517ea2f7c0178c6f0556037a02ec0510096271c4df89ab0246270c4e08831136a0c1c29e883505b22df419089c5106601e42e589230c620c3c1ec802f0556021c6bd8503093213a434a851f0e1e1c2c5e3405180aa33dc022804b138e26fc4d583d90fce00bc09189c316fa27044188835060e14f419089c51066351c5ef8b1f136a248c3188dc31b0a37dc51684c11bae356c03c8c6f031e09e458783ad00fa01740b380cd0fc61fb45e08a0b1a1a1a5c37b823317ea23fc09c865511f62b8447880030656241428682ef0bb231ec6238d1d1432155463a894b03aa14b40e2865105b635946a78a8316ce202468f8b6b00ee014202ec9bf005e012c4e3805513562c3c03e8307145a0eb413c8cf7008a0f643f389c3138220c44da853d106a0b645be8321138a20cc03c8d4717be370c6c28df70982375c6378de700ba1f8c3f688611782282c68686970dee2eac5fa88ff02ba1954221831b01bd017613c8a1b136a14f416c89230c62271c2608acf13960c3c44f85e10932019453c8699159a115c02e8053063635341a5405d937e271c221859b02a2134402e40cd943626d416c8923159e272c44f85e10932019453c80cd159a115c1a58c7f00a6352a06fccf71ab6270403280cd08562e940a480df101207cc19440559386270441889b5005e0c1c29e883505b201e42e589bf064227144918631145a21e402589c709821f6444780550b9e0c740b985e10af215f43ed88ad058236c41ad869900a60f6c1928125056217ac5e280ab14ee17fc0f881ed0dce137c4a7865306960b2c00284e3057a0dba158c3070a7a270c3ec89c1106a20c419089c5136a0b6418e82c1138e0c3c4df804b0a060ac2196c77b0f262752194cb6705050c8e4198b7d1c410c864e089c31046270c5be895a863b26d44e5857d11990c562f78d0c860f27044e18823060d07ce5b58b1f0a1a176463d85f31a3a2d9c623880903e63432183c827041227044df89c3138e20cc2818b04844b0df41ea8362837f370c535412592ea25fc2d640558fa2236c16c86970bc21fd2025c9c10096208c4e1404b938201e44de8881005e26fc1ec89c30fc6012c4dc82cd042a303409289b502f60abc01f81cd0d6e0a5429d8b7f0dc20c744e2822500aa24fc4fc86a512ee1d3460c838914261cf47178305037e01a2112c02f024a26d402589b9059a08544e086b716fe12c405d89c70a3a2c3402f822509d106fe1cb8356824b00bc02589b9042a30344de89c30fc6270403c812500aa24fc3708306824b012c4dc89c70a3a26fc4e08125138a0fb459b81be860f1a945384229842a0b344df829505d2064c2b58855114d04ae3f18e0e824b00bc02589b9042a))) (q (q (ReplayFast.packedGroup 6 0x314c07482fd1079019e1ec89b900ba27044c085cb112621e4017829519560b4c16186430bfe2d7c47c88350fda06e446d8a1304fe11745908b42806701e4014802f138600ac0bd82af138226e42e5898100ba01f402a89c511261afc43c87d91242019c29e808d005e271449087d900f200a40bd82af138226e42e5898100ba01f444986bf10f2012c105821b043a017c40b803305a61dec3c9840b100a06f407a83130fee2a9418f8887111a190c1e889070e95023614a8cab05a618f441a80cb19aa2462033c055138a248401789c30fb200ac35f8079005227040bd82af1372172c4c0805d00fa224c43c89af013a06f41ad883507b621bc66a832d11ca03d4189817c80bf27044dc85cb10f2019a02ac827009600bc4df802b055e270402a84fd04122d4c02f85350a7605ec42a81310baa02ba03ec9b9016e2b0c5e2864314ed017e0e184e7017602e45cc4055809600bc4df89c300561e3c4e0802900a200ac02589bf0f1e249c4e187d900f2270443c80291372037c544805d1586015402e89c1106a0b6202acdad0a7a2d4c7274051924e1f6410a8c0d1b5a19bc02a402b80be012c0918051138a00ac4df807d09ba378c2b5407d80a2256c4e2405f80a22714017802b1382270c419822880a3017c0158215059a012c4df8051024601f426e84d5073a0e7c2b58b0f02aa259c111824c80fb351c4e08029009600bc4df89c3136a00ac10a8c0d015633dc022812b1a1a1f9c47f865507b2224c4918d8501aa370c318870900be37dc5ef8d5b18de20d4419883105b209b471c88db07121fbc0468c7b188e34740ee82ef00fa26fc1ec8dc3136a248c44980ed0e1237dc4748e25018a24ec6b8822680fb35cc50c855503ca075429681c50ca237bc63a8dd51c4a080c03e8138819b33dc2f98282811b2c7c215871680a300a401789c30056085460680d5059a0a541748193032e02744da812b124603343f7889300be36142bd8cf7008a26fc1ec8029009600bc10a8c0d059a0a540cb8da717ea0ba40c9856b1b8626d431887091bee2f7c58f8d471ab627046378015017201f410c842b00a202fc09c8b6b0e2e37541208d1711d2347c63d881901e602340ff40ed81ea0c4c57c89b5124618c444989bf107a04e4289808313ee0f1466880c481ab00bc015804b137e26d4014812307b203541c482b70ad6093a06ac9c1138608546068831112627044e1883504d903164da892310ae213c06286b081570274337805480bf00bc0158215181a26d44e0804b138600a4544805d00be00bc4e18029136a2a2402e89c1005608546068893106a09b202fc055024620d402f405584a619dc5af402b936a270402589c3005226e4544802b0246015429e805d0156270c01489b513722a2402e80550a7a2704449883504d902ae41a805f937e271418884fd07b22f0416c8b7f1b5a21541dd81ab12662e646d9869f1476383202ec831138101560258123138201e44da89bf138600a402e80b9104e015403c89c1009600bc4df89c310f2017405b8029136a26e4544899d104e02e405a81231302172c44989231066082402f80ab0172012c091818f0af502ae14a8cab05a618f406588351062217c6ca4055938a0154419805f89fa33d202ec05d041101564df89b9151227044c085cb1386082c10d845f01aa15ac000805500be2f02015c029136a26e454489c1138600ac29e82530cee2d7a015c029009626fc4e187d9136a249c06689b9151227044c080790b96212401580b7104e0d6c0de8b53106a20c45af82d90b460bfc2be8dad00a612ec05580ed10de26d449387d91302224c3188605119a246c34c893d0ede28742d686e713221c42076c9c501be1662015c029137e270c4da892713722a244e080ed00ba00a44e080791372172c4c0820b005e26d449389c30fb22a2443c889310622b3c56180ef1382270c01489b513722a24015838516bd00ae4df84fd00f2270402589c310f21f6401489b513722a244188b7f124e224c56785cb1302082c06a821d04362e64015830913ee20d446d82ab05b20bfc40b8bc5048e373c18f82f9090503be10f82ab0ff22f1455a824681db271427e80df106a20cc4188b7d16be0b642cc8bb51629037e0258029137227044c080790b96082c06a8123043a086c4df84fd124e270c3ec8a89138226042e58b9908be15ac000830913ee20d416c82ff1b5a373c40b831f18a503360ca81971b5902f601489c511260f64017804b024627041578b7b1372260403c85cb02f61afc4e188790a462f1423e820b14ee00041828643017a09fc033cab500cd032e55a88cf1192314c15e85f701e9019e4e289c1137226042e5898d048e262c3d780f505ea314a02ac05505b2017e41a89c080bb00bc15581c280ab0cf44df830500020f644e085cb07760fec18f883518a60bfc3584051938a18c40ca818f161e321c2b5807d119604e2015c02f08be0aac0e140299382270c41189c3138220d44df802b13860c1c4e0883312f2271c05d80b912ca0a1405b802900962b6c0de8b7f07b626fc157817b0a6a14ec4e384c1007e080c0ab81d903820f4c034402b80521c544df40299382270c4118307145a012c4e3802913720b340658b0d00560a3405d805f0e7a088c4b3402b805e0c1c516802913720b3401582ab053d00ae0178307145a) (ReplayFast.packedGroup 6 0xc663f787b485fb2a0414142659a3a07741778cc3056e05546b284c90aaa0f2c17e4217988e371468e81dd05de085c6178c5718b20cd413287490006132450c830d9276155418642179b8a17cc1548a811bce37a466188ef08da05546b28003042d0c3e546884510b20eea186cc75060f075413881c50a590c061f683308157250444980aa850722c40ee82b705de351c49d87d50505074e10a8e2113560e7c0e9428f82aa15540ee8d6505de0664147413b8276046217ecb17014f029c17e89c485ff1e6c49642fd9b8a00aa129c555005509061208af104a50bd63ff859310e1085e2aa82f48057078c10b81d5005614b217acb1705e9033668580cc85eb27146e282f4811b342c04689bc85f3245448887ed0d490bd60f1821703aa1514015c1c504e200ac3108dd514d50a3e0f281e3051d0ba63c58a5509290ab63c18c45131d0aa66238a811162077415482ef1a8e24ec3ea82ac8553330c16081550551017e2ab805e856f22c466182c102aa0ada16dcd4719850b2e4f1836f0c721caa161cdeb04f10b066ad825283732e1c0dc42a985de24ec15442b19a3a0ac202fc94b00bd0ade1778555056d0af62aa8157014f338c4a581d50a5a071413880a700550a0e50c81d50aaa0a0c29642b798ea0794147c27304e20a3a158c93b055b2864154c1d50aaa1514141cc7504e2071213ec6590df21d9a0e5cdf1039500ae6f8802a84f337c42af42739bde072a138cdef005509b66e58dda84d7372445d42559a0215ca0eacdf703a9077664281dc84a7175c0ee424d8caa0772123cc85120909062eb89088237046c1394235901209ca119c7a90be108a63d48d50844f333c6a842239c3226c20b3c6f302cd04e60fd8138800f1e7c0034103820609520aec15d13910156524805480471c144e4401b8046006a101c103169d070629e81c083ff0ffc187404b809626ca0f9c19d16162e5c0fc4009928e00220f8c9c5062213f425283fd006e15aa048c39f012106e60dc833883830ffc0e041ed85d60ec20f3c56500c1077e185830082eb2c2c0ba41d98b1e11620e9c03707e1070619f8ad8837f2fec5af40a7814e06fa0dcc63f0c4d06de08d8c4a83332c5c6e68156832f09ac4e341939372170c398873a831f227c4104167930219143be858482bb2594198415b814e370a0abc8831a45055626581e082a3244c619413f8e72298209cc2a9004e207a086cafb021904ae2a78244824b119423489d2823b0c5c224834a822319143c686d2821f0ab40b2410d91120472081c48f067e0c341bd8360807b0e0401e40f98cd2094a079cc2d19620ccc00c8c31183a03ca07ac4ad072103565f980d5136d00f601e806081e72e1412240ef938a143c21240ed93661db42e2867881bf31843c8850881ab26d45ef87d30e0d033620f8d4e819726dc4a4866907ad03164db894d0c8a182205ec39d073e2c2a057cdcb03cd02ae4918669122902a60f2894b0e12375a053c6211725023658b8dbd0796156c3e3407d88421f1203cc03f0b2d01b62a18b08805300a44e489c310662702034c38118cd013e4da8dd3083a013c374850480ab102c206805480cf102c2068b2680bf37dc11a40558e7a11f2028c4f7074d012e43c83188067248c527402f821a0342015cdf70ca100a601489c11046270a014c82700a2012c01789c31382356c014802b00aa27146e1803300be0b3435b80b9017620d45e083890af5017e4df83d919ee0b3435b80b90176270c1578215181a224c38486bf16d61be40bd8a7318de2cdc41a883111b62da45f083e501522fd468f850d101209cc63d805f142609fc18288a50e79017e6a380450ace19543f38d851bee08540bd89bf138636b448b8c1914ea34344f98c47120a34741778a190aaa07940ea852d038a19446f78c751baa040c1014051805e00ac01982cd0d6e02e405d804b137e270c6c28215181a37dc0148055138a224c3848dc30d7e2dac37c817b14e601e44e08d471ab631bc3ec892115be01443a6899b16a626bc60c8bdd17c20f9449e8bf503be2d6c0878d0d0a1a27cc6a1811b03b609cc63d853f1ac6047c32a81dd14320bbc2aa81e503aa14b40e286511bde31d46ea851d0206259465a403380aa00ac4df804b024600cc29e8493017a02e439b4033805e00ac0bd8033041226fc1ec81cd007e01e4014804b13860abc4e089b90b96260402e807d00aa271435f80670a7601a43f7806d137201e4014804b005e26fc4e1805d00d21fb437b802b00661f8c6fb817b1b0a351c63786bf16d61be453989c110922fd419580a70a1a176463d8cf70ace195409182af0b96260403e8055138a20cc44987091b86356c02f8bc5017202344dc89c115122d7a046cbe11a3e20245b380cd1baa20d456d406d9246284c550811106b901a60178079009600a44df89c300561afc0bd82af00aa27144e089b90b96260402e807d006600fc10480670a760f640e68893106a236c0468a1304fe2c84550830b00d201b41df8503150d02360178c6f005629cc35f8b6b0df201e401489c110922fd4195804b137e270c4dc805d00aa2714449817b10f20abc2e5898100fa20d446d8be11a3e20245b381bd1bee36146a380a70a1a176463d8cf70ace195441987091b86356c6d689171832335449e8935019a1dec5e28dd51c4a02e410188d11142)) (q (ReplayFast.packedGroup 6 0x1cc4da8189055e02b424b803f08f2016c1ec8029136e02fc19f81b502e22fec5af40bf939201540cb8073136a062415780ad092e00fc23c805b1366270429e89c3005226dc4de821b0aa2276c17085e505e2183203cc9b9042a086c15284e5067e1e647094073832e270402a8cf7008a272429e8c6f1b0a270c0148bf3136e1f4c03989b9188608541c784e5138e37546ad851f0a36145c10d87e7017e26cc5b582e90cb209f45848c7b0ace058c4e28dc30e12224c12c8d25043a3434623821f067e14f40c481cd054a01e210fcbdf1a3e20b454088b105820b6c1778555127631d41398545038a0b0c535821f1a8e330c0ab881d16b6169210fc823138508764498923136e1f8c3054163867e272429e821509ca145c1ec848f0622058c1a28c690a6631541be819d058e0a5205fc33f042a0f6429e8029136e02d410c82cf15da273430780bf05661e643428b0b060a0d841af80411251086e0cb89c90a7a0854272851f071e27044e1821b017a271210dc029136e271c4de87b7060e2a543208b5e80e7065c01489b700e625e41a6404780760e040234213867e123c1a340739392065c01489b7138214f41098215071e0d6c27289c5047e090c6888295137a067c0ce833f0ad601cc585830515a9084e01489b7032e27044e4853d10920d244d941979382270c41189be832726cc5b68ac70f2d04f64e38637060e1bbc5ce406989f6110446e405b8312125c01f82af07b214f405a8a0f0a02086c10e858100b501564e4853d005226dc03489b5031204f40e089c71382065c205840d00aa2c9c01b8192832f0d64034813d138226d44e481c1138e0cfc4df81cd031200fc1ec853d005226dc1cc8215054a13943cc8061072e27120c9ce47136504f603489b506b226fc4e48029136e04f41c78691138e26cc2fa89c0827b04f44e28069136a0d644df89c90a7a270c17189c0827b01a44da8359137e27244e18029136e02f44e083a912f20d92034c359137e00a4034838f027a27144e389c300520e4c4db413d871e271c1dc89b6817b272410a853d066901a64e48359137e00a44db821f078a0cfc4dc8359137e272429e89c3005226dc2478311068e19a403489c70c8a25041e48927042602f444989c10326260409e8259190502f64e389b90a7a0fd401489b7091e19a44a08213124e19144df84fd18d627044c08399017a065c4768302843f0f444e289311392270c449821f138200a44db89b9066224c429e813d0326320a1e8c9c712f20ffc1a643c9937e272427e831107ea123c1ec853d033e06742b58855035619741dd8bb90d3e147c66b43c5805227241ac89bf136e0f144e3897907fe0d321e2c029136e26e44e189c115120c1c5af435987222702181c92706b2271c3228303190623144bd434793920fd429e834715ad0f0e01b8b06878326d42bf86d9140e069a1dfcd1f06490ef615581fb0b52006c2ba415382a6360a1b2c53d06c9069e0d389b48613272410a89c316fa139a0dfc9b90efa1bcc4da898f0bd206fa0d7c9c9042a148c5798181030e315209dc7870cf9045e09d801b022d04ee5f989b71a86387c36e8563000a020c09d4137938625043a682af0fb213f405a82cf0432292c2d98c7d0a7614d43428181061203042538137035e034421385748773270c3ec89c9042a13f44f08af716fa2eea1d4c029136e21244d980b50a7a0d921ccc029136e21244d980b50a7a0d92027c9b51032013c479897a872f270c5eb867b0d062d7a1c9c893155d0e4641189c2869b272429e82ab1b1e08241a6411b846a046c70e8a43022d0e3e4e483ff0e250e1e0208aca80cf14f46c7820900cd06de5b6865917e626dc58d81b715a232f21bcc9c9042a30fa1b9c9b310fa34da09ec921055e224c55f813c85c727241578029136e06241b2813d12f10a664e4850304122c1209ec9b9005226dc4a088930c8a21244188981136602d4507813d0532082c17142cb835206940d0878d05950d9610488b685c326e431c888b041218620d3c57f1ab1064e4dc85c3034e066c01489b710921914418898102ce26cc5e18193016a0b8410586f7017e17e205ec029136e21244d989b9130219140cd81a70326170c0b3820b15522f0c05e829485d326dc334894105d10d6e4e4821507ea27f4272839f073a08fc5b8413d8d0a04f2158cdc5138a1f2432d82b0842700a44db82131b520ba45f6829886b314ac4da434f936e1de43114349869227221a6c0bd052d065e01489b7138e21244d980b51372065c1a7834d14dd0d3e01489b7109226cc4dc87310b86064c21b8c5c869b320c109829886933054104819f033a273a1a3c9c9033e06742b583ef11090d0e32c8bf3136e26d45ef87d31a3e32f219ec45108a625ec001433596fa1662198c8e912f50c86585865e85db0ccc17683210b0d0cbe204889513a10b3616687951226300a076c9b70efa26f44a680ec82b7056c6e2400b8a86002a13ec27d0a850cb656389b086532c5c02f43258dca144435a854686430ccc00c8c1c80bf1554671805e85b728640aa87d505b50a3e6e18282814f15540534229916233dc40e8229051d0c7e46c874e814f155c053431d973217542b5896a85e727143228941130230ac1798aac860f26f443a85cc83cb26ac71441e383ca078c183430f8b860c3a0ecc1d91365) (ReplayFast.packedGroup 6 0xaa402d8cf7141a20620b1c9c507da19a427e8311067a09446e98c6b08521b645098cae827b111c1de410f924e173a07ec9b70db21b2a07cc8ff138a18843348dc51392361402d82a904a2283467b40c1936e19a44a08a89018103be4db8669138e250454480c194662d7a023c029136e270c05f89c50036272418884a50f1e1f6457b886a803b00a44db80551382001c334878d12922b9464a89c30cd22d143468acb16bd006e01489b7000e1e3405f8055138626f4553894910fa2b942ca801b136a0abc01f89c10b9634ec3d88ac31c02034200dc029136e26f42ca894915ca2a9c3c68669192a27043d88ac316be115c3468b44800f078405f89c9138a13f418883d9136602d400389b502620abc01f84a50a02006c01b81f110aa0eec2ea8b99007a1a7a00dc0bf000e26d401489c3136e270400d823f1391006e07789c6800f27040148b6d136602d456381e11a8e02fc4e4805518de270c5f989b70fa6356c060804701fa2f7c0c98c6f00522fcc5b68659001626dc3e9827d1386272402a80bf03c226cc06080fd17be347c11a8c7b08ee011c6b18d0d0fce27144e08d5b0cd22b1c6a383111b8a0f646c289410c8a04f46ea8621000e1fbc3ec8af919ee311c5ad8d1d1a862a0466182291aca058c60b8b17021e31044f98a2d03c5001e4e289c90052015405f81e11a8e26cc5b689c1136e270c06080471a1a03f46378bf30cb2002c3e9827d17be347c11a8c7b08ee358c09e8dd507da250433480b509fa0c443f083d9000e08246178cbd18820aac00d808717921d1400e87b50ba5001e4e289c90052015405f81e11a8e26cc5b689c1136e270c06080471a1a03f46378bf30cb2002c3e9827d17be347c11a8c7b08ee358c09e8dd507da19144a087e71ab619a400484fd0622361408f810f0a7614d407c8dad19ee247422589251502001c0cb419383262d6c6a14193938a27244e386211bae2fcc5b68659001626dc3e9827d17be347c11a8c7b08ee358c68687e7136637143f08d85023e016c126825105de06840d8800318da36d45ad8c410325078e155801a832f330c0cb410f938a27241f680b5041216ec1cd810f09ea0b4c16b82c9087210cc21d86c715d231ac1b883e1177d06c64e286211a1a19a46e289c9198e330c16d8d650aaa078c58b819904a2283440e413d98de26dc3e9865917e609f45ef8d1f046a31ec3f38d5b158e27141888dc507b236144e1813d0fde1f6457c8cf7188e2d6c6a18a81050636dc132413d936e19a44a08645069e31bc5f986590fa609f45ef8d1f046a31ec3f38d5b138600245638d8501f236b467b891d124a311c20e8d1d1aea28640538b171aca330c5408b5b1a8503f64e2878f0fb204f2023c0c1005226dc4e18055017e27140f089c11ab626cc05a8ac716da351c4e48dc518de1f8c065813d008e31bc0148bf316da196400589b70fa609f44e480bf03c226cc06089c300aa1f8c09e8bdf1a3e08d463d84770196270443a89c51ab602d45638d471b8a0f646c286ef03ce18841f6825103661a942c98b5b018a1acc1c181b1138a0fb44a487e30cd202d427e831107b214ec07c8b450f6a386c225836d06d613c407e41b19a8606c42c68ca6836325c4620894913861f8c3e98c6f1392361460b8255051628642aa81e3162e359417f8cf718e21a9410481b083cf1bbc3db8981136e191443a89490fc619a431b8e3f05ea1acc36682fb153a2df41874047938e375c310825103ce31045e48b5b008d079e5f98659001626dc3e9827d17be347c11a8c7b08ee356c6a387e11b0a0d0c617858d1aea0bbc49d81d50a5a07141388c750aaa2864145825516b6305a0d9c949138a0c4410f413d816a271427e831107b20abc01f84a507fa1e3c0f8850115ee215407385d503cd030601489b71386015405f89c503c227046ad87d317e62db432c800b04fa26cc05a8ac71a8e371463789c91b0a26f409e80cb0c4208344e289c9005226dc4e18055138202fc09e83ed137a26cc05a84fd06220f64157803f039a12940608501184a174c0d985b3056a0e542f78c80841b2f7c68f823518f611dc106823f1bae09446ba82ef1276075429681c504e231d42aa8a1909b62d6c6a14251938a0fb4334833d10322f94635803b020a284c6668490847f26f44a487e3138a0c4418386ef0d4a087e12882f2843b0f841f441e183c2270210dc8e11385078641189c2836b1f644f041ad852a060c4ec40bf817e27020cbcd65162e058e6b28dc5138a09340f082ef04a5052e62189b90686144207aca651379016e6c288ff023e093450c805a817f0e444df407388ee01ca023cbf316da1964005827d138a18844e483ed1b8a2b1c4db87d318de2c6c11a8c7b08ee01cc6a18bdf094a2c441e381ad020a011a039cd850b1a01ca03cc6db147a2efc07a40739aea0bbc49d81d50a5a07141388c750aaa28642f9811f062a33da034c33708aa23aa02dc2ef061901564e4853d00aa102c206805b1372085423f8bae80b7272402a83ff138e102c206873d0a7a00a44db805b08fe01cc23f83ff138e00a44db89410816103439e853d0cd201a422f82ab052d01ce4da8b2702960f0c10589b30ed2270202dc9c900aa0ffc1fa89c5005226dc4de8d111381015602a89c90a7a065c03989b5007e06240e680791382270c4e48055032e)))) (q (q (q (ReplayFast.packedGroup 6 0x271427e8b35026a2e62017c9410cd2271427e831114e2195c3da88a911561a7c56180c316fe0eea012c9c3036a250433487e30cfa1b8455587b507061a941c383568043272400f85350a76015405f83d9138a0c4401489b7000226e44e0800b136a19a44a0801d138606d401e8c6f17e62f7c58f87d30656150c5848c7b0c3a33dc2b387e71b8a310c6c289b316da2f2456382cf0432052c6ad846b0aa6008405a83d9138a0c443348941036a00f427e87e3005e195c3da85b3085e039c59a869f054e0d2c150812480433434540822916b6169200fc055017e0f644e28311005226dc00089b91382002c4da8669128200744e181b5007a31bc5f98bdf163e1f4c1958543161231ec30e8cf70ace1f9c4e484fd1b8a08546218d850602356c6ea801f1386272427e87e316fe2c7200fcd0d009e007c01080830556363408c8b6b0686052c1548133042e379c6a384151122273c05d8024809f31bc5f98bdf163e26dc4da87d30656150c5848c7b0c3a159c6e289c51372361423582a9029636345b5403d95f20c6413d402f836a250433489c509fa0c443f18e330cae1ed405185d5166900760008029136e015405f89b91382002c4da89c3137a0c1c4e18aab106a1a92005c9c9138a13f41888215007e073425283fd001600bc4e189c9001625044e2878f0fb213f418884a507fa00fc15783d913c2390c038801d004602e405d828d0baa2dfc41b8cdd007a0452017c9c712f238841f68c23093a26ac1cf844d0baa31f411282c68047271425283110ada1754030837b0aca2a640c080e6803b008c0d7400b938a12944e481cd007e0abc27e8311001626f44a489c30fc62714252803f055e13f4188821507b211cc16f89b3016a0b3c280829f030204dc07387748017271c4bc83ed184638dc017400791260f645b780ff157d000601489c31392015405f8007136e2fec00589b5003a00044e0817116bd011e4da8b6f007e0abc4db89411126339c50285c10e52014c02c8a8e800300fc15783d9136e02d4072856d01a231f42d9810b00020c143428ac3008e181c4db4047937a26ac13f884c803b02fc00589b5193e26ca005c0bf00aa00a44db8007006625e44e0800b05562fec1ec89c3010e088c5658b5e8037271c28e83ed062e36d40a988eb0aca130c2ea83370b9e2bfa005c2ab18de00a45f98b6d0cb2002c4db87d304fa001c4e189c100aa006c5ad8b1b046a31ec23b82f71ac6272405f8033138e26f44d587e71a1a14d429d8a2d13662b1c6ad89790cd20f6400e8bdf1a8634cc02389c310462702023cd47023e07740238c171882086453385a912ca01a2023c9c305ee343400480331bae248c31886691b0a331c16d8cc30aaa155c05382bd1aca207458b8803034e013a00ec3d917960d044de89ab007e00dc2b680d117a62dbc63e80e301c2101c2b283770e39006e1558c6f16da2d6c0148bf313662b1c4db87d3017e015400389c3006625e44e489c7008e26ac02d801b17be350c32c827d163608d463d8d8513821f9c090858d018234346998d5b1bae248c318866907b2292c1a0829b1796310423082d70592305c66388b105820b6c2aa855700be24ec0ea852d038a09c463a8dc309fa0fb40b284e709da145400e8ae907b20d045e58317074a0eac0208dc10d32042403c401d9a8e330c00e815707822072060c2f7136d00762aa855718de2db45ad89b3158e350c1ec89c906820a5c5e5801d08c2359449d82ff03aa33dc29681c5010e140c53385a9139e09c425e8353014631d41a883a71b861154218405b84122722023c055005226dc00389c305ee26f200ec341179611845f2832880370abc01f856d1b3d001e05f83d91392271400d801d136a04c4157803f000e26ac0fb873d136a12945e981871531001e00389c3139202fc4e281e1003600744e088790b96356c02a89b50f1e1f64157813117c21f9c01489b70f1a351c27e83111b8a0f646378bf3138e375431b89410c8a26044248e47008e2dac0b8865904fa347c37b800b050e0b2c398813b1a1a2d6c08d811718f611dc03884c900b620642c48ab713ca08f40fa85b880e727244e284fd006e07c40f2407181062b4c0384023817202ec0114047938a04dc3c7401d80361f9c01489b7000e1e340f08d47017e27244e284fd062237143f0805518de270c5f987d30cd227042e588791ab60074686804717be2c7c6468543001603bc31083ed0182375c4bc8113005226dc05f89c300aa001c4e089c503c203044bc89c901de0fb43108bf3008e2f7c58f8c8d0a8600746ad800900361f9c6a38dc50fc20f6463780fd098624e40b1807318f6176422383bc80e7375c00587d300e630bc5d28cbd027a310207ec9c30182375c4e280ef0c422fcc5ef8b1f191a002c6868d5b136e19a43c68d471b8a27246c280fd04a2043c4db8bf317be2c7c64685430fa62e9411a410f98f611dc6b18d7505de24ec0ea852d038a09c463a855514323474623810f19ed044e5b58d1f046a31ec23b8d63032614ec0cb8d711ae6073c3cf833d10b2214c63584291426126c5df80e914520b946a2804101a2044c5f24197939200a44db8c6f00aa02fc5ef8b1f191a18841f68bf31a3e1f4c2a1823518f6002c23b8193145a270c0398c2f06860c8c62041938cd21f4c4e48d8512e231041708cbd185e) (ReplayFast.packedGroup 6 0x26d45ef87d3003a1e5c6eb8cfd0b1a00c4686821b14be2d142f78d471032284c67b827b1aea154c2e982ef07160ac2018c00102ee00a45f98b6d04fa17644dc87e1188226cc5638025000e00244e189b716b606dc630807317be26d43e9879719fa1634005801d1bae27146ad89c113920fb431084fd062237143f380b51b0a03e41548d4719ee082458283ab0556299c4e783530285002e01489b7000200940038009138627241c781c1042627140df89c0801326f44e18025000e00a44db80010cfe002453289c5136627243f1894919ca2d145098c6b089e0c4427e80e70aea02d41ec85a88013270c4de87e3005226dc4a48001000e26cc05a802507b20e3c4dc86f30efa00245fd800b136a0abc01f84970312380c6058c5b015a35f437889c111ce25dc0648bb68013001c01289b313920ffc05a83d9138a0c4427e848f18462fac22785750b51001e4d9802507b200044e489c3005226dc4e380310cfe250400482191792015401e803311262fe455985c1136a08846268e05055e001c02c403d936600944e480310012086416783d9138a0c4427e805b00aa00044e389c31c8a33dc0bb8029136e00743e98b6d0cb22fcc0368031004a27143c78bdf1a3e1a3c2b389b300122f2433f894107b20c4401e846b188627046ad89c91b8a08643f38dd5158e361402789c5136e250418889c9136608643f785d50f6a050a027c04f14262d146868c4705062a045ad841080b726d4098803f006e12942ea831d06c62e64073836680b32a146954055806226cc0048bc9004a272410c89c7005226dc000867f138601343488737136a27043b281610b6e015441a853080ab0cfc1ec89c5062213f42478dbb166a15944938d1706c5002601489b70002270c4e380b5004a0f644e489b900aa00744da82af007e00dc62d8c0b19e215b402389c5001207c418884fd173212942854047936e1df433f83d9156603fc0234055805226dc4dc877d138e19fc518864513922704173898102ce317c3d7888680a3272410c8737042a14f46528017139d013602688dc8063271c01280011392270c01489b7137a25340188561138a1f8c4558b73138206cc05e89b8806300a44db89c7138627041838b5e805f26d45ef82568057178c4a0864b055a1fac18f4025938626fc41189c080431a34610401f87be128429a8050803b1df4379898f0bce17a454489a8803717a42f38ae2801300a44db80010cfe270c4dc877d0de6271c32289410d9e270441a800904ea1c9c17c8b7712021cb439983270b3a06f2005c98f0d720fe2000c2ab18de00040148bf3003e2f7c4db89b50fa6002c4e1805505ee27043348025124602fc00e8979005600a44db80551382002c00f89b50cd200940108cf713860bdc68689bd12461f4c5ef8001003a02fc4bc8c6f1b0a2fcc4dc89c904322c7c1958543161231ec62387e70c3a23fc4e389ab1bae0f645e58341174a118400d882d1ab6370c17e402b96d6052c58f832b0a862c2463d89bd0fce187468688ff1392271c4d589b90a3a08541ec802b164a019445e8035075a026c19b8159049100ae686802119ee2a0462389c9138e26f44d587e71bae08541ec8d85138600ac01d84611ab60a0c6e18e21073e006a015c3d9010e2172012c2ab001600a44db89c300aa007c4da82f71a1a31bc0008bf317be2c7c3e9832b0a862c2463d8b6d029634cc62189b9137a2f244d987e70c3a23fc4918669003a02fc4bc89c11b0a356c4e48219158e271c4d587e71bae0f645ad8bcb0b4a118400d8cc7051d00864e187d90a82266c44f8ac3106a06f43fd8acc803f00a44db80bf003a25e438a401d80aa00a44db800b138600cc4da803f055e224c4a089c1139200044dc80bf07b21d3400e89b310f211cc00f80211382270c01489b700aa002c4498ac10cf625da010ca971b4e1ca42e0827f06ba0c14010803f055e0a340c181870add00865908aa10aca008405b873d07122f0447c85c680430abc534401f9382015401489b71386272405f80011372002c00e89b308e625043a68033136a073401f82af112608541ec801f005226dc02a89c10016270c4498ac10cf62d7a00fcda70e52170413f835d060a0dfc1be81ad058e13cc28b84ed09d60e7c0038b39014a2c9a00ec033136a0abc10a80b5059e086414f8685000e03d2005c9c1139200044dc8215017e270c4e2800b0646271a005c01d0fce015401489b7128231bc0008bf3017e26e44e0800b17be2c7c4da87d30656150c5848c7b0c3a27141888dc518860f644e48d85138606d467b8567003e008443c80251a1a311c01783cb170a356c12382ef006200ac04185350a760c444dc83d900b22914131825f12562ba410e8bbe80572dac0a58a8111620b6c2aa802b162e35941138ce9103900c653888a911562b0c0618b7f035500be637800100522fcc4db8055017e26e44e0800b17be2c7c4da87d30656150c5848c7b138606d467b83d9138a0c4400e8021004a343462388790cd2250401e861d0ace1f9c4e484fd1b8a3614235802f0fde00c44e18055005226dc4e480bf07b200044dc89c1001626d44e283110cd2250400e81b5007a008443c802f0fde08640278a1303920be2018cb6b02962a046ad82831baa0fb40188a1303920be202cc9b9011e0b3c10a8b9b013e06ac26a824a809f)) (q (ReplayFast.packedGroup 6 0xc8205ec0b714cd02b64da89b70fa62f7c58f8c8d17e62e9419240a7845a08c2052c2bb02fe1d543a940a3937e15ac60d409f937219143c685bf0e41026e0a2817c810326c44e189c101362724040882316fa26fc0438503013e05141ec817c814301a40be4081813627244e189b105560524040804f0412270405085031716208c5be83b48143270441189be813f208c5be83b48137270c41989c0811f20cc4e4408396ba10340a04079817200b2033c9b1010e0aac3de8a85060a00f201ac18b0cca0a5a00ac00d002a2dd2016c9b1005a26fc4e18823138100b6033802d006a1cdc4e1853d0c922702033c08700ce02d415583d910b9019e03389c310662702039c0b70bc62bd2038c2ab02a22802033c067137e31244e14067937a270c4d9887d005a01cc4db85951362019c29e837900e2271a033c9b900f226dc4d9878d136226f42ca89c3156203140768b7d0d0a019c4da4079938e0ffc4e085711a760d32039c04f0a06082401689bd138626cc29e87e31362021c1558dd100e614f405d8b7f177901ce57a8e0b16fa0f64034817c80e326dc4e189bd0fc626cc57e89c080db208c4e1402d805a270c41189c080c715a44e0402d936200044df802d124626d41ec812f00c602ec39e856b049d018e4df8715136900b64df89c3137a1f8c03889b1000226fc04382090556344c5ae8503138626f43f183d9005a2df40318a23076a05f4587873d028a04bc05280a1136a383c17b89c7138219243708831050a0b6426280ea805b26fc4d883d900020aac71680870412140c01689bd038601b4034817c80e326dc17b876b136a224c44d89790e2901b629a853b137e26c41ec8001055638b404382091a262d7428189c30fc60e7426a84dd0e2a299c3d2803d136a15ac078830b1c1e02841d889c7087a12bc1754069876e29e45c58b02805b26c400082090556270c4de87e303fa26dc0168069138100b64df8503010e38b403682b9127e271c4e080270dc201c400082ab137e38b404385030412270c50989231c0a26d41ec817b16fa05f40698da3061600b2038c18f19421e14204889d01f606f45bf83db1b0e05f41db89b9171605143a2874280db1a2434389c116be270a034c823138501964dc818511ed01864d989b90b96177c6ab405f85a61e0c2dd405b93162a741b7863b0cc100ce372803280b3066c088402f805e33f2021c9b90d02310c61686f90846071c0214055833a003c009853d1879013e00089b0808f07444db8bf30fa60efa021c1d10a5100f65338a79040e2e441a54037840a22d2019cc2d18c2043406f401b98ea006a018c53909720d52017cbf3005e26da015c5e90aed006e1398a6b003500a6139801b8586006a012c0a30ad5008e6868cc48043208c4e1401d8332270200dc1c50a59002e66387e71985002629e81748003270400088331385001e05a82ab179500060008025000e26d44e080270e29001e00580090002270c01489b7000e1e0c2f1802507b227246bb82090c9626e437d86fd1782195c4b8828905020a4c4e0887912ee2dfc1c28acb0b1e388402089c510b607f44d189bd024e2f4a005c009005226dc000867f1386001c3c185e3004a0f644e4838f1372010c4da81c1137a165443e891312921f8c1308cf10b7e3802004c0011386001c01289c9005226dc4e3894100122704239800b0036224c2b08ac1106a26a200dc9b5007e0abc01389c307b2271418884fd02621e3c3ec8a9300e2008a005c9b71282178c325802b0dfa2b2c2c780211c7100264e380011386001c01289c9005226dc29e800912260cfc4e08849003625044e185e30b6e192c37e848b0015006e4da82af007e125c0c480ad0eb6006c4e4853d09fa0fd4184401b938a2fe4534400b938a2dfc4fe4009805226dc00389c308e62702003c02507b200044e489c3005226dc4d980b5000e00244d5867f001600740fe801b137208541678219179200c44d980250012001c00d89b91392086400e800b005226dc000867f138626ac05a83d90eca00cc31889231a2e00dc29d853505220a0427d8965066e23ac22a885a806f248c31887651392147410c8215005226dc33f897102ba33bc49781ff070a1a6c30887eb188a1a9c351899519d6263a018c9b5055e00fc01b8b6f12ca0cdc0a681270aca2f2c068871d01b203741bb401b8002270c01289b3000e002401489b7001600740fe867f139226ac05a83d917f6006c4da82af007e07344e08037181633c462d8d210ada2f4c4b28107008e2dbc13b814d152e159438e831b0062130c29d845503be110c24f8c8a8063041c08480b51392139428a8d2d095a0384071837080371df437989230036263a00ec029136e000401289b3000e002433f89c9135602d41ec89c509fa0fb400e821504322f2428e89711c42074c1488281136a13ec3b2833702b204b44e2831117960c5c08e834b126e28e419d83a30445007600389c9138a0fb400f802509fa0c440058029136e00044d980090cfe02d41ec89c3137200c4148828109f60d045e585d3058a0c5c509849b136a04a43b2801d01d2345c0688bd30212041c050882b02bd00c60148bf316da09f42ec89b90fc231044d98ac7000200940038009138626dc5ad81b718c21df44e289c105ce356c4e483ed09fa0c446e2800b0cfe0f640bb8d8500e6) (ReplayFast.packedGroup 6 0x30c28180a68033270c4e08823000100460d280ea8013002429e8062801327044e180090022082441186490002102c2068189164e26c2008c0091382270c00c89b10022067c4118000802300440078209175e14f47218000803326c44e189c10032208c4df401980120aac4da8209018603b4689802b001601b4069816b0066002415580c3010e00ac07c802500da002c4dc89c1130203a41048d1301e224c41ff889301b6042c00c80b5090a26cc02c805a806700cc2dd810b02da0fd404181470a4100ce4e0806d138602e439b8648804b08244e380e3020e009414b402b9386270429e88230001002e06182ab0412344c03680d3046e0a54060819d0816036a004c9c30012271c5fc80f08013002408d89bf0e2a244a004c209023626fc0368503001228fc072400981e2270c4da89c1001200ac370808a8013046c4df8503023a36fc00484d513620f641d98351097a0aaa004c11b137e26f44d587e7138601b408e8aa31a1a147462080c3185a2f7c0898b6d03a2277c58f842318a203c428180571ab6076c4da8dbf126219943e98d471382361406e839f17ae26c46eb832d16b6105c1ec84a900660464055853f183a358c67e8d33023e013c40c88fd143215542ab893b022a002c6b28b170036370c0044115818630b4319811480af066c02b4113822626d208ec9b5138226cc08e851d022504764e1817900d9046e4e18823138104664da8665071a1b546fe85750082350202bc9b5126219940d181a700ae03a4469411784b6344a08acd2717e5044e4e1806d13821f6c4b1820902f2147c0324111994a0044028410f831204e204fcc2d13be043c1928c5718b2387c52d826e80f301e457a406380c6000202dc09f00b502964da895d014903c607889c11046270a082cc2d11e204aa078c9c501e2256c4d840f196fa270a077c05d170d03ae0d4862d00b502a64a580ea805302bc4e28dc30e1202a41358028808f011c4da40e781c6042a066c503097d013e4e08d5b009d01ee104853b0a3201ea00fc01f09fe099c0668ccb01f9031616b853b0a320f8a036c9c100da0002055c0b5020a00ec4fa409d80422702042cdc3138a006c52e8dd680cf019c4d9404f848e07743ea88b28093351c6ad824c806f26e462185ec8003270c00089c513622df44ad4019855600da000c00101e2270a000c9bf0032270c4df89b101da0aac1048001009e140c5be80a080330f644d84001922626c44df800104120aac0438503003202144e3809d01560f6400b83b50136034406280e301720a14146873d005a01241f340c5937e0004104809d0a0626c404383d9055601a2055c09d010a26fc00089b1055608244db80e3137e140c4d8808707b201a204ecb7d138502160778bdf163e00046168423136236144e1808118de26d44918d470e12224c0558c19136e2fd44de8d0d065631440428c7b01ce270404e8cf70fce048c62381111b8603145408ba5064904464df8087055600dc2b5895a81cf270407380ef136a248c4df89c3112626c407c80e907b205f4189895b108e389441a8e38813b270c04e866f0cee2d7a073cb7d138500660778bdf163e26fc0008c2d0846020463789b5003226c41558bf50156039a00cc32b18a231ec08889bf01de26d44e08019000226c404382ab0412270c1158648803300046168bdf163e108c0eb89c318de11dc00c85671ac633dc3e88e0f138e2df40834019937e270c6e18019138e2df408340e784122fd45f980e3038500664e089b1137e0aac00082091a2630b46c289c3010231bc07789b512462f7c58f8d470e12224c0558c19136e2fd468681c3065602d45b58d1f064a34cc08f801919ee1f64418883511b5006607789b51a8e2a0407380c506660064176871b188104464e18dd516fa041a01cc9bf025e15ac01c833681cf351c17f879b02aa0b042aa80e681df03bc4e1808f138103be4d889bf002e03bc4d882bb025e021c1ec803f0e7a2172073c52501cd043e67e80810e6903c604789c0811326cc5b68ac7011101fe62489c280eb00fc15d89bf002e021c1ec812f192d00e61078075016201fc281809b007103ae136802901d6056c0f78278800b02d4002406980d20eca051c1fb0599005e008801701450056009801481db0aac0788e2c800300044d840eb81d603b203bcb4d00ed031606282b6814302844d8410d8cca06e2052c0a51369042e062834c80cb05cc032405983460162038c1fb00e1042641189c280630b74018403781e200da083c0c5053103fe0788b9e81fb03c45d040fb841203145dd40cd81e21b42005c00b019903e60788b5c81eb208c4e04033985a00ca042c0851ac5027e09f809e808f2f7c02340e798ea24ec073827101db03b429640f1800226c2077c001136103b606281c48037031400d4029818a00a2028c0c500a103ae06281ca81cf03140ea406f818a01ba072c0c50421038e062897881bf03141cd40dd818a2c1206dc0c5139d03660628bbc81a703143dc407b818a13b203bc33700ee01ea068c0db197d032604385030556374405a8740818b12c44e040a1937e021c050409b81360eda002c0e90556021c11185a9097a15d40dd800519a501a606d8068814f0f6415d80a6818700044d840678bb62fa419c403d937e00f4033830b091207b2060c7cb052a067439e40bf8556))) (q (q (ReplayFast.packedGroup 6 0x7c0058783001a001c4d9801f003a004c4d889c3018626fc28189c110f20064004802b000e26cc00f801d136226fc4e089c310f2030c00185cb03b201743228981170e018452982ab022d000e0148dd500121f9c00389b3003e00740788709137e26c41ec8cf7008a351c6ad8b6b000a00644e089c3018636144dc802517be010c2f9800f000626c400389b3003e007407889bf010e140c0d0801101fd000e00189b10555000e68980cd0206000c6e18a1905de155449d801b14ba008a015c9b5014e26e43b481d901dd00364de8afd060e16544a687b70cc60dcc3ef809300ce09744c588970c82210c556400b800e26cc00e80870a06006429e82ab01fa030400582d3003214f44e089c3000e26cc43c80f10b96012c322898104721c844cb813f13161ebc4af8648801726e4005800d017602fa014c9bf0032007c01489b9147e1c32014c007136600744e089c310f2006402e86451302018428e8178803f082400389b3136226fc4e18019138e0ffc07389c110f2007c4dc81d90052147c0328b5e805327044e181790031007e4df8019138e28fc3864013937e270400389b300321fbc19f89bd15fa276c4e389b916fe1c32003c9b10032001c693400f8ace154c02740079362270c00c8007001e14f405a8c150b7603dc07a8019137e005c0f9400f803e003c4df8017010e004c1ec8503003214f415580ed01a600a420684d9013601da014c019138614f432489c0802726f400c804c801f007c4df80190026003c014801f1386001c2f18595137e0f6404380170f06270443c801901e2172c6888e0107fe14f4067806e802726e401b400f8032004c00780590a7900a600c80b30162016429e401f9382208c4e1401d9382082c1008768800f27044e18007104600aa003c01d137a030c0038019009a0aac29e820918de26d400f89c11046270a00fc9bf006e344c069816b003e0ffc55184b3018a00d200fc9b9138203c44e189c70b921c0c298401d800e007401d89be803b0aac00c853d0412270401980c300120afc0788503010e0f6401b80ed1a2626e468883ff020e01ec1ce839f005a2c2c19f84fb04ce15a4151803c800f2db45f980190186001c00f89b517be1f4c58c8029137e140c1ec804913862fcc6a389bf17be26d44e08b5b158e00641048d5b007200140048cf705fe35943e98ac71382030c6c28b17003a35c46b981cf0f3e214c1d78859011a010406180870a062b1c00c8009057e33dc4e080f1185a1a040188245045e310c2998d1107421c32020c9b91882041201cc039008e14740bc40399b0a002467b80050f36030c6168bf3086a19646288c7b0aa608cc17f81550aaa01142b380390aae01041ec89c1137231040a780510fa600640048cf701e2270c0618c2d048a222457d8a2f167603cc0f580850406342a028c7c70a9a032c40c4049841214f415580b501da299c60a80a1033a15aa023c0f1138629744e3404181e2270c05780a914ba375a01dc569138100a647089c2803f327c4df81091381001e5f9800919ee00144e180c3185a10d45b6865918a231ec2a980450ace27044de8d0d0fce2a044588039000e327c41189be800f00140048cf71a1a2a044de87e71382030c6c289b517be1f4c58c881d044e05542aa8557000e270c41189c0800f26fc6a383d901da007c00389f2803f3614002800919ee343454089bd0fce089c2678019067e082429e8d5b0f8e153405780a91baa375c25980c50052037c00f8d6f06e900e61208048806b006402680b5055614f4104833f0186021c1ec80ed1a26036c064874504d2111402a402f818626fc00b83d90071001601d800516da00bc5f081d1018626e46208041000a00bc5f080c3006a02045f989b116b60222020c417013d00ee00c8005136600bc4da829d138214f40874035805e08244da8005136600644e080330a7a0b54300402f8fa602744d8800516da26cc00c80c3185a349c5638bf300562f7c5ad8368805726fc1ec80b50186005c00c853d0412180403a803901c20632002c019000a270c0618c2d016e178c63789b1041214f403984130159001600289c310462702002c02b1362006429e805f055626fc04383d9005e001401a89b9006f024408840358b2a27044e188790b960b42002c019005e349c155853d041200dc4da803501e226f402680511882248c01d80ed01f20f644448004807726d45ef8b1f191a030c61689df01aa33f2017c0f901d2270c06182090556344c1ec8087003214f401b89b5006a017c4e080f116d600bc2e58ddd0096014c42e88dd008200ec069826f0a3e08ec49187210d421a62017cbdf03a230b44dc8c430d0201c44ef802e806f0aac01f80371386208c4e04037937e021c1ec885c805700ac02b89b0805726f44d8802b136202e2015c9c301862df44e08823137e140c043800907b2026c1da8017106a20c44288019041200ac01b80d7169a0e2456680410556031a01bcb6b1386270441a88310412208c0618017003203c461689b517be011c0e88191006e05c45af8697021a0e2429e8bae80af270402b89b913b602d202cc0191382270c5be8823137e040428180d880af27044e1801901e2080402b8d110a3a05e202bc9c1006600640618c2d006e14f403e80a30c6900ce63780268057021c15d855901a1009600c8009067e) (ReplayFast.packedGroup 3 0x125c4e0800b001200144df82bb07b2003401f80a511f238d2005c00b13610036002806d000626dc451802e8017270c5be8005137e021c28183d9013500264d8806d1372000c4db853d00e100164e18823138100064e089c30002208c4df4001936200140008003136e065429e89c30a060824091801516fa0362000c07f000100164e18009000a26c2004c00110462702003c007138626c45be895a800f00844e04005800626dc07882090a7a01e2001c9c31382208c00389b30032270c06189bf0a06000c05b85e3017a26c4080853d0556021c1ec810b01a613640344003938626fc4e08007136621e407889b1002e)) (q (ReplayFast.packedGroup 2 0x270400485e310f2172c3bf85fb0a7a0cbc08380270a06082407288070016001c1c281e901b206f40fc83db1246090c1db83b302d201ac18980951a92025c04c86b1079e149c1e6816f0a41000e00189b700da349c4d8400f938e00144df806d07fe140c07d8b7d138500364d889c30002000c4db89b500da) (ReplayFast.packedGroup 1 0x9c31382023c4e18b7d000a26fc0008087136100064e18001001200344e0800f01e21c0c5af80f1000a26fc00789c3000201b400680031366))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000080000000000001000000000000000044020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000080000000000001000000000000000044020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000080000000000001000000000000000044020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 86, 90, 156, 211, 235, 250] 0x400080000080000000000001000000000000000044020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
