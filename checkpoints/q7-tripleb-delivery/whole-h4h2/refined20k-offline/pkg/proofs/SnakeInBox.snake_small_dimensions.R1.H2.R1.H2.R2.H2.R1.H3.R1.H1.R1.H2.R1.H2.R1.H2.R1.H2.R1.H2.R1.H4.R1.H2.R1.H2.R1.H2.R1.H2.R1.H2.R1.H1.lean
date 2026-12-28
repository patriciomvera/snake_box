import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb5d64234)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x105147) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x73066)) (.fork (leaf 0x1c22844e899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce19431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e29c4782f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee15c1b817)) (.fork (leaf 0x1171a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c678af)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b44682d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15629451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc2d7e23c)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb1d5c2b6)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd1d9c244)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19626c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x112a23)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122814)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1161ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19631461883)) (.fork (leaf 0xde19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1da2f45682d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc4581300)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219c32829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10813f) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x123816)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da39452865)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb6d66234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10c175) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1de3ac678cb)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xced96242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10f1ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63b4758e3)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1942682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43a85d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1101a1) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2844f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x108a0f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d638c658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x6d05a)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11e23445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x121892)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11518d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11f80e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb4d62234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd45a1246)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10aa13) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394628a5)) (.fork (leaf 0x20220430841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb6565234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x110197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102175) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x79072)) (.fork (leaf 0x1422744c821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba56d236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1422744681d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc357f23c)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x104a07) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c43786d) (leaf 0x131832))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c336)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba16c2684b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c658c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc157b2f4)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x122894)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c63867)) (.fork (leaf 0x1922a444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631461883)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2b44682d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10f1c5)) (.fork (leaf 0x1d21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb4561234)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x123896)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x11b806)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b875) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc05792f0)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16228448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1121ed)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5a034)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x104151) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219c32849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43a83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb355f2bc)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b916c2a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c63847)) (.fork (leaf 0x104169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb956b236)) (leaf 0x16a2cc51833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d45683d)) (.fork (leaf 0x105163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45282d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c71863)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10a16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd159b244)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x72064)) (.fork (leaf 0x1822844e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3985b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f88e)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb5563234)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd4da2246)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe941d0819083e307c455681eb039a1d620f8c1d103e21d620e0c1c115290c8e45f8b6111850c864548a2511750c7e206850e863b107418cc5370a050bce49282f286132a741ee83c505ff0d641ad818a85eb05c447d82f39252068207fc0fd01fe064216fca550a150b4e29c850285a3235c46c818e859f140c166c35506a6062a0b8ca9b11ee05c447d42cb868a0d040c542c9953a0b8412b42c786920d1c0c542c5863e0c940c842c39ea23d8210ec21d1b250b0610e8d90857f08746c742bd843a363215dc21d1b15076e0ed8ca48573076c65142b383b63282156c1db193d0aae0ed8c9c83bf077c64b42a783be3252152c1df19250a860ef8c90853b077c64741e383c631e214ac1e318ed0a460f18c74851f078c639428d83c631c2145c00b18d10a2610a8c12850b08546084283842a303a140c215181909fe0f68bf0841308245f0427d84122f7a106c20d17a508661068bd083cb2f0c10c81e5176909ee10c8bb084f32a2c43b427795161b3213aca8f0ba509be54585b682472a240914057951a015a021ca89008509a61ef8a9c84b70a9c54f4259911a268212bc3d50789089e1a7818a844b1d8c360874481eb03d454842219b4a223c6d3421d9b0e00046c4421798f61b2463e4023952203c401180f680570bf40158304841f2a4c3a28b2d0e85081e51289aa840b2fa45f581e98c162a5a04ec61f013a2a620f1cc6d036a31ba0efcc8b191a04ee3728a9502762a64373417798f62b9c63e416b994e32a40b5817715261c2c54a41db993206fc64d40e998b2315c5708c2c81cf31040738c428017002c6298c411886075c0058213042a314c0748c0318263094005821503da314c0748c55187230ec6168c211822087460041d7982e2b7460c40e9988631045fc8acf17f5002e11080e9042a30541098c07041e2fdc1048be703be076c0f181e9040a075c0058f5f1eba2dda005c00b1709075e0eb8b92840b08145ce41e983d22eaa0f1c1e31775076e0ed8bca83bf081c5ec40e9842a084c0f68209041a30a46158c171832304c6018c0517f22fec5f98be117a603a40f281df17662ed45d78ba301622e82074cbc3177a2efc07482168443085410981ed187a30fc616821b184a304c602821d97e22fa45658bea843730b460b8ad71831086610c8b9f03462e8210cc1df1745085e3398a90842b30240de8c0a842707b41078bf483db084c10a81ed03ca077c5e28bc7177e2ecc5da8baf174602bc5d04215841a2f52109c20917c5083e107820d040e2f5a107c20917c908365e68003179d08265ed81b117b9081e0ed81ed1791076e0f181db1771078e0f481e3175107a610281e91735081610282071eba3d6c5ba420780162e0a102c1d7172107b60ed81e5176d076e0f181db174d078e0f481e3173107a60f481ed1eb63d645b941ed80162e020f4c1d7171d07960ed81df1749076e0f181db172d078e0f181e51eb23d5c5b841e580162dfa0f1c1d71719077e0ed8b9503be078c7aa8f5316d9078e0058b7a83bf075c5c441db83b6077c7ab8f5516dd077e0058b7c83b72e2c0ebca8d170d002e5448b7880130024595800a83ab0024594800a83930024593800a838b0024592800a8387002458e800a800f0024581800a800b001455f8006837f001455e8006837b001455d80068007001455c80068003000455b8002836b000455a800283630004559800283470004558800283432a3c5458aaa83232a345448aa8831f2a2c5478aa683172a245468aa48313002c5438008830b290c0054183947e002a0c0ca3d001505fe51d800a82fb2284003417b913e001a0bcc89d000d05c644d800682af22640034155912e001a0a9c893000d05464488006829f21a4001414d90ce000a0a5c865000505264318002828f2184001414590be000a0a1c85d00050506429800a827f1bfc003413d8dfa001a09cc6fb000d04de37c800682631bdc003412f8dea001a096c6f3000d04ae3788006824f1bbc00341218dda001a08cc6af0005044e3188006821f18ac003410d8c52001a085c627000d04263128006820f17dc00140ef8bd6001a076c5e9000d03ae2f3800681c7179400340df8bc6001a06cc5e1000d03362ef80068193177400340bf8bb6001a05bc5d9000d02ce2d380028163167c00140af8b3a000a056c0070b360012055c0070b320012054c0070b2e0012053c0070b2a0012052c0070b260012051c0070b220012050c0030b1e000204fc0030b1a000204bc0030b160002048c0030b120002045c0030b0e0002044c0030b0a0002043c0090b06002a042c57f0011020e2be800880ff15ec004407b8a9a002203cc549001101de27c800880eb13dc004407389ea0022038c409001101be203800880db1014004406b85a20012034c2cf0009019e166800480cb0b1c0024063851e0002030c2850011017e140800880bb09fc004405b82a20012029c1470009013e0a280048097043c000404982120002023c107000100fe0588004806702bc002402f81560012016c06b000900ae033800480530194002402780c60012012c0610009008e02e80048043016c002401f805a000200ec0270001006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x143455145418fa62a6229fc7a3152d14f63d08a968a771e9c54b45338fa22a62297c7cd153114b63af8a948a4f1d1c549436d86da2a6a292c00110d5148e00288a28a4307542bc43cd879a2a721e5c3cb153914761e48a9c8a3706f431a450991fa2a6a282c8f915351406000829289fb23ec54d444388862a7a27dc1b502210dd61ba8a9a86e70dcc54d44f9836201f2018c1a3006111262248a9e8883110454f4447888e2a7a222c445153d06760ce8a92832f065c549419383262a4a0ccc1991525066e0cd8a9289ef06d435b421184222a62143c007050d13d63a28a9289e7075453e44f180122a12276c79f152d03ce0798a9081e303c454844eb8a0a2a8a274c6851521135e0d885f885231a2454842838cfe2a42106c6871521075e3418a9082332a4c54f811f0242046413b40bd852202f463080e918ae316463186951522310c6238c31041a305c0698c18817b135c1418c431882075c1418c4109ae02f41068c3318360a0423a820504fa0864249827b175a2b0c5d741d7985a30c40eb820c817b305c05e8c18832b065454940cb819e032c0c544e79046182433044e5952209cc02680f089c333743b58cde882f105c0c540f781ee2a42249c49317810a0e1418c4a88fb11f479244dd88fa3c8a26bc283189908161028bec88eb11d45fe44cf83a61ddc54a420b95320264139820a89932a5c30384bc89871d6454a44bd952e1f743d144bb943e28140c188c089673bfc5148f00864f37dc1938df8895f34c43f08d32894f2a5c3ed86c10f4d127e54b8a990fb61e9c09087d2893b39244958e4a88ef35b40f18d6a878734fc6a08d311a66349457f8d1c86331f2c54c429f953a0f0c56a83cc85170c14560830080ab01542e78a90850b2a6c19c83d506e909fe0688567049509c619c83c884d70f2458583c284370c645514215953e0a7c23b8446842713540af84a083db1c3c38a818e83c709ac1388a9910922a420efc2510481076e10081ff031505de30e867e81f72a5437083de81eb1c8c392818e81cf068c2d640638e3e1c640c7404b8096018c0c540e5952203d456680fa801705dc24e81db03be082464481e3050a09fc00581ed042608546348c5718d6305c10d80e5183231643248bea81cb2fc460280e71832305c62c8c5717f22fec07286691521039e6098c011822309c61c80e7189d09fe13f8c21051603a461a4285851603a41428c3918a2002c635449d82d632ca0bbccc7198a127465a8177196d12761048c85054e0ae414ac16b1961082614a849d050631441048285187512766338283189631046218c6518b22b8c62b4283841230dc61a821b041b079460e420983ca09fc61141e58506127424f8209041a124c0f2449f840a2fba24ec47517fd124e2498a91177a173c5df4493977a01545df44879af2001c6bd44859b6600146da44839b82370c1728a9c890312045488e8508023a0a240ce8312aa3a1223fca9f1dea12dc77b447d95463c842158f1e88f73d040ea8f4285133d240048f4a850b09fc613828908ea084c601427f850a11ec102827e88f711d4600420b84162a6223cca990dc220ec3e9447597f2026c5fd447398ae316435486a3034111c66f88e051c0e37dc6fc8deb161e378a19dca9b06760a5c1ba446f834211b60de819085d30ac4174829288d710ac286446180020b74230446791a22aba232c8bb118a170c22881a111922aba228c8c708a1118614c829288bf280c5b289fc88b727044d544599db2121476d4451919a0682227c41f0875113631c85b10b5910fe09d809b0f8e082a21ec6370c72063a21dc8a906d103be54b80ef034204bc09c87a088732a543ad8127086f03bc0d0443391ea2a6a218c79d152d049e54a83df024e1d6a217c33306560642216ca95108a1b6c1ef42278696089a215c51b153d10a62848aa280cb0e540328398884f2a4c0b484b1032d10963a08a92883f0f7454e435d86ba2a72204ca910d06042c203c68f03411016182802b153e1124221806900b606421ffc3dd04d2198a1fec8a5114e063a02ac5d100aa2a521fcc429084e062a1fac9551521042e5488683021619fa1f6c8f715350fa628c84130a1d0f8e49c893f03410f7e3ab8a9487af2a7c23c811d088d09e654d817111ee096c13c43d184da056c194436b867a0daa1e3cf270a863ca21e2c9b9137a2aba1dfc96d12d6063a1decce319f10eee598868881f303e454843b991fe2a6a1c1c40d07050ed6445818e87670fcc54e41c7890e2ab20e0ca95038e2bac0e043af8dba26820e2cf09038a3c2a1d6caf904810d861328360875739241d38e4a87533b6476d89c1138606821d2ca9104e603ea1d1c40d153d027619e85088137026c04e8a908743386c71841c39d22070c74943859e560e121cfca9d069a0f0a1c8c41d0a050e263ea8a988393072479a438583923cca1c1c5190a190e063428b2f0d0d080e54c8203152e0dee3ed87d486e325542e6836486df18dc2fc436b8a32141a1b4c3c515390d9e76c847b1db5072679781c91e610d96548867f16821a021b1cb1507890d860fb823e838f071c54a435f905a2a5a1abc113026206821aac75716a21d621a7c3c315390d2632e8b410cb50d1e1e38a9c85eb0bd454d434585b60b540c5433f899a133c3ab432f836a1aec38786b68653092457e8242864b)) (q (ReplayFast.packedGroup 6 0x31c1ee836905c60b740ed462f80e62ab2316c3d906d118ae51380fa8c53166475586210c4f3af4312ced11dc1188e4468a25118918862d084810392154c14a83850571187e12883d08c2b1f740d042ed8fba146a173c2ed05ce076a306cd0f1a49182e2e28a2d1181181e30084d68a671f7430a85328bf717f426b4245847e2bbc12245f9827e04b42a045f795221a3430984e8840707dc1018a98897f12fc25045f58d1e0d5a2f9c609105a19722f8c7090e42077c54942038daa080a2f7ca990dc2187453083188bcb209c2f2451f94aa147c54d45ed91a6233c55745db8bb62a62062c5030a722a62060c0c1018a062a2f5ca3309aa22ea2f4c4b1007a0bf22f3c6d90a81173e0fb85ce8bcb1c1440e45e39526065c572819c8bc32a5451880fa8bbf1c6c38b818e82cb05940c54439917622fc0a9843886f72a6436c837a8bbb2084389881c8bb718443ee85d987122d3c29945cf818e173a20bc415082d175e14b85008bab0ad4280438387062a8a024c049008e140a2e9c81d03ee20f454c45d1954614e4281832583fa07ec0c5429b807217420e7c29b0a01072e0e581cf0649108e09984fa8843108c210818a8327064c57681948ba30a8c25a82fc8b9f0994128815b0495147e28f8a9e85e32a4c01d81cf03310bbe32184d6829b0bbc178818a828b05140a689a0829f053c0a389a08b7b395c72c83ab1c7a387c71445b79d6a3b2215ecea51cf20af22d6ce4f1cc516ae7128e3e8b53389471c45a79bfa384a2d2cdd31bcd120e6e98dec88ef11dc241454f9a6e352a286cd371aa1124e6858d20890f342c69342ab855633e20b5c16b19a9121665d8cd4857705ac66742a19976333a13ec221090e37fa110c221090a37a2110c22104fa0a8415d8d9c844308846ea427d88fe09f42a78d6288ff11ec2868d4c88f711d42498d3888eb11bc23f8d2288df11bc23d8d0c88df0aac23a8cfa85570a741558ce4853b05ac14e8cd082d70a340b58cbc86670ccc46588d5065611ba2d1c84f0da115ce42785d68abb255c2de455594d21b3a2a8ca7913a1123e53c87f888cf29e4356440394f2175202cc40300b111962b9848e866f15cc19b41e583ca157210cc1e5188e08642338c5e851b07941468465189111f62a8847c838b07142aa45a18aa215522cfced71dcd167676a8ee68b373b5c77245999daa3b922cbcead1d8516567568ec08b2739bc16045919c8e39722c7ce451cb916367238e5a8b17391472d45899c3638ca2c3ce1d1c6116166f98e088b0737d470445819be6382a2bfcdf51c1515f61598dde843b355c10e457b9ab208722bccd2f1a8515de6968d428aeb34bc6a245719a02345a2b0cd031a31002e0058cf08abf002c677455d988e0a320f2c55d03ca307a2aecc1b18650a2679c828885733cdc14442a79e723cf214acf371e7902f605e8cd884f702f466b400b817a002c66d420984f632fa05ec55d052a0ae415380bd0412321a2aec27b1985155e13d8cc085133cec14441c99e5a072223ecf1d08f9155678d847c89bb3c6426e45539e2e13720e2cef30389154677881c488b73bbc22d44819dda116a228ceeb08a10b0674082c0857f39fc15f41c39cfa070c2408e8a8387070c74c44879bca12161108dd08567368c15942ad9b420ab2152cd9f0549120e6cd82a084430aec24184851b3208846d44485890a36da241c4831b8908766b4821c851f359c14742819aca0a0223bcd6104f90aee2a782bb090e357c23b8d6e890f121c6be454f9a92143669a84939a3e11fe684847b99ee11d667082ab999a0a760b58cb8851b317410c416b88ce05ac155829d18fe316c146416b82d632aa233cc4508cb306c6174205975e0812161cbad04090a26161828908f63d1a144c2891e9d0b0e161846508f63d12232c2891e9907160e28f0708fe3bf20e2c1c51e21116e22d8f0508fe3bea22dc1c51e1d11462288f0308fe3be2228c1c51e190b0616084811d1d0b060e18e9c857f0afc2408e8c857f070c74d42bd857a120474442bd83863a5a159c2b3057a08846d842bd890a36fa159c4831b990ab615682b3044236ba159c4851b790ab62418dca854b0a9415682211b590ab62428dba854b120c6e442a185420a941108daa854b12146dc42a18906371a10ec21d054211dc6bb42a1890e3612147c2c1051e11dc6ba428f890e360a140c2bf050211dc6b94281890e360213ec2bd04fa11dc6b8427d890e35fa13dc27b056602f464182a484f705ac657421984320ab4150828f190108660b58cac840b0a0423a820504fa086413d8492889b39d41348e72880325542008a9088231f643ee87df0fb6119444181a10b8622fc228846687f707b41fe818f0b921132167caa30a720b3a1fac88308b50f2654e835107e609aa174c3c907f60fd2088c00105d102d60da8411022e044203ec1b1016a024c03e436b95460cf428c836b15fa14321cec1a308990a4e0008299081e0a4a1cdc1b502de04d4088437192aa0e7a1b7c1b106dd0ade1b88a90840707dc1014207856a0adc1034225844a2a4a18ec31d15450e661cc8b0907350e5e1ce8acd072d153632f8b370cc9152e1208af1048912b654b87a716721e920eac3db03aa12b42ae85788a93212c0048a3712a62a12283caa30a1a2bf428345478eb62a52285c50b1545140e2818aa28a8b) (q (ReplayFast.packedGroup 6 0xd2e207834b056a1182215c569085610a2340c681090b085c24246d18da22a623b4c401129e2a4454e80d10a391d9e03a8aac8ecb035c1b4475f95461594275475d8d7613b215fce6b057d1d6e25c85208eb3035c0ed475781ae062a3aac5b505f91d4e5518567085113ce52784f28e9b0cbc0c747338832106c0c545af952e1ccc27644f98b5e039a23dc0d509f10cbe04b808b0f060cba07cca9101ee2b1c07c433188f61652196c32d06622ab23a5c29d05560ef42128cc88e03394c0e1c7011cce070a080c1010d2a2a423a4c661165a198a34cc7670d311d1e3898827103a1e4c3c8818e8e8b316462b81010dde2a42198cdf7066237e2196cdf9065a37da2d6cdf7161e37e215ec5ad05791d0e55184eb162e142a3a0c5cd117d15a62b48a9c8e7f1c8c4b689fa833b2a4c0ce8ac50335147e28f8a968e7b1e1430d85fa84b3289412c473b82c6059c0c5473396b610c2394ce49076e019e03381908e372a6468d84af1a4a34ea0a6c0d502991c5e24086278dfe189a38aca97105a129a1e1cd410786346c69243e9867a14e41f44707848e2b4c11f438187022a42341c5cb0e0e16c407343e38d060f8c0d047118e0e0e720e3ced91db611640e341459a62051469946c9952609440cb406580ca1b2454944bf891206444e084be8e1f395c7708e6b1da20afc386c6ff1d79046e54b811702362a4c41084ec8e1720f418c47059046182432e4697952612c434b469d80060ec40c84697807a065225fc003034107e64458524823f2a4c0cc8065823e2a7a011c08f004601940c841859bc6380c6e785a481fb06140fc8a98811f2a4407e808f01ed128e25184be880f2a8c0fb82d283df337466f81e703de0642106c68d080d075e54881d716760832035c06b032118a631e86608c4300e40b38194837f06fc0d044b395360ee4282444d953e12cc34b42c3896611341618e071c32380434e45938966113416186288aaf12cc310447d896611f223dc44d0b250af6161844d057911462598450838711340e14217842e155a23bc64908ed0a9632482a4840b085c102847b1aa10ab632482ac8afb19242be4209842e08220b5c205042e05aa05ec2170179088610b8649040a088223ac217040a11d213ec205042e192413e8e128577081410b82ba88ff085c102847e8e07081410b847b1a950aae10b820505550a7610b820505390a3610b8205051903a610b820501d111be10b820508de349a2b8c00b0ae1158600585608b4312cc2d041c58966071222dc4b308b5120625984808b2f0b0c2cb45958586165215fc44d057d0b062268e7105811c061618ea88dff0b0c75546fd8c7e19040c746f990461be2014c1950052066a124c24715be092237dca93096a065401e80410691177e1e18d051a1d05163f987ef034102ce3c88793152a20ec3708145031e177c05980fa8df3210438e881c8def37dc1998df88deb173451888ba87b30b74171818a84e32a741ec82708de7058c0ef46f18dc21502135c26b15391bbe62c869518ad1bb660b863d183119f654d8e21075619f2375ca9d0ad60b22374c17504ca091a373c205042e0a741de82ab09c2332a372c03d096a067a36ac1c90aa60e1436a46d18a5e2d6c18c41e5907a1e4c0f241858f0e2a5a0bfc17f030a26a22afca9d05c20d8e1ee827b86c60d1a005c2170abe09ec66486e30da2002a13dc27b00151b8e2128cb485873a7c4b78ea0842f2a7c63d8c7d0586085c54b42c3823e2a4a102c6e3040a16d416146e395260b0c02082048dab3cfc14446d1841202f2367c4cb09410dce54e80c706e500d60b380348d4f2a8c29a83828c3f0f9c1e740b98172187a316c6a7135118ae3158a94865f063c1df86df065d14ce2998a98806b00d401843738c5a2a72058c0b1015e0a0a0f4c1e90c120dca366c68f01c6198a32fcb350cbd1b2e30b85fa8d8f1a443498aae8d8b2a44346861105210ee659b83b88d8705ec0ab850488132a440d085c308111afe54a8a2d0b9a018c21c46bd95221a3430884e88d6f1334250436f8c2e0dba35ac3ef145a1942359ca2d0b9a22ea358c833105a090c0ad8a92826313b4098853e87cb0f944a28a9a8d5f00e401846ad81da038c32d46a9952218741b2435586aa2a52353c15513411a96294850f8a22143a351c3ef053d1a7670b86299c5e3904314469b8c3a1f5a319c2650c651a663b181a08d2f3b4c2cf86211dc23b8c1b38ec51d991a2617182dd03e51a1e43685248d0b185c03141e199ba078466f46839a621f8c699468199ce33a433fc4e119960a8233ece291c7a394a10cca970a7a2d1c29f41e58c2e0c62074c1e501d2086233dcdd71bd5109666e81d319bd0ede72483b71c9503ae075842489eb04e427a46779d723b3232bc657152919d614a82b881932a5407d86e1019119c66838d0e8a5b2a5454c86d50a8204e4296466f821a06821f1cd310fca34ca087ce4907c6392a084c10f021213f20fac5cd152907ce0f981f5031519b645f8b5f118119a6128815b0485196666e876f19bd195e3708a2701f60326064852c8ca710041f983230b862a42314c5910b7a164c7358595057e18a2326c7d90c99194620083f3117e173454845e795321f6c2f3464f83420bcc44089208c9b1f7c557464b9c82395a324cd9504b6365a31ac26d0c6705d411f4631953a) (ReplayFast.packedGroup 6 0x23407948578c12208c31d820d0cca139c419c7fd0d630f9417e46a7822e13ea2e2ca610ef901360008aa3092a124424c849b092e28944528a9d0b8a27c438e8a950d6e13544448687109e2a5c4118609069a01340628a990f5e04ac3ee81a110ba2a441f980d104d5171654e88a500022a8c24a84910932126c24b8a250b8a1adc26a896b11121a1c4278a97104618241a680c5009a2a643d7812b0fba068442e8a9107e603441cf45c58d622a74551834d10662a5445284950932125c51286a70a6a151454b851f104618240988855153220ec26488570342171442c485d8c7608342e1866501c623023d7c53f095a147c3d7404d952e2a8c1a680c50c12208c29c85d10a8a00e428f82fd009a13b429f83e5152218ec1ab485b80720132090c12b086204dc09085ee90b31b841ef4857877205c432883e507992156551834d080d214e03284ec90672a745518495092e03f43588833069a140a428c94f0d651ac65518a97092a125c42886b1018921464b58aa3114a222454b860910461a1c54a8495092e214424b8aa3153a07dc4034851953220ec32b877d06da2994358846a8bef0fcc1cf413f952218ec4a785f7081104ae095813f134d18be223862f00f7110c03d8446909f0f742f4484d953e2a8c288854500f21122110c81306a2034c11085a7105e09f236ac3c7038a1b5221cc0c71539042e2e6810b0871212e40980d305760ef437182aa8a8f2a542e68a2d0a8d212624988478a1a0a0241cca93007a20de549811700cf12d40ca403f907a1e042ee402d807e00b40334835896a0bea419c535154520be2d68de2878f0f1c7938a651e510f1e1e38a988ac3204c67f8560878734ac1e142238fc2088c54c4829953a0b94323834f07e618ec5484825900e1f9c54c87998a6a29943be43578f32139c32e80d906ad058639081611529206627683570a7d108e08b8422902733cc07e8cf48bbf2a6468e8d290bbd202e5518519068613aa404ca9d018e0f741b4480795460d3429c87e68fe3022c2e587f08fcf2a8c3f38502861b0c34182480590822a42401c3f3152120063868ed08feb270454f84a90fe905b63fe82fc82cb05b40b247ff8a9e11da3fdca9f05461fea3fec5b500822a4a3fdc51908911fe6020865c8feb146415184130891087e698821f1a651fce13380d104890dce54e856706e51fc61fe866c8ddb0d741a7420b8a72082a14ec0d315223104377829c851b0a34069cc1718321bb40698a908f6f344469287b6813b14e404e47eb8eae37ba3f4c0bb0a391f9e58f84288fcb1e243c5818e8fc72a742b18776851b0a3407486ef18851f6630e89208faf2a741e68adf07950e6e210839a8fab1c8c27b45ef934e2d8c4d44027953221142f74025804e00b41804021804a008418047d38cc619843a480410df206523bcc3d30ef11f466fb842f1bf11f3e70284711bee37e43dc8dd7119605143e6c2811a76353a3e5cdf70f9306fc6fc47c78c9a0e223cbc31506220c02324c4830af10c4e02a831311750db625e879680670db401983748503192414044778c9211da147c649051d15ee324857a843b192410e42218c92088213ec64904f9014e20b84a90941013e029804f03351136159844d1d723ac23e2ca9d06860f5421d452184ca08fa026c0cf009a00c228bc5170a411f0e54c88450dc218443684627911e0ac437a45879bae37c4238857f1c32161c716858b1c820cc472b8599057e189c2ab47c18d76047a3dec63b1046207204bc0a1012e2a542e687908ce334fc1e184af0ce11eee2b48a9d069a1512093ca950b9a210409347b99bee23546fc47b79a7a341424947b39d8a115a3d7c44300cb019454b47ab80b611223d4c6f909d91e9e36f84f6896f12dc54f478d81320fcc1ca46499aba1be46ad40bd8c9202f439c8cd2817b02f4675473999ba337c6658af719910d4670783511c191916422873887231e043c68a99154614dc1a185630721190e3218645031d1e960e881cd1559135e2ff84d68f472abc3ef8a490a7d1ce60688a908e6f1cdc39c84ec8f43076c39984fa8eef2a7419c83ef0eed1e7e65b84851526339c674842519920a821d6c0c704a20eb412144fd84d213f23bbca9d05ae1dda3cec4c90f2f04c40d0479594ca14d44d04791952a018c1ef4773952a17343b9478f907a18ec27447879ca6395424e8e350b511a6651386990e121d823bfca95144e0d523bec6e1144e26823bdc04101cd0d461a88a9c83db02440f6468387fa1a0a3bcc3db15591dde1ea83cc8ee72a5442280fa8ee3031c2af476d8c0a1a34331439d9522253c35441ed83da0e722bcce01064e06122bac5790aea34c46998d291a3a2bfc68d46ff8aca0fe428145978e66146428345959522310437680e885830b042cb42a585821652140c2810549192605e8cec8b2f1bfc2cb42b38dfe3afa156c2ad0c920acc6f0476b855a37723abc2ad1bb51c4606a87568c7b034c31e8a908df320cc54b464781a6191c54846c38c761be2358c34d1539194e41186b08ca30fbc328463187de194a300cafd0c6117c638e85f088bf12a425a84b715261c4c22f45cf8ace173a062caa30f1a1e0406244bf8f161804177432f81420cba207c5c70e2106fe465842f11aa06fa061c48b097d00d6061803483cb079454c43b982ae2a6c0bd83b90d85)))) (q (q (ReplayFast.packedGroup 6 0x37bc2bf85891096124c2a78477030a21d47178e410b2216f415f82c104fa38ac71e8e5303861664159867481bb1f8434a828680ef01dc54e40878b961dea03cc0dd0bd101de24884951546061c54b8229045e18f40fb8a9903fe067c24c849b092e289442780d101ae1c4403b8a9105fe0004280807903aa021c3048a990922126424d8497144a002404184d3079a2a541f288450b9a1b8437287d30efe130c3c88693078e133c30b88310f8d021e43b808703d60f9437281cd152a21142e681f10dc107ae4478491092a2a5c2fb84990936125c512830505fa0f341858041080207d4416819b03d6073454a88450d6627e42a341f5952e18243d784ed0a9a1f842fa8695050e232c0e681f51179075628a81d480f32a8c288844b00f2141a0c3caa3092e01340c3849b04821be454b86090922125424c852f1026094c122805d010a077c3fc8301060a01041f283490ba62a420c3c19f1546013424a84990936125c5128a9d01a2035c5488187049a091c12f805f04ba2a5454c83b3022e1c4417f85010a06223c23186e114ca26844f8877287672a54026849b092e091c0f1849509222a5c2fb819b0c121c2441684ed0e5e151a0c3ca9d0c7a2a8c24a84910932125c4128253030e01fc1a687e6830f2a7437c8a970c120ecc03a8879030e142c3bc82fc90f32a7454b860907662a8c409834d0ecd20960268a9d01ae034455184950922126424d8497048e021443c81170e220bfc28084eb104a144428a887690f3013424d8497048e021454e8495093218f4551849110262a5c03b8779060a21e428a834d0ecd21e624b84950e85218671e82bf1ca61c340e186759da23ae47708ecd038a3b740e4845b0cea154e2a98384833f2a8c02684950922126424d8497144a03f40cf8117152e14bc54e871101a200041ac8501152213ac28185110a2a01fc412887710c20934124486183c6097c12e8a9515321e0c3c286e110c2063a43bca9d0ece1de41824825892e223c5488aa3144a130454a8807104a2a644f887728ecf2a7403a88768a5f0914120808500ba061c129850b00df0bf4180806f0ecd142e55185110a1601e4224419f81fa2a8c02684950922126424d8497144a2a5c30488130e86145454e884f069a201c2818a9900fe29945ad887915322a74427863d01a22a4403b82cf049a091c0f1825f00be2a540cd819f0dc220b42da83550a5e19ac2a64879848a09042e9836900ba1be454883e50ff20d243fe830080ef182403b8075060a0ecc1f286f90dcb1b940cd819f0b6a17ca3fcc0750ff121de3bc8aad00da0f32409caa30a22112c03c850a8ff32a743bc8aad00da0d1a3a5caa30a2214ac28546978a22145455645f78a3e110a2e9c5f71539161e1cf85d310050f1e0ca86970ff10d461a883c70b0d11361e3844c81a7204c069874a85870d441e382c28dcf204c06986e68b270f1c2c94557878e155a2d3c3510b4d08160698813040916261a8858887430d441d0416b81a605aa23ac0d3102611d213ec0d306a2204c13e42bb81a60aea23fc0d3102611fa381c0d310261c0a155c0d310260aaa074c0d301d10ef640983bc88df204c069846e8ae3204c2b8400b9026002c6808d1883930f1c0e44385878e0e1243ac3511c2d21764098cfe8ddb204c67e46cb86a23862167ca9d0ef22ab41f383cc809b0134167442790ba0c12167c073092a12442238a9f152e208c304811700ca12542488499092e01d403984490a3e13b42d78a9901fa0c0401c82ce87670c141f2884f0ff20c02026caa30932125c02683b30922125454b8609154601341ae8497018a208c3d78427154601341ae8495092e101a213ca990d96171c54e87df0fc21f6c24b88750932124454e884f0d9e0d7424a8497018a18244118a2510ae20f443888770d2a2a742488499092e1ff417e8301119620cc54a871d0d861ad42a38a7714ea1bb439886c7045a133c213487786920f9418283cd11961004462888290eb2a4406883c88767191c31d86ed07662a42419c3d307b6134c3d2877904be20ca438c9f913ea207242ac60910461b3c06c865c9067093414346cf9046139c419854c8d97124424a8a970c122a8c026835d092e031441187af0932126c51282130d9e2a5438e86cb092a125c42a8a9c8d972a643ed87dd10761b8432b81a1153a0fbc376863d103a08e44f5850314ca18b2274c3bb09d11aee1df86df1341018635d806500c21f0207dc94f0b9222ea030c061032901362488495092e12640268871153203ec54b88230c121e043d78aa3153a213c36586470c7617dc54846cb95462a741a68499092e21d43ed87811046124424c8a250d9620f442b80f5103a27d453b8a7510e521d654883f301a20d3a439c41111062cc44a588c1119219322e3caa30a2214a42a240fb953a125c24a84990922084c54a871d144a20ec07d8aa3069a0fbc0888a970b8e191c1cf45c78f020d3c0688711152206d42e386cb031d21c65518495092e2a741a6840690df14641a1886a8d5b1ab417981a102ae1422435c44908a61512434caa30a8a2bec275486795220fdc1a7486582620bd2431c6ad0c15040e0b88818800f248c003810290c3171c3c8485f86d22b6c1e6485d87ca1fe21abc17106ad21661fb80d1069d040e081887b08ce1aaa30ac24d0ef103ce3ed8614811b) (ReplayFast.packedGroup 6 0x13b403284471382220c54e8a251a8e171411c8b4f0b0e27ac4d341dd9aa60a3c156852d0cba0a7c1f983e70b2a2ab434082a10dda343c38d8d4f05021dac6f7857f0742162c1988599061611dc2a78493077a33740ee8cde8a5b082405e856110ba341468985751a3634a454b8a99095e34fc2bd8d53051e0ab46f18cd30eaa1cb46e783dd19be1d5c6168ce71bde0a34376857f0542343c1d083bd0e36162c2498d4f0662153c29645f5952e124424a860902f603f43d7852b1532013454984990936125c35b8aa3153a0d3451289f1101217cc2d9872701e616bc28f8545089229941fa452b954607dc0bd41879382268a0bdca970c122a74551804d152612542488499092e28942958743069a147c2818539153216bc360817b07ca13e4182885f079a09743228a91080211e42e685f482f7125c24a8743154601345498a9d069a140c29c8a99153e1454405818714ca147c29585290e121264512817b0ee617a22fac883119622f22f4ca910b7f03442e9454781121a0a295c187152e182454e8aa3009a2a4c24a84910932125c5128a9509aa151c54f880b0e860d3428f85110a2a140c2d78a6500ca1b04223817b07ca13e417e830510be036c5488261041a220c1fa88cb13de07aa0bdc04d15262a7454b86090b5e1b0424a849100ca111c0bd8499092e28944f887130e4e0fd42df8a91041a199c33280c709f105ee26a84d30932126c24b8a2501d617142df852b1522083444183f513de07ac0bd81570865171654b87810b8a220c3ce45c5892a12442d78065088e2a5c51287810f5e1e744e083f5134627ac3d6881c8b7f034431a4547953a2a8c24a849715320b4e1a682d281d72a4c24c84970b6603ac32e866713be0a7c07680bf08020c8a0c3ca970c122a7455184950922125c2a381870b5e01942238453069a140a2a3ca9d1546125c54c834d0639149e54987630d82149a265c793099514be36b89c30bdd14b62cc828108ee0c2a075ca930b6603ac333452b8cce09842da870704be01ba287c04100dd10b62008a91152a018c2e68845056e10b430883fd0d7d142e06c8660836706cc07841f586e207d421e44f987ca0da2278caa30a6a175426bc1db0a05133e44685c48997186c26b447988020fcc1ff44638c76219a1a3c3e5068d0bbe2ff861905dd01360268a9e876339241d88e4a889714b423c862d0cde0c62204c95109e10ffe35e8408814f029c204430b9bc637642388deb0d960614716830a87d7392472583b70d3a043a1b7c5ff06dd05560aa81ea878f1dbc3ba81a0876723543184393815602a4106829116621af21c5c3fd01da02fc186888911810c3e2df830d81ea13e40c7430b9c8221d472b8e2910c105b63bc816c8593083433042b394c2096203dc07b0c5e1de41f58346850f0ce41644139827210c2130c54d0ffa1ac4330425d861a0f32121c52b0a1d08be35d818e845301940cd42078c2e0dea0f5c8c116622312077c4cd09960344077871083ab093412f8246833f1e141b741878a3e0b7c2298448809b013454e40779196068202fc24d04be090a026caa3069a0134551805f093201dc0c381f71532125c51281eb1546125424c849b092e130426985c703aa094c126819e83d72a5437081eb069e174c2008a910c6e21142e687730f2227e40fa405f95460d3403b8aa3030e07dc54c84950932125c512805f03b614041a78401040e126403b8497069e020c1b483db1546013424a8491093613042e38877049a0752103ca950ba62a443b989f90c4d07d644486b283d7125424884990936063408881da80db1de4556830500da0f3a0eac24303aa097c0cfcaad0ef2187a02fc497093612642488495009a2a5c03b884f007200c417e830107ca0f6c1a7808300be126403b8497069e020c551804d092a126c0db8329049a171c3fc405f80be171c3fc405f849a090c0f1826100be2a440cb85f30e621cac2a3418d807200c4187830080ef01dc54e41058756387a06ec88f134e2d3c10340798f6a1ec44d04077893201e4616828d042e01dc08e8065009a061c114822f0c7a2a8c54b860903ee346c54c8d0503fe067c6e78d47092a124424d849701a2035c3888a9118820bfc377850102d604446f180ef0d6e10947628ce70dda343c38d8d4f0502375c6f580dd1b9e2a5c2578d05051a085c05e885d1a2634a469f8d53051e1d5c6f18def18822a44377816b084a339c3768d0f1a4a1f3c3658e5f023a019478a83e5060a00ac17e83cd0e5206342008387071632dc2838e350a3e10d42768eb11db219540eb81eb0b9a332a06ec4d31cbe2a5c54c84af1a363414616828d042e02f442e8d131a5234fc6a9828f0eae034454881111bc637bc2808c410dde05ac55181d50c7a182478a86b7098210947628ce70dda343c692871b0f9e353c36582811bae37ac2e382a9059e073406e84c1152e18241c58393079a141c28f84ed0a7a20b43f081971066010434a83fe81bb38d406e882d196e065c01d804103221db433183b7020a1a3c14383a9044614f428f85451d6229940f58ccb0c8a1bc206eca970c121ebc06e866081df126424a8501111e2a4431e8497144a2a5432285cd0d8a17543b986e113f227c426188c10f32269c0be846b01dd07ae2b88577043a15f41468217017a21746898d291a7e354c14787571bc6)) (q (ReplayFast.packedGroup 6 0x353c1408dd71be215fc23886cb0b12346c78a84af1d8a38d47748a9118821bbc06984930a9e11dc241857910ea38bc72085910b7a397c15f82c1089a070c0828eb10b263b6476d848b13860fac7298e3d1c52387c3bb8de30dee05420e3c50b0cb901365518a9d069a159c1ca8aa3153a159c1a6804d07e60344135404d952e2a4c0b08a9d1546159c0ef86ef1b9e32dc10480bd0ac221746828d130aea351c10e857d095e01341a684071a3634a469f8d53051e1d5c616828d0f3e1bb4687871b1a9e0a046eb8df10afe11c43658589153e202c70f8e2d1c6a39042c88f151dd2310406984930a9e11dc241857910ea38a42de8e3d1d620a9472f81c6872b2a441f980d104d5071e7628305057e3b6476d844d0916270c2ff404d954601345488a9d069a159c1f980d104d50136551804d153a159c4038a9e809b2a4c0b08f151546373c65b8209017a158442e8d051a2615d46a3821d0afa2a5c2578ec51c6a3ba468d8d291a7e354c1478757153e12d458f841908362a741a685670e221d4c0ef804d048201fc2948c2d0df2094c304828d065a1e7c2c186ed1a1e1c6c6a782811bae11c46f886cb0b123ac41ca82d71bc637ac72f826b05860f9c0e3461f8c121a4441582608bd3165414680b9185916b665b8a93152a332c21285e8872b01a4287834880cf2a4c1288066830b21d42d6818483bf031c0ef40978db6025a0bec3f30729019e549803d00cd05560be8154867f2a4c25a833e8c33354c14744ef84ba017c3bc44e381ae089c2ea43bb87fe08341dd418d84d6020c0104059807a03aa02bcce70dd9008651280d705c6063401c80310602008402b807500b213bc27145d581aa1c441ec85d48bff0fac38042db81ae0b6a2fac2e50be917de700887486c70b5c1b145f581d62a722f5c311062a0a2a2f4c2a107790b6e16d818c8b8b1a8c54e42e585ca2a721cac095072916d65008b591409161e0828e41038616442de8331057e1132296c3f3019609aa295cdef0afe0e846e78e351bae0d446f58e491c960b0c49f8df70a4f37bc2bf83a11b9e38d46eb83511bd60edc3e482c286bf38d437b83eb1c0a162c36583311c5a1664720835e89ef0ef4688449b89362a7226ec3bd092502ce05989fa897f0fcc3b98a9089371dcc548849987e6034413544978ace2a8a24ac44d0b4e114608281c2872718441c9438588a213741c244918b4a1f2c2d3448d9bb237aa23fc3390fad119624987fe8897380443a8e2882132a443468109052106f666e8cdf03de06f41e3435f8e1e155a19fc62115250cde54a844a860b38d47178304866b353c140430b877a344469243059c8216442de8331057e16643868ed11dc2120436a43039c82070c2c885bd057e0b0422642b185621402154c305158a0c0a14fc47f08ed09ee312855684bf106c39983d910b5097613d8a9c820b38ac71e8787020a394a073c643031e172407342298a7e14f437c822883eb1ae436987d483bb07ec2114187869a0f7406383ce82f705442d4416d8a3e17dc275811705fd055e5278a49155d054e30c84be82a316942d34125919607aa091c17902a2269a077c7830f0a063a075c3dd05f9010e1fe80fa803b126424b801d0c7a2a8c021863b0ba62a4202ecd31044634ca026c23f00ba0902021ca97009a2a4c55184970936007431e80eb152a0d8454c832f0c120d7c26984c1092a124424c8a9d073e174c1a6806908022a444268637168210f41fe8001008622242f5865b00aa16d40b6803104be076c11f40eb809a2a4c54b801d092e2a8c24a849901d62a64197863d153a0e7c2e983ef152218dc1fe81f481d72a8c31e8407153a2c541cf40db910a061a021c49709322a74248804280d313e458a834680b71ad40a986b2808f16cc347854c808b21fc34340438abe0f7406d82fc80571b6c27b401d809a2a4c1af8a9d1546013454984950922126424b8a970c1205ec07e834d008e1c2402d83e509f21d5417e83050056217c1e6825d0a4e036c00e807515220f9c08882610086083446580690089016e0268a93008e1c245518a9d069a124424a8a970c1205ec07e87af0932125c02d8aa303ee05ea02dca9900b60444075849709321c2454e834d01fa048c1cf81ff01dd03ae37080eb01e627044418a9d0932125c51289a7134627ac4f789d714ba13cc43985e8808b011419b833482470fcc54888450b9a0adc3d8833e82231124223851f10a5016e54e834d07de04443ac839e808f2a8c54e834d0922125454b860902f603f43d7804d1526126424b8a950982135402383e509f21d5417e83050056217c1e6801d01b62a441f3804304c20114347833703ee07fc3888a990a0203cc15488cb0669011e24884950932126c24b8a950d6e13542608aa3153a0d3454b860902f603f43d7804d0a562a6442685f501d603cc00281570a3e17dc3cd8449008e016c4e08123091a119409241578922125424c849b092e2a5435b84d5152e18240bd80fd0f5e14ac54c804d15462a741a685f501d603cc44187dd15262a7c1d48715021e32d410480bd0ac221746828d130aea346c69484af1a7e15ec4268eb1065e378c76284d30982332c72f8f15144a13b403284430a32145470f81dd02e20b441798911114e10cc0ab88c483bb38d40ee8491092a126424d84970d6e2a5c07e87af01e6) (q (ReplayFast.packedGroup 6 0xe561ca8d3a87972a54665842504410e5e54e833907aa0f2a1b1c363153900b6016839701fd085610a8190888f0f643574397855e0e5a010c021154510b630b842c812f2a544228096888b2a4442282b6860b1a5c22242918b820a420f3ccdd19be19640f386f6853b2a7c7588367060900860268021153a11742b3834d080d0906041876680432a742b3834d01562a5c3048a9d0ace0d3454c804d08ae11745498a9f088a0d2c25a851f0a2214542238065022e16bc2ea86f90042131426c815b00be152c14e806c80432a442b38a25152a1dcc2e6816106520904042802103b513c628a82ce8933159c1a685350a0607fc10085d507b21abc2784445888a2a7a224c197023e18ba222c44915ca1112211c1590845125e28f851902050cde54c8a950e3a20ec3708336891313ac405851f020511b62ed85e703410b9e1f782e7073d114653283ba88831e8c54b43bb95460d343f34395895e34721b7ced91db60ea4245848908d90cfe441815513550496441812485b730b465b8a931522310437780d2809b013454c8aa30a722a741a6824b153d09de0ac81dc80972a8c1a688070ba207f4025424b954607dc2b387e6837b0fcc3f4418795261c740b08a950bc6069412540d987de0b5c0c340678c8e18ec401826a809b2a8c54e834d15262a7c25a8a97009a208c3c08a25092e02ac548883d06de18ec033851f1492293c0de8a9715460d3424b80ab152218ec3c0836f107a18244118a93144a0584391872501ea0efc1fe8889008a149447880d9095a1f6c03c83ba837b207453b82db037a1f6c13b82e500b20e5213bc87308f209ac06a823901ae11420decaa3069a02ac548863b107a2a4c25a8a970c12208c3c087af0a7625bc20c841b00ca1c44220826b037a08ac19f81da837b2a8c1a688070fce299424f849880cf01345518a9d069a125c0558a910c762a5c3c0836f107a2a4c54f84b50c12208c512853f0b5e04c43ef8065037a019c032863b107a125c54984b5152e182441181610e461c9407a827707fa0efc06c88890b4616d44a181eb1436060c5094067903a1dcc53a8a7702b6019c1ca8873041a11e4332826b008208b40ca449987ea11e216dcaa3069a0fbc16d823b04d50b6e551834d096a0fbc16b82db04d617fc06a84518e661d0a1caca7714ea18ec304882305ca279c1fe826110ae1b7c36388831372269a14ec20107b10366551834d152612d454b878100ca019c330865d0082036413781950b7608ac2aa88070fce09dc532849e837b182441183ef05ae1ddc2e2826b079a191c0de427d8c9a252c20841bd84d20d5a055c499153901365518a9d0ace0d3402683f301a209aa026ca93153e12d45518a9d0ace01345128a910ee6056c0558579185902ae5498a9d153e28940268a910ee612546f18a971d62373c6a38cb7041202f442e8d051a2616543cf86ed1a1e0f0c6a9828f0eae10943778c411546159c1a68f150ac215d410e857d095e38d4774829d01a6121c69d8d4f0502375c2388df10d9615fc2c48deb072a25bc2038d1b015621d47178e410b2216f41528e5f037a0afc665844d04fa11421cacdcf1a8e2a5c2578d050b2a1e7c3768d0f188232dc5498a910dde034c2438d3b1a9e0a046eb8a9d153e28940268773092a378c6f58209017a158442e8d130aea08742be83c31aa60a3c3ab8df10afe11c43658589053a3ac42128aa30ace3c5471a8ee91cbe0e540fb8d1b015606f443a8ccb1c5e09f42c343959cbe34142ca879f0dda343c6208cb715262a4437780d3090e2a7454f8a25009a1dcc24a8de3152e3ac40ad8aa30ace0d346a384af1d8a3ba43f381d50a560e5403f852908b227ec3bc82e5059e14542a74579818e00f433481a50d91153e129875a892b056c5518567069a0c5418884df098e189415487e703aa14a43bc42c38e66202a0decdeb1b9e3b141618ed91db6122c4e089c309121bdc1f581bd1c02162c1de88750662124c717854f1c8211dc2de85a5057e1252161c593058621d46fb8df90af20cae465832b08ee06f426e854e8a57373c65b8209017a158442e8d130aea08742be828d0f3e1bb468783c31aa60a3c3ab8def0afe3c545518e351a761f3c6a786cb050216242c98dd70a5621d46f58e1f0156146404e8d1a8bff08040ff81db0e6617fa317c6f90b5d0136551804d040207fc57e8a9d07b218bc06885d28c63111c58f84408c5f373c65b8209017a158442e8d051a2615d46a3821d0afa2a5c2578aa3009a07dc68d8d291a7e354c147875715262a7c25a8a9d03fe08041ec8059185a0a343cf86ed1a1e1c6c6a782811bae37c42bf84710d9616241a68afd02c23c547628e351dd22a4462086ef01a6124c2a784770af221d47178e410b2216f472f82bf058211340e181050c4a378c2d285a71d62164c313ced91db6270c24586f68c4b12d4100831705b6076c239c73308c102ae65b8a930af2189423b80a90156153c23980d30925189665b8a930af2380423b8df71bf2153c0df84930e8a034a03bcdf71bf21ee403b462191121bd22ffc2cd056115e66e786488a17170c0eb404d95260584551804d0ad22a741a68a9f072a0fcc068826a872b373c65b8209017a158442e8d051a2615d46a3821d0afa2a4c551856903be30b4146879f0dda343c1e18d53051e1d5c54b88070e36) (ReplayFast.packedGroup 6 0x1fbc06141af8bde26ac531843e80e32984038415d8e0611da091ca990a720842080c03515262a5c18a86091046081425a8a9e81f3057442d40e594c217bc4d586df11161bf2067c94309e5023e530873d076a26aa046ca9102020232038c4cb045d00965498025007a00d438e8a25153a0f7407285690042133c54c806f035206bc038803d0bea12d454f4071940212dc07582e3153e090407c406d862a0c4420f82a8804b2a5c010806d152600d40378a9d144a1c7450089fb0ad2023c2678a99035206bc3048823153e0094323881100e20b8c16e804a80e32a7c0388a91099e2a64446856910b6021412084f910c6219428f853910d2048c2154025953e133c54c871d13f615a454e802505c60b74025402590462a7c0388a91099e2a6438e89fb0ad2280425b8a9d1526216c120885f04d21c1402081990602047401280711522133c54c80890fe20ccc29780ce804b009407e807a824707f439940f9899e2a645498199022e0f640fe85390fcd023e25b81bb035e0b5c3cb83110ffa0aa41348a970e0a2a7c16b86470d5e118c17f8241036a2a6404786fc80db00d454e88a500da1bf40da82e500de06ec0d78a930c8e1abc17f8021099e2a6429c824b153d01b601081b9114a229c172806f035206bc01a8a25153e2a5c54984b5099e2a6454e87e50ace009417e8039048202ca012ca93096a1b3c4118609153a133c446826907aa1c1442a804104de047c0cc83010b7214ec276806d023a119c24781130282292417983330fee06842848223000a048c0c887510dba009445e80f9128e1aaa0dcc2e500de06e40dd81af006a008454983170636133c54e88a51532091c323863b0dfa1abc0788a91036a024c17f818b0a02106454f424785ca0c441548269153e12d43cb87fd0e0a2a5a120c35b0481090e3c0881c84830bfc3998276847f183c30341bd953a0d340de406f80de2a8a10ac4270601081618884270f2d077639981fd00f5033e54b8609153e201c2e980fd03fa033c3998110836f0e543db408384d20bf401c82ff09f101ee29c87e680e703442b38a9f096a09a41a384f905520bf4041835b06b201d401c873b05fe01cc08b8253049a01ea07cc15301f102ce0fb85390fcd02161a1825680df01bc54e808480db04ac36b806d095902561028280810b159c0fb8807153d01ce0fb826704fd01be5128021006a2a5454c871d107618ac0478a6100de25b437e84cb0b960efa037ca950e3a2a6441d8657066e2054059406d826e17ba02fc73309d500d65518a9d152602140ad856700be094406381df065207fc10081b707b200d4184405f953a159c549808502b602544b78a9f152e12d4304805f04ca07dc1b081dd0e96075412380d501ae18f41ec86f904a60bfc125807f00de1d9c213405f9526025454b8609153e12d44b78a9d0ace02140ad805f1526025454b8a990c122a7c4b68a9d010a0084512819f077e1254021405f952209b406883d1047e194c02f825301fa07fc100811107b201cc42d82ff109a01b4041826a808722340214095953a159c549808502b60084512821504ca07dc04a83610492075454880d501ae18f454b86f904a6182454f84b50e66077438883d905fe11841308243111e1a3c120826907aa0d24287807f05be048417a4241855209043eb40e5944a27ec07282e505f9085654b8a9d0a9e2a640428a9d00422a7c3048a6115262894548861d033e12544468259129e248436f86d907fa0bcc2e188ba835714643a141a58c26146a0bec59904f503fe551851910d203fc2214127877a121a07fc117058d02562b3809481f30ff40384085810a2a5a072c4b5153d021655180851522153c54e409583ee1fca047ca61111625ac3be408595462a540108a9d069a013429c824b153d01c64468850809b2a64530861d108a1b84368402d8f3e1bb2011ce0310e9008654e804d004615bc5518535069a2a7c3f386010042008c551804d0a6a2a5c54f852b0f76147c54e856f069a2a4c25a80c50fce182441180670f5e13b44118609069a07fc100823907b20da403483d506ad008e5518a9d0042013454b8a930a6a0d3454f852b096a0f5c14e83dd007a0bec03a802300422a7c14e84db1539008e0168a9900462a5c0168a9915262a7c25a805905ca0f7401e82fb07ae28942e7834d152a049c19980c70ca20252011ca91013202ec1f9878d00460e6422a808504c601c4182402d95262a7c25a805907ba00f417d83d7069a14d406380f9152200b42bc8a95011e06b40d580e481f31e0441e87bc812b159c135408f952600f454f84b5152202ec1f9808f034a066408b83d902fa025415780f8811f2a441f980bb15262a7c25a8023011e02541ec811705e2085207cc0ff01f1136e549803d069a09442b384390c02061a14ec04d153a161c6e78cb7041202f42b0885d1a0a344c2ba8c2d051a1e7c3768d0f078615ec2be8a970042208c304804d15262a7c25a852b153a2a6468d871b095e1e046aa81110f5e0a3c3d987dd0fb61d5c2bc8a950b5a136c2498de30a1a01dc6f782810b0a38146eb86cb1bd6162470088750539161e54f834d0a6a092a2bcc7810d86153c548429d9dd2397c78a829c81b3159c06c454f869a159c055452b881a2a8a288cd05152e169c1108df71bf21ee4465814488bb2a4c12881631071))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc207fc57b055903e610e82ac81ef15ec2be40f1843a15f2075c1c9054d03960e4829481c31b2c2c440dd8d9638ba06dc6cb1c5902f605e885c819f355414740cb99d21bb2061ca650a862a62059c2c3154502761a680668137191c2314099856a0372049c2190451023e2cb8aa2811b1bfc5514085810a2a72041c287153901fe045854680fb0274551407b8f1e2a4203cc08903d901d6205815f09561ada039c831019d01c62a78a9c80df17f40cf4041820a19f201ac2ff0a0500be3188a9e804b2a6430e870a800f00d4012896d12d61bf4012800700de00d40108a9d15262a7c25a803d01d60b7417183dd106a17d42f5888d154625ac4b6896f144a01c454c8277013609041ec80c103620efc07a8043152209cc03e809301c200bc1d284010625001e549802515462a5c54f84b512d625b403780350042289441186fd0c122a7403c80db000e29d453b856900e22a6402080fd100d01065518a9f153a0104171809b048201ea020caa3152e18244118a9f096a25bc3d78277153a25ac4b686fd111a1b3c10a80c3008204ac0898141077e100454881a30c462b6c07f85ed01061fb435640079526009454f84b515462a5c01a882312d625b437e860901b62894010806f00f22a744b78099153209dc03980fd0f161f940218a91000e0b74065808e800f2894010802512da2a4c54f84b515462a5c01a882312d61bf430480db00e61e2c3f28043152201bc4b7807901322a6454e81a304820c3c07e86cf042a01d42b380ff10be05b43f3886904d20f4c27e827900fe1a5c494800680e32a7454b86fd111a1cf403880430a9e2a42017ca93096a03dc078802f00aa069c0d6866d0ef6066441a811d085d01ce5498025154625bc0378a9f144a008401a896d12d612d403c809915322a7403982e30482159c0594073944a008401a802512de25b44b58a93153e12d4551806f00f2026454c86fd152e208c132860901b62a743678073152600944b78a97006a208c54f84b50c1225ac4b686fd042a1ebc367811300de036c512802100f22a7444685fb05de2a441f9891b0c460c4c04681be80e70efc1c581a30086159c0fb8241152201cc24440db862a081204cca970c121bf4411888d14c21e0439e80710f5e044407a830f103a03cc3d680da80f32a744b5896d0dfa22345518a9705ca229c1fe87e500e2159c0618a9880832a8c54b8a9d153e12d402c896b12da1bf43678609104625bc06183bf0082068c12083cd10d209a424b40418dfa02fc1864025954600d4020864700422234012806f1526289454e863b0c822a4404c8a7514ee15a44088079153203942da8a9f020603e41354099804200d4020863b0c7e2a74323806f144a040404c8035008218ec5488a9d0c8e0b942b385d2813327ec07a8001013103e612082e301f1040e25b8a9108020fdc31188bb030601540668a1304ea15cc50d40e58ad218ec548864705ca174a03cca970c122d0c320863f111a298415980e500da08bc1fe81f90b6a12dc0c08a13142e155408c85af095a23bc03c409995322a441f98099011e139419241018c7e01b41fe881713f502be1a6852c811f2a441f9808e80db1b7c159404180de2a4c0208035153a2a5c03687810b9e2a62036ca9d00822a4c037806d0b9e2a6204dc1fb03fa0f62036c021006a2a5c0208a9d07ba2a4c036803d111a2894530809b0b6a12dc07582fb05c60b7454f81010ad2012c0574101944a008401a8041152600f454b8a9f153a026c2da84b701d60b7417189fb0ace031c549825103b6061a057c0af037a2a42057c1eb107a049446a846c8137223445388a514c208bc30d8606811f2a645488273013206cc1054041808200d454b8781153203f45128103153e2a7440789fb0ad2201a020ca97144a00d408185b5153e040454e802100de026c53a8a770ad2058417182dd1616012c411860915262a7c25a888d1532298415986d90dbe048c4d5808f09ce15340c080af12820104509866d08820bec50a88cb066606242a8848b139d0586411860915262a7c25a8a9d111a1b3c10a8123153204ac54880f90482217c1348855092e0774434412b8c1207ac30f81250d1e17b452488188247208c3048a93153e12d44468a6105661cf436c86df13560e2c0c082f31426285c2aa81190a7601e603c864d128e248204dc035144a040c2da8a93153e040454e802100de27ec39f872501360b8c0478241035d026e01a8a25020627ec3928a9302c21cfc41186090b6a2a7c25a810100422234012806f0d9e048c13281b9152600d44118609153e12d410a80210206040454e888d00de28940d881530c0e132c0618a91013613fc12f84430f5e047409583331236188a0dcc0f5071601140fc881911e2293c382804104de16e42ae84031432284c25d818300aa07ac13a41af953a159c059408f904618245498a9f096a223454c81230566023c03884e7030207e44a188f1142613b450b85550231048e4118609111a2a6453082b30e7a023c03886d90716060402281a110321a7c3508533149e20fc2204103944a008401a888d114a229c0388a99153e2a740fb8567100d030e54f84b50d9e208c30481b102a62a4407c82410e66217c07f886904d2147c42a810281372a6454f84b5111a06c40a98607047e2a4404d81af04be048c08887af0446) (ReplayFast.packedGroup 6 0x1034088884d10d6114c28a84350a0621dc0e6815b017502be5498035084a32dc0108c2d051a121402b8a991a36082405e8d151a5219c454b8d051a1e1c6c067801d0082373c3ab8de3001615d407f8aa3144a00e43c088230c1202c42578007153a397c1728eb1153e0d74774882904c2085407d841b083202bc3888a9105b61f1441e85db0d1e124c70f83a9108e3c5429340fb9526008454b8609003a01041728a250072208c551800706ba20a410a8261006a109465b8c2d051a121402b8a991bc61e040588ee9152e2a643c0810d0fba1f6c41186090222346c65b8209017a345469486711a0a343c38d80cf1b9e1d5c005857501fe397c7588071152203ec42b8e1f1382220c46588e911c2148a07dc4af15220b6c34784930752211c78a8526817708ac0ce4059902e206c4fd40418082289401c8aa3000e2a74010803509be2a5c1ae82d701362a7c1f7811d079a09a438287fd00b2106c20c871080b30b5c1f783cd07b60f4c08e8a93109a1e940ad822d032d010654b8609144a00e44118a990f022a8c0038a9f00820164206811108ad01660cf808b11ae236407a807100b101066e78a93006a109465b8021185a0a3424280571532346c10480bd1a2a34a43388d051a1e1c6c0678757001615d407b8de31bde15fc5518a2500721e0441186090162397c00e80071e2a3ac454f8a9d1dd202740208367081a08a408683d71c3e1f6c07d40419c6a2a4c2128cb7185a0a3424280571532346c10480bd1a2a34a43388d051a1e1c6c0678757001615d407b8de31bde15fc30488230f0212bc72f8a25024a20f437785db00e2310416d815b0926211c6eb84711bd6038402085a5053e332c0d486e10e3a1734361876114ee29d408f87db10e6083405d81a0823f12b429f811f11ca04aa092c071152102ee06f854c81632a7c76287b3081a044202cca91107a02c2010c00700422a7405d83c8807b176454c4021944a00e454c8a91107a2a8c54b8781153e001c1ae8a93007a2a7402c83dd05ca0b5c16e82fb024a1174060826b076611b43008450800f00745518a2500722a4c01a8a99000e008454f840d153a01c4548883d129e1aa402a815b093105b6548883d07fd04360fe8a9681f70e841af403981f62a8c01a8a9d069a00e207dca9f1546001c07d8a93006a137c263835d021903ee00e8ee91546001c1ae8d47152600d42128cb70bd2121402b8a991a36082405e8d151a5219c430c8a971a0a343c38d83350ed63494005857501fe056c6f18def0afe373c0ef8dd70f9e37ac0708071152203ec78a81a681f72a646f18f1502da223407d819e82db351c54b8a93084a32dc2f4848500ae3414687871b066a375c6f58d1b1a4a2a6410480bd1a2a34a433886190ed637bc3e7800b0aea03fc2bf80e106ba056c0ef8ee902d9069e54c88a702da067e46b88d914c222341174039953a159c01c410d953a0b5c2b3815b07de04743eb80d701aa043439981d50d4a1de20b6ca9d0ace397c6a38e3500e2010416d822282471ffc2578a96800f0074003410782462a8a01ccaa30a6a2a5c549815b153e103425a87e7069607ec24c80fd03b6069c01c8609020d01067588a9f1d8a008c06e8e410b2216f402041078bc6047c3d44035806a2a742b38aa2806b084401a816d152a28d4551835d033e2a6407e8a9d020e28d43708063029e114454f419f9532126a0b6c16d152a1c7454c8a35154601c43b98a9082db2a8c0b68567153905b61088aa302da2a5451a835d09362a62086c1ff04020d142ff40c9952a2a6437080c9063204342a0416d952a00d451a821119922a4c3908aa306ba0074774871f0e320b4478a8a9d0ace02ac54881df048a0b6c65b820919a6310407482a101962a6468d80bd1a2a34a4338800b0aea351c30c80ff153a159c71a8e5f152e34142578d0f0e360cd43b5816d1bb211c46f8857f01c2067c16b811d01ae091c54f419f9a0a2a443778c2d196e310407482a11526378c6f58dcf0366169406e819f037d091e2b385ff08a1091654c88450dc2053c12241df953a159c30081de848b1a1418c410d821a08720c6c0a3021d00d65518a9d1526084400e8a9f096a10342b3835d152a14d4038834b152217341dd803503fe076c271818c848308040ff81db07b214020f1c1e30c8a091211fc5670a6a0eec3ac81188423084454a8aa3153201c40c04229953e1034437403582ce058c0ed8034844705b42d2421d935218b42fc81a084230074010404186620afc386844d1da2070c2cf80410aae169c3138ee082db346c0b68a9881d703ac144420b952e1f6c3c186b90a7904c60988a9683fb182441187ae83f7147c43541f58c2e0a0a0f6c88d129e1bd20f3c5bf1539077640f866083931dac6f741318c12208c09841bf80820c0a0dec78101e612b20ddc487036d06e6370862c81cb039415c41b39b9e17dc0118df71bf20cac2d240e78e360cd2058ca910c3a253c05880e6835f2c8427541ad81d20a820d1ce0501b5061e1a68186833f373c65b8a930b4e079c28841898f021ef20c3c5350a05060654885cd108a0e720b6ca971a0a12bc23241619c86395a0a0c63f099504ae3fe87048247159c54e411d953a0fbc1cf4017802e004c3d04119953a2bf4173411387262a42082c1ff00260e6a081c96d0f1207d2080ca9d0ad6)) (q (ReplayFast.packedGroup 6 0x253c345411186860e0a086c88901a1041e669805681a32a4432181f5031d030654e83d907ba0302067cd291a7d0336441816c814f028c05340af800a2a7a053c0a5014d013e06688c4805320f434d400f8c0a003a012ca5b1086288c204401f953e00160028aa30832106c3888a9c800b001454880d11539001654e8dcf000a007c11e823b0472191c11680d5018e03441e082d705c20f644058e5f1536098c6828571185a0a3410b80bd1a2615d43778c4102d602bc0dd80f71a1e2a5c4118503018613ac28f880b1c3e2a6c0da8de31e2a2a8c1698187018a2a6468d871b1d8a046c41e81131a4a033c51284fb00721d5c09d8eb1074237bc0f28025020e046c0988a97104606d477484b500521c4c1fd873712d6092a014c8370052013c0d9835f0d1e0dba083ca9307f6011c4b5821c812b06ac551407b8a320642002c005153608f411c8aa30a321d0a02ec4a909aa1282020c2a30509001611d8239046608b45518005152209fc54e402d89520074250400f8d1a24a40d24005847a001454e8239100d001654e823d0472001406183ba800b2a8c54e8439000a2a5c54c87810c12208c41e80d501ae191c24f802d036a003c388402d953220f421c8aa3000a08f454e8a970f02208c304849f069a08ec11c8647045a010408b86a7027607940c387430a3e16bc01683e5079a0fbc23c83fd144a220c0aa89a280832a6441e84391546001454e8a970f02208c304849f01aa035c323800f0e2100b61a487350df5003e1a687810c12208c25a825f08c20a6410981d910ae223c4658a2503d604441fa89e713da05da002ca9d000a08f411c82d31545001621c8c2d051a085c05e800b196a00b468a8575152608f43238239001e373c68281bb01ee343c54b86090082332c7588a0f1412209c02386ef1532346c38d883d007e1e040678a9d1e2a202c53b89db0e2a1d5c0688e1f1dd2397c0878c41000a176c02e83a91c6a061c092405d953218743c0883d007a08143ef894900f5010611e8239153a061c32384391546003c549805d033e274c020405d952e08f411c8a9d0f02201c54c400f88722a8c549800f00ba08f411c81871539017651380419082209c3238047047a08e454b8a9d069a0eec16980c501862a64124819f08da185c0dc83bf13ce103a002c0d31a0a124c146802d00822a5c423809500ba0514002810c801f10e454988270c8e099c6e7823d154608e411d8a950e2630b41468217017a002c65a802d1a2a15d402386ef153a035c0688c4101a634441e180f7152e01040678757020e003c0da8a93104e373c616828d042e02f465a802d1a2a1bbc62080d31a220f0c02080cf0eae2a5c005857501ee2a7438980471e2a202c70f87430a3e04e437b85830742050c1a682d3030e0eec0628a99048e3b1425e811b007e0db46eb8a251d620ea427d88831be204ec72f8795041e0d7a083c71105fe09b400084610a3e146409c8e1f021e3c543f38129020e0fec0a1878b1c6a0864758822705a62a641238a25099200fc1b683a914ee29d44398e5f06a227d47744107820e2a5a107c9eb1dd1050e0a983fb11ae0bcc259825b028621b442b813f101a117a09cca9715261b0409c820e84db2a7406b8239047a2a8c17f84ea84cf182454b42638c122a5a130c3ef0799089e06b8227043e1c42001c05d0005097e399818b059a087e14c82b0832314d418f4003895e051454c8003043e0642013c0fd03ee009a126ca9d069a1802125ca2507fa280210dc0fd0435059e0b383ac84932a6406186e10da1091e54b8d051532346c2578848848b0b8408a42438a3e15120d7caa303b606ba117caa30aca027454e41fb953a0bac08e41df8316105c35341af954606bc21441b38ffa199205dc5290175034e37380d31525025604a82ab036506f615581de808706f454b40178112010a007c00f002d026e04d8a9081630b640584187830e2a8a0c4c83d0311050646c814082a723640a94105801e041207dc3e505d102be0fd80fa805b02bc016422987aa0a6a0eec69103b9088e0f986328327064c549421581fa147c27541cf818611aa0a6c14d01aa035c3888417039d010e512804284270ad414940fb81f600b2108caa3069a092a102ca990c9a1e0401e41fd90b22a720fdc05709c200b20f7c96d144e0eba0f0c5631539077e0d98334838739540e141d9851608520e6c033080906fe37c82510cb900ae3c1802a81f7085c54a8ccb19a603ea0ddcd0f0bbe34ac33841b78c7a0d3a0d9c28d042e334c02b8d1108de06dc54b407b95221b1c03d415d9a3a0572086ccdd19be07bc54984e1152a078408640c181822a720d4c71103e614820d3c88d129e22ea0cfc8410bc9065e3d5844282ef20f4121412b8742162a094cec508d103060608368824b3b141a8411f8d8206f208ac1750ad61282086c1d90321005e08a8129002d041e3c4875c81f702bc3718056817714c455640b18962084a057c48500ae19fc065409b907a05da020cd051a1e06ec54b40399bc616142c08df71bf21ee46f788cb0eae0f8c01acd3b019d00864d58b4f134d001e0838007152612d454f400780820b940108a970c12289401c88231546001c1ae8a9d006a026c1028a92806b2a4c01a8a99152e1824512803910461e04003804105ca2a7c551835d114e02bc0cf84c509b2) (q (ReplayFast.packedGroup 6 0xba030ce3500c1029e54e83db0ab20f32051caa3153a159c05740618b7a0184720409d9c6a163c2c58e410756387c06d4061846609b406e402f805e2a8c29c8a9f04222a72018c34d153900be54f8005153a2a8c2b38a99005e0cbc1a68a25006201c41358a91080220f403c80d1114a04ea017ca9f154600bc54e8567006201c42b3809d07aa00141a68a990f022a4441e851d010a100416e82e3014e07d40ed845108d900be54d860910462a4c5518a9d069a2a643c0856702b600c404e8a9f000a12d405182e5114a229c227843b00d2174c1a7865d07a62a4420083f10ffa20f41b280d10c2e1c8c4b687a700c21f0401781d10d2e0a22051ca9f000a2a8c54e8567013a00c41a68a2515321e040518a7714ea2d64406807104d62a442008365014e0c8c45d81d70c2e220c066846d020629644ce824b03061b1a051ca9f000a2a8c54e856700620d3454c8281013f2894038826b1522100441e818911761c940864089818e2a8c2b3834d0c0209ac1f380bb077501ae41080a5015a047a02ac68904b9012e6ec8deb0309006e05180a500ed006600c801b0fa101266e780da8087133420e803a807b012c692403b82be09ba01bc4cd095206aa018c09d153a0d3401085350076015401e8037046e080411c83d900d200c42108283153d00de0108535153a0eec54f403187b2111c0188a930ffa00dc2f9403b953a010c3c0803b1531010e54f8a9d15360084143882300aa103428c807b04ee077c40e85dd0e9e08c454981c1008100f602481048077008454d8343043625bc1c8878b0f1228941fe806a806b008c7144021954600ec70f8a9b1cbe2a746e782871046010c044809f0f1618fc2b380f5095e050471a8f1500e202bc5488c410c2e2cc42e685c303c22894089814519960ea4349869119a608fc10e80210ace07dc4038a9e8043346c067803d06f603cc0878077019a00d453b8a7508220f144f38020806b289475881e10016334c11f821d0aea03dc6f185850742162c1988ec50e8e20745498cb7084a06b427b8d25006a1fac0d18e411cae0afc386817d1dd221c44f88155004103d654e8a9f04ce2a62021ca9d0ace010c54f40af85ae02bc08e404380762a6c0968a9d050e208c512834d013a0014038826b152210041f785c90b860efc01788a5111200840aa83ff026e010a017c3bf07de1004548809d069a28943c0874d031e03d454981030dbe019425a8479019a1e544d389c10fce0554017822b0326065a096ca99153a07dc4038a9e80fb223451289ab025a0962025c2190dc613da01dcaa3007606c454e8567015e021416e82e303b602cc54f403b95462a742b38a9d068601f41ea8287007601c454885c30b9202bc14983bf010a2a7c16e82e303b628943c08451067e012c236407d95462a742b38a9903ee2a7c28c807d15310a4e057843a832f001421d406b901e20544fd403b85ae159c057808480672a7c54d8519096a0a8c1ea81cb00660b5c0cb82c500d600ec183428f85ba175a019c2a30a3200ca06dcdd701b50a360d0853905be0ee2145c253061102fe54f8413095202fa0aec8d7039902fe170815c816f02fc05b417b82f60af2143ca9f050e20f454c826715390a2629a840d0a890a1e54880711545036e11680da850714d41a581d88503289439f427f954614d420e8544816f02dc33241cb95360a8c28c837483832a540ad81cb038104260b88109034109ee444804e84f314a428985068377033c68381ba84ef2a8c29a87ba80bb104c02e40f5831e03d43d341fb953a158c0fd415d953e2a6c28c83d502b909d61f283d507d909ce6ec848284df12c40d5416d819605b465b423d847a2a7206dc1a301b609b64178dea84cf2a8c29c8210837307dc0dc42638aca104c2504217869a2a8a065c21700ae032c39c8124843f341454b87cd043e12bc68e84dc84bf1f9c54f425384a62a7a12bc4010a39094e17182dd0ace012a124c0c30a6e26aa123ca9118821bbc15d423f80ae1b8c074423d87de0b5c1cb423b89ba1b8c069406b8ff6065c03540e981d2015c0658739035903e6005821d0aea033c07c416b83c205aa06dce0701b5037670380dc81c3381c07042339c0a03720a1c76b028508b63b58df0844f1d5c0a1421f9a7a0cd205ec0bd1a25087605e8d14801702f400540d381a6124a10cc0d31a21085e1468484841f0a3410b40e981d2121202ec2d900b908161a2825e83f32a7411f8aa283eb220c19041cd92d60732006c00d153907ae16a821e80f70cf403d41e587e60ada0acc539049102d60ac80b4828b13a4548408b87c20512012ca770049005e045801681f3186407c4079914e01e20f0c0e9042d01e62e48078819f2a6468d84af019d003e3ee800e826b0f9431440b5826a02d2091c4750245073645281f882bb2a7c54d82a306860732091c12302b9077e038863b1521027604e8a9c82cb05940ef412982522a520ecc4d71545013e02788ba830b06142fb41b983c20fa2006c013001a0b2c12b40238bee008c41785a483270bdc17c8192836729843ec41ab85c2158c25041a588021f5a0cfc2d902ea01720c8c65f0cc503ae072856d01d505de370876082db2a5466484e1020d0516129855b0972145a0a1c57f0b0620bc6f7413b911222ea09cc617077d04a65188772824b0a34150411b8c3a) (ReplayFast.packedGroup 6 0x540548e351c3e378c02480f7066200d20c8ca9d153218e431e83bf04d610041f781c50e321ae4015414583e202960ce80a38332021e3fe81be80eb2a6442285cd02de2a4c2f081d3096a029405483a9009a38d454d86091c3e01a428f80a31d8a16646e781c0806b2a7c7588d47185a1bbc65b8c41024e1f3468281770ffe12346e780351c7a03d415f8095025901a6549820b08920ff4043818e802b00542b38a9c802b075c54c806f152621145138a9b0c122a741a680150c7218f41df826b08020fbc0f281c50ce618440508719012e00ac03a81d302b62a7c032819d096a1be43e087fd069209a4034843b03ea10dc3a04113953221142ed87c301fa114200acc2d041e351c0eb8cb7019603e410e81bb0c322a642578d1b0dde01340388c41024e1f340a18a9d069a397c71a88451c3e00541348dcf01b603dc0848de3022619ec03b844b1c7a03d415f82c1153e3ac40a2401583ae2a6454d8a9d069a01c472f806f152621143048113153e3ac400a871f0e321c84031804507fa0004444820d03420784366860a828b04b40e185a902a21ffc68280d2825b043409680cd01ca02ec0e4814506ce3b1433b410983c62a7200aca99108a044c03b85cd185a083c6a38cb7019603e410e81bb0c3212bc68d86ef1882049c3e68143009a38d43708a271536182470f80df021e04241d4812b0a3e341419880a302ee3b143ff801481bf1a3c2e0819101be1d820fcc2671539078e16b826083c30fbc16b84b5069a04743eb871107ca045c3e941df87460b7a0e2c1c5031d075e54e8267153d07161fe8620808f20b402341ad9b9e06b201ec13b0079016e422840100b611e20e0c0351c7a03d415f88010392070407281c51dba025433b40158b32071c0d18014820f2a741a581f8802b192c06682bf01ca20040e480ba8023004400a84728103083c0838080817f3b8c05f41459dc605120e8cee308b507267708144838f376411641c59dd20e12066cee901990706774847c81ef0e8407b40e181c2162a0dec0e10b1901ee03d83c281bb13dc1e14023804603720d6c0231c5501060208a9c808b0efc022405f80be2a8a014ca61005106ae41d81e28203040454e40af815e2a8a08fc0ff023d065e0b4826e801b2a7406a800c83270b8c11441898b6217ca09dc13b0101015e54a8ccb00ad061654e81838eee2b7c11e410b8c7a042a091ca93152a10946658a910dde310465b8d47185a341409141738c2205ca0bece350756192a0bbcc2d1522310437780d2822b332c54a8a910dde0452093c07b1a49042e0858a9080af015c27b8d47043e06f465a8425024d05ce301868d05d900a63c087db0db200a20b7c6e114621d820b6c1590775049e682812682d705a4255801d04c5055631e863b0c6501160c783fd008904566168c4101b208ea03ec299082a00b2027c07d00da0ff40274041953601041be810082171a3c285405182b60b5c02880d70d5d04061ea847e81db2a7410b81fc81d31594209819e81cf184c1c040d9985a091a025c04b1c51033e076866481832a4454a8a2d085a111205ecdcf044102e654a810b1521025638081c3076e12442d44089952a1b8451885cd108a0d52040c20f02d9002e0058aa280eb28942e68063108a05da030c88901dd002e0028115153e002c06c8a9c8017040477480811c3e378c00280b9153212bc68d800b1a8e2a7472f8567018e341405e80cf0c3203fc08f83a1049a05541dd854b1d8a14c4294825104aa093c65a832d1b9e0f74038808900ea310422c80e91a1e039c0308eb08103146419e8a9d06e6159c12682dd012a106c54e80c70ace09c419e824d018210a4040838d08f5030654e8567018104e609c8158817308240f08cb501723102083c1070195055654e85670a6a0eec54f41459dd2120202fc51900bd050636085ae822b099454e8567018e094c1b0811502e60c2209bc3dd07b20f3a08ac16f03fe1c1a04ec4c1022901860e48dd7013a37ac19885f70b32018409b41078dc6041a09dc0e90dc6015a09bc0cd057e039438b80ba825b167408883671d89043675c810c823f373c113411b8b6e3b7a088c70d0b3504363868ed2820b390c72c40f79c82163a07ace411cb1002e005857681a3002c2ba40cd9e2a168205fcf15038902ee78a85528083010454d40b582222a8a057c33d04f1028e1448aa2813f0d04147407b8196086201bc40b099a00da027c04f067e068203aca9d069a0e3c28e4019803202ba02bc16b00ad01ae2e1868f023500be0ff80b4800b00140178aa308262a7a01fc1db00f500de2548244800b2a7c01f8a9f006e00bc0028aa30aca157a01fc267153900de54c802f1546159454f800502ea01d454e81fb069a02ec035803f103601c41358037080227944fa8021014500fe04f863b007d02ee551802f017e2a7204fcaa300e22a4203ac02f15462a7c0028a93153a07ec068809f00ea01c45514075952227d4406860915460d34017822f10462a643c08565000a0b8403a806906e227940108a7714ea139c0ee81c70646104434980bb0881027e0178a99019a06244fc8a99019a00bc54f8a9309562a74551800503f6062407a84cd00420d342b28723013d03d6122802e81a32a8c05f8a9c819b2a8c0388a90817714fc46481cf08d902be00d836e8147033445d402f8146)))) (q (q (ReplayFast.packedGroup 6 0x2a641338a9e802b2a6c00a8a950c1200d454f8a93096a2a74551856700a20b5c0ad834d07de047403283bb0212029c0db80d50a6214a41e983e5040a1e9408b80a3033500d65518039002a2a540018a93006a2a7454d8aa30ace12bc616820f1996020410e80d1196e049421280dd1a8e186408f8de3093a397c70f86ef00e2310409180570096071c246804902c206f415f82c1153e099c68d8d05017a16ac380805a807301c45484035953a2a6403f40039cbe2a74616820f002a332c040821d01a22a5454d86091c3e351c71a8077095e000c4168039064e0b5c1f78aa300e2159c1a6811d1522310406c81b701aa035c37780471b9e03c454f8267012201943998d1b037613ac01e86190a3e1f341138eb10b5e036c13986c101ee112c0878034807301dc2578e351cbe2a74616820f002a332c040821d01a22a5470f8d47154601c42b38a91188203643778dcf01e22a7c1338d1b037600f430c87cd0072012407b8091009638f407a82bf0582021a048ca9d04ce346c55180711a8e1ffc6828114810f387c0258e3d01ea0afc017805a80072a8c00a8a95152601dc0ad8a9d153618242b3834d00060b5c1f78051021204740db80a707a60f9406a8a9f096a01941028733077613ac08b85c70a62147c3d28449010e066a001ce351c3e005454a8a93084a30b46658081041e087465b812501ba03446a3861901fe01dc25780911a360c2c3e68143009203dc72f8a9d00e2048c0258e3d01ea0afc1608a910dde31042b38a9b00b62a4c2128cb71a8e34140014091953a01fe1338a9e80ef2a7454c8267153d000e71a87010386392472583b10b5224e400180bc802b2a8c00a8071152101960ff8201040900d6198864b1c7a0afc032402f806a02a401740758b9603ba034ce3d00cb1c0402d404b9bc6012a02dca9f1d6204b200ac015154500d670f8a9b0e020634017cde3012900ae0b882c8802b075c00a8001153d005600a8567153900560eb8a99108a00ac032801506ba2a7c03185cd03ae2a64422802b153600541ae806503222a7c0178a93096a2a743ed86e1144e18241ef876103a6056c097803511ca14f407e87bf00d20eec29a814e806b2a4c0eb8a99108a1b8451383df02b61d840e9802b153600541ae806500e2064454f84b51cbe2a74304803505ae014408e80d5040a045c05240359a8e2a642578cb71a3630b410780cb01f208740dd86190dde310409387cd028602a40268e351c3e378c02480f71d620cc401a400195320cbc41687091536182454e8567069a01dc0008a9d069a159c41688450c1206c431b861703ca05640b6826b03fe035c1ec87330fae090c1f285cd02de16bc39685f2800301d403f83bf031e00040a581470f320eec07e81ff04020f6438884a704d6047402d4077953a159c089834d15320cbc42286e115361824037807500fe01dc056802f0d3219e433581c50e9209a4084407780de0cbc54d8047034201fc0224075953a18e431e826b08020fbc0e24063953a1c7c38c8063077e00040a38799077607fc388826b023210040e2406595321e14103402b953600541ae8d47185a32dc06581d7041e08740dd861901f22a4c0268e35153221142578d1b0dde289c3048e1f153a397c0388c41024e1f340a18075153e12d40898077012218e431e83bf04d610041f781e5038a378c02486731b9e1c6404b802b02de19ec07b81d302b63ac403287c108960cc40ce87fd1c7a1be407a8349057e2374050812c8123075c54e8a99009a351c6168cb70196083c10e81bb0c3200542578d1b0dde01c462081270f9a03e40a18a9f022601dc72f8a9b06ba38d470f809104d223746e781091c96036c6f1812b0c9619ec15f844b058238f4380812d1d6102460eb8a99002a0d7403a8071153e024454e811300ee30b41078d47196e032c07c821d0376186454c84af1a361bbc62081270f9a050c72f804d1c6a21143708a271c3e2a6c06f810f075204ac68281770ffe071c0d1864b057e0b04758812d02221c040668e3d01ca112c05d848d0392378c40081071d890286725870081232a7438f8063077e00040a581470f320eec0ff871104d6046402d4075985a083c6a381d7196e032c07c821d0376186454c84af1a361bbc02680711882049c3e681431cbe2a7454d801506ba38d44228e1f036218dc3c286170bb6079413580d700ea043c0958a9f075205b40ff81db040a0f641098d051bc6012476281770c961ffc75882a5091a16646e781c080eb1a3c1484015802a159c54e402f840605643f3401583ae2a640378a9d069a05141348109153e005438f871900c60efc0e2800111121e6407d8759077500560eb804d1c6a387c616820f1a8e32dc06580f9043a06ec30c8a99095e346c37780711882049c3e68143028a373c06d80f71cbe01bc00a8a9d069a064413481091d620cc45498a9f1bc619ec2e688450dc2289c2f0816f02b604f468281770ffe01d40508091111225ac45281c50a4a269c07d825b081a00bc271414583ae2a640378015153a0d340c885cd03ae2a741a68a93153221143708a271536182454f84b50332042416b83ef07a60f6c1a780d501ae1ccc10281eb0b8e076408b81630a6205120ccc1d715323ac4616820f1a8e32dc06580f9043a06ec30c84af1a361bbc02680711882049c3e681431cbe) (q (ReplayFast.packedGroup 6 0x35c06a8053082e007414c81f30846062a003c0d701aa07cc0b240058b6600ba000c00500122a7400187e303f60b842b1834d152e07f406a80d715220fe42038a99000e2a4c54f819f00022a52003c0030ac602c44fb8128800b00540038005152d001e001800708262a7a003ca9d069a000c2b18015000e0b8401481010dd6035c54f836b00220e1c0a6402180f21d3200ac007153a01c401e8a9e800f001c0018413153d001e001800913d6005454b800500e22a4c2588a9d05c2057c512834d0ac6101c019803b1532134c010808307aa040404580af01ae06941f382cf0f4a075407e81db052e027c003837701320cec0f487f50a3e024c08580f2804300540018a93153a00ec2698a97000a00cc0af834d05c2158c54d801d153e171c14c802101ae076c0ea84f10ebd00560388a9100122a7400189f7153e04a400a4009801200c40028a968063002454b8003152a00c42098a9e8063208c54e834d0006158c03380c50e3a207403888048013000c004803101d22a7a018c003001205d454e82e10ac600c4041800d0202035c1fc8a9f0952098c151851906d600741bc8284806300c400180090052104c54f40299c3e2a6c6f18003185a083c0388c4115221bbc09d821d01a2351c54e834d0ac6397c71a84071532346c0dd8619023e2a5c68284af0c1a2a7c75887cd1b9e00dc00080491d8a024407b804b066238f40828029057e043433b859d017e03ac05d81d11dba046c76c8edb1386122c37b83eb02f500ce00182e1094a0272018c009153a000c5498175069a0b842b1803101060f5400681010116035c1f883f90076130405782cf03aa076c14b809f003a0ddc0e58a9e8063000c54984b1001205d454e834d05c2158c54d8a9f0826098c01682990b8e134c260802101ae076c0ea84f109d500862778a9c801301c454e8a9f007a000c54f841309522a741a682e10ac62a4c0b48197001200840fd80350066128c26880d70e2205ac0ed811705f21a9430a81948013000c54f8a9d0ac601c41a6800907aa06e40188a98801301c45488a950b9a000c54f8413153a158c549816905c2289c54b834d15361824016840715321b844228129098627844f889f900e600c4004851f039e085413f854902fe09f42a040098006104c54e8563152627e40388a91069a101c54c88450dc2044c2e3825b0b9a05a451384a907a60f6c17c82750892018c0f883c70f0a185c0048873071100f60018a910826158c1a68089080e2a62018c003152204a44fc8a95153a0b841e681a50c420302017c68f0cc900a670f802e80072a5c0014021953a0d34084401f952a07dc54e8567003e2a4431d800f005200c446d826b0802026c01085370fce2a7a018ca91107a18ec530861d00d6253c327401995362a440a98a9903ee159c0d3801900420a1c0228537027e077c098402b851a2a6a012c0b7117a038c067401b9536054c31d802505ca2a640fb86090ace007c44688a707fa0efc081801911b62d9c27c84e703ba08343498a9f0fce09244dc817902ae10ca00cc1030c762a640fb8a9b0c12159c00f8823006213e4015851f0a7210a2009c88d03de0ff2001caa3153a000c0028a950e3a01c454881291532099c54f4011802607fc02f4003954601c45518003030a000c54f82a3153a0d0c1ea856700722a4400c80470ed2006c0088023036201bc059808f0e662364120837f0395008e4468a25002e29841df804e8037003c0b983a70395004628c8567068602d40d784690021006600c8071154500665518dcf153a000c0c18de31a8e30b41078c4115221bbc09d821d00ca06ec30c87eb01a2047c68d80470036022419c83ab1c6a0f5472f84af0ace00e454f803f1d8a006454e833907aa159c01c818300f20cbc4228057004604e40474023953a0ce41ea85670072060c02b80768033332c04880d9007a1f3433d80e1004605f415f82c11d620eac71a802302fa0afc400805b0b3a1c040668e3d01ca06b405d815100320722032ca9d04ce2a7a00dcaa300062a745498dcf00ca2a7c0c981831bc6351c616820f18822a44377813b043a32dc03d86190fd60eac71a80d1023e011c2578d1b024e1f3433d80e11cbe159c758833100d2397c54e80030306378c6a38c2d041e310454886ef0276087403d86190fd60eac71a80d1023e011c2578d1b024e1f3433d80e11d620cc401f8ec50ace044c68280d30ffe008c0be82bf00b62004380859d1c7a03340d680e502a202ec00d807e80d3048c0118d0502fa0f2c15f81ad00d101fe1d481c880ef159c19c80b3011e1ccc0ed8799111e027a01fc567069600fa032ca9d04ce2a7a02bca9d0362035412b81c480a32a4434680e6808f2a7454c807e80732a741718764806b10641a981ea802b099c54c4003806a2a8c0288015008e0cbc54e8aa30ace00d40018a9b153e00e41ae88d705a210f40c482690211014654e856705ae03b45484039808e2a745518567006a0b5c00a8003023a00e406a80d70a3e1ccc0284039953a2a8c2b3882d153618241a6803902121a3c1f2814105e901460328742808f2a7454c8267153d00e654e82d7069a047409a8108806b2a8c01a8071152100d6001888d144a00544168a9b0c12005c4a7803514c2003c30e832f05a201bc0d9874d07fa073413d88ef0c9e1b042d74035953a) (ReplayFast.packedGroup 4 0xd3429c825e80032a8c0018a9f000a14640038001153a0b8402040078006001c2b58a9c800f2a8c0028003153a0b84006808501ae0fe41a18a9f00be0a8c11a802c800b2a8c54e800305c200142b281e6800b2a8c001801102ea1594002805d153d001654e801115222a6c002800111b2235c54b8003002e0b441df80071532008403680431525001e1338a9e800b00044468a91153a001c00182e10aca00440ba8a97153618245128a9f082600dc016825b001e2a640fb800515360004001841302ea2a741708565005a096c0ae8a251522005c0048361003e1f9400d8018800b0554549882d000a004c17980150a3e1d0a00aca9715261b0441680010006048421889f113ae13d2009ca9b0a720b7c282400f8002253c007806f0045001e0018565002205d4003805d153d001e0088a9700022a4454d81ed0302001c46d88d900060004013804d0aca0c74518801b002618cc06180d701aa0232003c001000600442b28a97152201340138155129e01440c085cd0002253c518888d117a07b40018565009a009c0aa82e1153618244ef89f9003618cc37480d701aa1be41fc8025153e00ac003822480232a7c54a8a9700022a440fc804c800f000c0ba856b000e01f4001400180022a8a003c169044606a409980068013000c2b5815f05c2))) (q (ReplayFast.packedGroup 3 0x2a8c54e800b0006001c54e80c70abd001e063844f152a1c7451683dd007202ac135828b152210040da8005800a1acc321814900b1000e5518a9d069a2a740638aa300162a5400186010be1000e5518a9d069a2a740038a991546002c54a8003001206ac007800d153d003e54c800b152a28b40018a9d018e06ac37981870a06030c37084bf0c5604dc2e581b1077e268403080c8801b25bc54c8a95145a10341dd80c30f3218ac064888900e900263008aa2800f2a740638aa3000607dc37981670515001654a8a91108202e2001c00b1526000c0448a9100e22a8a001ca9d1532031c00183dd00a9000e54e8a991546) (q (ReplayFast.packedGroup 1 0xd8a001ca9d15460d3405580090016001c54c8a9500062a74063844f145a2a4404b8005080209aa002ca91152a1c74516800480132a74063855e800f) (ReplayFast.packedGroup 0 0xa970002000c54e85671545000e0018a9d018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4089004009000000000002000000000000000008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4089004009000000000002000000000000000008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4089004009000000000002000000000000000008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 157, 204, 207, 218, 228, 231, 235, 242] 0x4089004009000000000002000000000000000008020000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
