import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xdcdb224a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13f84e)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10960b264)) (leaf 0x1ea35469895)) (.fork (leaf 0x12e23c43883) (leaf 0x1c237c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12c828)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x14c868)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x11f63746c)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422744681d) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe75c7250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1458da)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1816fb2a8)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c848)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ca2b452885) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x142854)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10d613424)) (leaf 0x1c236464899)) (.fork (leaf 0x1a625c4a893) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf75e73cc)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x1706d95b0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x125e44274)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c23045089d) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xecdd23a2)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x148860)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1378be)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1422644a819) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x102dfe260)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x14621441803) (leaf 0x2b3)) (leaf 0x1021fc3c877))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x13065927a)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1da2b45282d) (leaf 0xd85a9350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(start h 1 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdedb636a)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13a66d280)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x133836)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13a23445885) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xf4de23c2)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14e86c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x122e3e272)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x150e9a28c)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13683c)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13225c49887) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfedf625e)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1887092ac)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d6534a4)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762b45582b) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 45 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x145e84286)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x110619268)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12e8ac)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1528f4)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x128e4a276)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14a864)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11d633270)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x17626c4988b) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x105e04262)) (leaf 0x1b635469853)) (.fork (leaf 0x3105209411822042804) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13365f27c)) (leaf 0x1e23bc5786f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 31 2 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12681c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x137e6827e)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10a60d264)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19226444885) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xf3de03be)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14d86a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x120e3a272)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x129822)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14685c)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x114e2226a)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1aa2744a885) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x184f022aa)) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x12c6514a0)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e29c51827) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 32 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142e7e284)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10e615428)) (leaf 0x1c23644c859)) (.fork (leaf 0x1a626c4b893) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xf85e93d0)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x151872)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13b846)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c230450891) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x157ea8290)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11b62f26e)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1318b2)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x2bb)) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x13165b27a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1e2304588af) (leaf 0xd95ab354))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13be704de)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10c611420)) (leaf 0x1c23646b899)) (.fork (leaf 0x19a27446885) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12d82a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14f86e)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x124641274)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1c23045089f) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12a824)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x153ea028e)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x117e2826c)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e25c49817) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x130830)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x18c7112ae)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x13d8ca)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1622b45282d) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 33 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x148e8a288)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13583a)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a25449885) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfb5ef25c)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1538f6)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x129e4c276)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xf15db256)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14b866)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11e635468)) (leaf 0x1c237c6e861)) (.fork (leaf 0x1422744d88d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x132834)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13466127c)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1762d459833) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x136e6627e)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x109e0c264)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18e25c47887) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xf35df258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x1656c3298)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x11fe3846e)) (leaf 0x1c237450861)) (.fork (leaf 0x1ba2744681d) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe7dc8250)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14ce9228a)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11462126a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xfcdf225c)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x15587a)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12be50278)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ca2d452825) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12789e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x141e7c284)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10de14426)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a625449883) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xf7de83ce)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1736df2a0)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x126e46274)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844e821) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xeddd4254)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1576a7290)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11a62d26e)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x103e00260)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x14a23442883) (leaf 0x2b7)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1de2bc5588f) (leaf 0xd8daa352))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 66 [65, 70, 82] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdf5b736c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13b66f280)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x10be10266)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a24446885) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf55e33c4)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x16c6d129c)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x13a844)) (leaf 0x1d639c71863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xeadce252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1478de)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x116e2626c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xffdf825e)) (leaf 0x1b632c4584b)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x15787e)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x12de544a6)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1762ac4582b) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 19 6 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144858)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x11161b268)) (leaf 0x1f636c698cb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfadee25c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x17aeee2a4)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b276)) (leaf 0x1f23c474869)) (.fork (leaf 0x1c62ac51883) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x15e6b5294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11de34466)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x106e06262)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3105209411021441004) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x133e6027c)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1762d4598a3) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 31 3 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xde5b524c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x140850)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xf45e13c0)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x168eca29a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x121e3c272)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe8dca252)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14fe9828c)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11562326a)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xfddf425e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x15687c)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x12ce524a2)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 52 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe35bf24e)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1438d6)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10f617268)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf8dea3d2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x128649276)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629c528a3) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15aeae55a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11c63126e)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x17627c4d893) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x105603262)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x2bf)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13e84c)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1e230458891) (leaf 0xd9dac356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe05b9370)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10ce12422)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x19a2b446885) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf6de625a)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x16fed829e)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124e42482)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844e899) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xec5d1254)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1546a128e)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x118e2a26c)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1422644b895) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x101dfc260)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x158900)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x12fe5827a)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1da2c45682d) (leaf 0xd7da834e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 20 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 33 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe65c5250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd219424829) (leaf 0x149e8c288)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11361f26a)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16a25449885) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xfbdf025c)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x17e6f52a6)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x12a64d276)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2b452885) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x161ebc296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11ee3646a)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1ba2744d81d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x108e0a264)) (leaf 0x1ba35469895)) (.fork (leaf 0x12e23c44887) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134e6227c)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1762dc59833) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 31 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xdcdb2362)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13f8ce)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18e23c43883) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14c8e8)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11fe38270)) (leaf 0x1c2374688a1)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe75c738c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14c69128a)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2644a885) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x181efc2a8)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xa213424811) (leaf 0x13c8c8)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2d452885) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1428d4)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x10de14266)) (leaf 0x1c236464859)) (.fork (leaf 0x1a626c4a893) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf7de825a)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x150870)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x126645274)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1822844e821) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x156ea6290)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x119e2c26e)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x14226444819) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1035ff260)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x14624c45883) (leaf 0x2b5)) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x1306594b0)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 65 [69, 73, 81] (by decide)),(start h 2 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13ae6e280)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1338b6)) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a23445885) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xf55e3258)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14e8ec)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x12363f272)) (leaf 0x1ce39471863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xea5cd252)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14785e)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11662526c)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x16e2644b893) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xff5f725e)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x188f0a2ac)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x12de54278)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762ac5182b) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x128820)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x146685286)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x110e1a268)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a62cc49883) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfa5ed25c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x17a6ed2a4)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x128e4a492)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1c629c51883) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xf05d93b0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14a8e4)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11de34270)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x17626c4981b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x106605262)) (leaf 0x1b635c69853)) (.fork (leaf 0x3105209411821441004) (leaf 0x1822e450899))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13365f4bc)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16e2d459893) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12689c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13866927e)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x10a60d418)) (leaf 0x1be35c698c7)) (.fork (leaf 0x13222442809) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xf45e1258)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x14d8ea)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12163b272)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1298a2)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1468dc)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x114e22442)) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a25442815) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12f8ae)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1857032aa)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12ce52278)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xe2dbe24e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x143856)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x134838)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1a625c49883) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xf8dea25a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x176ee62a2)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13b8c6)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1c230450821) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12b826)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x157ea854e)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11be3026e)) (leaf 0x1c237c6785f)) (.fork (leaf 0x1762744d81b) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x104e02262)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x2bd)) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13165b4b4)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1e2304588ad) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x13e6754e8)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10ce12266)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12d8aa)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14f8ee)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x124e42274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844e899) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12a8a4)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x153ea053e)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11862926c)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1015fb260)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x11621441803) (leaf 0x18c711620)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x12f65727a)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622b44682d) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 46 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 23 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xe5dc4386)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14968b288)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x112e1e26a)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xfb5ef3dc)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x17def42a6)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x129e4c496)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a29451885) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14b8e6)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11ee36270)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x108609264)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1346614c0)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x16a2cc51893) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdd5b3364)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13766727e)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x109e0c416)) (leaf 0x1b235c698c7)) (.fork (leaf 0x19222443885) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xf3de0258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x165ec4298)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x139842)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe7dc838e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14d69328a)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x114621440)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a885) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xfcdf23e2)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1558fa)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c651278)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e29c51887) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14267d284)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10e615266)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf85e925a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x173ee02a0)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x126e4648a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c230450899) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xee5d5254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1576a754c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d893) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x131832)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x2b9)) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x130e5a4b2)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 47 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xdfdb824c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13be70280)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10c611266)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x15a27446885) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf5de4258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x16ced229c)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13a8c4)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f89d) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11762726c)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x1578fe)) (leaf 0x1021e430859))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x13d84a)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1d62ec5582b) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1448d8)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x111e1c268)) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2644a893) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xfadee3da)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x153876)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12964b494)) (leaf 0x1e23a464869)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15eeb6294)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11e635270)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1422744d895) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x107607262)) (leaf 0x1b634c49853)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x133e604be)) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1762d459893) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdedb624c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1408d0)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10ae0e41a)) (leaf 0x1be35c69897)) (.fork (leaf 0x15626c4788b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf4de2258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb29a)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12263d272)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe95cb252)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15069928c)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x115623444)) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a885) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xfe5f525e)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1568fc)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x12d653278)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1d62ec568ab) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 45 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x145683286)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10fe18268)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a626c49883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf95eb3d4)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x152874)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x128649490)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x15b6af55c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x138840)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x17627c4d81b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x105603404)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x63e)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13e8cc)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(finish h)⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xe0dba24c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10d613266)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf75e725a)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x1706d929e)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x125643274)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e891) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xecdd2254)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1546a1540)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13783e)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1b22844c895) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x12621441803) (leaf 0x18ff182b0)) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x12fe584ae)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2944682d) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14585a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11361f43c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a885) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xfbdf03de)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1548f8)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12a64d498)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1626bd296)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11f637270)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1422744a81d) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x108e0a412)) (leaf 0x1ea354698c5)) (.fork (leaf 0x18e23c44887) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x134e624c2)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16e2cc51893) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c634285510c9d30be33f84e90bb6180a616c6350ca1309e2eb85d901ba04925f4ca0117d2280a579c8c917ce232a60dcc171006306c5794c179826305c6134c1b982e306c3e84c139856304c3d74c179826305c3d94c2b8f4e1ea4614c0510cde0d2c02a866c984f1f343f187e5169e1f1a609cc13181a1e7a609cc1315ea1e3a609cc0f18261dfa607cc25181e1db2612c7650ece307e01c866f063600d43364c1d982a307442b4c1590922fb44254c1d983a306c60b88451066308c60a87e70f9e1f443de87b100d21e9a60acbe5183a303c6098af5182e30344228c23108e20bc610881b100230543b6877f183e1e3c3cf87b2984720d441986bf0fad308641a883310121b0c4054c1f981e304c57a8c0d106a20cc40088030fde1fc43f187cd182a1db43bf878f0f3e1ebc3d387a901420ddc3374c158fe21fbc41a88330eca1d9c05183790cdd30765f28c1d10612f964118be51049307660e8c171836207c4108809101630543d887d115e6200460cc7ef0d821fc2579caf30fcd305640588090f4e1aec3d44c1b982e306c3db4c17982e30343d04c17982e2bd43c84c179826305c3c04c1d981e3072609cc0f18261dba607cc0f17c21d6a607cc0f17be302c3a287470e7a1cfc397871b0e2a1a6c38b4c1d983a304c60b8c1b181a2bd44038af30fce20143f887ef0ede1e043c887a10f6e1f443d887b30f4e1ea43cf878f0efe1db43b28767014a0dec3374af39836303c5f08c13182e2bd46068b4f15e630443da87450f9e1d6c3f4876f0f961e043d887910f41306e60d8c0d0f45306e60d8af50f25306e60b8c1b0f05305e6098c170ee5304e6098be10eb9304e6078c130e95303e5ef8c0f0e612f7e3948bdf0e55304660887d6983b30746068af51836305c5f08c130fd61fb43eb8b4f0f9e2bcc3da87a30f261e0c3b9875d0e92304639e86a10e7d2bce3eb87a70d721ea25a7c7d70f7a1af43df4c1d983a305c60d8c0d15ea2f8460787d30faa1ef43df8b4f0eba1dcc3c187930f461ed43db87a70f421e443c0876f0eb62bcc398874500d61cf2579c72915e61caa5a7cc13181e1d243a5873f0e622d3c3954c1d983a303457a8c1b182e2f846098c0f18161ee43dd87a70f461e4c3c187710ee61d943ae87490e961cf4399800d0e2a1c6a60bcbe1182e1d7a5f0c75317c21d5260ecc0d183a1e92606c79717d61e6260ecaf5183a1e5257ac78717c61e2260ecc1b183a1e1260dcc1b182e1dd43bb87650ebe1d4c57a8754983b307460d8778983b30746068762983b30746088750983b307460a873a983b307460c8726983b2bb457587129837303460b8760981b3044606874e982330546088738982b306460a872498332bac5748710982f3034609874c981b30446068736982330546088722982b2ba4573870e982730346078734981b3044606872098232b9c572870c981f3034605871e981b2b94571870a98172b8c5708708980f301c5564c099556301e3408aa897f72fec4c94c0597f62642601cbfb131d30065fd898c97ff2fec4c54bfd93122fee33b898697f3002436e800a97ef002436d800a97eb002436c800a97e7001436a800697e30014369800697df0014368800697db0024362800a97d7001435a800697d30004358800297cf0004357800297cb0004356800297c70004355800297c30004352800297bf000434e800297bb1a0c33c869297b71a0433b869097b319e4341868e97af19dc340868c97ab17140054bd38b86002a5e8c5c100152f3e2df800a979b16f40054bcb8b76002a5e4c5b900152f1e2d3800a978b16940054bc38b46002a5e0c5a100152efe2cf800a977b166c0054bbb8b32002a5dcc00b0b2e00225dbc00b0b2a00225dac00b0b2600225d9c539000d2ec629b8006975f14d40034bad8a66001a5d5c531000d2ea62978006974f14b40034ba58a56001a5d1c513000d2e862888006973f143c0034b9d8a1a001a5cdc50b000d2e662848006972f141c0034b958a0a001a5c9c501000d2e4627f8006971f13f40034b8d89f6001a5c5c4f9000d2e2600384f700092e1e00384f500092e1600384f300092e0e00384f100092e06270800296ff0f940014b7d876a002a5bdc3b300152de61d8800a96ef0ebc0054b75875a002a5b9c39500052dc61c9800296df0ccc0034b6d8662001a5b5c32f000d2da6196800696cf0cac0034b658652001a5b1c327000d2d86192800696bf0c8c0034b5d8642001a5adc30f00052d66186800296af0c140014b558606000a5a9c30100052d4617f8002969f0bf40014b4d849a00225a5c24b00112d261248008968f091c0044b45848a00225a1c24300112d061188008967f08bc0044b3d845a002259dc22900112ce61138008966f0024112800a966b0024111800a966707d40024b3183e60012597c1f100092cb60f78004965707b40024b2983b20012593c1d700092c960ea80049647074c0024b21839e001258fc1cd00092c7600281cb000d2c6e00281c9000d2c6600281c7000d2c5e00281c5000d2c560df8000962706f40004b1183760002587c13500012c360998000961703540044b0981a60022583c0d100112c160678008960702f40004b01808a001257fc04300092bf6020800495f700fc0024af9807a001257bc02900012bd6013800095e700540004af18026) (q (ReplayFast.packedGroup 6 0x265425289969ba726a44d584bb09661a2a6e8c0190205373e02d805d0d1137366ac8d169b9710d43394dc986e6371e1fb846e9b8b19bc60f831d1a76012c3364dbd88ea36f26e1cbf317b1370655b8271157136fe56b8ad89b7b0fbc2374dbb955e09a45584db98d0a155c6c74db784ea0a3a6d4c04d1b5136d616886749b6709640944db183361a2265fc421084630a43758cbe9b5f03bc07c8bda9b5b09545ed4da59b4a1a1a6d5c12f0d5204b26cdc0371b3536a601180889b4f0bc43364da58c42367a6d1c6871ad6367a6d0cbe11849367e33386869b3b265425889969b3719f460f802f09b63636251866c9acb359433f4d959b2a36326ccc35306ae2f626cbc6690d0d365633e86e909bd364e34386630df219a26c8c6070cfd363e32886849b1b136433e4d8b82de05c46c4c6630d0d339e3378bef1642339c05a4d878ca61a126c2c4ed0b0d353e6a7805f0115360e04a809b17ad356607a80ed17b5353e6a780890d6635626c0c4cb099e1a2a6bfc17702fe19d424086729afb00dc0574d7b80ae01240484c998d0a18d464c4d798bae193a6bbc58b172a161a6bac0f101e61a226b9c47b093935c619e83f7083935be33780b10d6e02ca6b6c66d05f61b941794d6b84f218a43394d698ce604f40a94d67836a19f26b2c6090dfa181a642c5511909358e1c7866e9ac307845eb4d5f84b609646a286029abb307c01780331a1e19f26adc0491ab3014c5eb4d578d0a171c32a4d55836e19f26a9c0b90cdd35461fc8d4c9a9f022c34b808e9a9b05443394d4b81be04926a4c3eb0ce2037c0924d478426080c10685871a8b13a433e4d4387d612826a0c6870c4211fc3334d3f8a3614545ec4d3d8cde0e34373838a960f04940978b07168e2f6a69dc0af0cdd2c1608180e1160934e6027804717ad34de1dd83f5084d34d6167867f0bae1a12699c1e503d619ec27684c29a63067c33d4d2f8cde0e34376838e9a5b17942f08bdc9a57161c2c4854b0ac62f62694c14f0ce5349e3378d2599e62f641b3838c9a4719d41f584969a4319b418c84a305e1347e2f485e317b934762da8d169a37038c3384d1581ba345268cc17702de0fbc2374d17820a19c268ac0df01c619b41a3841a9a2707a433d4d11829a19ca687c66f0a9e0e841c34d059a0a28ba681cd0314f934366828a309a1734145194d099a0629fa683c66f0a7e0da41c54d0594562fc45164d0394f22fdc53d4cc5879e331266accd51485340666a8a4499ff33545234cfd94a6085452a4cfb88ea11ec23e86730d0e09bc0a64cf9874a0e740484cf797ea08aa67ac47b093d33ce19d834d17b133c62ad85590d0a083c33e4cef97de09940e84ced820e19c2675c6750736125a674c4e50b0d339e1b9837517b133960d1867a99c7077c0ed8bd699c311d424f4cdf88fe127a66ec60f0c2a336e158868499b32fd412b822a99af14f42a48bd899ab28fc5f98a4098ff0f4c63f4cd3968a2d2c0964cd1848219c2667c6850a9a177c3274ccd8ace2f62665c5430aaa2f62664c67101b203b461a4cc78cca1a1a662c3cd17b9330e1f78422998330a41a18341197f02bc59fc02f0cd932f65fa85d11979329e34386611756199a652c16f02d605c46528ca6960b19c40818105160a2cfc5ed4cbd895e167265dc671197308fc65bc023020532d6302867e996719cc21b843107e632c65cf8bd8995f15745ec4cad8ce60fc41e48436990330a40718141083532ae5ec83f306a610d2653c181194e1a1c30786730c420a2c33f8cab0c5e16ac2d986710cf632043188bdd07e210dc1e480230209320633886870ce6199c2f08bdd07e2320421b4cab8cfe0a3414586870ce61884292851f0a3a145c33d8cab0cca199c2ae85e10bca2f645ee83f3086e19c4640c023190132ae339863317b20fcc21a83590116008c3384ca78ce2329c3394ca986b210d2653c6870c1e1884145867f0b5e18bc28f851d0a2e19ec64380231852040c1e28141083e0fcc5ec855d0c661992652c449088219d40b5867299470be43364ca18aba14fc2c64c9f89ca19f264ec67f0b6e13b43014c9b877e0ee45ee4c998d0a183c32a4c978caa1a1264ac1e303d61622649c3a10cde00c402580ae99230a5c3208686991f04b4646c111022e2f6a645c63b19130dd42374c878a4e149428f8089004619ea642c66f0aa615340598c83806e19f2640c6710792041263fc3d702262f745fb8bda98fb19d4063849698f7125c33a4c7995be2bba5f4cbe9141531de5f48a0898eb2fa45034c7397d22812579caf311ad31c657988d498df2bcc4694c6d95e62342635caf3119d31a657988cc983b30744344c15982a2152633cc1510a5319660a885098c730544274c61982a21325f2cbe5105d317e5f2882c98bb2f944154c5b97ca20a262ccbe5104d306e60d881c98af306c40d4c17982e1ffa62acc170ff9304e60987c898a7304c3e34c2b98561eb2628cc2b0f553036606879c989f30343cd4af595ea1e32626caf50f15303e607877c984b30943b54c4b984a1da25f0cbe10eb131265f0875697bf2f7c3974c4797be1cb2605cc0b0e393116605871a98872b843834c41971e14ec5ec4c3f8b0e16245c7870117b130f624f867498770fbc61c826f0ce530e61f783f9186f054c3394c35821619c2619c67b09d213bc33e818d033d) (ReplayFast.packedGroup 6 0x392a721c93d1c9531366268e429a0b313449f4e39925238e2686c9271c7138ee4928e3a9a17248c71d4e3d924238f266ac91f1c79393e48e8e4e9ca3246c7274d019a023942726c9171ca131366268e4c9a032464626cc4d11f533fe47f8c4d989a23aa6f2cc4d11dd2bce4628af29c53231c5794c71918631c2713c8c118e131be45f8c6e9a0722f46374c6d917631b2635c8b918d934266848c6a9caf22d46354c4d989a395a684c8b7189b313444e4ddf9142313662688849c472224626cc4d10dd37764398c4d989a2172631cc4d10c1319e41f8c6698cb20f46324e219c42318a630c83918c531366268c609c43313441d4c5f9032317a6ddc81718bd317640a8c5c98b7204c62e4e199c32316a62cc80f18b531366268c589c332044626cc4d0fe5304662687f69827304c6084c5398a63042626cc4d0fb137063ee8c4d989a1f026d0cc4d0f892f7e5ef8da098f32b7463c4c478e06311a70bc705188d301e6038e16981330246e04c07980e3862604cc091b7538967128e209bc337846ee4e259c4a388a6f0cde11bbd38967128d089bc337846814e2594de38926f0ca6d1bc138ae7158e269c5b38b47144de39bc63792715ce2b19fd38b67168d009bc7378c66a4e2b9c5628f2716ce2d1475378e6f18a389c5738ac6854e2d9c5a34326f1cde31a0938ae50f8e2a9c5b28747164de39436378a5fec97117f938ce7198e1c9c6b38d47174e379c6e38c2724ce491c89392e7258de69c87390c49d8e469c9b24547264af395e6387a638cc711c7d31be6378e4098db31b47294c6b98d6395272bce57116631a2630c83718c131664068c58981f303c6154c4d989a3142607cc0f181931366268c4e981f303c57a4c4d989a1dec62587411891311e6238c430e313b46291867a9d9f09a43424d2b95b62b7463c4df39be619ba706c3c11c192c165828670994332846954e159c2a19c26e2c31f1b89380e1a08e029c1f175c7074be597ca1a12766cd730ce93b2e16786749d93338433a4ec7985a1a12619c4ed1865324e1d58c929d8b2fcc0fb4ec397f2093a760c49d0ce92f9e5f383e69d7f182c33f4ebd893619d275dc4990ce93ae60d0867a9d6f19843434eb5871a19ba759c0110cd93ac608486709d5f040c3384ead886219ca755c42f0ce53aa621c86729d4f10dc3394ea5886619ca751c3890cdd3a8632786849d3f137433e4e9d97da0eda74dcbeb06693a665fb85a89d2f0afc3434e9589b619f2749c4c90cf53a465fa859c97c72f8c01d4e8f831219d2746c38b0cdd3a2e1c3866e9d130bec3364e8785ee19b2742c0b30cdd3a0e05a866e9d0302dc3374e7f837219f273ecbef03a139ee058866e9cf3003c3364e77898e19ea73ac4c30cf539ce262867a9ce3130433d4e6f87420e3263fc11d18fd39b609d83fd0ce539ae0748124967704a4092811702222cec5ed4e698cea0e8424e4b7f96fe399e2f3868a9ccb135c33e4e6389da1832730c05700be2f5a72fcbef0a0539760b986350d0d396e2f585ed0d1537661388dd89cb30fbc6a84bdf97be1d0a72bc8d911b5395646c88dc9ca7236446f4e51925624ba727c92b12613936495892c9c9725444aa4e4992a2255a723c95112a5379e6f389649c8b379c4b34e439bce258a6f1cde3144937966f28a4c9bc3378453a4ddf9bbe2a126eecddd151936ee6dd8ab29b83370455d4ddb9bb62b22720c8d911c138fe46c88e29c7b24ac4994e3b925624d271cc92b126d38de4a889589c6b25444ad4e3392a22572718cde712d138be6f3896a9c5b378c5134e2b9bc628a2714cde5149d389e6f28a509c4b378453b4e239bbe2a1a710cddd151d387e46c88e49c3b379c4b64e1b9bb62b2a60acc1510cd38666dd8ab49c2f370455e4c1d983a21fa70ac23501ea0422591cb291646023a709c25f04c22f6a708cc1f006e00bc33e866d0946153426b4c838bb2175464181269c1f17642ea8c830249383625485d30b39382e16c82d50d15382601180250981381e01b82590249381633f85d707d6180a701cc29068e0224700c0190cd937fe3438b95173219926fec3c307762f726fdc04b011137e6301867e9bef108c5b1841a9beb307c01b83869be7162c1c3838b175a33ca6f8c5d50cf937be2ae858a97a32f445ee4ded87e2107a6f5cb6308dd37a65b28b6908dd315e026808898370fbc2124d6b857a1a1c6b58c230cc931161b3836917b1302e17a866c984705d4243867297cb15346c74be1834a06a43444c25884a1bdc20e4c21813e2f5a608cc110fbd307660e8c15982a30846098c2b181a2bd46078c2517c22f7c3a1873d17ca21044198c5300e21ef2610cc21182e2f944208c230fbd30865f2884318be21046108816982330445a78c530fc130466088bdf0e862f846128c0f15ea30346158b4f0f852f7e5ef8c0b18861c143818c450e2a1a5438b4be597ca306c62a87f10fde315c40486c11015379e6f3868712c212144af4de792c235fc4af4de394422fbc5114de59bca19f46f186850a9a292a6f1cde30cde29241098a4a9bcb378c3378a4b042229226f1ca4b19e229226f0ca7117ea29ca6efca8319a22a026eeca8917f22a2a6edcddb0d0a2b1c6488ac49bb72b1431e8ac69b772abc6dd86850c362ac26e0cab7157237046eccd6b0d0d375e10182051b1d36ce01b8db29bab))) (q (ReplayFast.packedGroup 6 0x30b43424f959c96284c5ff8e53133e278c4d889c69b2715d46c94f939c2e0b846234f91870a34ea7c7c6590b1d3e3669d86c101753e2e7618bda9f13354c3538e829f0f154c2a685511afa19f27c2c6850c1e19d416486870c6a32646c38f7f0aa615446be867c9f0707940444f8183f608245eb4f7f8baa19fa5f1c1c317c53df65d4855f13b2294c7754f7b93b206bc4eb4f799cc2023a7bbc7bd06b21efa7bac6731cc2353413d8bd69ee718d46c34f579eae32ba7a7c67d09ca3d3a7b8c3bd0cd93dbe5f88bd89edb0e7c3454e0d97ea38326e8c0e51ba13dae2538e5e9ed3008c67180889ecf00ac01686889ecb1a1431a8c969ec7294c2b78a549ec3338c6d44f5787fe3d5a7afccaf198d3d76662846c9eb7308c3434dc386b6370c5eb4f5187963d427a3cf470d093d664ec81ab13ad3d5e16e8e9c9eab307c01b8ea29ea70ce41a48bd89ccf0b7416b82d31cce2f727a2c67d1e8a359c3658d549e973d2c5ec4ed7936e272c4f38e55142a3b5c6288a65189e284c72989e113c627644eb89c7035626c45eb89ab033a26a2658cbad19613d461e48bdc9e9f128c7324f4d9a7a3a343368c1f1a953d2e657861f198d3d26786851717b1359e33e8e7f1ace062c7a24f478c6a361a7a2c05d00b62f847304f439536384c54c4f4184a62f6a79fc5d50bb219f409280331bea3cf61a3866c9e7719bc5ec8c450672358a79cc08f0d3e024279bcb6d1d692da67568b691d4d3cd63648e8e9e672bd470d4f319a3e2bd2797c995031e265a796c89b02322262795c18d006639e2794cbad17b13c9e5cf8dca9ad305ec6b44cc199820d043374ef981c2035c6ac8ef91a2d3c961eb83d317b93c8e3098547095a397a786ccaf1e193c86657858c9653354423d8d7f0d0d373634c80e71b992be657c8b2917ad3c7e2748e20967f0d041a18b3f0cdd3c7639e80250e7d3c464ec89d71e2213343454d1f9536347c54c4f1b90da03dc4354f198cda307c01b8da7096219f26d8c1991b6132be2b18cae9e2f019c0328bd69e2b01d46a64f138fe202743f74f1193b2134c4eb4f0f97262f645b08b631d393c362c686ff0b112de65bc8b7708e13c2e5bc8b751d4d32c65b28cb09e1335646884c0b8cda302c3748e889dc3307c7704f07894639c2782cd2d1d7d2d665ac868a9e0717245ee4efd983e00dc0178efc9e032f741fa83cd08e13bfe06e81249dfb369c251867c9df72f74696861d1b3d3be611e823717b52f9e54d85ef153132f630885af19792dee5bd82d916fa0b547058e5b17cd33de0ca8cf69def139c33e4ef59a5a3642779cd2d1b112e96648847517493bc663f84709ddf0d445ec4eeb937626dc76a8eea96ff2dfc75f4eed98fe2e92775c9cf139627944f08e551ca628545098ed7189e29946284b8b971619c2774c3130d153b9e0868bda9dcb0a44771c47b0d0d3b861ef8124974b0fbc2384b8b9ab23ac274ace651d2a2e2c5d28bd89dbf00743364edd8ce230d43518eb09db719ec1838e7716aa302a60bcb23181f07741474e218b122e7461f4ddd938a277a711c9c513b534264cd89ac989b31344d94c01933626ca682cd0518012ff66828bfc9c87390c5fe4e4f91fa393a726c8fd1c99395e72b88ec9bcb221c44f4c6398c6229267fc8871149391642f887098c3217c43b4e199c32318262ccc5918c138fe71f8c4d989a3914682cd051a03340467f8de51a12377e6ef8c6398c6388a65fccbf0cdd318e6318ddc9be735dc6f94c6398c638647104e0d8b62383270ccc111c3135e66bc868497bf2f7c6074ed997be3b62609cbdf182537065ef8dc09c7f2f7c71f4c4d97be3132722cbdf1c8934165ef8d049a032f7c6804cff97be33fa6f2cbdf1bc934265ef8d089bbf2f7c6ef4e2397be388a6eecbdf1bb9318e5ef8c629c432f7c7104e1997be3862608cbdf182136865ef8da098a72f7c6294c139826305a6e0cc130ff136866098da098a7314c6e04ed998a63b62607cc0f0fe936866d087fa9b8337043fd4ed9981e1fea608cc0f1821386e70d8ad2980f2a846034af5953e301a712ce25152d31466288a969c5738ac57a4c2b98562bd276bce2b14b92fa64f58be898d327ac6344ed593d231a2769c9bf13a5310e4de89d2989326fc4ea4bfb97f6269a719cbfb1349387e70f89a49c7338e47194e319c7238c2686cd0d1c6136ee47b890c98bf23dc4874af3915e2bca714c8af1c51307660e889698ab315462f4c17982e36ea6d0cda10fb5303e60787da9b83303c6e04c4b95aa2b62623c715188d385e38a8e16981b1c5c70b4de19bc22a52716ce2d18192bd67168a5e989f38b452c4de39bc6295a606cde314b5303e60787c29827303c6094da1981e368270dcac31c35376e5608dda980f2a9c6034c09954a3022712ca6b1c4931465348e249c5728647154c2b942e38aa5f4c9ff17d131a64fe8be898ef27ec63b4e5593f231da63ac9f718e9394e4fa8c7498e727cc6394e4193e231ca71fce3f135d3136626899c9c7f31344cc4bfb930a2fea70fc98317f530164c08c049c8f25fc6024c0392fa300a6f3c97b180530064bc8c0097ff25dc6004e459c8a2ffa5fec97317fd31366268bfc9c8b31344ba4e33929e38ca718c94d1c6538d64a58e349c5f252471a4e37928e38da70ec9451c6d39264a18e489c9725047244d059a0a) (q (ReplayFast.packedGroup 6 0x175c5788124997319c428a8cb90cf53fae01286709fd335fc23d86869fcf32bc5ec863f198d32a665486729f1b19bc6228eb49f5719bc7428fab1f19352e0198d4a9fcb1a1c3108eb69f77307c18f81249f173b143364ee7821e3b9a58ac9d909a2275a74fcba91d3d36c606b80e117b53ae67208c731c4734c47114c9f841a327a62ac545183318ec6c74c1d982a220c60e4c139e3a304c405880918323152698c9ed1f8227ba7b3ca351ece19ec0f38a369ecf28d42918a369fc719fc5498af11521305660a8fb390b2346c42d4f1d9e3a19c262acdc118a93cbe7978fb30cf53e4660f8f909cd7027c1b98bd717e2335a78bc7bd1e2e1efa6d0c4a31d0d2d3e4ca8191132d2e460448091164a2bf45eb4b679c2e0b6c6234e899d12369c5b38b91195d314e6298b4f1b41371e57d8d4c9d5719b40c68e7896db35543658e7e96cb0e9c2c34af184b617643424fd39e4a04b25becb7d18153bee77d868696df1fc41b987ee96d72dac5b7846e96d31a1c5b48f5e9b1738240484c27859e19c461386849f5b00dc0984f55998a11c2613c67f1edb03747074c239ea23a9a6dac0dd1c0d3d6e6bf8f5a9e9b07f41058e609afb08346be4b0384ea30da586c4e30ad2163a7d8cfb1161a2c0c3374f8584763e127bfc253022e04a2581c6850cea0b2434385511d8d3d0611a8f409f633ec434286750ce22c343378b031efe033406585511fbe19fc27685d90b0e35dc7a6851b175a349a7bfcb030d0a19d43388b0d0cde3dfc7478db50cfa0b2433f825d0d0e154427685cf0b8e308c7b68c271f7205ac3398f55024a352c09480e301ae0384336811702322f6c1a38bf71f5a2f7432186191b160fc47e984251d3a0c541888429078e396c6cf4f558d0a1a1c6118fb902d619cc2e385cf09da154412e8c1f006619b41a38f551fa6190c3198fad161e3abc75880251ea22bc42538f5716ca2db4755841d0c4a37f27d6c0e31f5a34527e9c66d068e05ac33986850d0e308c27685511b0e3ef430c83bb1fa53ee634285cf0aa21a1c31a8f471f72371c2378d8907ea34b2613c6850cea19c474782c90d0e308c33f8db5161a19bc2a88f7f0cfa09746138e6b0cda0d1c7dc8f5495e3397c5b58ca2961f08ec11a8c8e9fa7362c6b64fb98d0a154434386351e8e18647dc4b038cea2c3433d8b030cfe0b24343866f0d0a15447e98f46960719ec0f28671004608fc34286751efe3a3c045867d059219fc581825d0d0e173c6118d171d5e2c3c0a28af101ae03843398fe3005600b408f8f67038234c475c81b31b622c547c54fe38cf62f8c0948fe31f76045c3448bdb0382066475c4fe38c6a3bb27f0c2c90d0d3f7e2c586fb0b193f7608e846a9cd700cc7354fd78cde0c5c1a38e8a9a7b364432c858a9d1b162c6bb8bab19e53f4e30c86350baa19f42ec85cf03ca19bc0658551019a0b2479f8fd31d1a34f475a8c1f0cda0cec2038129003603ac06d8caf18fe162c7eb846a9fa70d9c7e98c451fb332bc79085f51fb13f6e0b084709fb32e646cb4fd7986608cc11c8f419e822cea7e9c5871aee3f4a7eac58b0cb23afa7e9cb8d18893f464d586cd13513f3e4ca8197132d3f3616486749f971fc41b587ee9f9323c44804fc7913631fc44c4fc594a6295410c821717ad3f0e3de80610f7d371e2a886870c323ee46e38cae97c700845f14fc193b21b3c4eb4f6d8ada0e5c2c54d8b85b20b5416e8caf1b16162c2f685eb072e3db27dfccaf0b153ef63438bdd1a5a18946cf4fbb822a00ac0944fb98d0e0d9c6228caf1bfe36242fa858e9f6f3e5c3434fa19c2e0b7c6234fb19a6a19d2762c67d063a3d3a586c67501861a14747867f05921a1c6118b0d1d8a3ec4642815d1f413ed6668828e9f67265425589969f431a142a486870c6a325c30b8fa09f6319d41648c2d0d0d2f8633f8bdd1a5a16b475f4e918b6212a47484b278cf608fc011808b164e339675c86cb19c9397e69f8e5f1ead30b661686849d8b19d406182c90d0e1a147c386351b1d3d5e6578d3f0b1d2d064ec89d70362069c3444f9981be39e27c2c23517b53e0e0118f82961b19d406186711d1e0b243438c231b6a19fc3428f7f0bae173c2ec85c71c1e19f407180d701be038401b866d02522c347c2804f008e3e6430d860f0c32190c3258fa702da05ac08c811702aa19cc5ed8bf7046a2f745a0828f03ca07ac03e867b1a2e13b47a88f570b1d2d0611a86871bb209cc5a08cc71f022f5c68b856f1d8a007c00b8be09f4f3e9c3434f858cea030c33f86850bb2175c7bf867d006e04a470780e101ae173c74782c90d0e308c6da8f871f0a3ec47b985f50c3618643218fa5022e05545ed80bb046a305c7c08beb195e331c2c78dd903d60a3a7cccc290d0a383c06e80e30b9e320420e8f990dea19ca7d8c675018619fc34285d90bae3dfc33e80370252383c07080d70b9e3a3c164868718463e1c7c28f730c3618643218d89195e2fac7cd811702aa2f6c05d8faf846a305c7c04fad8dea10725e0cd891782331a7d5c09f1a713ea613b8d4c9f4f3e947cd8caf1b113e962f28d2d1e4a0fd42384fa3832e3a4a7ccc0c30d0a3e640b58e5d02ea05cc2a48c851f431a1c6e48cd7195e2fc46c48d391a5a027c1fa846e9f3f00dc7cecf811b063a127cdc3f71de13e663428e5d1b0d3dce7b986849f2f) (ReplayFast.packedGroup 6 0x3740a18b011f5e3fd282bc66f009a415a83ad06b20de41c4578866f0cfa0b24343804d20ad41c633f906b0cde19f48388eff0cea309c835906f0cfa19bc77f867505921a1c01b9074a0f31a1c3428635185a0f342bb8bd0a0eb19bc673804d0cde34ec82c8c2c9dff0fac33880371dfd41c633f826d0826418483590710cfa19bc01b906f19ce41d47c48d3b03f6082482b868705921b8433a8c3d074e3fa457d8c9d20ef305c1478f8100ee2c0423a8d4ca0af19bc67380371a7641646164c9d993a415c33d5075809a19ba839c6850a7a18cc6c75071a0d641bc342866f1eda19c2837c66f0cfa339c0268d7c972319bc04b809f1f022f5c5908d3aa0d7418420c8417082609b48358b909b4f360c5eb809716ab18d423d846ea0db19c4184830b0cf641a611f8eaea0d7339c83583a7074241a48368b551b4e11ec3434da78cde0134370867f09d217546fc8cd1182e0a3c0f081e50cf638446a98671165603745eb8b0102852d562a68b55187941b683583a10cde0e9c026906919ce41b434386e10cfe0fac33880dd1b4e050c60f8d53024a04bc5958b01168e2c247c28c171ac20a3a836c2ad0a9a19fc2ea8c2ca0d715345aa8674a0d3339c1d383a10cde013469d867f009a13a42ea8e110cf63e0c3384b9199ce106420b841304da1a141678675074e0e84337804d172234ec60f8da78ce203746c6808915fb0a247574b9185821a1c16782a903fa082c5c88afd0ce12e4633a847b187936360118d8d0cf52bf602680dd02862bf433d8b911b1a307c1ed81249b4b0a546d24f619ec219ca771c2931dc536367f580191b1a369a7b0c35b1b9541868308670990f2f346635061a0c219d41d083a719ce19fc30786850cde01346be867d190e19ec0118f60990f13a464385b31ec2419e00c90649ec30a340444afd809a3ce457e8f60a0cb363470450639dfa0492830c60f059e1a1282fc3811a753bde77b8df8a0bb096433e4afb81222c9457d4af195e219fa603c66f19e23e326f0cde1180d305660a88949fe730544494c1398263fca82dc5610aca1a2a82cc55304261a12673c0c70cde0e8c06686749e8308ec7a04f3f8bae3cfa7f3cfe70d0d3e767ce866e9df33be43384b55859e2d52735c0971cd537366e686709db73b6c3364ef59dea19fa58fcb1f19cd348600c8d209ee301347b84c5598aa1a1282bc0230ce13c660178f189e4714747914d69885635a2641c5d719053e267c4866e9dc3346c7704cbd878632f27c9cf930cd941561fa841c9e0717447814f958baa3a825bac63508dd3fde0a3828e96ab1a14164867f0d0e17546164b5196a22d546055037938e272481b89c29a433fac0118d210cf52e7e5cf843a98cb370462d8c651fee19cc4898fc319aa2f7c70e8c591bce31845ba89a1114626d463589cb11e2279c4808e551ca23e5480450538d0a17546c74ba38ce611d45d14b979ce62e5c7384ba387de2e8a666c55f1999414618c8e8aa09f037c3364dd59f9e375433e504d8742153c2c34cb78ce2037465b504b89da41267078e10a08f186c152863d192d4116337839d1d15410e33a83a7208319d423a8ec0a07f19d4221847f1d8140f633e854d1d8940ee019812aa0731a1466b8ea09ba337443384b2581122c940484f099e1219ca7b8cc2900963dc420d503793823f446844dc79602371a81aca13201137ae5af8deaa067025c610503198ee4024509902f9ca631d469889dca05b1a142a08c18a0572fac5eb50298c6a11c257dcafb17ad2f165e18bc51b3d2dd6445888d11023c6c7224bbd977a2dd45ee4ba39d4e2e8c75450279ce22d4474950258d0a15446c74cfd8cde0e8467e4ce39cc2338c04550238cde34ec6a9820b1b0540867f5808aa03f15443374cfd8aa23a2a76aced513ca395450a89e11ca6284c71589dd1c8228447168e2514ca299c5308cfd1bc540765318de11539406e3de80590f7d40666328ff6a02f065c336501591360f4444c5009942a38ac6279008a02340444d550138bae19fa808c4b91351403e1fa8c24a01b145c28e8bd8a017175c33f4f2f9ab204dc61b4fcf9f9e3cbc336500994ca3142803c86d1ea221aa802c6870c6a3d7a700ce011d5d37ee00c8dfaa007188c33550018aa20e842c34fff91ce0fe44744ea58ce63aa437c8ea497a32f045e88d889ffb26ac25b89a89ff719cc1f78ea89def096477b867e98cf319c6a94ff987de322a633c1ff1b0538fe23d8e3e95e713bc33f4e3f85921a1a78ec68708fe19ca775c47508f619cc13786869b5b09446d64f3b867e19ba7a9cd070cde3d4c79d854b1d153a7e74f858e9ecf0fac33f4ff5825e3fd40924fe39fc63d9c7754f7d9ece3f8c7be4ed79ece3f8c76b4e2d9ece38b27d9cfb31e3a38fa680cfb31e3a34026efcf1d1f66377a60ecc1d15e538a660e8e2897bf3c745ef4ed99e3a3b62608cf1d1821314e78e8c5298c73c747d98c6298c33ecc6304e199e3a3862609cc1318cd370678e8dc098573d9c6154d059f663c746824c4d9f663c746264e2b9ece38aa712cfe31c4939167d98e4498a33f8c6284de19fc63782627cf67189d378e7b38de297fb3c747d98bfc9fef3ecc4314ff39f66219260acc1510f937c61008df11fe53fd65a38b0917b53fce10282031d413fc620284631b0d3fbe33e83191e9d33a62a68ce89fdb)))) (q (q (ReplayFast.packedGroup 6 0x268a865caf3142543265798a14a18f304c43c50c59546312a786c4e9185242dc7868cf119ce34ea861ccd11ce94306342854d0d0a18f42ea8d8e9fc30dd43f84da7858a1a1a857cbab215d3c362748f0d1f7d37c61a08345066e30a469d8d531bae37c40fc81ff080e369a786cc410a323c3276ecedd167a3aba6d3c6331ede369a633cc671a7542ee85d8cf11fc20d046148b3f044234ea7f0c3372176310428c854d1fc20e9c1a28f0d0d0e0b0434250bf81be3aba617ccd1185d42f62c58d7717562f6285dcfe1068a0cdc85d82210436330285dc3a709d2162c6bb8fbf17b21a1c5d582c121731a142ea8fae9fc33f8433a854d059e1a127f0c675068a0cdc16884e91d1e339c7df8fe0a16f32bc7df835f0b1d367634384831843189c663508f95e626ec4db89d113ca39545f490091fc6284c83a908e9cff03045f14ca7994e2f62589cb131cfd2d9e7148c131fe637545a78fff1156389c47a89091b82316c80c887b111e229c68188f3120a38ec7178e47134621d444588a318d623c44808e3d1c3a379c4d090a51b7638c47198ed30cda2f7c62c8e451bca395c7278e4b17fe267c4db89cb13ce2fa481889c7136230046e98e4316ce340281ac9b1138e40c657990309f9f00dc0944eb99bba3ae2818c9e3206130766098e291fe63ffc6ea8af31156389c47a890918be38c470f888310f6223c4538d0311e6241471d8e2f1c8e268c7698c611116228c63588f1120238f470e8de7134226ec4e78671183a392c5ff899f136e272c4f38be91f9e26c469889c7206930767ff8c1c95ff175c8124c4798222f7c62387f10fde3f2c57f8c210cdd3f3e6098ff31c522bcc6ea8fff1b7622ac71388f5121238c470f8c43110621ec44788a71a0623cc4828e3b1c5e391c4d189b9139e31a43388c611116228c63588f1120238f470e8de7134226d44e589e71caa40245098e5313c6271c4d8899f17fe392c60ece511c9e244472b8f1b1c8a3792672cce50cf538a67f98e29183a40544584ff39826220c7f94dd59baa19ec7e78d9d0cf938a64558e28a16b3abc6648f84a167158c61f4d739ae619d2858c0251d5d304e6098b4f906a339c4194fc995e63ffc47c88a318de23cc4828cd51c3a379c4d08fe3133e2ffc7258de51ca231b47e44d9d9b3a2d3c3364f2b9e5619b258acb1517b92dd62418b74a15f2e745ec4d9f8d0a18e46c74bd397a62f3c6cf50ad8192080c66050ab9ffa374c26a8bd8a15303241008cc0a14f294c6668a54a14b26ec4e789d113823f444da501d989e378c532901c99d3148467450a384ae3232850c12502522d2c6d8509f8c2e0f0c7484e9589463a5284ec67f09ce17546fc4b4d9cfe2d3409550178956405a81ac9e113ba31dc63a903495e7283c5798a0c9e5f08ec3398f2f1f09425e11f9096a137139433d5099896a2f7284bd0970cfd417618c905ca12f13b433d50838cde3a2c8418d2ea12b3a845e58d86967b2cf40928b39160d424e83884a0a12316cc33d80230ce1423e4d88e53139a2782689c5231a2542361f584a095f3022457c808a9d9f186c767508b8fe21fbc04f8afa9dbf3b7c755508999ce421e2748586a10b147c33d4bd588ea0fbc6de8bd508e5420e2aa8c4496232c4474b50698ce20074834508183c637ea83fc019011141f60618c7c9fd33fa46d7507b868e00643364cfd99ce060c7604f3d983e00dc019866f1e7a33f25fdc2c70d0d3cee60f80371e763a2a60ac913182621e460a888f115a389c47a89091a1638bc60e8dbb1a1a391c5fd89a31b82316c80c8875111622a468188f3120a335470e8de7134226ec6248bdf18b2391467f8c6b11e224047288e4b17fe267c4db89d118d231927d7c54d1b1d3e2e00c80231f1619ea82cc02301193cce34285d7192d312e3438c4b17ce3cca5b6c67d168e2d345b64ef795e23bda678ccf120b219ba83bc5511b093fa65fc8f509fdf3d542f28da29d4f35646d78ea69beb0b3c691867e9abb41bc307868520e2104c16082cf1d9a1a1a580cc1f160141be837907108261a1416082cf0d0e11ec760506fa0de19c483880dd1aba19ec2a88df49abb19c411f80231d5d37d629186d71b0a19fa611cc230ce52c0667880ad1d15350e646812e9c7f3f7c32f8686a0df41c4209906f0cfe348c71f8d42a0df41bc8388419082609b45808df50aa21a1416782c11d9a1a1a6fac6711bea35747608fef1fbe19ec11f8c9d9dd60a3a6aec6710cfe037416782c90d0a1a1c79f8ec69fdf19c406e8ec1024a0964578825704a6409432e90411dd61a1c3398d7f1c2a35647fa8c36960319f42a7867101ba106420b826d16021a1c16086e10d0a19fc14785d5047608fc11a867b1fde19b46ae8d21160e30d2580c67101ba41bc23d854f0ce241c420c841708263b0416786850cfe175427490531faa33446908eaea0df41c420982d1058e3b343435071a0e20e8483750579b6e2f6a66cc4ab19b141d64e18fd1138141be8388675059e1a1433f82d1073a0b246738fb10c7a409457885d720de3ee433880dd1d1e055c096506f8cea339c7ad8e8ea0d718f46c750619bf22efc6c85071a0e22bc4136841320c241ac837866f0cfa339c83a8675074e415c34386e1006e19bc0268f890cea19fc5788d3b03f6082457d8b01187a32747f49076960301341f5867104ae) (q (ReplayFast.packedGroup 6 0x2bf4336511188ea2e4c85391110d0e0b1c5308abf159a31e46df8e1b0dc2106447c8e290d0a185c2038ecf154619fc6148b0b0ce23e0c33d84ed12de27044418e691d8230f4405839907520fac1f488b115fa19b488b893920923344144823b01123f1c07f8ff310d6389c86390d1111e24244538e311a06387c86989051c7638bc72390cd1da63fe48328e09223627bc17389111c2e33546298e1d18b6379c80c90cf10ea42944458c69114631ac86d89011ca2392c5ff90d9136e2cdc4e58f8513ce2fb468f8af51fc640c44ec89d7138e42ac4d84ff98d0a34fc7fc8f88a237023c02b805f01123fac7678f830cf641947048e750cfa12ac79e8f811cfa446c740858f19164402824c6710d0a3b3c1f59117127222c41f4880b214e298430b8f830cf613b44e087d71106305c1478d1303c23f8480d9049215e192c2e385f70c86163c8038a9b1b7a2bd46588b67178e36ea857c6851c22446c2c78d8f175642bc7938bd8a0933f8449c866d07d622c41f4880b214e298434286170ce23e0c33d84ed22323abc75880f720920fac34286171d9e446c5cf8af10baa17f4321812b0cfa382466c8ef0a23733c43228e81206636f25cfc58f1b1e2eac8578b9f17b1446633880d701c23f1c7a1911315e9445e7c1867b09da3e2487c8089051e040411a823b1c1e3234708812e9f1313b47c48d53222b19f42ea8e10a227270433d87d7110619c47e18f1b16cd44465c98ecf0cfe30a4585867108fe30f457e866d067a444415982c7184332bc7c1867b09da1a147c38f570b1e41cc6898e0f011204041474afd8ce241fc00c80df15f944463429111195e17dc6168cd70c8a3082888c687220732bc8814f399e72015c7b4510f8cea11fc21e8ec0a21b34443638d28a21732bc66b8fde981f09dc60751098ce2005c0798d16a20f33546f850fd86fe43f2882c33d0cd92d8e7f18af4993f327c87f4b5d8ce619c45ae8b631ba23a9430b8fe8a16f42dc80451038d0e362475b86330c4e2f6274fcb0b185233c4101820d03fa082c87f867d1cc202447f580191f1619b4377833d069e128c74f8e7722032e6c5ec50ff99e2080c2c750fd86760d341c190fb995e3f7a74ac67d067a3a526e8c33d1bee374433650f983ba07846c14dc3a0fe00640f08afa9c0319c468d86eb1c0143be66b90ef17b142ce8598588a0371ef43df8f772036370a87bcfc517d6429a879cc5921e543d65298a551f8a157c2b38beb00ae2f6472c8b93084543ce7218e451bae393262ed01918b6317440590f19f962f7a832d07f20ca022285bce5321953b7e62c8e449edf0dd47b79032a15336745ec4cef832633ba59fc5b309da38843174d578c72355a585cb0b059e2c2c3428671167e19f485483430cda19fc0188345066e30a406f8edf0cf6148427682c90d0e32bc85b858919ce3e1a877c6331b0d43b65968dc717ad3e8e84b90aca07f19d41d3903ea18b431433f508f8dbe336a59bc9ef0cfa2cdc7bd8f43211d305660a8674987f33d433a4b0b8cea0d0c3368b3f0cfa00c419b8c290cfe2c2c1d3867101be3b7c33d84ed0a42162461f801917363abc73c8cd11f452c2e3788b0b06c23b32875c25304ae2e2a759c89b02262262585c2c70d0d39c666886710ce63b7c33690b5004a3e1407f8e71186e065c5858eb2a1d32bc475f4b4d8cfa094c5a650e7832a39e259fcb3f0cfd43966f28bff1cae436472689b71c864392847d08f15e943964e890e39802273481b89e717d240c2870cc8d02613f863f78b4f1fc23dba86fcfe117b13fee72090d6978f372c5e38ffaa1bb379c8674dbb91363c9444c50358cf627046e99034982b0e9c63d4c1d982230725a7c7f120661fba81ac9cb20693ffe342854d1d413c7e63590da9e53392c6f38bff219e3ca2776c4751dd934665ef8c58983b316460e4b9d97fe4362794d0d9211d3f267f087ee9be333fc63590db1202394471b8de7219e423c86c8bff1983392c72489391c9a3cb46ebcde51cad42b66688df8a13b427433d50bb9802273481b89e1205e27748658e41189e435c5328de314c637865518de0967f2cfc85d90ad21762cfc6eb82cb0d0d375e34285d5167e42ec06486351bae330285dcb3f217637c4101867508fa1bc467e8cc09be342ec33a847d167e0d0c33686f10d0a175467e802f1be20b1c3434d7f95362bd2786c12f01be19c259fcb3f09d242ec3788341068a0cdc6148f0d0d0e35fc7e481730ce60fbc7948ce706be0d7469d8d531b9633c42c78b9d17b20dd45d58d189e5305cc33983ef1afe13a43788345066e3ca4620851906ae3c7a794c1730ce642f42c58d771e5234627e4c675074e3b0278fcf1f1b9537566ea8fc895e72bcc7ff8b4f1baa305281bcdd5206d40665a7901898cb3ffc5a78dd515e63192804caf320113b565798ed49fc72bcc7f14f7d95e63df276bcaf31dad3ece7ff8b4f1baa3eca680cfff169e34026efcb4f1bbd318e5a78c629c332d3c70c4c59969e3162719cdd51c6534266ea8d0898572bcc6154d059ffe2d3c6824c4d9ffe2d3c6264c019baa30025fecfff169e2ff270fcdd51c3d395e7ff8e569c5338a47ff8dba98bf3ffc7148c5ea1b73ffc47850d99baa267a86bcaf314213fce7f988aa9827304c43d50d59fe622b2869cfff11e543467ff88f4a19f37544d050cd9baa) (ReplayFast.packedGroup 6 0x391467f8c6b21b6241c66a8e1d1bce433c8528c691bd623e44808e511c962ffc86c90f51a361bac33680191af633dc6768fc51b3943d647c867308460fd42308d1f17ba226c57a901118ca294c15c90f49bd700dc06e81431a7604e47c04f3f8baa19f401b8b0b185233341c1837f1a2a3cfa861c6851c0a30a47c38f72a0173814750838319e230a47ff867d006e34ea6cecb371ab13816888867318522c2c3388f830cf61a1433f8b93080e185c70282c905a21a1c87e84ed1b3a2bc42ea900b0c96190c33e8f8915fa00dc7f68fcf0cda3334070833d18fe3d5c1ba846a9b3b0b243438c290d0a3e1c6164e058cea1a143078abf16161f5c88886731f863b643388f1b122630a47c1867b159a31e433f84ed1c0a36743438dbf058e1b8470d8aa321862bc42ea864b0b8e190c6f591171c06344c80051178cea11f433e8f3d0d0e25bc20c88f90c2e183c2038b93082a3b3c339911718f60e641d4847718522c2c339867d199a202c4f786870dc219fc3388f830cf613b457e8f7d0112023c147801f00ae017c6688235047603fc0808f81196a30dc0958e8116123b9c57b8f851c26373c5a68b4b16213df6336833d214e244c45888830ce219cc78d90c7111e2c2c3eb8fc31db2316c80c8875111622a468190d3120a335449c8e1d1bce433c86a8e2721a224247148d0b1c72387c4e08e351c8e433476982c714c22a8c33f867b09da344c14481e103ba163c5a78c47223231647578eb1025639147f580f719fe31ac86d89011ca2392c5ff90d91efa2f6474ecb9b1cea39dc2d682e717ba3c9474e4f7d975a3df42358af507a6347a88bc80b0dc20b1c458867f18522c2c3388f830cf613b433a841911f2185c307840717263b3c24791170b16361449c8d13191602241478bad047604042358c7f025537ae33f85d513de190c3258a6112de106447c8883218e223c86a88b11c4e43444848e291a1638e470f8c29161619c47c1867b09da19d4307840717263b3c4e08e691d8230f4405839907520fa42fe85f718b62bf488b8a9b203219b449c846f1bd611c457a88751c5e429c5ad888b1c8e374c45490cd188626e468189cf21a631a44828cd51c3a379c86789b51396279c72a90092196394c4f089d917622f6469f858f1736416c1838e74a187367434382c70cfe30a458586711f0619ec2768b9321860cec1c1837f217a4092861c68518522c2c3388f830cf619fc2768e111016430c6788d3a991719d423b84790dc20b1c33f8c29161619c47c1867b09da25bc1f6848f15fa19b419e90a717b234fc5f88c8b0b11430e4b7841911f2220c33891110ce63c6c863888f21aa38144588e2721a2242471489131a1638e470f8c2916163e0c4e087d71f863b6462d901910ea222c4548d0321a6241466a8e351c8e433476986752186367434382c714c22a8c342860f157e2b3463c8dbf1c361b8433f867b09da185c5c984151d9e363c5cb90ad1b2237e460b828f179a16b468981e117ba163c87b8b4f17da2eac5ef8c5908be115c6dd8e451272228c6f28e1d18d6395c6f390db1206393c72690cf1c96390c8528bff21b226dc8718c0113962bd481b89e71e86278c0708c77205e43248658c4f14ca37845318de321ae3ae46848fb31ffa3e4c787801901ee33b25cbcc29091e2bf488290bca1871a147028c29161619c47c1867b0cfe13b4708860f157e2b3463c8d9d1b7e386c34386e1116225bc33a841911f2185c2038b931d9e44443398e691d8230f4405839907520fa457e91170cda24e419e90c319e2191466b8e8108de2fc481981e11cfa022414784ab1fd633445cb50c3a14e2bf437082c70ce23e0c33d84ed0d0a363c31d8bd91a7e2fc42c78c8b9736322c044828f1fd6430a645c2c714c22a8c3388f1b1f86270433d87d711060a240f08b4f223242c469985ad0bf236ec54d8b6715e93676702867517264444339867116161a1433f8d9d0c86322c16390810cda0cf461f847b195e17dc6c44c8b8cea11ec6454ccd9a7608240fd8d5321f23de2645cc29161619c47c1867b21fa19d433f85d50cfa3cf4321864b09da183c2038b931d9e30f42fb8afd0cda0cf46578f570b1e36245f98d130dc23de488b820919163a026cecd9d1d9a16146164d9da0e61a146148b0b0ce23e0c33d867f09da38445c990fd15fa19b419e8f5719e234ea702c67f18522c2c3388f830cf613b433a868507d6175c6918c3d06fe11f461f8e050b5a36747678671215a1a1430786870dc20a3c6898d91058e185c5c9841518523e0c6c7858f0c7a2f345d58bdd079a2bf41f1866d05da0cf43438bd9199a2e6c74b825f160a3fac73b4d9d99e2153469d80370cf944463428b0b185244446ce8fb10c7a3e1c6c34d9da22219d416882c90d0e19c458586850cfe30a476784151726183c6ce864316ba32bc6108fb11ad63a3a6ced1110cea0b24343868520e62e4c20a867f18522c2c3388f830cf619d416884ed05921a1c5ae8caf1eae2f643228d9c96bb19c4614833d0cda41fc00c82890122345c757814901ce2d72888d11105920b44661867f18522c2c3388f830cf613b4343847f0d0a3b3c5c9860f15fa3e1c336833d195e30847ab8dd90c66331a888c6851986183c8884cc38d0a19fc585867118522bf433686eb19863e1c7b68ea0a22330a45859111067a))) (q (ReplayFast.packedGroup 6 0x8c68b8dd11d8241f434284ed167e173c2e385fd0bee410422883f50ce6361c5ee80f70a7a335c25a8d3f1c423a6259fce050ce2030c673900b223208fc65b8e0108463b042288c96a017446470280c50cfe19ec276900b161619fc7028ce7018a030c33a91190cf62cfc55f86711382348c458907d07d20fb47608a6112de2b343428c790fae220c4058e7115e217542e785f70cfa2a8c54d80371e3a24e4766904108f236fc3398e1b1f863c6c57a8e0f1eda352468d80e111f219b42118df71f8e0d3c22790a70fe22d9a78ec5d50cfa00dc2e385cf1efe383c7b68d1b01c236c42118bf717ba0fc43398d5904ea35a259fc28b0a3e38046e88b3e9ce319fc88c8b0b1c0a031433d868519ce030c33a8d2309da325c7088ea1174e3ffc33e8ecd0d0e1b8463c8dbf171e202c33889c111623b0423e907d14c225bc56687d711062afc70d845f12724104228845b08ae19cc48987f111363f0c78d8dc11fe62f7c8638c5b1c4e3164447901921a2318472288a7111633fc6f28d0318d6395c86990db1206242c4838e3d1ca2342c71a8e1d1c96391c6f38bff219a433c86c8e7101ba3bfc87582531e5d39c64f790a5136e272c4f38e5512263fcc71390d118be343470f8ed318d219c43398f1b1f862a8c370867d110630a447c842316c2346c3758e011a7e429c738823b166d44667028ce71616030c76086750d0a19c46148ecf0c1e446401181e5047e416468b828f0dc2051c78e51199c0a030c6738675018a19fc691907d0d0a19c433d91190c963f7c6c28d130baa19f401b864315e2183c2038b931d9e383c7e78d4901ae19b419e8d3f195e2eb434386e1051e3e147a08fdca23319fc70280c50cf613b488c83832186409288cc6850cfe2c2c70280c50cf613b40618ce70cea348c70889c10ce2183c20c88f91c522afc30b8b931d9e22c483e83e907da3b044b78acd18f21f5c441880b223224e476690411dd61a1c6df86731226386c7e18f1b1a1a3b648638e1f18b6223c80c90d510ea389c44590d1115224246818d0b21a638bc4828e4719aa433470e8ed31bce433c8528b73051e334411a823b1f8e228c63590db120239447258bff21b226dc4e589e717d23cfc33e89ed1f5e395475c4f3f883223e47148d0d1c3e27044588883218e223c86a8e2721a224246858e2f1c8e4334769867b1db2316c80c8875111622a468190d3120a335470e8de7219e429434286171f8e228c63590db120239447258bff21b226dc4e589e717d22a8c60c8f3f1f5e3f0475c89e118ed3cfe20c88f91c52343470f89c11162220c863888f21aa389c86889091a1638bc72390cd1da619ec76c8c5b203221d444588a91a06434c4828cd51c3a379c86790a5114631ac86d89011ca2392c5ff90d9136e272c4f38be9172629843388c2913de39545b08d3f17b2429c2c48b9b166e3cfc73a4b73818a2984061896f03c207745a78b72a2331a1433f8e05018a19ec27680c319ce348c70886710c1e3b3c76686870dc244641478d1321f2161c6788d6ea2331a145c98235047638ac6468f7f1e1a19f4336854d1f5e0cf485e4b7399ce32545b991189c5708d411d8db11a8544665518671051202040f08eaf21ee037c88c4eb99546106447c8b9314c2191485e845711362d8260cc6850a7a30625b0d0c9218e223c4538d0321a6241466a8e1d1bce433c4db89cb067a2d845b78c0d17fa3ecc62690371bba3ae44f18c7521ae432c7168e2b14ca38946f08af514c62a646f182b514a53816342867f161619c46148f830cf638142078ccd05920b4434384ed15fa3e1c3368d87067a0d3c3198f56999b33341c186850a9a19f46788c29006e34ea666c67f18522c2c3388f830cf613b47028675087a19cc78d8fc31226112455f896f082223e42078acd0d0a31e46c38ea11af217542e788b10cfa27bc01b8f730d0e36fc1638e1b2186202c66689390c7634cc1a78afd0cd934ce58587d71db2316c80c82c714c22a8c33f8c290ce23e0c33d84ed138234cc044907f1fd619b419e90a71a7e2f642c78ffd173639d473b85ad0be60b9c6dd8a9b1c2e307457a4d339106431c44790d51c4e43444848e291a1638e470f89c11c5e391c8668ed30cf62c2c3eb8ed918b6406443a888b1152340c869890519aa38746f390cf214a31a41638a61154600dc578867f09da19c46148d1305120a140f081dd0b1e2d3c87b8bdf18b2391467f8c6b21b624047288e4b17fe43644db89cb13ce39548648d3317b22fac19e8b6117ae19b46068f5901be33dc6f890bb1f8e2ff2699cd13138219ec7fe8b9b1362271c8188af515362a642f9826104be34cc79fce931b623fac888c6e5202e39e2861c33b069a0dfc85e4e0598521a1470290c305921a1c7c38f72a18719c433f8e0518522c2c7c1867b09da430c34382c72222402e19d834d07060dfc85e8d86a2231a146148f870ce219fc34291110ce638148058f3f21861a1c63c8dbf18522c2c49c85d50cfa175c01b88b10b8e173c578896f159a361c6f5808f00ae017c7c08d3a9bd7220c33886731e36431c44790d51c4e434462f89131a1a387c6148b0b1f0627043eb8fc31db2202c62d901910ea222c4548d0321a6242c6858e2f1c8e433476982c714c22a8c37089ef0cfa19ec33f8289051a0a140f081dd157e2d3c70d8bdf18b2) (q (ReplayFast.packedGroup 6 0x42cc28a8c40a20b339c33d82cd05821a1c36f8671161619fc276910500320204336828f067a0d3c6ec90b30a2a3f9a882c671185244647578d1301be44148594c178cf6381416682c10d0e43f44058f6314c20b3c4b78aa30dbe19c4585867f09da3a7c88488b1138231e43eb888318523e8c6fc8d91187a3af42d985ad0b6217ac2f68411081610f4673839907522afc60b8ef511f219cc4898d7d1c523f0c78d867d13da3b648638c5b111e406486a88751c4e222c86888a91212340c68590d31c72241470f8cd51c6a391c8668ed31b76228c63590db1202394471b8de7219e42946348f131272392c5ff90d9136e272c4f3908b1fd600643368b7b09463a1c60f83131a7640d4156900aa117202c3438f630cf613b4044809103c2422c73081fd20fe34ea789d0c7111e435471390d11212342c4058ed918b6406443a888b1152340c869890519aa38d472390cd1afa27b433e86871ec613b4789902317be307c708802f18b22b3c3368e4518962dec2518df11d0e0c1c788507f9c2200bc567911318953a7e70282c108f61a1a786c02f1e19442633d867f1c0a0fac27682cd05821a1c87e9109161619c461482cf0dbe3e8c6b28df9187a3af42f085e50bd616cc2d8840b087a339c1cc83a917ba19cc6be867d1d3e446483f8feb1f1619b46788f9116f6368274fc67b1a263a7c6e283cd07c5442670282c108f61a1a88ccd171fef3fdc046500b959e312a702c67f161619c461486851c0a030c06080bf0cea402c21e86732232008c0f2808d00be015c88485d50cfa3cf47c08d66a213402c5858e05018619d488c81e5185219c4011808d087a19cc20780bf01823a847ff8cf10cfa00dc6b3c671047e359a6aac25704a635626b3c67d00ba19c40118d17207203c41298f451ace062c0e08d55035a1a2288cce05018619d4805840f018a339c342867f0ce219ec88c8af10baa19f479e91091d7a35346c38fdf1b0a2eac69f833d1a9219b26a6c5fd0baa19f479e8af10cf613b4614853d1a9a335c69f8589173639d474990170dca19b47f58f989a9b0cf46a4866ca22319ec73a91111d2544265858e05018625bc805841111f2220c3388675087a19cc78d90c7111e435433f86852232175c4588e2721a2242471489131a1638e470f80c50baa19f479e89ef0b8e173c578867b09da27043eb8fc31db2112455f840f0806102c6738acd18f230a48848d8719e20e0c29e880b08f63bac62d86871b7e40646a68e1b10ea2a8c49c888b1c5e22a47238d03219a434c769890519aa38746f390cf214a31a45c78feb00e2006467d866d01f603dc19e812b19ae34fc74e8588971f14f45c789c10cf629843388c2916be335c8538d3f1ffa16244da8b9b1396279c72a90b719a239d474990170dca413c73c50b78ce2345c757903901da03847bd8f4313c242dc57a4b5f8ce20cf45af866d08d6037c85d903aa21319fc0628ce70ce219247ef8d85175634fc19e866d01be383a88cc9c10cf6220c3388b0b1c0a030c33a900b087a19cc78d90c7111e43543eb8fc31db2104447c8e291226112455f840f08060314530896f017e03046738acd0d0a31e433f8c29192e3a847ff8ba719e22e3c1c1867d13de202c01b8c5b203221d444588a918e243444848d0b1c72387c88c88b11a06434c4828cd51c6a391c8668ed322123af431a86871b7e1b8470d8aa31a9a24e470e8de7219e42946348d7f18d6436c4808e511c962ffc86c89b718ca272c11a823b13ce39545b080710032005c07f866d1a220cf40be82b7214e2d0454c8b6296c3220c3388f1b218e223c76c8c5b203221d444588a91a06434c4828cd5127238746f390cf1546435463890d1121238a46858e391c3e38d472390cd1da62d848538b371b62356461a4b6192722a8c3388f1b11060cf45af8b610cda11cc44c80df2177047485a4d7f9db2316c80c88751116228c67f889b1c8a119c62c87f117bd31964f7867b214a31a45c784ed1382298433889b71396279c6328feb003219b419e8cd7214e34fc7fe858913622e6c4e38e75206217e46bf4c658ce23abc81c80e101be2cdc336833d214d353633986711efe05e473d8e2b2072058c0388d4ca213104447c843d13de19f42248abf091219c47d188830ce63c6c863888f21aa2c2c3eb8fc31db20e0c4058c5b203221d444588a918e243444848e291226342c71c8e1f138222c468190d3120a335471a8e47219a3b4c5c7867b14c231e4884845f0c6a116c22b89390d0e36fc3f8889b1c3a386c5ef88a31bce2a8c6b28c5918d6433c72290db214a37944808c691cae39447268e4b1c862ffc86c89b71396279c72a90c916c2335c8538ffd18ca2bd485d8a9904c62d0281cc6711a2e3abc0708d58a23319fc70280c30cea0314805840f0cf613b42058ce70ce20fac7d18ebd223240e433680df1d5d40e67508c97174e19ec19e90391a7e115c2c483e317360bb41748e76a2333a8464b8ba72232115c1f151198cf63fac00c866d067a0bb481c8d3f1cee2e6c2c4500b8ce2402c01191191c0a030c67380c50cfe3b0483e868503ca08fc65b8e011ba2345c2118b3f1ce217542e785c70bfa17dc2ff867d19ca410422883f50ce6361c5ee80f719ae12f474c8b991c4139c62288c96967f446470280c319ce031433f900b0ce208fc65b8e010846) (ReplayFast.packedGroup 6 0x36fe6df8c789e2319fc27583ed1bf1434e31a847b198d375e7268e191bad434645390d498eb21d46094ec58cda176c7624ddd9bba31d26afcd5f0cfd433e7e7867ca19b19d41d08ec0a197226c1ea8898a1933adc2bf8d90a1b3160c6fc50379da2351a783c0191e0d300660090369cc719ec2d68e629c4f3d9c7d14c719cd611aa86bcd850cf53c5e6e08ed90fe21fbc04f8f1698a32e7449c8e4a98e71fc45b7845520092db633e8b6d04a604a2641cc8d1905388e1d08ebc9ff72e7459b4e2d99ce0e848598088985740f433d4fb3938e3ecc4f18ddd18ee31d663a8c2b14ca38b47fd8e2318e53b460f38ed0985730ac6284c7398e6435a86ad0d518e13fce7f98e269c8b43547134c1398262242630cc13111d431e863888e98b331646304e199c323912682cd0521b131de63b90c898eb31d48654c05980a4332601cc03219d31c663890d09c4f389c8684c6f98de434a681cd0321a534ae33790331d052cde59a8b369f133e2433750efa1de1a1276ec3eb1db9376e6ed8674a137078c84d4e9f9d3e19d2821c43f2085424e2099092a21b44343394d8b9b1619d2847d08f0d09427e2e7909e95ff2bfc3424cfd88fa33f26becd7d0cdd3c8e1a78f22a05f40bc6954eff8ce2037477f4f958d0a155c7ca4c9f9136047444c4ddb87363b0285ac9012169436e4e790a5138531b663690da98131a1431a8c171f0e363a625c5fb18953bce6578ef2a05f2b448178c091bb5321e3438621190e3f925bec6850c6a40a45f28b7d193d312e2bf8d889cab39548644e479c8e4332743c2351d0d41fe29085290cf6373611f828e96fb2de45be50b59ca243927d0cfa10cd9332666490b51f0a373280ecf511d612f6e290839d20ed2c0e3398d5916062f6a671ca5314aa15c42b5868aa1bf1fbc5b790de9f53017c7d44d3d8cf613b469e4f399636008c79c804719c534c60278e6097d3082473e4f6b8a363daa634cc6917d234c44f24f699fc22d9a7fbc6b71fed2c6e58c8b1b009e3da27bbcf7717b21ef41ad87be9c8319fc27685b11bf140be6009037139a278c4ee902f1c82432c86b901ca01719d41d384471a45337e33a843d19bd3a1e139828e9ceb19fc2768e749ddf0d54777508b8a76151c5ec4bff9e862fb468f4f6b8a923daa731ce630cf5439649c8dbb1c964392789c4e9217942ce0f290f91f1219ea879cbdf21e5327e2e685dd17b92c5e58b8c9e9bcf23e46f8509b9a26079484d858e9d873ed46fc4e5b93b237c2813c63b1b0d421e2a690869c271a1c0c9819521da384a64fc1dd1ef13f865b78fe09e1b18d432b4c6b8a323c826c5cc3d0de63af27b0c54d09d22d926dec5211b092ec64368fe910d53a5687c828e9ceb16b465a4effa1d63bfa76bc9ef18d23d0c57a867d1f8a3b5a80cc19321ed316e62d90189cc713b47318bc31d273a4c3728e749fcf3f145f790a69913271c76a4fff8d0a17547ff4ba188f61a1a81ec67d0bbe40f276bcb371dae2f6a620c6e319b53c1e783866c9c27384c74b4e9f888a4102783c0231fd64244783867a9a3334647224e059c0a3a7c16782c10cea11ec34350ff91463c7c4805105805e352287ec675089230f274fce9f15e2381433f90fd19ce030c0628ebd0cea0fac2fb85ff15fa0b043368687067a0d3c7df8caf19e219346c48c91211d43f67028e9f0cfe2c2c3388c29059e0b341608f830d0e19ec87e91050cda00bc69d8d5303fa370a882cc290d0e2c2c3388f830cf643f46be867d0baa13b4578833d069e128c65791050b1e43fc620908f1922331c6c48ba10be63a4a882c687069e0cf46578c291afa19f42ea8b0b0ce23e0c33d867515e2344c69f808f17e6441461e8403087a19cc730820b0c7e423c74181691911441634385f70c7e362280dc7bd0f7e018c80d4e9f9c0a3a7c16786749d3f38146148b0b1d3e19c48828f830ce2008c60b8449087a19cc36f81e5047e446257ec02f2211441670282c108f61a1a74fce051d3e0b3c33a51098ce2037c00c90bf167a30d285fc671003242fa60bcce701863b0274fc67f0cf613b474f8e05161619c461482cf059a0b0434390fd182e0a3422485b30a3e3b046738d7d20ca19f260bcc170cf6381416682c10d0e43f436f867116160b3c33f84ed1d3e442461491050ce610f48878ce71afa2bf433e866d067a3f9c6688289046a08ec0449065020214542c08d3f1d2a36545d78bb1183e350c6de4fe7867a1a1c1a78caf0cfa128c673867316160fbc7f386730d0e13b4614858f1882189c75b8f610bf2362a882cc170cf6381416682c10d0e43f436f867f09da3a7c5858671185244146be8afd0cfa19b419e8c6b19a20a2483285151a7e3a545f98c1f1ef2082c69d4c6b8cf61a1c61490fd1afa19f419e834f18d60e6465784a307da19c458584ed1e1a17e464f8fe79a2614541478dd91fcd327e2f78d7d0cfa19c433d8e09193e419481380911d5e40e469d81e11cb6398408f812105323b0c2698d9a9e1b1a1c657867b1d6e362464886350c7e34fc5ec8c9f174234ec8478e77024242c2635c4ed18d5441670282c10d0e0b34167867f0cf613b474f91090ce2339c760840b081e441411a823b1e1a32346f3866d067a0d3c7488fbf21663e9c5d38d3e9bcf19c400c802f01be2cf461a4f0d89da36cc33e8f0d0cda0cf41a78c6b9f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x43a631a8ef116f204ac69690e8a0ff34f41d3907f0d0e35cc3388b0b0c2e186423d86351de6410c7078cbb059e302433d807f09da38447578b3d1869410e68d80dd084941fe338860f1d9e1b8483f83a705923b0423e90430ce61b841638671182a34f47b0867d1652037477f8e9d1e5d2ca633882c70dc20b2482183a71d823d8433e8d3d006e2ca43398b0b084a32c468d8e1521452ca6307847d074e3b3c1fb8c3b16523e4403d8079051e334411f909701fa44445b285891736335a658c671182a0b1c37082c920860e9c7608d3d1ec219f401b867308fa35cc1f68b0b0c32185c2128d1b197619ec2768d8517b61624678864b0a7a19146588365004a42c48368c3519a20a2411d866d01da355475f8d59009640ec5a58e831cf2024c02f8e12996311e40308cb11dde33ec2358d5502560f5479285ad16fd3cce68d80dd183530561648c149de71a1c1fa83f71de543662e390d91b3d30360928255160d34066348bdf138219ec76f8de51cae393c7258b9d136e438c4e58e4313ce40c46809035138e26c47fe901117b22f746fe82e3181933d6578812a9f6f34e47bc50939f0a046c0954c67978637f27d9c12f1d0a059c6e450698ce2037c8344c4d9f4231347d94ec9851e052c75850a3806e04bc85181249c4f139c5f04e6d8836109c02680dd1cda050a5c7c4490ce2111c11f8023051e2e3c0454d3d8bae34f41de86710cda389c85f4d3d87d634f4339843d1d9234f4339843d18ce38141f5818705920b3c7c386871af211fc30b8619212610941f883f3220534f663385d71a7a061c16482cf1f0e3eda69ecd3d18ce38142eb83eb18f631f467a8c3d1f0e1a1c1608d8f1af2114483884249a7b319c2eb83eb089219c47138d3d1e660e84711847b1dd61a1c16382c118613cce6338d3d0bae19c47138447087a11247028f330d0e1b8416382c11c5a11f42458e7b1af23b3c1478ed103ca435a73dccf11f0e153405f80c10cfa00dc73d8dc7208e303c14781e100e643b45eb8d1101322ccc59850479b8e19f43438ecf208e3f14135813f1eea30dc04c8b2d16632cc46aa8d7516263a5a716c4470ce2319c69e8f330d0e0b0471685d71c4e11241f58ebd19ce3e0c7c38b2b0cf635e433684ed207a3e246b28e411d9e10147f78e111bf22efc6078cc5172211ca799cc670bae0fac23d8ebd19ce3e0c7c38b2b0cf63e5c3368d7d207938b66338d3d0bae19c4713844907d638b423d8eeb08b2117c34383e30582307c6c78f3319e23b3c74a8e7a9a7b19c422385d707d6061c16482cf1f0e0b4424a8f830d0e34f46c74c3198623b3c1478ed103ca41dc33d4f8b8ce2111c0118b8f20b138b6338844718ce38142eb83eb1c463af46738e2d1f063e1c59590b31fd63e2c33d866d011e3bf402f80571f0234ea633ce050bae0fac025804d0cda306c3398c670742154418b83e30722119c22a8aff059e388a60dc43d1835319e02786b70bae319c16482cf0d0e3d9464c8f9708f618d430b8c851cd63dc45b1846d1eba41e48464c6798ce012c336804d009e011c35b8e050bae0fac86490fd08f63bac34382c11f8a3b3c638860f084a348c2288b291b1e01b42c18ec298e3185c7678eeb0bae0fac224848b0ce2389c2028c0f051e3b440f290870cf6398c33e8d85198a00dc7ce864518e232127e2cc9708a2107287ec3eb1c0a0134864804b0cda011c2eb8c3d21fa19c47138f5d0d0e1b841608fc519e235e47678c0f051e3e040f28c2a9f8b0fac87e8abf1c0a01348648c3d1eba36fc34382c1159a386c551804f008e3f1437088831016402c3eb8f1718b619c478d88751116175c7138ebd122625bc7e18c6714c2012c33686b7168202945b18939199e107475090d107ea160c57a8d911532347c15b825f17ea356461c4ccf8bae3b3c30b8405181e0a3c7d58ed103ca11cc7318cc4a1a3013447c9015218e43444848d0b114e228c637890519aa38d47238e291c72387c70e90dd13763124025866d0bae325c20e8ccf1d4235c4231863907ea19f44f7858319ae1fc46c88df917e22f7c5df8d391dbe2f747ac8e0d138637527aec5d71eba33c41568f969ebb18d42eb86711c4e012c336804f0d6e0fac5a080a516c637247ae8f0d0dc20b041478ecf1ec93d762eb8ed103ca077433d8e631f56427c7ae4f0d8bae19c47138f0d0c2e3fba786c635192e3c3436f8549051e37648024b639b0605740b18fa8a0d70a8c83551039a5a440a864c43d187a10ac2124f718592013470285d707d610f47b884250942185c21683f11a5a43225a0c5d70ce2389c6428d6f006e048c7c58eae98cf175c1f582d1058e0b34343847b1f2e161475e4fa99f5219ca6e1cdbd0cf52cae017804b1aa634ec5958dc296c32d8469c8c6696c307e404d8e849fdf3b3c202828f0dc23bac34386351fdd32ae655867298cb009468b50bb806e094c7bf8fcf18fe3bac1fa9028a16f2cf461a4b5f80d603fc0808ff51a513a7601b825302492e3e21e8d17028e19ca7cccd1b1d5d405e3198bab9ed62f646a6cdfd17ba0fec20e4e939d2619ea84cd09917b141566fe905517b937165e18bdc9b4313b48004f9180de3542641cee3166639a4741500d87e6403265fc47507de433465f509d99a208fc84e50ada15a08d46414dd79bae390a63ccaf51c3636fa862d0c518f1) (q (ReplayFast.packedGroup 6 0x2fcc71e4ce39e36185c7e3861921be19ec2768ecf1162410c8258d431272338c0268ff50285338e4e08ff31106431c4538d031216317c6858e391c3e1f5c6e08fc318ba21d444588a31e3e241c66a8e351c8e3b4c33d8e1d21ba4294634866d11f210944808e511c962e744db89cb13ce31344058551188a0e4417782eb05ca0c447399035214e338c5ab8e9a989b3f0c44189c10fae444c62690a6a15b34f445886170ce2183c83f90b51da23b3c370828f04763f1c7f98c5f17fe0b0456682c714c22a8c30c867b0a2a437c6e089c1059225bc3eb8abf074241c42be880b11f2295462d8909110631844538d03120a38ec71c8e1f215a0fd41fc83f707de34fc339891317e6306478d8fc319aa171c43a8bdf1c6a2f744458edf1c8e40444518de51da626e478f8e57139e24047278c691c6e330486e8b9d136a26c44e589c713ce40c457a8e1b1b7e0aec61d8fa901fe38f669c8088a15b42d42c086170ce2183c7688ecf0dc20a3c11d8bff05822b345518e0505922ec455f9043215a38f463c4bb187d211dc61e4e3d9c1e30b2856cd3d0ce23814821860f20fe42d47688dfb0dc23b3c1479071110615f452a88f90742202c1d483990c2e08ec7e3823519a20b1c53082c10c3219ec28a90df09da2704164896f0fae22c4856904b1a8624e471e867317622d9c7bb863b18323bb467a50ad8742202c1d48399047619ec2768d3d116211d42478673222642b449c50b58ce2183c76786e1216a07946e650b58c1e41fc164896f1a7a22c485a88830ce241043398f1b218e39143eb8fc31db2317443a888b1152340c4858c5f1226342c71c8e1f05822b3455f8d731b7e386c760847d058e421c5308aa30dc2381430c8ecf0cf6270427690771b0a3ed440590f71fc22f7c76f8cff1e3e241c66a8e351c8e3b4c70488f91202336472880e101ae410c71b8cc107f243748324cd9a0fe0b1c85a867b1b0a382447c9077101627041648ec108f231ec1f683e90ce2336486c4e09809a3e1a86ccd3d0ce242d430782c7210e19f483f82c9208219cc70a90a3127219ec83b880b1d9e1b842768fb513820b045668abf1ae636fc70d8fc31e363b0423c8c7b07da0fa44418a61154638144b787d70c32185c45888f9084a43646fd828f04762ffc7e38e08a16b183c1608acd058e298455186e120fe0b244b786710fae2afc30c86171d9e34f4458839907420ea4838880b11f238a485a867b1382432c2768c3d07d2220c87483f507f20fdc1f78d1f214e19cc4898f1b1f86431c76c8c5d1c8a21d4484888b1a1622a471c8d031c3e241466a8e351c8e3b4c66c80e101ae037c7e388a31e3e24047288e3721ba34046df8e1b15ea3ed47f08f6917be24e476f846502f2330485c90659ff62c0a7dac1e11f6a4192680c2c7057632bc581858f17f2192c5f04cd987de19cc16082c912de34f44588e1519b224e423290a3217219f266cc3ef0ce63f0c78d861707ea347c1fb888309da183c1608acd058e298455186e10fae2afc30c8ecf19b237ec1478cd1047641947e38f691a0133661f786731f863c6c1fa8d1f110613b41608acd058e298455186e10512078485f8eaf0cda01dc66c8e591ed20aec63c50e98c1e41fc1648ecf0ce21b8485a90cb187a220c1f4867b09da270483888f90742202c1d4839905822b341638a61154638144b787d7157e186430b8d3d1162410c21290d91bf60a3c668823504762ffc7e3906521ee3f848258d43127238f487486731b7e406c5d88e1b1c133da457a50659bf619b40279065011219f47048209095639f27b4d0f71ed14366441867b09da2704405860f05822b341638a6115460b244b787d7157e186430b8ecf1a7a22c414481e103ba42fc7578eb121ee3f84336807d00ee0eec85987bd1a3e24e486c8dbf1c362bd466c8b67222621b43398f510b8e2f546cf903319e23a0a66ccfc71b7616b48338e0919b219f286cc63516aa42e4819867d1d0633c47c0858f17d632ba85ac1e51b99432e307907f059225bc83888f91a7a22c433884750ce63c6c3eb8fc31db2317463a8e45121238a44898d0b1c72387c43a82c1159a2afc23d8dbf1c360e8440582c714c22a8c30c86170cf62704441888b1152340c4828cd51c6a391c76990cb07ea0fdc2288453089a113c68f90a7217224e444d87f115ea27bc70e88a317be2bcc86e8f1f1dbe40444dd90b4a19719ec276848f20e2183c37082c11c0a19c483f8ecf084a432c6fd828f0cda334486c8cb518ce3a4a865c60f05822b3455f847b1b7e386c23a89130ce611dc83888f907520e841cc82c714c22a8c164896f0c32185c69e88b1051207840ee90f71fc2432c49c845f216642e40238f9f0cf9432e78d87d71f863b6462e8c751c8a242468588751106222c4548d03120a335471a8e470cf6202c5ef8edf19fe3c7c4808e511c6e437485289c119822e744db89cb13ce38a471c8e1f1da631a485f866d0776347c57a9113219640d2680caf51c3636fc6968caf1d7e192c2c74e3d927223e445888831e36431c72289090c2e3f1c4538d03120a38ec7178e470cf63f0c76c8c5d10ea222c4518f1f120238f470e90dd214a2f7c76f8de51cae393c7258b9d138238a47188e1f1da62ffc5518acd0c1e2afc30c9043084a43a46df8e1b15ea2d9c00c8cc917f22cdc68085d52059) (ReplayFast.packedGroup 6 0x29547d08bb92022318c6ef8d1f136a3c7c72b8af5139624047268e4f13ce39247219031173a300269bccfd089219ec69b8ed11d9e10f43398d3d051e1b843438e0f209643ac33e854d185934de67e843d0ce634f482590eb0cfa2fee2ea854d210e30b45fd4b0799fa19c42488b071c1e3e8a583cce719fa111c702848b089219c45838ed10afa37ec3368d3705820a9c3438e59051e19ec6ec8515213e3adc66385e10bca191c80b4d3799fa11243388b071da215f42c0848b092234dc7078ea0960f32ec5838ce719fa111c70283a10916124421e8673089219c433d84ed1f020b3415682c1054e1a1c6078f8f0cfa00dc6498c9d1f5619b45aa8f6b213e3e7631a8ef29f1f17542a686571f1e36427c0cb071a7a33f421e86731ffe19f401b90ea9927339c00c804b192635ec5928f80a1d743ac0924b0799ce33f41d0848b092210f433984491d9e185c30c840d080a39646078b06993b32747ce4e63954633f421e89131a7a22c444186710ce63c6c8638e451212342c22387d71f863b644058c5b10ea222c4548d03120a335471a8e4718be38e470f89c11da619ec2768b2b0cda38142ea854d2172128c7318d91179a3b6c5ee8f9318223b7c67f8f1f120239446608b9d087a244c44186710ce63c6c86384470fae3f0c76c8c5b10ea222c4548d03120a335485c8bcd17ba3e4c6088edf19fe3c7c4808e511c6e43744db8e451212342c71a8e47214a2b343368e0508922afc6dd8cfb185a078c0f0909b0d0e36fc5308fe121ee2e0470d8bfd21c62bd454c85f11c163ba2583c67b09da33f42238671165619b469e8e05087a19cc70a8e0f1d623abc8258c0d1cc62c1c012812504ae364433e854d21722df460584a31b2a2f345d78b611cee44045ee4d379d9e0a3c67d8dd90dc234da5d8c67b213e415272ccce703ca2e3a775c28f1bb2434a774cee91ad933ee7d18c2d051e41fe37086869a6f190c6635055a0aa367e33d84ed0b5a3a4c5e18e7496fb19b460c867b0a9a128c6058b7d1b3e39dc3438bdd058e440616e91010b1d33f669e8cfd1a6e41fc60b867101ba32ec33d904b1f0604940388cfb05563ffc33e90eb08ea19ca67dcb3d19f533f669b8cfd19ce41fc69e8e05030e108420d8ec11a3632ec33d904b1f0601c47758e589a6f34dc0268d37176219c47b6907f1f0e3a8416782c117423b0269bd07f1c0a106c68d8e0f1a6e0b2416786870c6a325a69bd07f1a7a2ec4702841b1a36383c2108ec1197619ec82581250556114464b4f83a16e3aba5d8c671074e41fc69e8bb10cda3e0c33d8d3701ba38247b6904b1b7a3a8269bc67b1c0a34dc210841b07ee346c640904b1b7b0aac0924bb18ce20e9c6fd80df00320a247574c819aae19ec276909f204e42645ee90950b5a3a4a7c1cf83190232ea84cc34f1ed5409e2c090271a7d425684a84b519ad42566c390950c76426264ec04f041234ea63ec3f107761092851c0371efe428a6c1ced1043a421a851cdb121453e767ce8d83008e354a83fc60f1d9e41fc3388c7d047e305c0f28c9c98fb183c83f8671110633f46738abf0c32185c7678d3d116219ec4e08e05030e08844b78c7d176235cc760904114c20fb43438dbf08f23bac339891305823c6c5518acd218e386c7228c5f1b7a1f5c7e18ed918ba21d444588a91a06242c6858e391c3e3bfc7688515051e334411a823b17fe3f1c57a88a31e3e241c66a8e351c8e3b4c671840907ee11442298c3b11f2429c85c89391ab2240433e89ef1c3a39447bd8f2899c719c46738afd19c53bfe83f8ce70cf6061c82086731b7a3f0c3eb8d731b7e183c55f868705822b3470d8aa30ce23c6c7608eeb08f231f41f6822114c22ec44b78e0509da27044418cfd0c32185c7678d3d116236848438d850b12202c33e89ef1dfe0a3c11d8bff1f8e2bd4674840907ee114c22788f9214e335c49c87f11ffa2bca674c6710ce6244c30b860f1d9e0a3c11d8bff15ea08d46688afd0cf613b4338866d19c62e6c7494eff9c0a0a2403980811dfe3abc72c8d1b084936f6307907f19ce061c6b98687208219cc7608eeb04423814276867119fa3b3c69e8dbd19d23c54678864b0cfa021405f80c100ea0fe4708828f19f6410c668823b1ab235540768ebf169a04ac849825f16962c446ba507f8c1e186430b8ecf0ce241fc85a868708f618d477990b303ca08fc6d48f831bf60a3c614866d1b4610941dd8d2ca167185c30c90b50d0e11ec31a8ef30ce241fc69e867b21663b446ff8dfb0cda2f047608e0505a20b3c821910b2096383c8128c2d19e23eca5e0c68720e215f45e08d890bc237f47028424a16719ec27686170c3242d4343847b0c6a3bcc3388d3d21663b0470282d1208636846c28589209633c47d98caea16719ec27686170c3242d4343847b0c6a3bcc338860f20fe3b3c8388e05084a42cc6fd866d077634b46d1828f19a23a4c75f8bc50b8e2f72859c6170c3242d4343847b0c6a3bcc702867120860e8414481e103ba3abc03e90b316aa40cc7c450b58ce2183c76790b51da242b411f86e1051d42b6307907f05922ec433890b51da237ec4b78abf0c2e3b3c69e867b0a2a381416382c10dc22a8c5308acd051e334411a823b17fe42b463d8ec1208235cc1f6847d08f219cc4898dbf1c362bd467183f907ee30ec7d48d3f01fe))) (q (ReplayFast.packedGroup 6 0x360c31a8d8f01ae2b345f184ed17ce42e4812880b1a0a3bac530847b080a2afc8148b55018625bc75e83e907da434c061896f0c32078464a8fe10ac63c148624b5599fa10144418671087a19cc78d84470fae3f0c76c8c5d10ea222c4e08d3d1162431c72288f91212317c4898d0b1c7234dc07080df0cda427c7e388a71a06241466a8e351c66228c78f89011ca238dc6028ed31d9e18646c18b55089218d46c7902519e2303c7d550d3851e37648698c730ac63c148624eeb8dae15e47754d0593de19f47b18c0f218e39144848c5f1a1638e44538d03120a335471a8e331f863b6462e88751116228c78f89011ca238dc6028ed3157e0b2413782c712de0a3c5518a6121ba078464a90a51fc2311c6578edf17d63e846608bd71a0a2ff47ac89b71dae279470d8e55205d360e67e843d0ce6111c2248c0f122634f445888830ce23c6c8638e4511f224246858d3701c2037c336909f1f8e229c681890519aa38d44518f1f1202394471b8c0517c62b347e18abf0fae1a1c6df82c904de2ffc1638e1b12de0a3c5518a611da2360c0f08af51b0a368433e89ef188e43dc678880b1dbe37c47bd8f59207234e40408d3a97c733f45f180370cfa17542748fff1c223b3c72c867a97c733f45f1867b19fa409c5f1cce7087a19cc338844703ca008c72c8f391a2e3b3c0788fff0cfa2f8c0fd8d551e89409e7028cfd087a34f43388673074234dc07080df0cda427c245849119ce346c22490271d9e10146cf8c0f0c6a42e433e8c9d1de241546168af1025141566788cfd087a19cc2248c0f0742339c7d58b54a04f427c6ab8d71204e41526cfccfd08922afc5668dbf1c3634f43388d3701c21a1c5ff8aa315ea0b1c530843d0ce609bc24a896f122622c44418f1b218e391447c89091a16111c3eb8fc31db20e844058c5b10ea222c4548d03120a335471a8e4718be38e470f8fc711463c7c4808e511c6e43744dd8c4907520e642488ce701be19b468d8ecf0c32303c1478ed103c2367c87b8c471dbe439464e8e630cf934de69e8d37160e412e338823f0cf6425c668904b1c0e2bf47078f83025e049433e866d1d7e00945a3854d0946427c6ca8f851ce62f3c5f68dc4960f2b3467e84490ce234dc551823f138219ec11d8235212e33445838d3d1162220c21e86731e36431c72288f91212317c4898d0b1c72111c3eb8fc31db22afc8258d431272317471788751c66222c4548d03120a335470e8c051da62cf47ff867d05120a0c5d88d2907d20fb42498f9b12de1a1c6df90dd058e386c8528a611afe31a457885cf02563f1c5ff8c7f11462bd478f89011ca2392c5ce89b7169a272c28d851513ce437c66b8d871fbe42f41fb847316e231141b8880b206a313487b804b03262fa25d8cd3719fa112413f8e0511f22c1c59e8fff13de19f469e8671046a08fc33d904b0476350c6ab89c11162220c21e86731e36431c722890918be244c6858e39127238bc71984470fae3f0c76c8c5d10ea222c4548d03120a335470e8c051da62b345518abf091a11f4244847b12de3e8c3438dbf21ba2bc42e782c71c3642940958fc717fe29844518af51e3e24047288e4b173a26dc4e58bb11b0e361431d851b1a7e40646a690111362271c5844bb199fa10f44898d3d1162220c33886731e36431c72288f91212342c69b8235047e19ec825823b1a8624e471784470fae3f0c76c8c5d10ea222c4548d03120a335470e8c05214a27044db89cb13ce317c71c8e331da631a41638a611f46173c7028aa30a7a152480c8bb1206214544e38bab202226c27cdcd570c6a3dcc64b854915e2173c2fb812b1de23e6c66b83f5195e400c5ee4cd78c923e6c66b4b4d9a7a19ec8258af10256173c5308d571ffe33f421e86731b0a15243249019169a3a4a6bfca6111f2220c3388f1b218e3f0c76c8c5d10ea222c4548d03120a335470e90dd1aae2704722890918be342c71c8e2f1c6630147698aa30cf63a8464b8ebf183215242a8880b1afe3c7c4808e511c962e7480c8bc30a2a15cc69f90df14aa0cf459b8c63003233225e1cbc30b11406633e86710cda00640258cc91cf2406459b4bc39d262f0c5cd8dfd1ae2335a5a6cc7f08e23e6c1fa909517b934a67078fa2967b33f4338823f1a7a10f411a867b209608ec6a190970c2e1864202827f1c1e3e0c0978b3d1fea3e8c5af8c7f1a521224239847100e22d3432290bd06ce0dcc6a94f05910619c478d90c71c8a242468589391c5e1f5c7e18ed918ba21d444588a91a06241466a8e1d180a19ec4518f1f120239447258c03214a27045ce89b71396279c62f8e391c663b4c63485510c8a335c405846f06da31325a6c23b212e3344163821f04361a1c31a90b91de22d340958f8515e22fb47824b099daa3dec7c28d59161230da606c1e31b0934de65d8d3d1a6e33f421e86730cf6385670a8eb12096303271fc2cd058238fa69bccbb1a6d3fde33884470046345c22481e5087a19cc7fb8b8e9acf07943388f450d6e02fc6b390589e8b008c58d8f45011534de5838cfd087a19cc69e8d371ffe19f401b90ea9a9b427c6a64e758bca39d2818d09f0a2a14f42b98bab14aa2ee48188f3098c71454336909f218e391447c890918be342c71c8e1f1c5e391c76988a91a06241466a8e1d21ba4294634853d0aa215cc66b8bab1016) (q (ReplayFast.packedGroup 6 0x34ac33e8d8d080211ba617cc2f181d35c687c81dd1ae13c6663f8f18a1df43e46018e829d2719c464790390106021c69e908f0ce236dc81c90a31b62008c33e812d0cf613a40b28521209a3a0a601ced103ba07848158ca0a12b34f4342847b05821a1a720c67f0ba63902698c0891a62022a6b8cd391d0542966b781650251426669e868500463ce414c903898ff3fac1b1808897f33764663511587d63af282fcc1f20bd34de13a8d36a13f3e9c77990430259323e11a823b191d3fd61018fc799e208346a2858a994f1a1c1f883f31a5a329a647cdb1191d306e60d83ef20e2109a6d2cc911b4938562f08dfc99fb3a140b3812e9a7b34f433f504b995e34fc2c450e78cda039c8734fff9a7a19fa64ec037182e39a464e4d61803235ec6b08dfa9a6f36c45c54d3d9a7a19c469b80dd1ffe412c67e8d371a7a19c406e843d0ce63ffc1338ff71c2a19ea7ffcd3d19fa34dc2098fff0cfa00dc33880dd009a3f1c11a823b05063fd40a14fc79a7a33f469b84131ffe19f401b867101ba10f487586729a6f33f4338843d1a7a34dc06b80df0cda3f1c11f8f850cf6427c88a8bf904a204a4160868708f618d463f8ef3080a42625fcce050ce234f469b80df0cda3f1c11f867b213e035c7c28bf9046a425c6688d1b214a3ffc84c8d71083a19f41fa90a317ba24e484a8c031d26145487750a59f8e33f413f8e051a7a19c411f867b222a34dc06f866d213e035c7c28bf901fa08d484b8cd1087a19cc20290a512722cec7bf910d15e22d0c5a2867d00c23e8c75f8c190a9a42e478883e9092230b42348bfb0d0e34fc16381791d363f7c74b85711ccd429667e84050c3219c47e3823f1a7a10f469b80d71f0a19ec06f866d213e300c31a8c7f217219f41298fce980733f421e89131a7a22c444186710ce63c6c8638e4511f2242468584491a6e035c7e38f85193e229c681890519aa38d422387d71f863b6462e88751116228c78f89011ca238dc602823f0cf6392c60190a51382317c71c8e331da62b3455180df01c22afc3438dbf1e860b2470d896f15ea2e744db89cb18d219f44f78ffb1ef6429c76a8b6f1f42375c6004c6999fa10f44898d3d1162220c33886731e36431c72288f91212342c2248d3701ae3f1c7c28c9f114e340c4828cd51c6a111c3eb8fc31db2317443a888b11463c7c4808e511c6e301411f867b1c96300c85289c10d0e0b244b78b9d136e272c4f38aa301c23d0c55f8acd1b7e386c57a82c714c2317c71c8e331da631a470280df0cda427c5fc909719a2346c2ea854d217242747888ebf07d212448438fdf1aee42f486f8fa11c32379472b8e4d1c86300487189e314a631dc6ee85711a12399c4d584bf18153f1e67e8fc7160619ec36f8ff6960719c469b80df0cda3f1c5819099213e346c70282c1083a1a1c23d8f9c960734f488a8cfd0ce2037c336909f087a101432382c105561a1c63f81289fb701dc8864c7f81ae038423d8c7f1de205647ed811716053f1e67e86711a7a34dc06f866d1a3622c4441843d0ce63c6c8638e4511f2242462f89131a1638e422387d71f863b642248acd1f8e19ec4e180231fee345c81c8ecf01ea03c464f8fff114e19f4681803721463554482893919aa31746b88e2f1c3a21d47198c0511163b4c4518f1f120239447258c031c0a09f420e8fe71ee633c473f8d669fcf19cc3438ffb14a63f9c15c80571aa13f1e5668cfd0ce234f469b80df0cda038468d88b1110610f43398f1b218e391447c890918be244c6858e39088e1f5c7e18ed90892427c7e388a71a06241466a8e351c662f8c0118ff71fa2345c81c8ecf01ea2fe47ff90990cfa428c49c8c5d1ae2387443a90a7180a222c4dc88a318923c7c4808e511c96300c702841d07ea2f747fd847b0c6a43bc6578d2d20053fee55f86871b7e0b1c1648e1b14c225bc5518ffa97c744543388d3701be19b484f84ed17c6346c6c18d712132355c23d863521de32bc28a85891c0a0b1c779841c9aaf270469e88b119fa220c338843d0ce63c6c8638e4511f2242462f89131a1638e469b80e101be19b484f8fc7114e340c4828cd51c6a38cc22387d71f863b6462e88751116228c78f89011ca238dc6028ed3222a360c84c8d1b1ae2429c7ff867d1aae2b342248abf0d0e36fc70d8e0505920b1c20e896f154629841fa90dd17ba2fdc6d890a318a22cda88ac4ed006e44526c1c9c11a7a22c467e88830ce210f43398f1b218e391447c890918be244c6858e391a6e038406f866d213e3f1c4538d03120a335471a8e33088e1f5c7e18ed918ba21d444588a31e3e24047288e37180a3b4c30c8ecf09da2f8c2248d8308f618d485c867d17ce192c6828c0d051e36dc6d18db1217634b2606ced11819341613782c7051e3b442c34be799fa220c338843d0ce63c6c22387d71f863b6462e88751116270469e88b1218e391447c890918be244c6858e391a6e038406f866d213e3f1c4538d03120a335471a8e3311463c7c4808e511c6e30147698ecf0c32360c31a90b90cfa11246c7902519e22f9c8518d6f21f236da5f3ccfd08923b3c4e08d3d1162220c338843d0ce63c6c8638e4511f2242462f89131a1638e469b80e101be19b484f8fc7114e340c4828cd51c6a38cc22387d71f863b6462e88751116228c78f89011ca238dc6028ed30c32) (ReplayFast.packedGroup 6 0x25bc49c8c4b087a244c69e86850cfe362c1f588b1088e1f5c3398fc31db231743388f1b18ea39144418875111622a4681890b1a1638bc7238c5f1a1a387c24891050cda425416086871ec62afc56790c5059a2984702908f192242647fb823f047608d457d89c11da6311c5a48b4b193e334c4eb8fcf025203744f680a90146375440587ef1a31311e62386709fef1adc69e8685192210f433984470d0e303c7fb867b2232020464a8299207144663388687051e36dc88c8da31fd617942f08dfd1dfa428264ac4ed087a19cc0f08c95181a02045eb856320722fac8458b4b219d426669e8685211e3244625843d0ce6111c33f8d8b220a19b433883eb212a381484c8289047608d48838afb847e19ec7f5810119a604940968f851dfa044c2008470a13334f4342908f1922312c21e86731b161244223867f220a19b433883eb212a0b0434382cd1c0a426433d8afb05322ccc81c8e83169e0a3c6db8da31a6e36c45fa8fa4969f13b47688c0d19420df46f48b4e9d073fac3438e831d0a01f477e828f1a360f0c6d18fa59f4a04b257dcd3d0d0a19fc8478c4b088e362c338843d0ce6426433d84ed181e324424891050cda0fac84a82c10d0e0b347028d3915f6300c1478f79011e37645f78061198e158c6578c45169f2dac74dc3f71d352bee69c84ed1a7a1a148478c911afa3a0c69d867d1b92307c57d8bef1f7e14ec8254c4b9a7a1a1433f8d8b220a19b433883ed07d20fac84a82c10d0e2afc56790c5059a381460b8ec11cd2202c6258cf1041a19f42748b4f0ce60fbc60d8f3307860eec7708cbb1a5a19ec7a785fd0b923c0c3128eb7184615f48338c34969f34f4342820d0cfa082c0fe8cf107320e9c33888b112de3d3479c867b169e07746078b17163a02ac68d8124969f19b43388f390cf6128c27489391ec6298469c8fb7169e2f5c0488ed121362fac833855d0b6216b472f8dbb20e223e48894c4ba12a3b0469e86850cfe362c882866d0ce20fac1608e05211e32446258673174a306c7998b77078604b41eb8fbc989734f48479095182e1a146c586711c0a312c82f8b1919060a6448990391e6601f47644c4b9a7a1a1433f8ec10582324462583a7182e4414336867107d63814144823f047608d433d8b2f220f34c414c8c479ab236c461a4b2f99a234f43428feb0202381c092867d1dfa419c1e1851b213d2c664b789391a7a1a1433f8d8b07d622c484a8ec1074e1f5c7e18ed918ba19c478d8c751c8a220c43a888b1152340c4858d0b1c5e391c62f8e311c3e423c734880b182e441416086871ec62afc56790c5059a2984607909913823b4c82f8b1919062cbc5998c47009a275c7428edf11f200dc48289ed220d417e69e908f212a3b041d38d8b182e1a1433f8671213219ec60782c11922312c73491050cda0fac3438e051a7235f482f8e830cfa372457d8bef03c232bc5fc828e95f734e47418fb71a562bec768846d1b1a419c68d83c30b5a3f4a6c5d0951a7a1a1433f82c10d0e0b347028c3d1d7a362c66f8e5919ce0e8433986710cf613b473a8c7f1c823d546fd8cf103fa08341058f4d0cfa30bc6b04dfb9a7a1a148478c91053a35c46fd8d310cda3fac1de8e151dfa08ec11a810121c13d5669e86850cfe13b416086871eaa32448478cf1041a2cac762867c9eab19fc7aa8f0107ea172c77a4c7f9a7a1a1416086870cfe425475e8c3d1cb219ec73a84ed0ce2337c33983a119ce362c1668e0518fe2c348478cf103fa08341058f4d0cfa35840ee8c0f04ee34c407f910c9ac319c469e86851a7235845eb8fb7204602443368beb2136307c251855d1b1a103472f4b0d9a7a1a1433f82c11c0a3244150829d053635c46fd8d310cda3fac6478e158d0e34f43428c0f051e34e470a902298ff25bc69e868505821a1c66f8673212a30f43388f1b1106431c75e83a11016362c3eb8fc31db2316c43a888b115243544588d031216317c4898d0b1c72387c33f8e590cf639d44e083a90732339c55f8acf218a0b3470289391c5e391c7698c7f211e33c40fe820d04163d3433e89ed161a07746078277162e3a1c698823b01562d7a586cf1b218e1f5c7e18ed918b621d444588a909da3d8c5308d391ac22f5c7db8c47012219b45f58ed121363b7c7f584a320ce2c342ae85b11cbe36ec2068413181637545bd8b1498ff425475e8c3d1cb227044b78d3d0d0a0b043438cdf0ce619c478d8883218e0e844058d8b0fae3f0c76c8c5b10ea222c45490d51162340c4858c5f1226342c71c8e1f127238bc7238ed30cfe19ec73a84ed19ce3d8c55f8acf218a0b345308e05054231fc66882891f4632d46fd8bc90cda37f458e8b43009e39f478c8d3a963b37ec3368b1d00be34c4810810120c531fe69e8685192239644e0896f0ce23c6c44190c70742202c3eb8fc31db2316c43a888b11524354681890b18be342c71c8e1f127238bc7238ed30cf6339c3438f63181e2d0c58c81e1009e35841478c7f1a7619b470acda31c2a3bf25a1cd3d0d0a32441d08ce71686379c599802f1d09379e69e8685192225bc3388f1b1106431c1d0880b0fae3f0c76c8c5b10ea222c45490d51a06242c68589391c5e391c6738c471dbe33fc78f890719aa2d0c5978b3313ae3a147418037009a27b46f34b438ce2339c69e86851cc234e40488d7d20be)))) (q (q (ReplayFast.packedGroup 6 0x307c338867b004619fc21e86731bd219bc1f58cbb1df2413c5b64d8b887a19cc13f8de90cde0b341d0867f209613b46c5908f1b42407c28a851b1bde349a825cde90cde0b0434383a10ce210f43398de91dc6412c06f80d701c219b46d18c030cfe0b34160829f20ae3b9488a8f52a0af3e1482b4f53992219bc14d8b4b0252307c7a98d071bfe38c26d1c67f0ce2412c84b8c91087a19cc77184ed058219ec0f28023051e3be47728da2980737a433781e31805368e75e85fb1b45412e6f4866f059a0a7c33f904b1a5e19f47eb866d068e358c60f8317024934be337854f09d234bc6bb858b0aba33ca825ccbb209619fc166829f1bd219bc771867b09da3f5c33e854f1be6307c6a4847b1d793f5e33f829f1dc600cc6a4847b1d79412e14f8de90cde19b41a3904b1fae3a2c60f8124a09737a433782cd0cfe152c29f8cbb0cf613b41b3904a996f37a433790f1074232dc80f854b0a7e153c342867d058219fc3438bb704b219c420880dd024a307c6b18bb9197619ea5dcc4ed06ce412a5dbccb7203e1a1416086870cfe37a433783a11dc60fac23d8ebca1e7146c6c24cb78ce2037465b90f3197237a433783a108223e32879c51b1d3732ec33d4cb78ce243c46f4866f0742161c84b8cb70cf6361433f4de99dc64252800cd3d200219ba5b5cb6b1f1a15145ec4b6b96d637a474d4e318b12158c6508cf31c613ffe6c2851b1f7d3a6e6228e9a9dc73b8c3388495059e061c16882c90d0a3ffc343901f0cde380c879867b176e3b3c7b950f38d0a19fc80f84ed1b0a35dc28d8f8c9dc712540f2867b059e1a1433f8c0d203f34f480f4bb7976e10f43394bb783ca08fc0118449088e0a3c0c38bb71a2d3eee8278fba98070e846898c911942300c19d829d1dc638c65b58de906ce3a6a827c319209d3fce3378bd90a7e3e32620cc410d094136274904c9bb711ec6ed4c6192723b6462d8c61114e340c4828cd51c3a437443a888b11463c7c4808e511c962e744db8ff31212342c7178e471c5238c470f89bb1892436c8718fcb21e535ce1638d730d0d2ede0a3808aa1e30b3416384130d0a34f4343866f0aa23d1a660ccc121e23b7a828c66f0aae4142759cc9f1d663e12829c6850aae414a803d0070ce63c6c3384b95972a2e643354f958d0a34f47ca866e9c4734f4711866ea1b726ec86d4f3b806619b41cd8f3a976b2ed45db8bb91f79425684a8d3b167233445788d3d0d0a3814160825904a2357c33f86870cfa3d9c1f483ed09d219c457e8ebf047e08d433685e50bc217ac33d8db11bfa3a4462390b70ce6307c6cd8efd221e35b4183839916b13a4684a8d3d0d0a0b043438d3b04a233446af867f0ce23e1423d8f6715fa19b457882590cfa13a475f85e50bc237f411f867b17da2f7474884a3046a36c42f583ed07d20aa47028feb1b1a34847398efd06262d44715812f1ade1a2c089839906de3b0420284729a7734ec84a8af11a7a1a1470282c10552095412c867f0d0e19f42748b8b0ce610f466f847f221e39a41f483ed07d60e6485f866d0ce219cc23f843d182e3ccc1f78c1b1d623abc65d8cfd07860eec7f48feb0cf6307c6cd8be11d52128c6518b531b012e2e69e8685212a096433e825104aa0aa436f8e051a7619c46ac8d171b162e2c1478d1b024243e46908d6e9a7742545788d3d0d0a34ec339843d08ea0fbc60b8ec11cd219c465f8e0505820aa412a825904a242fc7998c1b0cfe1a1c33e866d19763abc75883c3077619ec6d78ea71c4e2e8c6ec8bd5051e2c7c0ee807d1a5532fe21e8ecf04ce0abc65f4d3ba12a34f43428e050dbe0aa412a825904a219f43388d591a2e2e2c6c58d1b051e3484040825120722e2c03e81211a75362e338825504a234da84acd3d0d0a1b7c84a8d3d0d0a3814160867f0d0e362c1f5867118963a4c339843d207e443c60b8e691ae239941448235161e040459d80ab0111399669e8685212a3814160867f1b16312c3438e930ce640fc887843d182e39a46b8820b041a07f467891050cda19c41f58e65051e376457c8feb004619ec69c8b231d0e02ac0928129022e36c269cc67d0ce610f469e86851a722f5c811808f183e3bf402c8f4f1a360f0c75685c92039399633e84e9221e10f43388d3d0d0a3b440f281dd0cf634e481184a3183e39942fe90671f32306a6b8d1050cda19c41f586871a7a1a1484790a519220a7414d8c1f006e35c4647867d051e37646d18cc70bee17942f085771bfa3d3c6c6867b16362be2749cc4b1a7a1a1433f8d8b220a19b433883eb212a0b047028e9319ce305c7fb908f014e351c09281291da2038406b8117191a3e146db4ff799ce19c469e86850536323c7fb4e93989634f4342867f1b164414336867107d6425416082cd1c0a3a4c67881fd04163ce40ee8c0f1ef208fc1d38dc29e7334f43428f4d041608340fe8cf11e72111c24890371f6d3ce669c867d09d219c469e86851d8239a41d390231e723edc0488c1f0cf63b447a785fd20cd3a4e33886871a7a1a148478c91053a0a6c6478c0f207234e40118e930cf6446427690ef074235c2625cd3d0d0a19fc6c5867107d60b0434382cd1896111c21e84910ce631740fe820b1f8e351c7a6855d1da23de435b80a7011a4164092867b020234fc607902a9ef33de47db8d310156303c080812498bb) (q (ReplayFast.packedGroup 6 0x32ca7eac5630ce219cc31084410c5a147c28e85730af63f5433d8ca71796008c6118d169afb32dc33a83a719ce19cc23f86211b261104146828b1afa0224025866d1cda16bc2d585b30ce2345c6568d2d17ba3f946a08bd3179615dc2bf8d95164e3272736c28d19ce0e9c2208d7d0112012c336828708fe1884702862f0afa3adc64385e50ce237f47364d7d8c424244317851f0cf6008c338510f8ce6110465b867508fe39a469e8685009a443c67383a71afa19f4274828d18ae4214338510f8ce632dc8874b69996e19d469e82cd0d0932de1678685196e19fa5dec6870bca178432c865f177a2da26a2c4e91a8a19f412c8cdc9b27364c3398e0516ea19d460d8e9e96eb2dd4167868496eb364c33983ef1a7a19d433f8e05059e0b24343863516ea3d2c2418bb51d5e364430b8619198a3c9464d90611859326e57885d51f9e19f26c8cd3d0cea10746138c96a0c332147c3804f1edd3abe69e80c30ce932de65b8d3d0ce9364e339867f1b263abc1ec83e119c241846c88c9b16ee17846d34eaf9b2619fc68d867307de3abc69e86751c1e0b3c1648b770d0e3afc616863509062eec2a68b79194a36ac33e4e9f9d3e4252757ceaf059e1a12757c6851b2619fc68d90951c0e19c433e8eaf210b008c8428f069d5f0a2c7574d938cfe19cc68d8d930cea34f42748ce10d0a19f47968e069e97120c8144d45841a351260dce511835376e6ed86749f7b1a142a88ea09cdf34f433785511cdd35ce1688d729bb7412c6ed508d9ca24232771cee30d093dbe1b98f6ea12b425433a4d938ce619fc6c985f5059e2dde1f7868505921a1c24190290c6a17845bb8c970c2e3ef26c9cd1b0ce619fc16786851c1e0b2434386351b2630b2652c2c9059e1a1c3428483205218d41eb8fbc99c319d47288ce09c07032c7014cb78c1e0b243438cb70cde15441678f46996f38141648687196e3d6c0c08ca50c6a3d2c32b8c270b8e173c7078efb1a36403a7a5c6870c6a152429e8c851b923d2a65bcd3d01863a3a771c5c70c6e363a585c341161619ba87fc5c70b9e2f72796c3eb0cfd412e225904a9ca311248254e378c1e3e5282ed05d1c6d3d2e7a586869c6f307c18b81249f730b4434281851f6218f4337867f0aa2363c7ad86c90cde057c7dc4e1d9c3a38dc49c8e511e5a43fa825d04b159a1a14771896f196e23e44418671087a19cc78d90c71bd2202422387d71f863b6462d8875111622a486a89091c52244c6858e391c3e19bc55f83a1203e388c49c8fcb1c5e2f7c7238edf19fe31bc4828cd51c3a43744dd90db1892303433f8aa31ee61a1c6df8e1b1d7a3a846c38d791f2a173c31d88b10cfa27bc78f8f3d120239446608b9d136e32d47f88c29068e41ec679866d21ce023406f8bff1d5639e457a867b1382064c7fe8e6113623d646444ff19bd219bc65b843d0ce619c48258685203e0e847118c0d0cfe3dcc3438ebd1af23e5433e8f3d1d422bc475a8ff1083a346c0924ebd84de3b3c2078619051e0b1c84b8f629ee7412c342901f1bd219bc1d08ee308f63dcc31a8c2d1d7a103c30c8b6b0bee17fc2b18b950b213036606867e9c4719fc711843d0ce6412c342901f181a3344689868704de0a3c767845f1b0d344e23d8e22996b27344e59075136133467118cd10912412c3428671212e32d480f8de90cde0e846898d870cb6116c3438eb5058e3a32689d04b1c461a146f4866f203e0e84207845d1d69388e771843d0ce637a48258685203e19bc1d08e231a2609bc0bc90be981b412c342901f1bd219bc1d081e5181a19ea85fc6850cde42fc75a90511d9e11a46c350bf8ce2103c1a38ea10cda2bc41ee90bf01be2c3a828c6710ce63a2c60f83db221219b4828867d1efe38ac8759039051e038403b8f089a27412c3428ee31c46407c6f4866f074219c421e86731a263b3c2078e8b183e0f6c884866d20a219f47bf8e2b21d640e407080d701f634dc7ed90569a27412c3438685203e3dca825c6df20953d8e6bb8f8ca1e7152c8794ebd88f63af2825d04b05821a1a825d04b1bd219bc166867f07423d8c0f28d130cf641346c28da10cfa33c412c908e9ec73d8c6c5828e9ec70b347b18de90cde0e8433f8a6105823b8c4b78cb711f2220c338843d0ce63c6c8638809088e1f5c7e18ed918b621d444588a921aa242471489131a1638e470f8abf047e3acc84b867b1382228c637890519aa38d47238ed3191a24e47e5847b1c3a2f7c75e90dd1dbe0fac86d8de5116231b472b89011c9e39347258e43173a26dc87190c5159e368480f8def0a2a146c6924c8d8ce208fc33d82cd212e08d411d8cd11bd219bc1d0867f209610f43398ee3191a3bdc75e83eb188e04a471f8c1f19e237ca623c67f07d608d411d866f04a209646238e2b0cfa41ec60f8d0e9c7f19bc1d0812919b6307c80f8df29def122477b8cb51c7e33c480f8cda9b170b347b18de90cde0e8433f8a6105822afc13f8d8b19e20aa41568acf218a3e2c27690f31ffe35dc19d8c069f1732dc21e86730ce23c6c2238fc311061f5c48988f91bd220243378ee312de19ec0118f8b18522c0423d8ebd07d63b7477c81291162327c08b8c609b1710f4339827504fe412c3388d8b0cf6008c68b80ed1b5a413c80f908ea09f09fc6c5867b1f1630a46f4866f07423b8c745847b1d7a) (ReplayFast.packedGroup 6 0x31ae6198b8718d53ef67de8f34a1e743cc79a5053a0a63cd2702ce051fe543368668f349a7b34f476f4c599a7a316262dcd3d18b5315662a8f34a0f741ec79a50839c0a420a580cb011e69411670290449a43348479a506fa0de3cd27c6ce051f193a2e7028e8a9cd339a479a4db99b723cd2693ce051a4d341e7028d0699f333e479a4cf399e63cd275ace051d69332e6658f349d4738147515095863e3cd26edc53f1e692e362a78f349abb151479a504b8aa23cd27ecc3191e693d8e18b8f349d8f0d3479a4c33873a3cd284bc3a11e69368619d8f34a04b0d1c79a4c2786d23cd2860ce051d15380e7a38e031fdb3cd406f83470cd9380e79a8f47059e2c2c1a3866d1c063fb460f80330cfa19fc6f990c1184e3ec27f6cf351e8e2c2c70183470cda41ec1a6833b059e19fc79a86850aa23fb4812863d1f620e846d090bd212e30ca7dcce051f713d1e7028f350cfe0b3c34282d10aa23d1c30c82c90d0e18d47638f6319ce0e741d08fb91d1d3d8e7028f350d0e3ad47c68f6306ce3f627a3cf35059e1a142a88f4705921a1a650cca11e69407e79a8671203e19fc8258b0b1aba2e342128ddb073635ca6edcf351c0a376c342901f0c1e18647679095161640042a890971b423cdc83f828e971b3cd433f8ddb0d0a346c5c68bdb1d352e3679a904b073635ca80fcf351bb61a1480f867ea12b3cd46ed8685212a2e345858519188a39ba84acf351bb61a1480f867e9bb73cd416782c11bb61a1a7ddcfbb1e69380e79a81e31c0537ce79a8e050a9e13a46f94c2787423cd271bce370d0934f670288089e6b19bc702ce051e6a19c469e8687184e1a1416786750cfe394484a90850cfa083412c80371b6a381c8478ce11a36106c64886110c2632dc23d909e996f19c484a8cb71e6a309c34290850cfa36cc1068259211e2d2c01b8ce11ab2381c68d8db51c0a309414082cf0cea39448528d691cd1421684a828b196e19c46138685059e19d4728867f1c0a3cd469e84e9210a33c457e90390cda2cd41288c3d1e4632f48478c911dca427a678cc270d0a0b3c84a86750cfe19c42749085051a32dc1668cf11e9a2d94844808aa12b309c34282cf212930f6613868504a20a6c8474f359e6a19d469e868708f630f279acc27059e1a12844c6b721123b440464ce1984e1a140708255024934f661382c10d0930f633a8e510cea3cb461e4b658a4a2d92613cc271a7a19d40c08ce0984f34f433a80c31d1d338669e867519c2309c79a86871d9618d464b4ce1984e34f433a8ecf0c1e186430b82c9059e1a1c839867119c2363c5f2867d006e42a43398d931d1e32147c38f5b1cba05ac6e48f5f205211bc6578bd91bb2188c5e88cc51e4a3dbc5f681291642094c7c2828e9b2734f40618674a15334f433a80c31a7a19d41648687184e0b3c6708be50cfa363c33890731c0a18647478c851f0e39748548d9302b63ec421f90431b3142a669e86751d1e338461382c90d0e0b3c83986191b9232bc8544d999b3210fc33886871b263a940aa8fad04a6095c6d7807f1869338669e8675059218d43434e5d8cfe397433983f107e6338272ecd3d0cea3d6c33f82c90c2e186472e8ef29b9334f433a8f5b059e309c0b58e5d1b9232146c74ce18c2e186469e86751eb633848814f5f9ebe1a1a881d1030d0d309e69e8675184e030c7474c278cfe175c61386711a7a19d470780e10baa19f45788fcf059e0b242e78d4b1eb605ac72e8ef11f4e10142a48d86984f404c6134fcd9bb2365e2fa8d96984f19fc2ea867d184e190c30b86191a7a19d46a58af101863f343388e8f1c1e3f3c7ad816b01c23e9a613cd3d0cea3814613841b0cfe346c7074d4b9a9634f461386749a9734f433a80c31d1e19fc70286710baa19f42eb8d931a7a19cc5788d4b1d963f3c851866d02ae2fdc7d890ff087e31f2681cd0318de22c480a88a2a03f407c825839b1a7a2c2c7458f9517b619ec60f867120d234543368fed20ba3a827cad04b1f2a0b446754f95a03e412c3388d151f2a0d043388f2d073634f47458c1f20ba3e0c00c866c9f2b412c3388d151e5a3e54750867d15e23cec0924f378cde0e8479b8f209b433b4469e866f03ca078c6d0867a99c305cc0b78d92996f19fc65b86751a7a1a1467082c10d0d338665b86751a7a1a141608cb70ce6338465b86751d4e44143388f2d1d6e19cc220862108fe2da43088613221e158c6538dcb195e32a42ae8cab1cd234f43428d931c0a0a341458d450542369485285e1177a307c6118c651d1135166a28cdd041a351c33e8ce7210a022a753ccb70ce6110433a847f221e2da430986210ac619c43088ca71a7a1a1412c825104aa0a7c33e8ea71a8a42141458d169d6f18ac5b4510f96d218448878cb70cea19cc23f86211c0a110475b8d2d07e23c2c2124b69a21e32dc33a867308fe18845b48d3d0d0a38142208d7d211a3aec1438afd0cda40346638eb7190e3fd464885e50bf217ec6fe8cdb0c5e162c20f82590a3a2e9c1f98f490cf9403665b86750ce611fc6be908d08822bf4336910f0c4238142ae900d1a8217942f08d2d1bfa37b2806c441078616bc20f900d0c5d35063398cb70cea350469e86851b2611fc6d2855d05160a1c2208d7d1d7619c43108b691faa351c3178cdb2122180468e825904aa161c33e8fe90a8e))) (q (q (ReplayFast.packedGroup 5 0x3ec26aec6851aba2ecc6c75097a12e078c0444e519ca23ee27d8ce511f61425e06590969b2f0b2484b4b9985a2425a69fc2cf212d3cae83d8f2a9d9739447654ddb9bb634fa648cc911b1d31ae728868518d62e647d88c911b2e41aa84bc6751ca3394433f909720e21a1284bd04b0ce2425c70190f11976346c7f690f3084932ee65d8cb9212e380c7608d851942186482590971ec6349a6c2c4750ce532ee65d867b212e380c760904b1b0a0b1c23d86869c07380c3384ca1a0e23cd269fcd3f19413b4e76990711d952c2e58590449ec73d8c83886751c0619c2619cb0b18663e327b1c6851aba2b347b188b120ea27bc7e48dc118b62e245c190a7219a29846738e5120e643c480f9097157e23e479a8c550fae38a430b8fc317be316478d8c131152340c722890b120a38ec71c8d3512de3b348208cef1c3e36fc4898e1b19aa387471a8c05189219fc5518ee30bfe17dc44190070b162a6c69e8ba91cb62bd269ace030ce1339e33a8e030ce1433686682d10ce9433672882c70d0e11ec16890cc9ec73d8c6738d350cea39447964ddb97062e246ed90fa9da73b4c3424f639bb63d8c3368c271d6a2fcc33880191a9e35ec5c28c29164a07845eb4b85970a1a148098c54970b2e145c18b891c0a2fcc6138ddb1d6a19c47b1866d0032353c83a867d1cc207746ad8cf89ec740947b150738d0a183c79a4eb5961630cc75a4d35859e0b2469a90730d0d3ee633a8ce718663ee47474f639ec63a8a83ad075059e414c83ad0750cea35cc33f9097170a2e246658b831e2636e26b9d0710ce93a8e6138ea2a0eb0b34342867f0c7636e2769c60f1e69414e34282c90d0e19fc31990529e37222c44688811e3634f2650c4ed19412ece5d98eb498933124769907513713cd679a8d7305a219d26b9d0971ca235cc79acf350cea43c47288e69212e31ec7de86852096361c22884211d8e368485e85ff0cfd3cd6701867099df19d484b8c7a9e5730a48128fed1e5536e634285d51b71398602f8e611ab607841038ceea0e33944167909705823b3434350f39d82113c75a50f19ca2425c3388e031d8243c4160847b0d0d43c687890970cfe19c406e8cbb0cf643cc2768685209635dc8388d270c76361a878d09721e235ca648cc910c7a1a12838d07108263cd47968df5059234d4342868720963e5a796c6751e5a31ea79acf3508323d1a79ac41920e23cd433e867f0826102420b867520de19c471b90431a423e0c60f8df305863b343434f3588323cd4342860f1e8e41be83786749e6b104c838841908123b3c12c8f35059e19c483790430c1e04945808c411d9a1a1a79ac2cf0ce9) (ReplayFast.packedGroup 2 0x3b3c6cb86870cfe3b2c6ed8caf1f7e19ec635823f1e562f641478d5d0c663f32765c67d1d962c2c7ec9025171a3a2a765cecb1ca12c2e33e8ecb171a2c2c8418fbb15e232443428b8d1866186479a4b0b8cda2c2c84a8c1f22112c2e5c68b0b218230a483d90971aee13a433f5083a106341c6794c919922)) (q (ReplayFast.packedGroup 1 0x3b4269fcd3f17321a148258e511e6a18646cb86871e422e2669f8685209639445c48f350c322e1c6934ed19da23b4c69f8b990d0a412c7288f350c32) (ReplayFast.packedGroup 0 0x3388d3f1712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000182001000000000202010000000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000182001000000000202010000000000001101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000182001000000000202010000000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 112, 121, 129, 168, 181, 187, 188, 225, 256] 0x10000000200000000182001000000000202010000000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
