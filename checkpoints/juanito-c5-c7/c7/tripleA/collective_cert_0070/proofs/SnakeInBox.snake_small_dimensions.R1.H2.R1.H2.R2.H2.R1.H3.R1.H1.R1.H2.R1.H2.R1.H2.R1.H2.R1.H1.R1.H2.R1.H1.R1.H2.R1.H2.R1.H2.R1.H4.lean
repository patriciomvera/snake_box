import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x107169) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x12589a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x19224444885) (leaf 0x2b9))) (.fork (.fork (leaf 0xc214424811) (leaf 0x105e04406)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x102a03) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf05d9256)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc3d8023c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b62f26e)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x108175) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb85692d0)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x134838)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10218420821)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xfadee25c)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd1d9c244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x128649276)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 5 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 34 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x2023f47d8dd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdedb636a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb355f2bc)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10a60d418)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf55e3258)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xcad8e240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12163b272)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023e478881)) (.fork (leaf 0x1f21e43b875) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe9dcc252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xbdd742e6)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x114e2226a)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x14624c42883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xffdf825e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd5da4346)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12ce524a2)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x119802)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x108609264)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11221404805)) (.fork (leaf 0x1fa2043e875) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12c8a8)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xc758730c)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e635468)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbb56f238)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1358ba)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1021f430841) (leaf 0x154878))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd3da0246)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12a64d276)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 3 2 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21d432835) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe0dba372)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb5d642c6)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ce12266)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a624c29813)) (.fork (leaf 0xfe1dc3785f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xce595242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x124e42274)) (leaf 0x1e23bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x43)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xecdd23a2)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc0d7a2f2)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x117e2826c)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1d638c35863)) (.fork (leaf 0x3105209411822042804) (leaf 0x18c711620))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1035ff260)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd85a9350)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12fe5827a)) (leaf 0x1f23dc74879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xda1ac3182b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xdbdb024a)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4688c9)) (.fork (leaf 0x19626c4788b) (leaf 0x63e))) (.fork (.fork (leaf 0x104151) (leaf 0x106e0640a)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf15db256)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc4d82302)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x11d633270)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x144858))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba56d2d8)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110e1a268)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1021fc3c861) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e244)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12964b276)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 2 7 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1de1fc3784f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdfdb836e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4561234)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1338b6)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x15e23c1780f)) (.fork (leaf 0x1021fc3783f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf6de625a)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x121892)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12363f272)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x5a034)) (.fork (leaf 0x1f21e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12a824)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xbed7623a)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1368bc)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1021fc3085f)) (.fork (leaf 0x18a23442883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1015fb260)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd75a7248)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12de544a6)) (leaf 0x1111f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 4 2 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x110a1f)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12681c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb155b2b4)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10960b414)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1322240c809)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf45e1258)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x120890)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11fe38270)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023f47c8f1)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbc571238)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x113e2026a)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19231c24847)) (.fork (leaf 0x10e21441803) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfddf425e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd4da2342)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12be50278)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 3 4 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe25bd24e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11b886)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10de14266)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xc216410819)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf8dea3d2)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x122894)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x126645274)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x73)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeedd63aa)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc1d7c23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1378be)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a25446885)) (.fork (leaf 0x12e23c44887) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x104e02262)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xd95ab354)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xd219424829) (leaf 0x130e5a27a)) (leaf 0x1f23645c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0xf61b435863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xdb5af24a)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e4608b9)) (.fork (leaf 0x13222442809) (leaf 0x2bd))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x106605408)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1021f43d875) (leaf 0x14a864))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf0dda256)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc458123c)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11c63126e)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0xfe1e43b857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb956b2d4)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10fe18268)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x620b414825)) (.fork (leaf 0x1021fc3e861) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfb5ef25c)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd259d244)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x128e4a276)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdf5b736c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11a884)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10ae0e41a)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12223c0880f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12d82a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xcbd90240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12263d272)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x4e01c)) (.fork (leaf 0x1f22043c875) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeadce252)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11d88a)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11562326a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b634c2d853)) (.fork (leaf 0x14621441803) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x130830)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd65a5348)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12d6534a4)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 7 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xb0559232)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x108e0a412)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11e21c07807)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x14c868))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc8589310)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11f637270)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbbd70238)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11361f26a)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1021fc2083f)) (.fork (leaf 0x12621c42883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12f82e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd45a1340)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13c848)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 0 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 3 3 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ea1e43a835) (leaf 0x142854))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12789e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb6d662ca)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613266)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x13a2540e815)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf85e93d0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xcf597242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x125643274)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x64048)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeddd4254)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11e80c)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x118e2a26c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x158900))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x131832)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd8daa352)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13065927a)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 33 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xde1ac3182b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b46e8cd)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x10c151) (leaf 0x10760740c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x10a20c02803)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14b866))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xf1ddc3b6)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc6585308)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11de34466)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0xf21dc2b837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xe65c5250)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x11c888)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x111e1c268)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xfa1d41e835)) (.fork (leaf 0x1021fc30841) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfc5f125c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x123816)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x108a0f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb4d622c2)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10c611266)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3205c0a813)) (.fork (leaf 0x1fe2043f83f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf75e73cc)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xcd593242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a8c4)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5d03a)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xec5d1254)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xbfd7823a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x116e2626c)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca38c32863)) (.fork (leaf 0x12a22442805) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1025fd260)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd7da834e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13d8ca)) (leaf 0x1161f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 1 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1141fb)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xde5b524c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb255d2b8)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x109e0c416)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11e22c0780b)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf4de2258)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc9d8c240)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x139842)) (leaf 0x1e23b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x2023f4788c1)) (.fork (leaf 0xf21dc3a869) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe8dca252)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbcd722e2)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11462126a)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a32c2684b)) (.fork (leaf 0x14622c42883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfedf625e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd55a3344)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12c6514a0)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 5 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 16 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0xea1942a835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xb7d68236)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10e615266)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x151872))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12e8ac)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd0d9a244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13b846)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7c078)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12b8a6)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc2d7e23c)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11a62d26e)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822e450899)) (.fork (leaf 0x3185309611021c41006) (leaf 0x2b5))) (.fork (.fork (leaf 0xc214426811) (leaf 0x105603404)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd9dac356)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13165b27a)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0xde1b435863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdadae24a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x19226444885) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x106605262)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x104a07) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf05d93b0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc3d802fe)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11be3026e)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0xfe1e43b867) (leaf 0x145683286))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb8d6a2d2)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10f617268)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c628c31823)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfadee3da)) (leaf 0x3943a86d0ce19832c6104a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x128649490)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 2 4 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 21 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x11a804)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10ae0e264)) (leaf 0x3b03806c8d61a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x1fe2043f87b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf5de4258)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcb58f240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x121e3c272)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x42004)) (.fork (leaf 0x1021e43a869) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xea5cd252)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11d80a)) (leaf 0x1b22e44c895)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114e22442)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x12621441803) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1005f925e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd65a5246)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12d653278)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 7 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 92, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdcdb2362)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x119882)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x108e0a264)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x9a11406805)) (.fork (leaf 0xfa1d43685d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18220420821) (leaf 0xf35df258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc7d8830e)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11ee36270)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023fc7c8f1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbb56f2dc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x112e1e26a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1021e430841) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfcdf23e2)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd45a1246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12a64d498)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0xf21d42a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12781e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb65652c8)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10ce12422)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1322540c815)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x107145) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xced96242)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x124e42482)) (leaf 0x1e23bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xed5d3254)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc157b2f4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11862926c)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1021fc3e87b)) (.fork (leaf 0x3105209411821441004) (leaf 0x158880))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa248)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12fe584ae)) (leaf 0x1f23dc6c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdbdb035e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23a46c8c9)) (leaf 0x3285509a11822c4100a)) (.fork (.fork (leaf 0x107151) (leaf 0x107607262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf15db3b4)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc5d84306)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11de34270)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0xf21dc33837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe5dc4386)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11c808)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11161b268)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021fc3c841) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12964b494)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 69 [70, 65, 77, 85, 101, 5] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1de1fc3782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb45612c0)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10be10266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e23c2780f)) (.fork (leaf 0x1fe2043f86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf75e725a)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xccd92242)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13a844)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x5b036)) (.fork (leaf 0x1f21e43a859) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12a8a4)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbf57723a)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11662526c)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x14a25442883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x101dfc260)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd7da8248)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13d84a)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 1 2 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 8 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 36 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1121fb)) (.fork (leaf 0xda1942682d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12689c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb1d5c2b6)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x109e0c264)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd212414809)) (.fork (leaf 0x1fa1f43685d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf45e13c0)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc958b240)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11fe3846e)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x108177) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1298a2)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbc5712e0)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x113e2043e)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc216428849)) (.fork (leaf 0x12622c42883) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd55a3246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12c651278)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 0 4 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ea1f43a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb7567236)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10de14426)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14226410819)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd0599244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x126e46274)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12b826)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc257d23c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x119e2c26e)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x18e23c43883) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105603262)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xd9dac248)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x130e5a4b2)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 5 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0xda1ac3184b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af35c)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a2334648c5)) (.fork (leaf 0x19623c45883) (leaf 0x2bf))) (.fork (.fork (leaf 0x102151) (leaf 0x106e06262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1fa2043e87b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf0dda3b2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc4581300)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x138840)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0xfe1e43b837) (leaf 0x146685286))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe55c3250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xb9d6c2d6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x110619268)) (leaf 0x3b83f0700dd1b43506605c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021fc3e841) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xfb5ef3dc)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd259d338)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x128e4a492)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 2 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 27 4 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1de1fc37867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb3d60234)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xea15429815) (leaf 0x133836)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1fe2043f877) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12d8aa)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x121812)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x122e3e272)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x54028)) (.fork (leaf 0xf21d434859) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeb5cf252)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xbe57523a)) (leaf 0x1b22e450899)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x115623444)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1021f43085d)) (.fork (leaf 0x14a22442883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1308b0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x124898)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12de54278)) (leaf 0x3ec3f87b8f21cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 1 1 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 4 1 (by decide))⟩,(up h 76 [80, 92, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x10f1fb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb0d5a2b2)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10960b264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb21240c809)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf3de03be)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120810)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11f63746c)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc788c1)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe7dc838e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbbd702de)) (leaf 0x115197)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11361f43c)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xa213424845)) (.fork (leaf 0x14621c42883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12f8ae)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd4da2246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0xfa1d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe1dbc24e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11b806)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10d613424)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x13225c0c817)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf8dea25a)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122814)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x125e44274)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xee5d5254)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13783e)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231444885)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd95ab248)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1306594b0)) (leaf 0x1f23a46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdc5b1360)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023f4788ed)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1328b4)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3205404805)) (.fork (leaf 0x1021f43a86d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xf25dd3b8)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc6d8630a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11e635270)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ee1e43b837) (leaf 0x14968b288))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe6dc6250)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbad6e238)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13583a)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1021f43c841) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x123896)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x129e4c496)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 3 1 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0xfa1e43a835) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe0dba24c)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb55632c4)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10c611420)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3a06c0a813)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf7de825a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xcdd94242)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x124641274)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x60040)) (.fork (leaf 0xfe1f43d86b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xecdd2254)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc057923a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11762726c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x18a25442805) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd85a9248)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12f65727a)) (leaf 0x1181f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 1 4 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 4 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 29 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1161fb)) (.fork (leaf 0x1da1f43682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb2d5e2ba)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10a60d264)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1021fc3d877) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf4de23c2)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xca58d240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x120e3a272)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x2023e4788c1)) (.fork (leaf 0xf21dc3a859) (leaf 0x1468dc))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe95cb252)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xbd5732e4)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x114621440)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc21742884d)) (.fork (leaf 0x11621441803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xff5f725e)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12ce52278)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x143856))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb8569236)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10e615428)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1422741081d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xfa5ed25c)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xd159b244)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13b8c6)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x7e07c)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xefdd8256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc357f2fc)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11ae2e26e)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19222443885) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x105e04262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12581a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x13165b4b4)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2642760ceb31d813ade7598eb712fd3ace7598eb512d53ace7598ebd1d5e25544ab894b129a24f4494892311222492760cec11d6e3aec75f8eb11a3a285c68989f7142a28044ff897f132226844d889c713c227044e189b7137226bc4cf898f12fa25d44bb80fb0b122192689cebf1d663ad475b8ebb1a3a3ac46f38d131d7227144aa89df12d627e44bf89db132227044d089b09d7f3afc75889b29d7f3afc68e89a29d7f3aec75f89929d773adc75d89829d6f3adc75a896c9d6f3acc75b895a9d673af4759893e9d7b24dc74189389d733ae44f34ec19d823ac468e8ebf1d763ad475b89fb13fa279c6f389df1a2627144d989a31326260c4b689591d73252c44c894c9a27279c4db88b31371379e4f389cd116e273a760cec11d763afc7588d1d1d6a3acc4f189e5139a273c6f3896d1306264c4d189b3138a271c4db89b1134226444bf896b1a2624fc4aa80bd1295344e49b8d131271379e75b8eb312b2256c4a6893f1bce24e2760cec11d62347475f8ebb1d6a3adc7598eaf1392272c4db89b31346264c4c0898312ea25b44ac895b12962504007892312513aee75a8ebb12dd3ad64b18e8512c93b067588ec113693ac64d38e8f13513b0668e8ec1134934764cb8e8713313b0675f8ec113293afe75f8ebb130a261c4ba896f12c634744b24ec19d823afc4c44ec19d823ac44b94ec19d823ad44b04ec19d823ae44a44ec19d823af449a4ec19a0e34144904ebf9d623aec4b84eb19d6a3ac44af4eb59d723ad44a34eb99d7a3ae44994ebd9a0a340c48f4ebb9d623adc4ae4eb19d6a3ac44a24eb59d723ad44984eb99a06340448e4eb79d623acc4a14eb19d6a3ac44974eb59a0233fc48d4eb39d623abc4964eb199fe33f448c4eaf99fa33ec48b4eab9d563302756ccbf1d5721e465e4e9f9d3e2ea2754ce9f174d3a9e74f8ba49d4b3a7c5d14ea39d3e2e82750cb9f1d3f21c45ce4e9d801223c40054e9b801223bc0054e99801223b40054e97800a23940034e95800a238c0034e93800a23840034e918012230c0054e8f800a22c40034e8d800222ac0014e8b800222a40014e898002229c0014e87800222940014e85800222740014e83800222540014e8190f621cc4454e7f90f221c44444e7d90e621ec4434e7b90e221e44424e798f12002a73bc787001539d63c2800a9ce71e0c0054e718f02002a737c76d001539b63b5800a9cd71da40054e698ece002a733c765001539963b0800a9cc71d7c0054e618eba002a72fc75b001539763ac800a9cb7002c3ab80089cb3002c3aa80089caf002c3a980089cab002c3a880089ca7002c3a780089ca3002c3a680089c9f1cc40034e4d8e5e001a725c72d000d392639580069c8f1ca40034e458e4e001a721c70d000d390638580069c7f1c240034e3d8e0e001a71dc705000d38e638180069c6f1c040034e358dfe001a719c6fb000d38c637c80069c5f1bdc0034e2d8dea001a715c6f3000d38a637880069c4f1bbc0034e25800e1bb40024e23800e1bac0024e21800e1ba40024e1f800e1b9c0024e1d800e1b940024e1b800e1b8c0024e198dae000a70bc6d50005385636980029c2717d40014e118be6000a707c5c7001538362e2800a9c17170c0054e098b82002a703c5bf001538162de800a9c0716ec0054e018b56000a6ffc52d000d37f629580069bf714a40034df98a4e001a6fbc525000d37d629180069be714840034df18a3e001a6f7c51d000d37b628480029bd7141c0014de989f6000a6f3c4f90005379620880089bc7103c0044de1881a00226efc40b0011377620480089bb7101c0044dd9880a00226ebc403001137561f880089ba70fbc0044dd187da00226e7c3eb001137361f480089b970f9c0044dc987ca00226e3c3e3001137161f080089b870f7c0044dc187ba00226dfc3db001136f600483d9001536ee00483d7001536e600483d5001536de00483d3001536d600483d1001536ce00483cf001536c61b480049b5f0d9c0024dad86ca00126d5c363000936a61b080049b4f0d7c0024da586ba00126d1c35b000936861ac80049b3f0cdc0024d9d866a00126cdc3330009366619880049b2f0cbc0024d95865a00126c9c32b0009364619480049b1f0c9c0024d8d864a00126c5c3230009362619080049b0f0c7c0024d85863a00126c1c31b000936060028319000d35fe0028317000d35f60028315000d35ee0028313000d35e60028311000d35de002830f000d35d617980009ae70bc40004d7185de00026b7c2ed000135b60ed80009ad707640004d6983ae00026b3c1d5000135960e980009ac707440004d61839e00026afc1cd0001357609d80089ab704e40044d59826e00226abc1350011355608d80009aa704640004d51822e00026a7c1150001353608980009a9704440004d49821e00026a3c10d0001351608580009a8701fc0024d4180fa001269fc07b000934f603c80049a7701dc0024d3980ea001269bc073000934d603780009a6701b40004d3180d60002697c00100d2000a696c00100ce000a695c00100ca000a694c00100c6000a693c00100c2000a692c00100be000a691c00100ba000a690c0430001347e02080009a3b00fc0004d1b807a000268cc03b0001345e01c80009a2b00840004d13803e0002688c01d0001343e00d80009a1b00640004d0b802e) (ReplayFast.packedGroup 6 0x21b40f3886aa0930e3c1cb8e7aa08f17942ea81e103913eee2628fbaa07340e47c88ffb9ff602ac067504581be038c73d504382c6055473f50418f2e1e74808c49d10fd3fee7fd80cd115a404281fc2790c9e21b281ec271050621bc81dc65710d540e604e808101a940de43e88530faa200a81ac87d10b2200a819c6950d3a3f62818c7110e3239f2817c86f0256096414a502d90ba1e5c417502b804a026c068502986da0e3c1e5502781d63e8473d502584a205147754eef90fe21d4431868d1b163bbc77082b3085a110268dc87705c2346c175502382b6058444050218c9a19ea80fc86b1ff2089c052815b1101407643184f711ee13ca80dc02b0102034280cc2e110ed405e3e389090f8940560b68e7ea027169c4325011811e39ea806d00d10fd403e43f8807201b1e2c41b500b85c621da803d007088e4026400887ca00f3d44227887ca00b041c43250039c9e39f2800c87d0e3e3f9a7ffc7fb10f93ff636e88769ff7033c44780d29ff308944354ff788da21f27fac24710d93b660a38ed89fe717e42fe8867028e07027f8c87705560b827f7c5f90d013fb643b82e311be0b9a7f5c8650b4a23e42d14fe98382072c6ab8ddd1cfd3f9e43e877d0ff53f9607f88649fc70b0c43a4fe190ca169447d85a69fbf093c133829c9fbb1ea43d18e809fb7088c4354fd98ade15dc4414fd7849e099c14c4fd58bf219d27e9c8630a261a142784fd184ce0a5a7e7c7ad0f4e3a027e6c86b05063f1a7e5c17f10cd3f2638f835710e93f1e110886a9f273e4c4334f778e7e3dda7dfcfbf18853ef67de8c909f8b3efc6224fc39f7e311a7e0cfbd19253efe61f8e9518813ef66468e9b191d3dbe2ec8f6e9de321f425e84bb1ea2373c7784fbb871e0dbc1e34f899f12315a7dccf8918b13ede7c48c5a9f6b319c1d18c689f673dcc7714fb190ce07847714faf8aea3e847ba8e951cf53eb6326867c9f5718fc4364fa9845221aa7d3c7450e8621fc1c488769f4b10bc4344f9d9d2a3e727d1c18110cd3e862bd80ef10d93e7e43785b10ce93e761cb83389f3711cc24e4f99858e21d27cbc34b068239ea7cac34f10e93e4e3bf81809f230d2419f8e7a9f1f21bc42a86550cf93bb6436886b0c063bb27c6c5b10ce93e2e0e582371dd53e266298e9718a93e1e21a88689e7f179479f4f8584d60a727c1c86f02620a527c0cdd71bc207227bfcdd91bc607226efc4b91bbe12f27bec3fd10cd3dee3ff887c9ce31f0c3e08e691ce23a027bcc863011a053c0084f778f4220ba7bac7350e7639f27b9c1e510cd3dc63e687390df93dbe2ea8e809b1334dc7b18d8907813d9674c87911ec93db66e98e7e9ed7144c3644f698e2e1c3c73e4f6786fe0dec4174f658d221d8a7b1c3c3078236646d08e7a9ec3219c1fd8f5f806a05f27aec50d0b4d3d6e1e388df07853d666f78e7c9eaf15443104f5584ca09e47744f5389ea218a7a8c7df08aa21aa7a7c02b011a03327a6c42f086a3d2e41b887e9e930df41e24f4783923d160c781971cfd3d0e01a88749e83015443b4f3f8bd2064c7408e9b1cfd3cf61a3833d1cf53cee43781290ce93ce6095812d1e6f19d44374f35887621a2799ccf91a113cc667b8d089daf3b5c60f4f2f9dae3072796ced718353cae76b8c189a27344c5714f299a262b82793cd1315bd3c966898adc9e47344c56d4f219a262b62760cec114f13b1e7638a649e3f3b1c5314f1d9d8e298278dcec714bd3c667638a5c9d873b0c51f4f179d8628f278acec314753c4e7618a389e233b0c51b4ebf9d7e28b2787cebf14553aee75d8a0e9e1b3aec5064eb79d6e2762785ceb713ad3b5676a89bc9e133b544dd4eb19d6226b2783ceb11355347668e899c9e0b34744cd4eb39d662632767cecf12f53c0e76789789d6b3ad44b44f019d6a259a75ecebd12793bfe75e893a9d5f3abc4954efd9d5e24a277dccfb12293be643d88149def21ec4094ef590f61f9a779c8730d853bc643c84589ddf21c41584eed90f207da775c20710d13ba633e886e9dcf00544314ee5844e21aa771c18510cd3b8643c887d0f9e10fa6c8c3c11b220f1276fc0ab01120d0c0694edd901620ca76dc7970f32051476cc1e103813b5e60a8e8d182d344e56a8e8b15ad3afe75d8a131d7e344a768c0ad015e21ac73d85531d2639f275dceb71d763b4275fcebb1d7e278275bced51d6e26fa75dceb71d76270a76ac9b713723b4e04588650a7e02444314ed193ba27cc4fa8de713ad3ade75b8eb1135d3ade75b8d1d133d3ade7598eb7131d3ace7678eb312f93b3e4ba89771d93015c432851500a6218a760cec71d82299a763ca591d22296a760cec11d7e3aec52a8a431d9a3b1c4fb89df13c227344e080bb136d3b1e7618ec11d663adc68e8ebb1d6229547668a57147e3b2c5158a111d8e25f44c78ec9133e26bc4e14ecd948a290c45d89e69d9729145218a19117e286a764ceb31d6e34747588a451486284450989ff140227cc4ee8ec712fa263c4cf89af137e26dc4dc80f70b062192763ca0113fe2914521897512ee03e42c288649d833b0c7608a409d8728cc7448a349d833b0475d8ebf145e28c450c8a1b1d8627044f08d1314223b164ff88bd1401344e68989f69d87286c50c89b7116a26e275fcebb1d7e271a75dcebb1d6226c275dcebb1a3a268275dceb71d76)) (q (ReplayFast.packedGroup 6 0x433a8f0c7cf1e6a21fa799ccf11e6633b46758f3119ea23d467950e580aa439282bc33b20ad44162e59104a21f443c433503b8a3240ea884c79722113dc67498f70a04b40944344fd79fae21ba76ecedd10fd477e7648058a3bb3df41ff4eef9b8a3bba8edc67d10dd476674b836aa3af3a3417a51d59d3a104a8e9c24b10d94746122886ca39f3a4409e51cd848221b28e5c64310d9472633d886ea38f19fc43751c58cf221ba8e1c67710dd470631d886ca37f18f443651bd858a21d28ddc5a510c946e60098862a36f060c43351b582fa219a8d9c61d10d546c63fe887ca35f200c43e51ad8c8221b28d5c62510d546a6311886aa34f187c43551a58b4221928d1c82f10fd3b86770887e9d0b3a1428551a18d9e21da8cfce8f0a5d3b4604f8ed0a33b3a6c3b7519b8d6a21d28ccce8309f9465e744811ca32b090c43651938d7621d28c8ce990ec5463e418887e9deb3d4477a4e879d0e01c28c6c29b10dd462e14c886ea3130a5443751878b4621928c2c59f10c9460e27b8862a3030404432517f820621928bec10510c945ee1728876a2f30bac43b517785d221da8bac01110c545ce743851aa2e31ae443a516f8d6621d28b6c6b710e945ae3588874a2d30bfc17d87c10ef221d279fc19f1e7d459e0f6860310d5459612b814f0381458e3bb9008a2c3027c04180d2a2bf1eac441515d8d9221da8adc08d005a03328acc09d015639ea8abce930df93a2e74581dc9d7b3af44a951559d7a254286ed0dd15d1454e86e8aeaa2a34374576514f96822d128a6cb41168d452e5a08b42a2932da45b6514796d22dba8a2cb6916d5436e86d8b7ca287436c5bf5141a1b62dea86cd0d91871435e86b8c60a1ab435464450d3a1a63262868d0d1194142a68548cc4a15742ac66650b1a162337a89fd0dd15dd44f686e8af0a2772d045a4513996822d2a89bcb41169944d65b48b70a2672da45b9513196d22dd2897d0db170144b686d8b82a257436461d5129a1b230f2893d0d718c5449686b8c64a24743546455121a1a6326a88fd0d11945447686e8af2a237436c5c25119a1623382763cec714ed445e8548cc6a22b42ac6674ec19d822a3a889c5dd0bae3a02888c3a3109d443e1f981630305364e6cf8d9301a53d462248f5110f9443621184271cfd442e3cc87951e82070a884c7990f2a3d040e05107809a3fa2882c68b0f261d8a881c4dd09ae220a880c035006e1ac287fc055083a070287cc867018243e287ed045048d43ee43380d521f3083c0c250f79e6a10bc3fd50f59f4a3cd43fd50f38f2e17e43e050f1810e0332877cd1f110143b60f08866a1d71f5c804503b90ca3b2428b903aa1cb3b2487490130e6e4392871c73f21c543a676480550b3d439e0498e7aa1cb37f473e50e38f2a20ea870c11f01a6354414e50df8f2a21da787c13107813afe2bc8faa9dfb11cc4364eaf9bea3eaa766c5730af239f2826c87706e64134761c2c905a2220275ac47109793b3e7be886703c205f2765c0e71cf53ae675c89ee9d833b04763cec71d963adc76a8eb11a3a3acc7678eb51d7a25444a58ec314a2290c78580c113993b2e7658ebb1d86294476689ee9d973b0c5298f1714a23b2c5134eb99d72379c78589f09d733ae475e89511d6a3b3c7598d1d1d623b546f389d29d7b3af47578efb1226244477e8923111a2492761cec31d7e3c3450089ff1e1e286445e8a1aa1bb2b947b98ae6a1b72de481e8b76a1b330d47498c36a1af435c4328c5f0706317286bcc5f1f4e317286acc851d32321a869cc971efa3252868cc9d1d3a327a858d0b110fe337423a8cdaa163336c66e90b1219f204443650b199ba11fc66d50a9a15221f47c38cc2a153330c85487cf10fd42ae85590b110f943363fe8e3f0d69432e2998e7c9b0b219408080ff115e3612864c77d0f9136161e083c51b2236146d58e7aa18f174444150c59ea21f5c25e50c382ce057444050c197561a1c5d650bf977a2efc3528699110542f6015817ca17702840528880a1731f747bd50b790fa21d473e8f690ffa38fc3594ffb80563fea829c5910b26414a85ac62110d542ce43b85130d0a1b32858ccc90892332a857cceb19dd42b60a28868a15733247a88ccaa1533cd466150a7a12a219a852c87f0e7e4152851c87d06a211b2850c24910d9427e6a18e7aa13b1f7443550818112420284dc86f09a60a5284cc15702a6220284bc867028a10dc84ad0430305424e0ac816b1cfd3ff617f8ffca123106473f508f90d23bac21c81eb1cf542360a281c8a1173a3c73e50898396228c0e4507380aa41ca843cf7d0f8d42161b883791cf5420e1a79081806a033283fc4f110c541f641c887e9efb1dfc7be887ca0f73ad4767505990ca013482c4f718d1e3dc283cc86903ce409283bcbab0d262eb283acbbd177e0ad415c8880a0e721dc764804d0d9a41c63428862a0df077c440506d83ce3baa82bc865068a415c73d8085020541ae833836f06ee412473d906986760f0a833c3c507820d14824505fa0be1f12832cd951ff1418e0428097209141864328fe50202025c822505f8606405c43a505d8a8a152c73e505b9d9201548295059812a3f9282bc33b068a411282ac83310fd414e3658876a0773f9404a8862a07f40fc81d5051886a10bc827c83510fd413643b82e511260baa825c64d0caa) (ReplayFast.packedGroup 6 0x29cc8688f191532436c7918efb1e3e29d45448a9f1d8e3b045468aa11a262adc89391e31f6e2acc8928b09160a3acc58f8b1b162e450c89c913b24224474897912d229247948a28ea71d462ee45db8bb5179a2f245e28be317be2f6c7908bfb17ee489a91dc3c711b60f12861c6db10ed485e42b8fdd0f89353e6a780d9242d487e43a871d10ea1a143be8503243d426684c90c31cfd48e67389008a45b23cc916523783c20a7291ac1631cfd48ce4368f3f235948c62a18e7ca45f0e7c1d28880a4532f3c5e591e9245148b682483c6a4571dc43e99008a4532f8c5ef8bf917ea489e8a99225a2a230a461391eb1a3a31e47844efd8c8e3bf2911c1871cfd4886432877d0f823ff436d8f411b0937466e88e7ea43f1b6c8b5521d9ee6219c7d9889b236d486e764915ca433412490bcf3d078d39d68d08e7522b948565ec8bf2a4272f645f74ea197622f02752cbb1178d45068a08ea4a237446c750514da2823a827dccfb922994846589914ca2973ee48a5520f9626452a7decfbd15f5437686e8afa9d673ef458050d3a1a62aaa8f7ca951555436e54a8ab09e0b29bc5404f1b9e362a1a78cca6f150d42a68548f189e233c4478c513da27a3c1486d911ba2363e267c48fb99f723ede7db8fbd9f7a3f067e090d3a1a644868908f1b9e36434685490d0a20b1de488250a99d7242a2816d02d10fd3af675e91eea2ab455475951eda2aa47b275bd1551d6d48368aa91eea27b455489e4f05a2aa3c1286dd15521b5446e8aa911a9f1345547c44fb9a2aa3ee27dbd1551f6d3ef68aa8fbc9f8345547e050d3a2aa434a890d15522413c6e8aa8f1aa1a3455486850a9a2aa42a283dd15520f5445e8aa91169d73455475c51f1a2aa47c2785d1551e15482e33087eea4131d2c3a452078e961c92902c74b0aad480e3da86c4a4031fac3f451ff9032205a8fec285061947ee1d680b8a3f310b420051f7885a0c2a8fac42d02e147ce24180f29d77120405b4eb79d6e3aea8f7ceb7141147c675b91f09e173c2c8f751ed9e1647b283dd07b1409445e88b8a049d673acc50251f1a0f6282a8f7d117141547b67598a0a9d733acc75c5119a23233a2758ceb119d13aae65a8eaa9e0732cc7555123a24632aa784cf09195544a68948f029dab3b5478151eba25231c276bcbff1dad3c865ff8f20a3d32ff479051e797a62f9a8f2cbd117cd44c65e98be89d3f3a7c5dd511da23a2eea89bd1372261450e89b91429f7f3efc8a151e3961a2c8a88fcb0b16453c5e5858b249a272aec68950d79576435a760cec115453c367868f169d773aec88f4efb9e1a447a83dd07b13d53ace75989eaa22f3acc88b4eff92463bfa780c9251dfd445649191149e0f249488a50d5a1aa32a2895d12b1e0d3c0e8958c729a3b44ac63650d9a1b231aa783d0d918dd3ace75989d29d6f3acc75b507b9d6641ea88cccd922313ac666b9118a16333548584eab99763aaa756ccb91d59448e63f91229e1331f48915129985a44a276acc2b22513b5e6098ed69e43304476b4f2f981e3cba8a9cc0d1e5d3cb66058f2ca2a330247964f2b980e3caa89fcc051e5544f689e8bc29e0b3c145d9513d9e0a2eba74fcb9b1d3d44765cc8e9e9d532e5c7545145972a3aa2753cb931d4d3a965c88ea49d472e3c75250dba1b63a8a750cb8b1d453c167828ea0a1b73c145c6513196ce44c28a1cb65226144ce5b19132a25f2d84899513596be44d2896cb5d2269451e5ad9146a2932d648a3511ba23645228a0cb5522913c167829140a2373c145ab5137967e44da7dfcb3d226d44e659d91389f8b2ce489c513b966e44ea7e1cb3522754536599914ca29f2cc48a64f899f12453a8a5cb2d229d3c16782914a9f132cbc782cf0516213ee658a8f059e0a2be27dbcf0515f9344e5688d12a1af2b4c6894f29959e3ca2893cacd1e513c9e5658f26a24b2b247934f25958e3c92791cac51e493ef67de8f22a1bb2b047914f059e0a43727decac31e0b3c145544fc1955a3c167828a92a1a72a5c782cf0514fd44865418f059e0a29b278dcf0514e13c7e5278f1e9e3b293478e50d1a1a23c6a78cca491e353c167828f18a1a33c145254f1794523c5a88fca271e2d3c565128f149e27288c78a50a9a1523c4a788ca1f1e253c167828f10a1532884782cf0514053ae67828a069d6f3adc75c4f0b9e163ae2782cf0513d1445e4f68f059e0a274283dcf0513a93af675e907aa2ab455483d4f3199e63cc2855ccf51e613bfe4888efea22b244c77f4eab9d564452756cead21553aae75591169d5b3ab48545123a246447a86ad0d521a1448e8919120a1ab43548695123a2463f0286ad0d51f79448e6419122a1ab320486a5129a2524492895d12b224d436686c90d6a25344a47db512ba2563ee286cd0d91f1144a68948c50a25744ac62750d9a1b23132894d1291f8544ae8958fc4a1b343647df5129986644a2895cc312255436661790d89d432e247505131a262446a899d133225944d689a912ea28f451c8a15149a292436a8a0d14116a645128a5cb2b2295344e689911c9e533ca489e4f279e4e44fa792cf2522a13c8e7919152a1bb437455f8f209e33291c78c4f11943a3c42759ceb31da93c167828f089d673acc7584f059e0a3c1a759ceb31a393c16782898b1e06253c7804eff9dfe3bec49350cf88fe))) (q (q (ReplayFast.packedGroup 6 0x10bc12c937326d621f4820938310fe3f249c09189053a40f487b87bd0702404492386809f93107c3cc887ea7034e047e4938384b24dc4433538184b221f4390871d10ea4dfc43b879510fe0e0480883c704b212bc14e537f85f60df41e0537d9a1a22027e4c42f10fd41063179188a6d709644339371098e21fa9bbca010afe27fa9bdd1bf1bfa46b29b9d373085e4dec12c9377053a4dcc9b588670f3621dc1c390411e6a3f247f392b310e93f2643e8fc9095e0f1a9bdd37726e6107c9b58867085e096414e81450392359c0e080450092022443e937b1f9243840668025070222041e38d711e1d4dee43e8f4321ed4de68b38eeaa6ef131c9b95375a6ea21b26c9c87d1b260d0c7fb53759ede46b29b9c25910ce21fc0a29108a6e305148845367a56a46a29b6d00912163dea9b5d36b26da10bc43e536d84b24db49b3862b1f0a21aa9b7c14124794db6263936aa1ff051487f536b90fe219c12c814522114da60a18eeaa6cf09648c488d523194d962708e80a6c7112c772531f87ee4c7a9b0c41b1fd14d7e6fd8f52a6bb063c0a181caa6b746146f89186a2cb01448b25359a21a12fa9abd19f1cf94d562218ff6a50f21b40fa9286a6a746747405351813639ea99cc4d3267136266c480cea5e70dd497953398e7e4ce443b534f85f222029a6c19721414d2e0d38abca6932efc46c8bbca68f2eac1578baca68b237c1e3534381063bac69f80d2a6833b348d2533f95ea459c57b532da41a28044ff857d26594cf6500857b13fd4cee5538f3f15494ce617d9334a66f319c63483ab075239ea99ad2ed07814cce4e680ad139d4cb64f391ed265a2732998c027014e033a997cbed11ba2faa996c9e723da48344e789ff1f423b42995c195008e0712994d11509c63bfa993cbab0d1a2eb2992c77923231a2c8c85323a37a235c7cc532197da2fac16b82cd11014c7e1f98e7ea61300d4984531d977e0adc5de531b89aa220a768c5511da14c6688a84e51dfd4c468229310a62f16747f253159b8e378473f53139fca22f40845311a00a22848bf530f8aa239f2986d04523294c2e02280e120094c261aa80cca60f0dcc1c28e7aa52f203494b5305995a3c0a981c6db25d54c065f682d517d54bfe8ac80d2a5fb1f5c8d452fb939a15444e752e9962e4ba297cce9122194bde43591591ff24bd62298e7aa5cf15f497352f386da39ea978c1e1006a46d47d883f907ea3fa44518f46a5df2c0c58d52ed9f4e1d0443292eb86fa21da7abcf5710d54ba68a791491d4548967528be117f6454c7508bdd17ee4892973d0270aea3a5473e52e589fe220a882ce9922094b8e3b892e18fb6402296fcfff120646ba85ec14b21794b763449156a5b7011c0258880a5b321fc96bc80b1e954b560578e7aa5a73dbc9608e80a5a3409c7fa52cf83d63baa966c2a120314b2e3e991aea56b174c95a52b7a41a3c4c78e8a73256d3b3e01280cf1a223b8a7a1c1450efa3d0c7674e0790c61a147038fd2a55b4ab443f52c9874e465a963cbed05a62faa905c65f24163bd2962cec900aa4692961c5350a7a39f2960c86d1d9a4b0473e515f89c2136c26a915f1d014b0630491caa57f138480e52bd94fa424c53d51eb97962f7c5fd9153185247ac7848c791a3a309c8a88bf517ee2fb45f58bdb05a62f1473d8bbf05762ef295dcc6718d20e4c1cd8e7aa57300d477d91b4a56f2a1478c8a7d1e22183c4e79154a56b173474052b3869e420276ccfeb230e218c7648ed8a56321f43879036a55f21dc8bd9019053e4a92956c80b209d4aae0f681e723814aa60f681e71f554a9e2879172a54b02940508ec322b14a8e657910d19594a8639b873d253d4a66437886703c24a648c488d523194a7e4328e7d1d9a14d4809529d81a64a5494dd00110e93d5e3038f56a53304c4437529784ce21b294ac0d3112e0352949d15904554a46046814f1dd54a3e270919ea51b3b344368e7d03ce15d47fa528b8afa15d473e4f7990c600b415180511ef14a2643681ef250f063c850527d8ada49f2942c2fb07914a0e8c688d523114a065d582a5175949fe5538199154949f62b88882a4f720343c68f4aa4f32194822917ea4ef21ac82e8e7d0c0246aa93ac64d209621b413c8ee4a4e717a42f28e80a4e30544434526fa07a12e2889caa722262a92936c86910d611e40f38eeb086e10e48218fa91dca49ae69b8d9f1cf549a61488f36a4cf2194932cecd2025498e4328ecd1fc149866578cad0856497e2148880a4bb252c01b894ca4a32fb45f592510d7e15042a38e7ca4a32fb45f592510d7a220a92dccaf1f9e32b292cca7d02ca29ea92bc0b3016239ea92acffd0f81494e50080e513fd49465f686c117d5493e7fc8dd51f51491e434842f248d49367028e032359381e7038f52a4973ff417d87c124931df443a4e0b9c1646ca923c87d10be21a42d88865070223f42dc8f35090a478c43a923b20c623f443e885f1e6a478c43a85b10b7221941c0886910ce121491d843910ca0e048bf8869028a41246a18eeaa0df3df40a290231f2646dc014906ea48b410c7e352438fae42d2920ceeb236e35647b6523f8d0a45aa913c775244d48f60f48eeaa44f1dec74050cb8a76432a759c14503813ede21b9042a3c721f438e8fe69df70fe41fa8e7ea1a332bc3d78cac9d7b448475e8f131e3a) (ReplayFast.packedGroup 6 0x508a7e9d3ab006a3f4c43a54478f2a511636d8f6aa8873da440254419c724022a1fd16d1c6e45aaa1ec4bb119e1302a1dc513230943069a390c110ed50e6433803502c60fd47d14f5f90ce05147af541ba8362192a13c14b284d50de7f48dc3038150d696d81c6a86750bc24690cf1e9550c67be846725bd50be9d68868a85b21bc32391c8a8573f6c7a891aea84b3d44a125429a5523baaa13ceeb005643eaa12d0cf107e508a7e7c6290d014be6260910525f23f3aa11d03d0979508632a91c8a83f01440e350bda17a219a7accaf522ce2bda988c86504a64c426cac0cd1b2a03529f4c86b03ce4fa2922d24510d546a68d48f59235536161a983511ffd488642d877d2441504639991a2a4433ff4879540190d221fc3cb94010b6223f42dc92210bf221fc432885b1dd20964266877d10ca216ca0890f310ee3ff498180551b0950765ea93491d41506e1299278a8330e8414084bca82f10f48245415873a2202910d4010b6223f42dc866724414f2e9e59085280e0f141c78f3ca34f21ac82e91a6a827466c483916ea443219443f885b23c2097c43293b5244213248f1541190b61df436d90f29c1721ac3eb8e0b24854bf697e886a9d5f37c4757540190ea0d3ca00540f9ede46fc8e5880d281b17fc740540ba21a1f12865cf2f1e12309ca04d1511e5a4cbc5f8505990ca097c82c540190ea16c447e85b9280221dc43493ad2811501618190f2a07721ac323905d23553b1643f87331d89502643f87a110d2219442d93b523463d2ca038e470e72433c181830105f243cc2fc87770ee2219c82f8e771d02502443682532076416443185c90be250147068e0f1c12432c8e8903d04ce3ba2865c0db01c20394837886b20ba469c3ee8e7d2196467aa04c8650baa50242e4886304be4162a04c5f104be40eaa03c3c911d20f02a02c8c90be1500e82e91b2a80321d42d888650b720df417d937f11d20f22921d24310d54ffe7478e7aa0c321941299060a7fb21b440591ac9fab217c7ea4f6b90ee1a147b553fb8f824c0c91253f99a7639ea767cecf10cd46a68d48e4323554fde1a780cea7eb07848c453f39baa374c25f4f97a2b23e5c06752d990a24b62894d3ab019d413605280ab013a028443b9307209a013c7f89158a74b219409293a4a3d347a45fc915318522fd48a88c2722522fc489f8c252256448c63d8fb521b1495e90691ed27e2495a813ca0113fe4cf4813886ca7e328047d089fea7df31dc9f6d0d519614eee4e6809f139d3c7678e93baa7d71c4438c8563274d4fa68ac8ff8a7cf0abc43152ef954e176c5524fd1849a3f4299fd12f22662d447e1933f25dd3c2661491291a3a3c229eed3dd177d4f962198e7aa7c714e473e53e183e23baa9edd3db27b23e449e453df9b1203329eec6a317794f6e1b6838f07894f6673d8f9106ea0f029ebd043250307a4772534190ca4b0c9a05347a68e4a044314f0998f23c229eaca7d256a29ea878c02b21e13e1e24c8f87209d4b2e3ba92caa5bf4b7c43e53d39dde40629e8cc791d5631dc86a53cf977e1a7c5de50c3883a430a9e6cd4322fd4f2e19e93c9872e0f0a9e3d04907854f161be8fe4a7874eb421791a2a783191c223886aa123105484853bf8a6e21929d9d1852766404a9ded03d05393c7e7ba91869bc3355c6f04d139efa11a47ff52b7a07a09ac8e452258dc20f029dbc1cb276e07029cac38f078d4cb67fe83c0a4bb49749965393a7264e549125229a7264e5491451eba72a4e4c8f55327a64e497495b4ebda64e4e5492e93931d7944ae9ca912aa27b4c9c92e913c9f134c9c92e8f889f8349749938fc0a2434c9c92e91209d833b0468950d79d82435a8aad25d22a947b692e91eca0f7497483d5117a4ba445a75cd25d1d713c2e92e8f0a9e37497478d4f19a64e3c62854d25d21513ade75b8f1ea41b49749064ed5a72a3b527dcd32724ba3ee2894d3952251448e9c991229e0b4c9c7824f09a7263c2286ad39321a934769ca8d1ca1b34e5486c50d3a4ba4c9c869514ba64e49748a5511ba4ba4c9c88d4fbda4ba4c9c7de53bba64e29ca9dcd32714e93b1e7638a8ca1bf0df486f93b4a76f37746ad8e7ea76b0e0c1c091a2a5d71b8436d92eb07814ece6fb8e491cf94ec6317916703ce412c43587d720ba42d29d7c7971f9207029d6d1e1086a21f29d5c03710cd4ea60e081c91a32359c44053a790ca3b348dd53a584b202248bf53a385f63ff48b553a190fa1dc43ec9034a73f10bc43f52a1a54221929cecf510fae12fa7b6c601239537866f08f6ca38321b48df88ff23814e6e76485190381488e0c59222a73311bc73f5379a6f221a29cbc13f029239fa909d32f24253c3639b8ec5901e41528b3c1f322ce21b2760cec715223b0275bd25d1d6e286c50c8ec51e194cbe600932f18054e56624835318954e4e6538fc919493b1e763932794d249c4535525da4ba219a786d20d1e194a06940932710e94e462a8919ea71f391c73e52d3a5a621b298bcec9262d4e368db889b1dc54cee93f933b10d94e0e9c181e110cd4e2e0f48e7ea70b07ac9c25389806a0d3c06b5257939a495c4e7538797560a9c5d650fda1fa21b268bcfe51a2e45fa9c2c09d1ff14e063238680a6d711ac7ff51f1a22a137c77f4f0b9e16379c8f8523d828648f29b9d00b11ae45ea9c1d38310fe)) (q (ReplayFast.packedGroup 6 0x3af69c390c1298a3af27accf59270e430489e4f899eb24e1c7c44fc1a70e3f02890d38722413c6e9c38f1aa1534e1c8544f11a70e3c4274fd0c11d3d3a868608ea09dab531476a4ea5a1823a927dccf59270e3ee2869d38721a5452e9c38f592295446e7ac938722354476860911c9f7b4e1c7ac8fbca1bb3d6486e50d7a1ae3d6488f4f179eb2435c78b55099eb22bfaa83d0c117695416a628c249d8f3b1c55b4eb79d6e2a2aa81cec7157154067ac8b02a9ff3d6458354fda1822edaa7dd0c1177153e6a628c26a9ef531461454f59d6e2a22a6ac02f1f4553865fd94e0a4a7280492994d4a9e750047ea54f19ee648746df91b4a99f037ca6754ef828e46d2873c08321cd52ae2e585c91d013dde7bb887e9e1353145e78bcb17ca2fe48a98ed71e1248a46139311295553b60a28f46a9d7111c77254e983ce539e43480891dd553961499382a3e3435c75b8ec721824e1c7ac8ab7224e2c1c58f920d1e263c745458a9d156644945818b1b227244bc8a28bb9150a2a645578f2315fe2c5c89d912d1d4e2edc9a4911f22863a7c8f3886322aa3c4478291ef21ba48448a48ea3176a2f2c5ef8bfb1dae432c5ed8bc51d4a42fc8a691f11f11538e5e294e197b6432ea6290caa9bf0d341a9916ea0ef3ff47d383c09d8321bc0f0918ca1972fdc865534790da07c443680df1fe9419e4328519234941a6834908520cd41a61cb90689d9723ac2614d419d72455477f8a0113fe409c6a08ecb10c94c8e9918874a1af3b1c86b934710da3b049778abca68f3b1c93f90d69d8f3adc5488ec69eb33d6443450c1a18221d49a3907710ed435e55b90d6a9bb1314824923aa2c721f442c87cb22c54086810886ea9b700dc8da4f9b90fe13147cd54d985ee0bf44404eb79d6e4e1e5228d4f148541de83b938710c54c7698e907501b239eaa6bce951d993c1e1c08108a89721b432c944aa0ab21fc40690549e033c040068f06a9ab160443654d3a4fe2aba9a4cbcf17c62f945ea93491791534658d8fc2a7df347486c8c7927dd533e07190491cf6111425e50f390ba43caa66c6db0f2a1f02a65d17b1bca071a9f3c68d27cd532682484c0a98f21fc39e87d1234553166118ffd18414f5e1fb886b27ae4c7a8e3c629238d530e7a887d71fed53066c79159019d52fe1b6838f079952f696d917aa6d307bc9b454bb84ae219ca5681e1028a36fc9c654518a265142a01cda92021386e43587dd1c42386c3169402a91721f4315948aa97321ac8ac9244a82700d49d59412a93b21948c2949d1fc139ce8d18e73209d52de43791c9285a193c77254b590fe413c4868f4aa4f749ec43f52b3824e4aca718d1851c624eca6dfcdcd038236fc7f454b38db648941bd8876a9631df443a803510cd52be7b985f9231152b643381e11ebd52ae5e2915117c22fd2a54cfa71ffa501a7d7cfe1230a03ac7d7526b819a49ac06754a786a61c7443a84d106f65232875c85321d5529643692e72329528e4358fa9119e3f6aa50c33f28b534ee69d8ff4a93f11c41b790109cf339e48e5515b869e456aa4ec73b1d99526e6a781311e6d52666aa93a8a7374e6c43b5497a1423fd46f093f909854db69b6887ca92b3f243ca9010a9273e9c39f9010a923459443b53f99b5636649fc52699a9e3dcc934548f90ce410c9c6548d85f60f02a27cf91289e034aa2dc4c5072e0f1aa27d159289e516aa45c87d0fae21547bd50f186a243c2a44c02b0199521ea4293a89d3b3a74849548585123dcc81e8ee8a1031c3c38a8713210221d2a41cd4f051647229dfcec900aa4efc8c254818c561f748d8530f86a6049c1e04e41815a3904987886aa827504c43a547f9a3222029e4d47b10d551f6093947d210a0cfc9e4547d878a0f041a49048a8f351e41e0547b9f46083c06a54799ec60f0c0678da102ea39ec6cb8fdaa8ef16c4340547590fa0fec7fb5473806a0342a38c77d28a54bb643f87971e954dce43b8ddd1bca4dcaa29cfc928a54fd69fa886e9f4f3e9c9768864a8df1cdc9d34e9d9d3a4ad2a35cec928d54d9e9b3886aa8db3dcc0f08f36a8d73e9c07e91849b6342846d891d2a8d337548db531197ae4d245ea5465a8ca21b2983cf730bf2219c02a8eb2a6eb21b472b880d26e941864329061260e0e1404293109d7f21b44078ebea8cf3dcc8db5465901619347d554639c32220aa30c391071a2202a2fc8670a06141443a83fb236941c601a907110e951767b9939b0a26053c431507fa0fe024c04191591f22033a83fc0cd01aa02747c85071a75600ac838907ea8b739ec8ac80af24854bf60b5816325f951660159457a0e24402a2ac77d0f81514e86187c0a8a3107443b544f813e490a6cac0d51b2a4fe29dcc02b10cd3aae4328fa7274d4e6625c84bb08a24e6286ad0d51d553b1e7638aa09d6f3adc9dc4ed1939a273c9998ed110d54bb6976838b10fd353e09488650b6a04cc43752f1a5e2219a866c70f219949b623b926ca7d7159c9f55343a68621a293ac65524e94ae695c88669a8b35146a74fd380563f4a96cd2d910fd3f467e8886e9a27132c7c24fd59faa21ba786cf0d10fd4dbe9b78868a1ff098c87f523da47a21a2948d29110d149567e49254a2171e5c88551e1a3c2344a9c6d38d10cd4c6698c8862a89b1e548d1544b90163eaaa0ecbdb17ba50745eb54498c9a) (ReplayFast.packedGroup 6 0x53ce26694f2ab3321f4abe862f098a21fc434885b275a478a8c8c77b232155ae43e862b2ad539b68d78e6d233536568bd8109203236bc77782ab00563652a72d16720964ff2abec4c510fe55f42fc886910ce3b4c43e885b275a40b47d3859b1e834acc09388751fca47cc7a0557d90d237c4433814529ce459c769907910da4eb4262887f10fa216cabe904b28ca202ca8f858d1e96413c43b8fc929ca3e9c02a93071fca3c566a791c4aafb3b4c4338df110fa131443f885b10d24eb40a294e726de55f47b9958126e2218c8d194331f4e166cacbc867028a4acc09388e910ea43ec7f2877d00aa21dc36d87c9247e0d4c06982130416083c25b91b71b824432abec4c519c6334443e887f10b642ac8578eb11da6219c6f89079169e2c3c86b8a9124b253d454e9503157a449ca7f8b1f228621a49d6814529ce21b4abe8b291f8a44bc74f8cb703d64ccc4f391ed2566049c86f84cd10ea2f54ab38b870efa47cc8a28877180653ec02a91e71fca04242cd9597267a468c8278e7322aa3f243c793712216203c3188f1503be078c68f8aa7270e2acc5429125153254045578b1b1e463f0ca84912d162e3a9c8a794fd22924d24751950717962f7c5fd915329ee31d4acc914d241e43748f78f052152413443185351ed25672826c1271e9e0ef4826559d90ee049c76992c327423a0498c84ef09da4e8c82655999f6a54e4781913d24c24b1c050959b9f22034aabec87d0c560854323957d253937c66f8856510d2566c262886b285e21f4315887f10b65662acdc87d098a21fc42d886b0c5637c426685611e6d554e02a9552ab333dcc96f8fe71efa3d7c43a51f38efa5332802c1cb046e04226f8c87d10d618ac262887f10b621a44338ed31be2097ca1792b3024e21d447490010efa4a7406694cd1a1621dc1be83c924964dc40ef88c500aa442c0848d1f1a9a53627c5cf8b200937c67b9886910fa21ac31584c510fe216c9d68df10fae4db480488751efa3d7a99fc23d22fe501c1188ffd096e44348644df38bf2097c7b981c9260e070411b88771d9245fc36d86851f4e45726f8c4c519c6334443e887f10b642ac8578eb110d217e412f88671da605147758f732af256049d68abd10d618ac7a591a32866391c7d3859b1be240fc323928910da4acc09388e910ea45fc9b69001046e3d44a5481c9096e43246e1910c9be3166c50d8e331f4e219c434957904be3b4ca1981451dd6459c9d68cb713ce2c9c435887d161e435c548957d23523f9468b917f253a012402a8d431a9a31d443b8c01099a4acc4748fb5170e21d45ea936d1fce400436d8f510c363da476794072192273c6f88df324c247b450091151e063c4c89093871d6e3c6c54e8a992a062ad4893912529fe540458f8b1b1f8a3f0c89b933f223a4514a7d91e72a2a2fac6d78d6f060a2204184842b23e612dc11880f0ab2f16548e2559582e650aa8f5d53d23d639faac9cd99016956468868f51096d563e91f8862a0df41bc3e0558d8c5650b2ac5c197257148fe01a93ab296248fc43a5521aa423c1282dce4b20b5562643084c910f9561e5579585aa462c5aac1c04d1fe55606026957ea69b11dc9a6557f90ce051c01594ef1b7e3b8aa77c867005653baabecd4f024a47227e5c8671f9623147d1557b8836105c821557190ea45bcab89192aaf3097c9b855779efa1f22abac0c11dc554bea978c76aae754b486c4e8b83be056c0c68e8aaae323dc9f39174aadf38fc42751ff8cb63bdc8ff865caadb3f1c4658fdaaa8f31e489f954721a955ae3eb936caad321bc12e9188a09b00ac82680d4aacf009405280d4aacb36ac84f556383d6528aab0c3712729557e84c91b6aabb049c1d08099210a0f1aaadd14d2ab354449075557a67a4552a2bd48928ae03328a8d15129f155567888f04aaa7353c1be8fe4aaa3203480654f3a9e621baaa7c809209d54f660188771b7a4c04951953caa9b41241e54fad9f5a21baaa5caa703262a92877c87708360ab480c4d459a8a43baa65c877082e532a7d6c8511f5955261569174aa8f31dca8290d8aa7747bc75190dd2a0e483c5e5914d2a7555168a68f012295550e6d78beaa5d34ba4a8355418136035a98ecce71e6534865e78be317962f7c5fd8f211e12432c5f58bdb1a424c745e253d19a3a43649e8553f97964e4aa9ecf091e0554ee5f295399d4a2f84860953597f654d2780cf0110c554de13f8880aa6b3b5c8655253a4a639f2a99ce991cfd54c66ab8d59214154be86c8bf12a5b44fca82552b9d4e53f2a94caa724e62a92a71c87517aa42fc5ef94e2aa4f0e84a0a5525904218c477454e190de21fc42d94011e6d4e4e9c98ea526222f84a704ee790ce3b9c43155239e465422a8bcea71d4653f4a8b5521a2aa3c42a8fc87f10a2202ca5a551d888e3fda6a2c0dd1a89546e8a495199d46541a773c0231dc6343c7735517aa0e3c22a8ad0db1e46542458b914f226a3a9ca7e8f092a0e3a8ca89d149228e2d3c907927f2a2347bc86e550f809a0702a86cf7d0f81542e43e834d28e9447e43f880f0e66463a89ecea517c243045fa940917e253e489f8d1d2a0a31e486c8c771e3947a672f8e65287d3c7665b90d4a83b32bc78150c1a18250729c3d3871e395316a6291e8a7274304a629392a453531491451eba98a47aa993d387264d)))) (q (q (q (ReplayFast.packedGroup 6 0x16c4a36937123461cfc43b81272b95418683091dd0bf23dcc474927710d618a4ac4942f23c621d44348867028a097c04481271ebe48749c4902526d23e2c7be83f507f23bec68881f1008a012480494ed08f63e047a88ddb096e09f413d8231110245f417c91d71b3a4212830d5c50ad24182adaccad095256d2830d58923ba133493b886b0c523cdaae2d1dd24ee21ac3149589285e478c43a88691ffe3df4ae28f731ebd57168ee927710d618a426695891f1a56248ee927710d6219c43e8629285e478c7bd8fff1efa3d443bb88e910ea21a412f95c51a9e418443b879501120d3c2ad94b126d24e247e5902522ce3e6474e91ab207e437cad783c9096e443482f4f99887a37147f18f990776367493c506184be01541be90611afa415aaa9c6472b415716266927723ba21ac31495891e6d574e43f88092ba549de2649276a46b21a443681e704ee3b9491a843108f6410a91ac86910da4a240f390a11dca10c40cb9234aba71ccc83e527790d2097c433814524ee21b40f394e6a4ef49dcae98874a4ef21f48ee862f285e56248f155d3898a21a443381452ba63dcc8ee938d10fa49dc0aa88e90bf257146da92b8ab8b21a40a2825f2086539c10882092b89575612f957b260d49de43f91dd0c5e1334a17886904be5624a8f9021101621dca008f4b00aa49daae9c8690112574a7b8c71b1ee1574e8ee887d0c5e5624a1795d32baa478c5eb8875161e2a44433925929ea2a74a8184c528022af489394ff163e32dc7da85b1143631d46a78ce319a242ac8578eb110d2051443f84cd170e435c12f923d20f2554c4368b4f21be568479d88772286191c3ca927b296a447459491a32a4a18cc7e28aa7140244bc559920d228a449478994fb2a024e1c8f38b1b150a3f0c54c912d155e3a9c79194fd2a122f3c58b914f2b4a0d1421e940729524a8c82f87c11e06399c3bb8e812a764c646f355a5a3ba21f43179589285e574caea91e317ae13345c3886720f22d3c5878a9124b253d454e9503098a500455e912729fe2c7c436887f2b42191c5948fc5225e4514a7d886904be16c4aa988770f2a468ca5a9525154e2acc892950116363f0c8968ea729fa2f3c5f18a1b0c6628049068f13270e2a1454c8aaf1e46542458b914f22923a8ca838bcb17be2fecad294f721ae450c88e91e70e72447c6a790df1fca012493d814510ea3cec431864922fa345c6008eeb03d6459c91e8cb71f6a31d42db85af19c6334485590af1d6255f4aeb81df2a863c0c6578cad25461eb421487b1094a3a646e08e812632440c83d8fcd20463c4406e8f051cf6571c74a925126ad3f364338fcd1f9635340149260aa8748a4aa18d20abaf478c4338875271a083c9c455d5ab12477443e862f099a3cdaae9c86710d20514262887f23ba21f431784cd04be3eb443681e729cd47e62d891c8a5af21fc83c92d710d94776266886e9dc33b848ee91f908814d265f1934917ad4c6e2f6819f03913c9679295089bd737ac98d55d1824e0df408480e3046e3e44885924b280d4f1602a93c4ab9f502475690b0ab9b338c7585243a2ce412c92155cb86fa0beca0352779f92070282bc2fb20ad386e70d9276a2a7454ca7b55c9a28a53ea928d23124a1571e8968ea729fa436c7919509162e453c8a48ea32a0e2f2c86b8fbf223a2f3c8989515227a3c0c8a68caf195a483c3d690dd2a5247baae2cf7f1f0212da88bc0550382106c9db553597b654d2994d32910c5494e9808f08a18f29f453d85cf218d4d8e435904326c639faac2caaf2b0a54eaae1d5c310cd4dde4ff937724a5570e6de95c29bcf3c14788907ba0f6379c88b55c38282523a997cf7d23693b5e0a081ef1dd53c867908ed7265e2fe26f8c877180637c2ae0cec920314afe95f8862a7df4bec73e913f939a154c4e754099d4a43045f08bf717e2502489f94f92a0a4fbaadfd59f1e054b2e965887ca463152491855bd88a63f32addce0f203956e69518e9124b556de8f39514aa7721b45a79529229254ea98bcfa7262d5616ac2914eab6b32b495184a12511415e82b83c8ab67201c3c5907cab631e343cf8e80ab5f433c2438f4aab5b10dc4345573aae631da8bed17f113e45f29b4d36910d156ae7a28e7f08f64282ad4cd111101569e763912729fe53d49068f13270e2a1454f8ab3224a540459089e720f63c447828a9b155e3c8ca848b1d227244bc8a294fb23de437458c913b225a3a9ca7e8f092a0e3a8c8a4914f1f724ccc593520ba416196aad2d1531e5e4cbc5fa550f84be3dcc0a7950e9b4336846d5917ea70b4e1443555a39ede17c2a3dcf7d296251eaabed57d099a21baad0cee911fa4712acfc87718064c84784559d94fa3a7453d557d899255f2826cbed17d64c0416b82cd213156667b991c4a3d721a4433825f028a3f2c1078eeaa66f300c79092a31e0621dc99b91eaaafb21a412f957ca9e73c4c9c35193a32623dc8b74df1a58e3c22736c87510fa1dd4736557d90fa55f42628df10c5e53ca6f8ced310ce37c483c886d10d205149d6959910fa55f431784c510fe216c26690df1e7641344314f3b805e0134a788f3b1f3e3f92826c867275a21f4317887f10b614cc29d904d0abe1c4ca368e7d26e2203c7a5504d90fa18bc43f885b23c241347b98f5ea09b18bc43f885b0ac23cdaaccd59910e9) (ReplayFast.packedGroup 6 0x22443f8859285e470c43392b310ea1df46ca8f73295e4624891866f028a437c94e8fff20023b3c0e0930f078e354c0248d712751365643492b310ea1df443f8859024e42ac9c180890f8247cc7fe930310ee01546ca50ab90de049c434808910fe2164a1791c310ce4acc43a877d215621ac96f83531e9e03349758863006243cc0a28eeb268651f4ae8887723e61e54a268f731be607246ad8eed21be07e41e391f7073a5752ae8c86f10d2022442c930700aa5744ae2886ca15721a443392b310ea1df4093808910fe2164a1791c326de437c8558f73295e543c9b8959b10c650cc96b8145289a1b6c77590fb22fe1f2491f835301a60f1c109820b27f210f49ac50aba85e21fc42c88690112437c9598875024e47cc43b959b244201546ca559b90ee21a404481272ace4acc0a2805503863bac0e081091b2a347c6af81eb03c60bdca6c90bb01ba566a798cf312b1242aa78dcab32a054e1e5428eb69b3f36646cf94229b9f373c25d4f13a5124d629c0c5f927013b1663b921321b13d067a09358a6ef52c48da533f88de11c4a5c558f8056563a9bac1452af21e3c88581a31e7e4c4c955550184164d62a7fcf7f1f0212faab9d2152ae63ab2ab1c86b013a558a860cea5218153ee0f494a2aa6f50f425f8d552a6d571631595c4a9f318a4a1654f7a21a405a940c1552501449e43481411dd635648db4f299e8a442a9b1c43126c554160f09370a247049414e506590d621f422690651fed4fb646991949e5700940665213aa5a484c79551dd84ce0a7282ad0551d013d062288e7ea7cb21a4a7381eb27c9470e26291c310ee015443480891e8221ac12f91dd099a50bcac4887f10ce051477593ed1ee617e49b8837d024e4f14802886d23461664264958d10f94fb643488670112097c0a28eeb10fe470c43b8f4110d6477426684c900aa049c1be81091a86562443e862b2b8a57444365573aae64fb276aced522453cae7959504aa07540c7944ec79d8e449aa83d503224d3ade75b8a9e9e333adc54e54f5a9ea2a72854d0a91e313c467888f18a2834504a834f2f9e5e53da796cf2d29f13aa675494fa9e533ca4a7f5127a24e53fa793cf272a0144968929500a84f509c433553d9b6a54f2ad5d5ab10d953c62fc94f09f5f3ebc43250cda19a21f2aaec0a32ab949b6468926c9ff7353c7fd55c5ab8a21ba8fcd1f910dd4c6e7b9931aa78b4f1443255c39b6e570a76bced710d15636ac6886ea0db41b4434551daa3a21f2765cecb097d527ea4f887ea903520443e4e539ca64dd2ac0cfa70e8d57567fe83049ee314ec7b8556daada21aa8bed17d10c95686ad0886eab5f5624ad754db9ee6536aa41d03f290550c6a179430a3871314a179589289a470c264887ca387470c8ee95d510ce11946688ce32b1242ac7a0886b10d24acc43a942f2ad642bc75888e91f6a049c044862b200203340188cb71fce1c5c84081451ee63b3c12f9343253a1b6c5ea8c7510fe1e542fc9581157a2a4459389e7099a2e1c58790d714364f14600933f10da2d3c9bb8ec51f7e437c9068f6927de447468b917d07923c4c994857f224235349c38f1b1536498475b8a9f156a436c78195031e52449479194ff2a02542458f8b1b162e3f147e1914f225e44b48a491451d4e3a8ca7d94fd2a0e479c9148beb1b5e35bc078830523ee03d299fc86904be470c0448127278a3d0443591dd2b12575443392b310ea50bc232956b11d218ac9b68f5120023dcc2fc958110c61a1436d887f0f2a051477593691f1637cc7648dc322ba3e9c99f917cabab5754264887cabab131443391c310d2562443f92b323e621d2a3dcf9125fd3d062628f40ab2f1ddc3c887c09e831324434808910ce41e48ee887f04be05147759167285e562409390df1e82513443b8055262651947a088692386022443390792b1250bcacb91a30b3221fc8ee95af04be049c86f944d10ee015408493132ace4acc0a28eeb03d6459c26688e928f647148e58f730bf257540e5957f236e445c68f818d1dde37246e384b70502082ca6c80d322ee36bc7c8547b91d2562443f88692386022443391dd285e565cad78f41289a21dc12f81451dd621f4093947b207e56447b985f90cc657548db9117200e371c25b559191d2562443f886923860224433942f2b2e56bc8d18f41289a21dc02a92b310ea097c0a28eeb10fa049ca3d90df247a405c3e0924b295236541a9841b2b2240d2acbc8692386022412f812710ce21fca17958921be3d04a26887700aa042495981451f9255e48858d9503be078c68f83bd05ee42ec069544d90fe1cfca264f4190d2470c044886720f221b48ee887f285e562486f812710fa097c0a28eeb247a4f1482c887710c61e54a8f95af1e823dccacb548b954e067c55255c58c8e3ba2a74d4e910d149de21b887ea387470c262887ea387124426491c31ee621a48ee927710d65714314942f2b1221f48f187d710ea40247be8f5ea387477493b886b2b8a195431484cd285e56248e184c91a9e21ac32a862910fa522c3eb83530ab240248b18e0b0ee23a043c595b32952485aae2d27710d6477431484cd2b121244ae2886d2aa650b4264856923ba49dc43586292b1250bc8f188751ee621a47ff8f7d1ebd5716264886910ce477493b886b0c5250bc12f958923c621d4ae2835320c2)) (q (ReplayFast.packedGroup 6 0x4bf4435907d28ee3dc443184952b053dc639f85b110d218bc42d94571ee214dc28985a91f4a1f3c8408ecca0fb470ca2b8381247621a4131907d2ac14bf6434814504d2058424a93a8a3d718bc8f58874a79b3e0425d507da0c621a2ab0c8691dd645fc21c8d4329b9565e1c0886904c6418c7dd945b211d47ae43494570efa43daae9c867024e21a4044885b276a574c43b862f1ffa515c0a290f723c21df4ac78875236a4e247b991eb2aa621aaae9c62f28ae21a417d88750efa43da9dad3b510ee3ff4433886910b6515c9598fa50f9e125443a95d31ee6543c43186852b2e21ac3158fe6ab2f21a4959887528ae098c04481451dd6049cacb90faaba7216c43492b323e621d2acbd4b122014ed6093885b10d2515c131841d260e492c9c195c510d6219c798c8690112098cad68825024e0e040a293751dd5515e434825f28ad42be8578f30a81f503c4364fe5a2a6571a762d2151e5a347463c8ec51e3944267fe90f2a803191c8fc4deb86fa015408450b990ee1cfc7b55081a10242e270bce171bd63d4aa2bd45710de21a48e190ed205d515e093886928ae42ae0a28866a8af515c317887f10b6470c43390ab280217e47ea8681207a078414e50aba156022443450ab90fe42ac23594572212216ca1791c31fca4ed41e04fe59dd621fc855846108d6515c433910910b611a44348433086250bc8e18fe510ee5134acb91b720de574cab0907d2799574e8b3862f10fe216cae9904b25fa3dc48838862a0df3e04920559790fe216ca1790ab08c211aca2b886722123f9443b944d1ffa21a477591670c5e11a421984311ee60784acb91f30f821f1443a87f120de21acaa9886d26d207c49fd95d320961e8c7b8936729aa218a9fdd10d2ac13f96775885b08d60df402a81091a863912884c62f10b6470c43493830f2a442488588771ee6068c1be8f8d078e418c7f25457824e42ac43390f110c621a4959887508d60224066803101a6342c43f885b08d210cc2188461285e470c3be92eb21e60514775934322ce3d8ca2b8d5f27f63dcc8db820f10d641cc6eb95612096490ca2787d70aa23a5ca215561a38641f4ab092189c8b21a4219942f23864ed482483c6a0e721ac7b98145011221fc42d9307038221dc76490730d0a5134ac7915d1c8a37cc3f98f6910da191c7ab4d5fa386442c3ca91091abe068c43b837d05ee3514084545790d2022495988750efa470c09390ab08d64bac0a287f90c56515c43588771dbe4f941be9394a1574a6443f88592156470c98985f92a0218bca7094011e721a0481e81bb05395406434950110ea4acc4335501a85e4c4c093887f21563f2442c85f923861df49fd950120014c4e093942f2156540443f88592626478c43a8fc9261e36544348867028a50bc855950110fe216498991e310ea370c8e18eeb26fe21dc88f8dd923c23dec8da802f10c63dc4776886d20d2422c0f5909c9bb31c6c389908b1dda21b288fc87f10b221dca2688691dd6459c8f18875271a219c7e491c305f20c0488f8f7d236a00a401788631ee2574c6eb8dd91ad648ec68b83a1204622040af9411234d35ae86f887e9bb30c0417c8fc91ea241f491d8d170742408c84c888110d637646b5939c9baf375c920511f90fe21648f1887506020be47fe944d1ab221a48b38fc923863ffc80487c90e363d44ae9910d20fa48ec68b917f0742408c84c886b1bb24e746b58231223d41f643f8fa7076241f486784c0a6ff470c1be82fb26fe01547a481091b22360cab253bda8ee4ef47c64d95a6263dcc6ca530fa38621a49da906324754c4e433887f10b2049ca1790ab2a0221a4044929d1f92470c959814510ea3bac9b68fe70efa400469f8f510e2e03349fd92eb1e9e4eac01880251ee64324431931310ee5134342916d276a4c3c7a8812710d20224a17887f23864ed48d194331e960f1c68b8e47107a35c46a98d9911023904aea842b2a6e0c1c75d80b4a62721a48b38dc31f92470c1be911700aa4c3c1e38dbb0212072c989900505ee354c68f9465286622046b39358aa0321fc42c8dc31f9250bc8e188690c5e18ac433886b25660514044812726de539c0f592d710ea50cca3e8ffd21924434a1e83b501a6084ca80508b90fe470ca5a880f211641a26b6d1b7236a35b49be5533aa6649ca776d1c310d207c4834511fa23e21b29d8d433097d574ea8f95d3276221b288fc87f2386447c86f923b073a0e84440902302d240ea820d1c310d2418c86f923aa9c321bc31794e0a0df21fc9e288770f2a470c434885903d6437c91d8fe51a2e0e84834839d00923ff483750ab824e21a404490ab10fe2164a1791c310ce36547b994af2082478c0a288751dd64e340e493891ebe34fc6e68d11041e35647be83f923c23beca76886b1dda40246f0855d1efe07ec7a887d7273a13048fd8d512b253656433812723864fd443f88591b2a50bc31791e310ea219c4348089024e4e2443f88592706470c7a181450f823bac7fe8d3f28f9365643f8859285e21bc31791e310ea21fc42c886f285e470c1a7812726fe21dca26879510ce00d44348089271205147758d3f1b2a21acae2886d26165574a3e8ffd05f20c043e08f7d1f263d7c6b095a89b2b21a443381451dd650bc43f91c326de4b5c8f58213041650cc1fc9359210d42ae855812710d2) (ReplayFast.packedGroup 6 0x17c40da93f90c623e14ad054e9824e53a2986c86d10d2515c43e84330862470c43581e7261a43f48508ee520ca37347a254e9a9d2219a9fcc86928ae21f42178433285e470c044835101a60f1c9fc934722fd53a6a74886928ae21f421991c31e5221b49758629210a54348228f8d03c24ef49d24f8da8ae21f443484331e5221b4842950d29d24bac3148f8d0112506aa86c869028a515c43e842f10fe10c48e18d91067a3ff41e3950d1b2e3fda842c86928ae21f4217887f285e437a79ed45710fa0dc479e908523863ff498183c310ea365ca8552eb90d20514a2b887d085e21fc219843123864acc878808906a221d443180d3019a4bac9a18f6300620094a868d5f1b264114842941b1bd642e2794c869028a53a4a2b887d085e21fca1791c30c8e437c79486292aa651dc9c181e1053a09bc434945710fa10bc43f942f1e96202c21891c32ba602148318e452796119c22f91b5236e130469a8de11ae635b402281caaba721a4a2b887d085e21fca178f4b101610cc21891c31dd645f46a18e452092119c22f95d29e5350bc434945710fa10bc43f90df028a470c0448351019a0f049a18031004a357c722550daa1a0fcc79454e990ce53a4967530d90da112c2268f4526194d1e6f5944d10ed4b3e434814510d6515c43e84332386427c83192cf2091427e1a883c6a9d321a4a2b887d085e21fca1790dea8af470c434945704c653a4437812b27ea219aa74c86928ae53a484f890b10ea219c9598263268e491c3fa87f71efa51b47af5347824e4d1aa4ad049079612ec7fe82fb221a21dca4a87c4a68f21a484f94e9121621d47be93471ee63d7a9a3d1c328ae0e0443494e906a60f1c21c906310d2219c0a294e906a6470ca2b8381078e21a484f890b10ea4acc3fa87f704c60e3c1cb94dd211e21ac9a394771b4156c670395b0a13f21a4044909f1ee621a48e1902f024e427c4349457087210dc43385f9028a3dcc131947d0912543c0e08863009201142fc886710d2515c1318f73028a3dfca74835323860e041e383c11ae243fc43b9381243e0e8484c921ca70353a41a991c328ae0e041e3886904c64d0c824547da9d20d4c8e1945707020f1c434909f10ce217ca3e842f285e402421c814504c64e04436904903e23baa9c0d1c328ae0e0443485f91ee6219c87f887704c65254a748353265a0f1c71c8439028a4e0438d959710d6191ca2d90491dd63a3c73e8869087205141c0826322ce350c0f88da11e0e3b347ba905b1f55565ea7483532386515c1c083c710d2219c0a29596a70353a41a991c328ae0e041e3886904c64d0c824547d9ee653a41a99457070221a48e1902f0c56049c433886b078e0514acb509f824e219c84f9457238621a413193f4aad72154ab5509fa13e53a41a994570702470c1e08ffd10d2217c9c187c0a13f219c43794e906a6515c1c091c3078e21a4131909f10d618aca3e8efd268e10e4824547d90de217c774509f90d20514a7483532386515c1c09597078d53a64338869028a53a29a3d03f268d53a64348089024e53a29a3c647268d53a6434945704c6470c9fa94e910d2515c84f838104c6470ca3e8869085e10e4a17885f29ce21d491d94dd072e0e3c4348eeb1b42423c0f885b110d64e04436547da9d221a4a2b842f285e4acc43a94e790be3f9aa74c86928ae098c8e194e910de04ac9fa54e990d2515c21c8263120a18bc31592b310d60224093887529d2539c0f5947b213e21b443481eb28ae17e43be9471213e17e4434945704c6470ca4f947d1e623ff43e0509f824e21a4a2b82632386427c9fa8866a13f21a484f814510cd427e433909f28ae0e048e183c1280647ac87b877d069e21d287bc86928ae217c87b51eba386515c1c0909f1b220f148f5886904c618bc31592b310d60224a738875211e1df487d8da921864042a01c8671ee6470ca2b8381213e0f04a01877d069e21d2a01c85f10d2515c217942f23860e0484f8d91078a47ac13190f725be18bc43592b3011221d484794712805427e434945704c6470c84f886f02564fd4433509f90be427aadbd5c92b6d427ea2b91c3213e21bc09590ed2ad14ed678193899d6242ba84fc12710d2515c84f862f085e50bc1c091c323c621d491d906328ae18bc434842f285e478c43a886928ae098c43381451dd60e049c48d3f2769427e84f886910ce4acc924509f90d20224a2b842f087250bc7fe91eb04c64b7c4358867028a4acc775887503d651ec87d8f73213d43ee4338145011243fc87d945910ed427e1c0886904c6470c92a8471202147ae434945704c6470c8f5886f02564fd44334da19dd645fc6d0909ea3d7049c8f555d3a0de13028f5d1c328ae47acae98381069e0f028f5c12728ae21d43be886910b643dc8e194570702574c6c883c510d2219c0a282630c5621ac044838f211d574e43395d310da470c8f5812b03c23f7a8f5c12723d54ed621c94dca3d747ac42d95d310da4ed443495611ee641f47be8f5ea0fb515c317886910b643daab0d1c323d6515c1c0923b10b6574c43693b50c5e21a40a282631f1a418cab052fd9ee647ca8f5c85b2ba621b48f593b590d20514a2b8263256653a443a8fa50f9e21ac3be92deaba7219cae9885b025621a487691c328ae098c14e903f21fe21dc0a293b50c5e47ac17c8301271a))) (q (q (ReplayFast.packedGroup 6 0x47042318467296e353c2d880cd01a6342c6a8905910ee53a40188866a96f4704748846919a6117423384631efa40fc12b8b87169e2c3c5538ec7163e29ec217887f23862864432886d267a4834a7993871566449458d9139225e572486b9143223a07f4101820519c650bc4338a911dc64e3401b887517aa32dc42e955120b24714a5b8877180617dc2fd9353215e3ac48c093c30f1e1efc92d8e811e064f748dc93eb13ce00c40158eff18ea4b647da8ebd1aa227328dcc87510ca45bc8b586970d424f9c7ec8feb2371460682c887710fe3e9c8c0862910d6528c1408d0b29b24cd41e58d33282946067d38031004a4b646a48d70a6a721b4a17842f10fe554443a880b28ae4ab48df878f0f721efc39e8e811d9a1f8434d884f1c6a45ba8e0c203236d34d66dd84311e8a064c0d78abd0322488c0d08d571aba3a440fe820329d634d47be91b69a6b080c69a845d236d416643f91c310ca2174a264d35840646dc436864704ae080c102842f10fe470c4328433285e118c2338d3520b2214440593fd28ae4ab48e0873d0b0e3b3481087e30c164e3443a95510bee17ec3c787b920664d4a82cd42f085e10cc102820304ae118c2338d3510da191c587887f2386219482c91810c5221748fc505988d2119c231942f10da191c5c38b4f154e21fc8e18865267a4164314885d23f141667638b1f14f6470c50c920d29e64e1c5599125163644e489795c921ae450c88e812f0242219c96ccfb518ea338c66990af1d6229ec43f91c310ca2864a3a8cb717aa21747d991e715225134012802b10ee300c9308eff26424ef6ad38f029a6b21b4323887f2432471c8c08d4f10ba47128c0c0cd01a6342c8c08d3507860e74440803110cd34d669a8881073a35cc25c51818742026405184bd078e368c73d50fd91be53648bec3a1078d55067d3873f078e550443b550d9efa21fc8e28d4f22124cd4816504587860e84a74530da38a240479b5349979e4d2290cc86d0c9a21b443f91c310ca2144956880b238a161c8df55c590b657128e3d1c310ca16c48e354eba9d621aaa48cfc90f2e1e54a4853c589923e0c3ca88770f2e3f240a293af0392011c9e28823243249046b2818d0312558c323937923594f1626493c51f0553a6a6c8881073a0f0a920c43326894f169e293bf028a0d449a184332689426e433835110ca426c0239219277e0514219934326894efe02888630b624efaaa0c3a129b1486626483511f4e4cd41e39395074210cca6c9219004a5502abcc79510ee024c0419579268b0d4482484c9268a4f6aabcc08301263b4c3ca88770f2e219c0a293af00a2218c7648fc9039255e44328d4f018a51ac87490131dc64a842bd8d571d2a39fc8738f7f059e41248ec54ed84a253b28e6cff5118e4732a22d44510ed350ea1793f4ab6f4474adb5117a07e1954326928710d537ae4339043272e3eca72ec68b1cba4402a2ccf6928b14c1e9cb8f469f1721d41a282fb053e3f8a7b5d52123dd3cf60f08f84a8ab1b6ca2a554990c60534aa450f1828a21a2806d0931d324ad284ad09510cd4f069e084bea6eb1e2c9ba900caaef3ac479990af19ce4344ae7555f90ce557c4408187263d4fe69fc91b4a98717dc3248ee8a16b3df47fe87c0a45f319c9178c689b233dfc98f54cfa75641fa915d22b10f9506e36d90c8a2ff40fc1468ee89ae30f1c1e08d711aaa2202802d0cf08e63d2a84fc7e11cf94b8e971887ca7f336fc771510b9ee61f028c9d19310e954169e09448a6eb39dc3e253f59f4e125c8d1555faabe219a8e1d1c310cd515e217887f10163d328e1c8692386515c437825902564fd2a2bc86904be515a8e3c647238d515e434808928ad36fe0bb8dbea8af049ca2b50dfaa723c0a959c85d25d9515e433886928ae21f421792b310fe217486f886b028a3bac9ba95050f2a442c43b823906fa4f1443693f90b6253e29bad43310fd437e433886928ae21f4217887f10ba50bc95990cf086205148368eeb10da437c9ba9432a5674acc42e909ea567515c43e8869085e21fa84fc12710d2022484f55d3a63e557a84fd09f0bf2219cae9886d20f221ac7b992b30c5221a4a2b887d028a3bac8b3842f10fe55e4219942f2386437c7a593c3200a391c02a8877289a1ce48bf941b20ba08c4a678d91067a19547fe90b5298620f4abb52b390d2515c43e81451dd607c4217887f2af24acc87893f910ea218c7d3837d1e7a3dac43b8f8b0d0a486aae9c869213e0224434945710fa10bc43f942f10ce3dcc2fc95791e96202c86f8145086610c48e18eeb2ba6513443b93071bd6445c20b8d4307e6110c92094c8a13f049c84f886d10d2515c43e842f285e53a48168fa727f24c3431490452a1a219a822c86d10d2515c43e8433238641148be820121fa465481f81b328ee46028bed17d021206e49de530d90d64c3481f826b2b41427ea74909f10d6191c434945710fa10bc43f8797285e4b648168fa70862470c9fc862928ee41644319553010a41048318e4510ea117c97c9016aaa721a4a2b887d085e50bca74902d1f4e21fc84f886b0c8e4fe431494772386219caa981e1028a1e5c96c8433086245f47758d431c8a4f2c824846708be3ff426091272815427e434945710fa10bc43f8797285e40b47d392ed0866470c84f906320924c5c0f58eeb24e2) (ReplayFast.packedGroup 6 0x50d67b9885d10ce410cabd9435073a0bdc1658421079647547d390cf1f0d5686435844703fa44447ed8e0d050209fc143903f2ae2080c217887f23862194ad08f730bf2219cabd8161038e50d49df839d05ee3e9c1a883caab432174ad05111885e21fc4358e0d050e10cc88885f910ba40fcab751119c1a0a1c81f886b085e21fc219911110ba55be8e28d4f013a4d12888cf731c1a0a1c5c3921910d609dc5a78b29161e55c4552842f10fe470c50c886510da4cf490694f3042e29ec9c38f1b163e3f1489795c921ae3efc88e8ab3157a449458d8fc3225a54ac5e79131150a3ed463a828104fe42bc0fe820319c610c4a17885d20b23ecc548910f236e342c54c846708d22abc6698cb72a463ac458b914f22925464a9e8e7f239e44447e487b9038e32bc02595bea22310cc69e9049085e21fc6a180c1078d427e1ce92da9c1b07f490c886b088e3b947fc84330862219c8218ddf071e4562920cd4f06a24cd278acfa706a24cd47878f14a4334864128886ca43350bc217905910ee21fc42895710406470c43284330c9a202c95694572aa24bb47d3873d0e6e1e3c1288257243249048e28d4f0b0e3eac1a893451c1a0f1c7478e811fba427c8885241a38621947e487370e7a202c32688511ee61ef43dc87bf038e507c76488631a6a38f49508e7d1a9e3a3c9204e3d9c6a464c71e956e9a6b34d44335219a85e10bc43f885110164bb412b82512386219495694571f921cf4326905910ee55c4101921926f646fc7b985fb0bee1ef43dc87bf296e507c43388631c6a424c69ac3fb1ebd424e43a9033232555c6101842f10fe470c4328431285e55c41288257034221b48498d3510a2193440592ad0e7a1e3c79f923324324dec8df85fb0bee1ef43df94b70b0e219c8da9021006e13247af887526a640cc2ff94df22de21ac3fc951c9a6b132421895710342080c69a8de1236d34d612b8b8704a22d3c58790d7035e2af4218842f10fe424c69a957103421e3c99d8ec7163e450c88e942f20b2300c43b878b10ba4a8c85791c310ca21b499e8203040a28646718433196e3ed48b093c1238a568463a8d4f06a24d1406980cd0132027469e886b164e219cae293d51f8a2a448db8f5f217a00c4669912f17aa3bfc8268eb12b92479c9de53c1886255c40d0825110da080c32393c110d6378c84a51619a6a094443681fd10ce458481f86472782378c9b15161840655c40d084311a6a46d48db886704a221b4217887f21261e3c79f942f20b221dc3c5820522c250648678de3235a39fc84a8e9b281a21aa8b0cd0d1aca470c43284330862353c2d8866d06a200c49a280d30132458404e94e910d6066c95a8e7f23563a6ca06541984ae2e1c1288b4f161e06bc55e8431085e21fc8498d352ae206843c7933b1d8e2c7c8e18a1910ca21b499e920d29e62a4478c8ab3224a2c6c89c912f2b92435c8a1911d10ba3d7c5ea91e718ea1ef47da942f20b232dc3c590af19c64724a0c886b164e4f54ac68fc3150a334c89690a315323ac4a958443155e39fca9192e92a79506610181a1236e46d46868d6510ee094443681ab035a06bc2188447287a506484a8de5033650fca6c83af29954f0681f93c0a8af10bc43f885128ad424e128886d035606840d795711a6a080c217887f23862194a17885d20b23c34a1991a31a86515c1a89541a36e46d468684311bc23594433842f10fe470c43284c90e7a10ccaa08e7f212a424c22193f310d63fdc260903f0c56386c82494831d1e458473e87dd2365550643b819b29965504a6c83b91a9212ea8e0c87f1eee47148d188771a9e45a41a89334aae310bc43f885d2ae152de4368ecd1cfa203c8df5571aae252dc116886d1ace0a1c81f84311a6a4c548e0845d08d2119c2318f7d085e470ca1791c52392219c98f94751bc637746f281ab033641642608d55287f21dc43a8f7310ce080c1028865085e21fc219839d1fda41249f38e8f287e4f0c3df8ee722d64fac81594d9110200c40978e869dcf21dc43380371dce5364440917b07663a1a773c8671dce517c815543f90ea21dc7f693e71f4e1cf439b917b1cfa3ff41dc94d9287e3b3ca2f8ee6aae352dc116886d050e40fc8e0845d08d2119c2318f7d1a6a080c102842f10fe470c432942f10a2547c4059457238a4ab443b8fc910ce1cf439b931f28ea379443a81ab033e17ec2fb87b90f7e3fb49bd91bf27ce39f4a1f9033006e55c471ace351c72213aa5bc4311a6a4c5422e846708c607f4217942f296e12fc8dc92d91aca54347fc8d111bca377443f885104a206ac0cd886d2a3e4ab443b8fa722f653646a98d47078d543696c8431085e21fc69a845d2382118c98a94b7097e21448dc8ddd1b72119c102942f0caa219c0bb81792a1a53b412b819f10da4ff481091c51016515c30687b91d96213aa86c5f92a1a3f3c14780cca5b310bc43f91c108c610c469a931508ba07f4a5b84bf10a23b9432a91b904a2095c0cf886d204247149fe880b28ae3b2c30687b9109d46e698f8866a96f378c98f8866a1e721fc6a790f320ee40b28e0d1c310ca16c423382051a9e034c0668d0b1a6a50bc21791c108ce118c82c886710ee4c7c018818b21fa41128e0c19b263e219a69ac205085e470c4328431285e36ec6ab8d5d1e8a06bc0d081ab2446064c0c88abd1a6a)) (q (ReplayFast.packedGroup 6 0x4b6c43b5275a07e412c326927502aa56aaa4bc86b238a40fc825864d24ea3fe4436949708fa4562a1ed42f085e46047c3943d0bf24712a1ec84525d946064358447085e21fc219942f230240fca1e92b3219e12f49c29048a87b219c8c0903f285e10bc82c887710d6111c90c8431028a50f40ef923502c2410cabd8de31bbe070c84fc3a1213d48d6a1e81e303be10bc43f91c310ca3e1c0a29181207e50bc82c887710d6111c90c8433086253ac7e381e903d648d482486492a0a12e46ef90cf286644349eb8e7f20a23f243c78e9b084a1cf495581c3008e42ea955cfa703d63dcc43b81a324e64aac2c78ecd1d2a39ec6d6917b1fda3ff417d87c310ea3e8c3be93ab27ce3fdc8b98353206645c2a1ec145230240fca17842f20b221dc4358447243210cc21890891bc653ac10081e903d6412425c931520dd4606a17842f20b221dc43584471f0e48642198431238a3dcc2fc8867028a42248c08de3236e53ac9eb81eb1fd341246ef4de3a08637846f184bea30321ac7c3842f238a3dcc43385f9028a443c2189219285e416443b908924460a048c081611fd2410c6f092db1bc60e74a1e518190d60a045c38f87085e470c43291c50bf210c47b98867028a443c90c942f20b221dc8448f45169e2ca492c8a9129ea2af4a838a1910da4cf490694f3150a2a6455a912516423f1489795c91e2e3efc88e92232392111c21991b71dc6471c0e08ec9008e012c6ae93151cfe378ca1e9049073a07ac9d48d0b294535762348467028a486421791c3285e064c6ae8d5b154e46048c28ed31dd5471e2348467085e470c432843124323dcc0a290891e8a21b499e8b4f24462af4a178fc9082e228c9e18e7f276e064c0c88d5d154e46027c3c433085e470c43285b11a9e50bc82c8877268a0d4490c8867028a4d0aab8c36d21cd56ee431887f2386219481687970bf214442e485f10b2656ea884c86310ca4b0c73e935f234942367ed8175019d362684180351b113cfe2f58f731f921e3c79f908d10cd4866264842f285e486482c88769e2b3b240e351c190ca387c7118531274d4f569ea886b24b2219a706c15910cd486690c85f9085e50bc816887f0f2e217470691c310ca094412b81b710da191c8e08f15238a34d4884858710ea1dcca075219a4323ed463a8e0d215e55c45528b0f21ae07f41018205085e21fc8e188651432338c2198431285e2af412882571d8e21b45a78b87163e4cf43239143241a4474a798f872b8a471c66989e71d620d4442e905910ce47147748c031522353c9938f1915324c240698f2b019a4d14a448ab3155e2f5404e8d3d013200c49dd8eff224a548c593912116362c5c7e28fc3229e47bc897912d22924374ae4952b2a32483c8f39349179645345ef953917f6454c89e8bed17d64c04826932105ae0b348e781df2ba53e1e217887f10ba50bc2178f7310ce41646018257170e09445a78b0f2ae22a9455e8ec7163e21fc8e18a1910ca21b499e920d29e62a4478c8ab3224a2c6c89c912f2b92435c8a1911d1c1a48647da8c75215e081467184331a6a21d45ea91e72aa23e1c6a785b10cda279c1a8934501a652247478d7f2776027469e8d41164e3bfc7888fc322422a6489690db23de54aca9190dd26922c5c908920f22924534a8c90c11d4a2f2c5f0953917f62fdc8a991511a3a31e46a591a30f721e3c6578cb727aa3c0c7ac95732231352e857873d0e6e39f49e78ea1242a54b486c8c771e3a3ac46698f690efa1f744024f87885e21fc90c825110da383412b8f731a6a2f5443a8a912386219499e8b87169e2af47da8c75215e55c45528b0f03fa080c1028a1919c610cc218942f285a53e4ac689e719a64c9c7588a991f0e2abc9e18f0d1a86548c58b91c310ca4cf44f3873d27de455439f8c03154a2af47638b1f14324834a798a911e322acc8928b1b227244bcae490d7228644745ea91e7227644b4a9593491e420d444338f731f6a31d42fd85f71a96105c65b92bd2aaa47bc86e9211229254645e58bdf17f6454c8658e7d1d1e412499b83cb1b760b6c5f58f09227a45349078f89164e4ca40158deaa1971cfc601915317aa21d47da8e95279e2f145ed8bf7219645447818d1d18f23c7463b90d92a5a2fc45f68beb258e0b6c16b8e7b266a40ac090812f24c1352e432933d13ce45545528abd1d8e2c7c50c920d29e62a4478c8ab3224a2c6c89c912f2b92435c8a1911d17aa479c89d912d2a564d24790887510ce071ca0f8ec910c64a8474a93cf17922f7c5fd8d4b21ba47bcaaa912114fa29ecace91150ba24c9427584e723d2404c36c8fd89a971cfc601915300960d447da8c7524224524a8c8bc517b62fdc86591511a3a31e478e8c7721b254b45f8921517da2fac9638ea105ba0b3473d914d266a0f2c815920f1a964b6c593904d04fe111c9494f8795223dcc436864710fe470c432933d169e2af45528a19285e3f240e3941f1d92218c82c95510bf617dc3de87b90f1e300c6578cb727aa3c0c7c3873d0e6e4a8441193ef279e3af48f893190ade3a047d587e50d36182c8ce4f8790c63b24432933d14323e1c8749187101e4b0c2b7913f23e13836217887f10d63834143828104fe40fc223957103fa080c102843122223f6cad0835101a603446a78d0d286a17e442e91c4a86b0d44a1a885d2389) (ReplayFast.packedGroup 6 0x50a68e1886510d23b4c2c59428a8b3558c73d5227a3a621a273ac03510ea00ac43186851cea46849138e4d28b156ee1a782fb1b1143ce1bb836f28f53ad61c78eb49bfb21bc12b81e1231537de12a93069ed74834a798f19156644945428a99155e548c58e8fc322762c9c58c90dd26663daa70acd4f01063852801c3cb11720f12716ce2d200537d66fa8e251c3e46ac8d48df7234937d66fa8dfd23494ce682490c4aab721b45a8927f2ab538567c893c6a8df10e443f54f984c2094443f886d10b653e26e7cdcf2845482e7098e6924154f8e29893e29e3f3c7c432534da69a21b270ece1d28dd3c7e7668f1ea10f3df48438e150f8148de96e8ecc9dbb4524a898b512aae5552786c86d10fe470c4328f0d1dba1cf47668e7d0c0251927a6c2511e8a4222a1dc8650e7e50eaa90d20d29e63c64a838b1f1566449458d9139225e57245428a99155e548c58b913b225a54ac78495192292453c9088b29164e4374314933323de279ca9051698f1e45a2920c2df05ba0f2aaa3d0c117be2fdc90a8bfb1e5e3cb468e93932a8d4f0e1c791d8a0ef024c8ac4f3fa552161c8e2544790ee1cfca23535fa6be404aa7bc85d0bf21e5ca7b51d3885e21fc42e8f86a7db4fb48e95219a4e23b4c7754f879f0e486421791c310ca50bc82c88771e7e353c2d884d306a241dc9e18fc924824f7c1e188671e9a00c491b4f4d9f0e10bc8e18865285e3cfc2698d4f24324f0c2d8835120b221dc83b8fc924820e741e15237a46e07840a28025293149061a884d311be0bdc17e83c710ce48dc0f08145248143c6433923721e20784920cd5527eb3b3c9d453c3a0ee50bc2178f871e7e21fc1a884d30ce2353c82c887724324f0c9fa9241078e219c85a923721e207846aa90891ace3d3283bc42f10fe470c4328f3f0b620d447c384d30ce2353ca17905910ee40b43cb924120ee4ce4879916926ea21d443387731e9e56ec7404f3f9e7e219a968d2d110d94596269813105393cfea17842f20b221dc7c3921910fe470c43284331e7e3f243cb8edb03c24594025804710c605148448d1320ba414476c90e91c9e3b4c9618e9509a60d4409890e126860a747678e7b1ace5364a5f505d9f4e134c1a88131053a3b3c6b38d709a2710bc43f91c310ca344c79f8797028a3e1c0f0942f20b221dc7e4916510c6486476d8433277e14dca2f86290e7a1cdc82e856b1ec204c443a90311d1e4d12689c86b1f0e078490c8f870262344a79fcf8702623e1c2699219246e10bc43f8f8706a250bc26993f51e1e3cfc69a826b10d6426c34090b509664c9a84dcf87085e21fc8e18d55051250bc82c8877243210c42fc81452112359c7a683f3071e0e5c873909b276e3baa7a6d21910ee0514844842f10fe470c43293c31f0e134c1a8942f27ea3c3c17b87371e9a50cc8db91b51aae0094a6c92db032a21b440595409e7f3e1c217887f09a650bc9fa835102620f1a69ac8671f0e134c81f9219026248da7c3c4c91f0d460605f8ff89f0f3e1c217942f23024c3469a86551e7e1174221943720b221daa1bcf73217a218c4339219085e21fc8e18431285e17e40a28f5f211246dc7a2943710da3b2440592ad28ae4a843dc87bf0f7a38f279fcf87230210bc43f8d350caa4724433930d1ee64864218942f264e0fcc2fc905910ee05148448f4510da515c79f957929ca3baa69ac867085e21fc7c39181261a3dcc90c8433086250bc8578d3520b217e443b81452112343496b93151bc2356c7718eeb010603149a252d7970e10bc43f91c310ca3e1c8c0930d215e34d42fc843124323dcca17905910ee219c0a290891a1a0fcc7a28b4f25ae2c9c436942d161e2af45488a19267a4834a798f192a0e2c7c7e2912f2b92435c7df911d29f2488c23384331b7e3b8c0128d5d03824ebc8e393b09abb470c432843124323dcc0a2908907e63d14436933d169e488c55e8ec9008e427c25c84c11aba36426dfc145211236fc6ab931f1efe13041c79049072e427c873902a9a1b4c342fc8f73211246dc8da8de11aca343499391c9207e49bc25f909f275e50ca993c62b214534d62178f8723024c34671846119a63ac42fc8a91085e470c50c843310ca1114813920d29e63c64221845d10ce4b5c5938f8723024c347b98fb5170e4864218942f157a0514a8391b71e2e416443b90891e8a355c4368b4f1cfe34d4a7c942d1f7e522c5ea89e7264e44745598b0f1532449458f8b1b155e3f147e19523225e44b458b95c92a56453c8f391492a3232dc63a953ca5af219c2238f8723024c347b9843308624b5ca1e81ff03d208340f5910f1fd239faa1ecf8723024c342fc9181088e4b5c7c3930d1ee605148878447243210bc43f8433086250bc77583510106412482c887721123d14436957928664fd425e83c7043203147d952d7885e21fc7c3930d1ee64864218942f0caa472431590a307e617e482c814525ae21dc77590891e8a21b4abc9456a3033e1c90c842f10fe470c4328433086250bc4358447230250f4a4b8f7310ce0514887927525ae53ac13b886d10164ab4a2b951f1a6a1cf47e48877038201443dc8f3f0f7a1efc431937b1c7a52da96bc14510fe50bc100916703ce07a496b93fd1cfe3f2498d54eb90d6111ca178ff929d63444821815502b650dc7bf8f812b56130ca8f83a1073a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5c1e594bd105a3fac2b985791d9a3da496192dca97b21ac7fe90b924960bdc7b981c103924ea496d8d651f8e115c9114da7871a369c1c894bca64b1f2c9925567919a3baa7b3d00f20a218bc1a78875069222e41a991c30c5621ac4338869120a1314ab18f91209211c47b3836f200621dc7fe95672202402c06a821d042e3ad426187950f5e506a805c86510ee1cfc769808d10c61a1428991a1234a3e848ec82d91f6d4406ac78876aacf403c828862f0c56219c45c95631f220dbc26283492092400c7fe8f6710ee0d3c43a83532b1e21dc8288869120a219c0a292fd1dc53d9e80790510c5e18ac43388b92ac63e44262834f10ea0d4c43491d310d624141bd877d27b63ff417b82fd04c2051420e942f206a3d447b394591dd6559c061820b1f663ad442487c2aacf21acab3877d01aa3f1c015958f22020a0413f88630d1a3b0c96d900aa8b302fc10094a29ecf4144434862f0c56219c45c95631f2211c41bd834f10ea488420e8261086e051417b83492092470c432886b02b6058482182cf23b23e847b380bf04023fe414094d925b6066c0e14f67a0a221a4433814504c21314315886b20f23bac8b3820928ca3ad2ab1c86b10d23604041956303d641fc46681731dd5403e807878f20a218ac43488670c5e0d2419f900f1d3224148e18865285e4b2c43b8f6728b2338c8e98cd1215e3ac47da8c0306a60d3c43a877b235e3d445ea9227170e2c3c548886b24b253d450c89e7266647b4a798a8515322ad4a818b1f21ae2ca47e29137223a409c8aa955521b63c9c58d8fc3226657248f38c7523463d2ca638737219e545486c886d169e4bbc89691ef2a563c949a48b1717f2453c8a991492a322f2c69a8f0917ea44148a88d1d18f23c74a9791ed29e62a1454c91552aaa436c8f78f25162e453c8a4951929ea2ad4a818b1f1f8a3c9c58d8fc322665724896952b2692435c89b911d23ce31d45ed90c1178a45349e7920f1cfa3ef47478f01196e4cda86cd051069e21d41a4862b10d6219c43481e704ee4fa4772838f02aa53dc25b551590d20d2419f887728b23ed4601834f17aa2c3c435925929ea2ad4a818b1f21ae2ca47e29137223a436c7938b1b1f8644ccae491e710ea31d455e95232b0e2c5ca95914f2692544ca8c8bcb1a6a2fec8a9951517ea454468e8c791e3a31dc86c952d17e22f6c5e293cf27fe46045a7545990d64c04963904328b14ffe6019349179634d45fd91531f6a21dc1a78bd5067e0d2463a8e7d27fe3a3c7c892c7196e44f499b914d2a965562965c73f0f3e468a7b3d42f201e0d4c828890510d2474c1a788750ef646bc3c788411e95403ea178c75196e403c7b353ff9cfa4edc9ff500fa0a22414807862f069e21d41a9886923a64b2c74091c310ca553c868877d206e41646018877206a3d446719227170e18ac5948b0f1522219c435925929ea28644f3933323da53cc5428a99156a540c58f8fc5067e0d2481391552aaa436c7938b1b1f8644ccae48cd11f6a212c420904f25da1cf455e94371cfa548cac38eb11d1e2c5ca958f331f22453c9a48ce7258e544c8588bf92a323ab48a98bcb2812556ca948ecd0c12446c9548fab2632444e12892909ecf32dca17905910ee4144317834f10ea1df41a9886923a640d47a88ce317aa489c5c38b0f1522219c315886b24b253d48e18a1913ce4ccc8f694f3150a2a6455a9503163e435c5948fc5226e4474432833f0692409c8aa955521b63c9c58d8fc3226657248f38c7519a224148578eb1286e48842fc879725da40b43e38f67219e39dc7348e8122263a448f78f25162e453c89a952b28ae21b45a78f6f22925464964903f238a165c2c385f11c0a472a964c86710ee3a1c9a4834f17aa0d2445c886b270a3e448249337096e106c6e08dc5085645e49938daf1d864a94964545790d621a40f382771ff202fc83c54379f6a21dc19f834910d62c3c4348abd1d0e50dc8c0c1e704ee460483c543798062ca4435925929ea2ad4a818b1f1f8a436c7938b1b1f8644ccae495872a564d24a918b17229e544ca8c8bcb1a6a2fec8a9887710da2d3cae3943717da2fac73d82cd05ae558c9c282812045553e39b954ea1ab4964a7a89e7266647b4a798a8515322ad4a818b1f1f8a4554aaa90db1e4e2c6c7e191332b9247bc7928b17229e44d4a959349229254645e58d3517f6454c86b9137223a479c86e920f229a54e48608bf722a2347463c90d518ee4364a968bf1242a4b1c7ac907f00564c62a1bc87718064b1c7f250ef80a243ba828d05110d1550609080a1019d4ede7da8df0a2eb0aac0479174a5cb14049725557a3da53cc5428a99155e436c93f95552aae21b2ac3d12d226a2d3c8a7927f2b0d54d65e68bc517c654d27aec8650ae23d72a8bd4f523da53cc5428a99156a540c58f8fc51e4e2c6c7e191332b92548c58b914f226a3b74a8b4e87806204bc0f1804b05fa3a1a993c867004a05847e5509b918e071a69acbe117be4c445e253b5996e56e442693b4a063353c1e3534d84aa4d327f9c0511fe552fe01a8bd4a037027480d50e185ae498276cc64d10ae4712828d1d310f947fe7008e4f0c6647fa82ecf6110e93ace7648f731f9217bc75952d1a07e024c873847125a1489e91388669a27020c847522790d2095c913887d0c5604c443584cd1e79) (ReplayFast.packedGroup 6 0x4404a3b54af86a61c8a920d24110fd559eab38868a61b4c34437500fa01e21fa9a6d34d10d947368e6886ca7db4fb443655c5ab8a21baab5d56b10f94ace959887ea2ff56248bf543186a650c2828c62b20a1359695e8866a5e32a4478c4f878262462671c886910b2095c8c48f871e3b489c7f38fff1e3a21d271cce3925e2216439f887706a6359443a8131266a492c17e8fa70e1e1cdc7b4871d10d21cf412b9189053a52bc33490891d9e359c6b88195033a21b41358ecd1eda21aa71cc869028a219a6b2d2f10e7e3d8443b5533833e54ca978d1c310c954bea9791c310c954be8e18859289a21dc2668f6123461e5ca974f6182620bec1a79334aa5f2164a268877028a095c8448f791e3a54bc266938d295a3d84a5d92f11aae35941fc931521d640247ff8ec910da4ae47a88e3906a653fc7bf84c11e021c6c29b856924c93c0612b929905163b3c84f552fa44e095c94c5295804e02940674d7590ee0bec6d3907f00660af48bc90191a3635d496d90bb0732439c94a4f1d9efa52b29bbcf7d26ed3476abd8876a1b3353c1a985690199386e70d91ab0aa20352adbd1332b6d46763d5919c9d7f40f41338ebeaa2b01340288865289a21da9c7cf4b2346389c9c750278f161e3c740518d90de462446a918ca7a31f2c3c78f4a9d8321ac0f392f6a79b3dfc9e650efa1de21da8c5d18b11823b02909d1011f3d485690a8f2d24264f42a99c1932a6539e673c8faaa2fb04848be4eb59d92014478f8876a22721a40f391129a7734fc69d4f95a0023e52ae0d0131fc25702805c0371efa46d29e3c0c5278d47ce8a6911b267a2d429afc73510c63dd4961935e9ef750bc8e98f7aa46705040f49566a84318aca105241919a404296acd3f25a9440631790509cbb216c43f4f41871e0dbc1e253c78126020c06393c6a9cb1f5438791b09f43410c05e956cab33474c43454499fd618cc8e45451a8a24816764851103814a161a79284a1bf4e345528d5729164ae2929c8771806494a735c9e726663f02ac2cb4f10da54a47638b1f1f8a44bcae490d71f7e44745e7913110ce2a4492c8a992aaa5612a5eca01251627fa6f0cde11b8e46da7e8c86f026213347e853e190d2020c9f0516b8f9a1cf48d151578f9a1cf48274f9d9ece3e741ba94069f3b4dbc7ce942f20b13e767b390510c5e18ac435886918063e748ab83c106da4bfc04193da9f3b3d9c7d39406a2af3d9c828862b10d618bc8ab8ed325fe0db4a035157a0a2470c432862f10d23d9c4338f4f10c64dbc8ab91a51fd619b42d985ad244e2e1c3158b29161e2a44435925929ea28644f3933323da53cc5428a99156a540c58f8fc5157a449458d8fc322665724ac3952b2692555ca918b17229e3b74a8c8bcb21ae44dc88e8bcf226231d48e98905280e0db48ac92ff21ce3a542298f9d285e21ac83f803517aa21d4a5894cf22b232dc4748fb510c6143499e8ce31a6a2ca492c94f513ce4ccc8f694f3150a2a6455a9503163e3f148928b1b1f8644ccae48cd12346413c73992ad0f1e433c40790af1d624b7473e932922d652f473587b70d5a437a735cbd510ea32dc7da87c322da39ac70c86a51d0254a444190d50f662d3c13b84b6a97b21ac83f803517aa21d465b8fb516524964a7a89e7266647b4a798a8515322ad4a818b1f1f8a449458d8fc322665724a5e86ab0f862efca9a8f03195a496c25487ad27d254a45a790d4a2d71e3c5ea8875196e34d459494f513ce21ac99991ed29e62a1454c8ab52a062c7c7e2912516363f0c89995c9206a45ac27494bd0f86464c7388e690d4a182477a919f0fda48142aa54bd8f6e1aa486fccaf177e39b6a9a8f02a2d745ac73687b72a5232bc88d90dea5bb1c5c96e5157a0a218bc4348f6710ce3d3c43191c310ca18ac43585730af2501c1b692ff20fe439c01a8e9510ea3b347b486890f9a455a9b7d36f20a221a431794bd011a218c041809310ce3d9c8e188650c5621aca249599288e21d2accc0351f763e5aa24d36f10d252f404980831ece12448248f5a9f6f3da4849536fa0a221a4a5e808d10c6020c0498ed304c2219c0a28f6723862194315886b120a489c6a7812f0242031405d943b10ee0dec20e9049098a0f2c7fe82f705f621d43be936f238a492c3e1903f1c2620ac4168feb21d246140e1850f246e21b40f381971f6e3ea291bc8750ae615e47b49093246d4dbe828886910ce0514315886b1ee63ecc0e081c91a32408aa5ec491092e52f49b7838f20054dbe828886904c2219c0a2848d092218ac435907910da3bac7b3862f120a489c9b780cd01a2353c1dc821321f25124acc536fa97a3d9c7dd905110ce00ac431803510ea00940188ffd297a21a41308145092a12342488eeb0c5621ac9b795ad20f23d9c8e18865120a353c09083b91f4242e492582f721923dcc0e081c927524b6c0c5818d29ca3d027d0d05110ce00ac431803510ea00940188e9710d209840a28eeb22ce125424b848d092218ac435907910da56b48e18865120a20944168feb1f4215cc8ec8f691cba44040e081c9248248cc43b866323e5440697e81df1d8621da91bd2c3246d52f6828862b10d621a41308867028a3bac0f58495092e10e4248907910da1f3cad68f672386219431789051cf651ec8ac8e951a9e04bc09080d128e600ac012887510c6)) (q (ReplayFast.packedGroup 6 0x4c948288869028a382470186011c4a515c12b9089039621dc76481311e7a40ec8d591a91bea15449d990710e7e19cc067887f06a60d4479a8f1ca64b21a443781e104ae3e0a78acabd169e21b4a948e8124e647c47488e0f1c063c0c951901d08363c5270cc8750efa138426d84d5204e220c3e48e190f4a457c992868b09ce45b296dd36d201235d643a8f7d1ebd55ee433814510ee4e347af92852af6056c6ba4fed90ee3fb48bc82f725b538de71b8e3f20693e1e4348867028a3d3c948802b011a43e40684d5580a255fa7b7c73f10ee1cdc42e922702623dbc6aa887d099a3e1ca648f61104640f443a8e0504ce3aba6aad1d310d13dbea2f922710ba3dbc33885971aaa474c4344d5582621cfc43b87371f4e21f42668f8729923d847e487970f1e21d49b68e051e6640043be8ffd05ee0bf41e38e711aaa21a4a4892bf24e24fd27b7d45f0262489c39f88771f4e21747b7887d099a3e1ca648f611f921e5c43a8f3320020bdc17e83c710ce355485693f49edf517c09892270e7e21dc7d3885d09a60d447b78f0f078e40f417b82fd1aaa3fbc43390f1215a3f2420b841b1d9e42248c4955f03224c7c73f94692145517e42e910128be51dc7cf903f28ae402ca659164a6c34d840e054cb84ae21a2805d00b0e7e21dc42e910128be3e7c8f184cd1ec221d2805c8690b62470c42e900b10d6517ca3b91011f3e532c8e0887d1db621b49f191851d9246eca2b903f03ce42ac78e93af0e361c4c8d1928b091a47329f1ced320f2219a76dc5b128be2174a3b91011f3e532c8e0887d28ae3b6c29b886910c63c74a4887131076203c9f14edb90ba470c8c291bb1d9218cc41d886921564ebaa65c25710d1470642e910128be3e7ca2b9477207e4592805d10110ba517c7cf94770c8e21b4a2b84cd29363f7aa2fd10110ba3dcc2fc8867215a517c80591e310ea4704436886904a200d49fc51c19ee6440443390ad23823e9c39f945f10ba402c8f18875243a21dc17d85f929964b344358edb10d14b3643b88672af64b34a474edba202217480591e310ea21f4a2f91c110ce3dcca00952f04ae3c7476d84d11c71402e8e98868a8bf470439f88770e7a440443390ad0bf23dcc2d8885d00a2218c29b945f2016417471d8e4310d2440442e8f7aa01747048e185b11d921cfc43b805110c614dc880885d1ee617e439e8867215a499c434886d04a242240c78197257221d48e991e2a8bf0144431853711463b248808867215a16c48e18503006e517c80588751b9a46d4a2083f924ce21a4a76886ca0bb15ac389871120ba21f28e0c867215a17e47b9885d238221b4a1e9059234621dc7e493bf2137426c0e0543da38221b443390ad0bf23dcc2d891c3287a56648c28ec9092a0702accd10110ce42b42fc8f7310ba566429b95ad092a478c4318f4710ea00bc6e651c1a202219c85685f91ee616c442e91c323823434a1e910f2b3214e429b849523c6218c0e088751d6a00bc9979440a21f219c2fc8f730b62470c8c28ec928a24fe40158862a87b09844344d0d90ce42b42fc8f7310ba470c82c91a31a1a21dc7e487bd101e4efc0e085b1220221a412b91c90c6646ec9f191d3288153262669578a21b217479b8d4f295155de5948b0f29ea541c58f8fc5143221ac99991ed29e62a1454c8ab5224a2c6c7e191332b92561ca95934910ca555ca918b17229e3b74a8c8d3517f6454c5e58cb724fe41e48f980932a7209dc76092c72aed4a6ea0392851ece4a6aa0dc87d10be4db4ab5941b1ea244349f094c89fb73734433886b03ce425483c90431b9202f47ed524f9b923f6a6e6d1b51b9a3b8a9a6c86710d64d3473f9043249e3b9405e8dc91f454e2ea178867028a3dcc2fc91b51dc637046e6815529da3d34848905910ed49164359043248a3ea46e4938aa4df2a4454c502b90b2492a762cfb518ea3b126c8d3db10b2492a6bdcd7b1b02020c97f53b190de3f5442f808d21b23ffa8e3c87f0f2e357643f88591f0e468a8f9ceb92aaa47bc86e920f23e555169a4887726422fe48a991552aaa47bc86e8b19229e4524a8c8bcb2b3e3c0c89e9545254536fe13781232af14b5e7818caf0f6232b2abbd13d2aed343643f918f121e413aabcd457053938f66f083c0a88351047ff4e0590fa3da47f34ff38bf23dcc7f988c7283d50de821886b207e3bf432a9531286d4b264378f73249649a4a03877d1b093dbe8b2945783c2219a9b5d42f26d53cce80083c0a91b0d3ca464d3b9a7639eaa1bd0431cfe21ac77e93f2a5db216c8e188650e7e4cd49258876aa9f49540e15559832a070a9b5c35326d546065fb9214a7ff29ec7068a7ca4cb395472d93d49caf394472b93d49a6b2f2c69a4da79b4e21da70ac0931c29455e8ab887ea803500443752138bf2484aaa8d55110fd3c0643f90cf209d3db643f878b1e95359e437864723b537867d3837b23453bde436847f1ded3be643f84751df1545eaab9516a66f4d2499b4e759cea21da822d0fd2089369e1b68da6a84f509c4344eb5809a3ad2835c4c520d5482e423920aa7f34fe443351dd849a477281dd101207543368668874a7a34f4443f5233a46621a2a10d42110dd5396a72887ca5974b2c43f516ba2d621fa6d9cdb31bc145d68ba8862a1d743ac43e5401a0a25002a73d4e710f9530ea61886ea8ef) (ReplayFast.packedGroup 6 0x42e45a8886d24fe53d478d8b1f1566449458d9139225e3aa490694f3150a2a645579523162e562412887d7196e42bcada8fb5098a1334671938f170e3ac497d93292a563c0c7c48fb92692451c8a0914d1e4254fa7ebc8751fae09444344fd790fa50bc7288e550056218c8c88fd7204e21fa7ebd42f10fa00ac43191911f92394472a902706f63e6a9cbd39710fe216c43781e11fad4e5e20e837b08e6216480855b190ce21b4ad8939710de093c0f09282a72f21bc460886710de07847eb55b1a4e621d43418867006e3a6443695b1272e3d1473f8fd31cc2398c72f835310d209440f792190056218c28985cb1ea63b5c04980c523a621f438787171c9a1cfc7ba887f1bf237fc27191cf02ea05547068df72356123ca1b4e4da38649cc4318513221246947278e4d294a463c368848509164cb272fc8691cc6397c8e9887d10be3ffa7e9c86d1fa63b4c43482511dad56c643a95b11ba6219c434802b10c64eb48e9887d12163d926e9c35310ce398472f8dd302f61b6c885958910be4d5443e4dd3a4e621b47318e6124e236ec4338e990db6416412a8dd307e637246e3887d10be515486485f9005600c4012886310d23f6cab584c508e61304a0d8f129ba7416443391b7098a49cc0b1886b1ba6059c6ea905904aa0d4c6dd8e991fee217ca2a802b006217e4431886923a655ac23984c127e6506ea0d83a1073a4ea4a37841d288d56c643a8869275a474ca734fd39fa649ca85cd1c3143149ce8e188649d7f437458c4d9f8caa367a9e3c1b1034a06a49fc50919b9a3b8c6ac90909b7f21bc2fc8ee89b6f4ae46db948eab472ef4a9a4e53977e54d294bd57f10c5534ea698f26a0cf4414431537990de17e4986519d8d4e46729dccf51088e46c2909d21310dd34de5fb8ec49f0b47149138680a31721bc12b81e123154a9e36f8501254d39b68928f27157a4bbc5575055a04e41529eeccb71cb24f7492d8e6c9f6f15cc2bc8fb71d995006a17940104ae21a2a00d1c310ca21f442d940110da1334338866b28ae489c2d88d4f2af23e144358d372772218c43485110f2e4de476980831b2221dc39f906710764a5c31c85f125c652aa9bcc51110fa21a443688670f2e0514841937910ea394c9b687db29564644ad153b9899a515c6a7887d10b63e1443593b91b7e436496f8f7d217a21a26dfc08d10d134de4338d37005621f426694571a9e216ca008f8510d6489c4338d37006a21d49b687db0fba009401890ad1f2a218c8e18865099a515c6a7957904da36fc436866b10b64f1c9bc8ebf24e621dc7ad9089208a0e740ce93a923963f2420e8587234549ce43292c30e7e4b7493953c790c64eac8e188651a9e3b4c434808301264f1c8248ffd1eb621dc85c85132b6134de8e18865244e219c85684cd28ae353c43e885b28023e14435886d0b6246d49fc8f7d1d92510496f835321b24f7c0678ed31ffa34dc434809320923d6c1e388771f4e46947668e290f2a4572a00c4cd28ae353c8ee8868a4e7219439f8513268138967da8c7510da180471191c310ca387c7668b4f143252f490694f325e238949f78b0f21ae21a472a8e5924ca54a45428ab31e362c7c8a192732b12133426484c5280221bc5c3887d19a232dc43f8ce313ce4144323911d2b1a512ca0795c522aa530c8e58d4f0b5a16cc54890af157a49bcaaa8e0f0bc6382486d91ef1ed63ac4892952321ba44b458d8b17242254ac89c9149225e5464ae48bcb179e4d248988e1b10c64ca429a8f89233e45342a7953925ae220a70dc1450c8e41443008e251c3e00ac0468fb301aa087c70d527390da21a4939903d0c8e37f2939c86d0c02388c8e188651c3e3b348e58e0f24e614c42a2919ea4e7388c8e188651c3e21b47668e251cb6395472c92d30c02472c939932520a23eac79e8e091c06383c4348fe104c221fca2590cf1bde46a46a791c910424e9a8d4c86d0c02388c8e188651c3e3b348e58e0f1c12389472d8e551cb24b4c93993251f563cf44348e031fc2098443f944b219e37bc8cf85510a9a42bc5c38b4f161e2864a5e920d29e64bc4a948f1b163e2acc55e9125163644e489795c921ae450c88e9265150a4fbc4f3926f155e548c58b913b225a54ac5e7913126923c8482885e30bbe46a4593914f2292546469a8bcb17f6460c10280d4a307338c43f8b8710d2051455e886d1caa3964a9492651f6a31d45a78e231c3e470c43294bd14322c3c7e993ab006a00ac601918310ea2f54431932922a63b2428790d3196e42fca7190dd10ba2f1490791db23922f6c8a68f730b2e2fdc75081c7242a3f2475891a3086a33428d4c26119c621fc4f38b8720a205147018e0f1cb221b472a92730bbe49947488e5b1f6a31d48d48fd3275600d40158877230621d45ea88631d92143c65b885d23b63dcc0e38a91082e106c78a90a71d624c7c66851a9840a03526f7d051238621947128e1f1da614d46f791a910c6189c0158f5120e240e406a838f043612f2838cd4f10ba47227f0d1c310ca387c992905110d205143008e251fc23b4c29a91a91dd6218c10a802b273f034445c80d49fc3388c8e188651c3e3b3499290510c0221a48cf85511fc23dcc774885f10ba4e7c43e4fe190d205148e19089039621dc7648fe120e2353c06780d5069e023495f88749e7b388c8e188651c3e))) (q (q (ReplayFast.packedGroup 6 0x4dce2d992729a3b16b493952638b6249ca7cfc53524e5477e8e191dea12315ec939528b8aee49caa7cc56f24e5478e2c29272a8d715c493952d38b1e49ca9a2c58724e54f162c592729cb715e49394e1d8ae649ca809d1c32025461e8e19186a30b470c8c24e21a4e6470c43f8e211c3953264349273285e53240988e5b10da21fc0f08257259a41647b7885d10ee468c9e2809301064d1272dc4d303c2093c7c191d310d141569398b4f2292546469a8bcf21ae3efc88e91e710da21fc9ee95352a7641549e78abd1cb64b4aa64d2cb099e096c0f08f82a5df470c8c24f25aa463c9455e92ef23dd4b3643784cd1f05477609894570c8e21b426691dca20349cc43491010b624b342fc92130d02526c12b903f29914b368808867259a51ac01a8875285e478aa35d10128d653e44348867028a4b3443e928b23c246d2964d28510e94a2e8e1927310ce21a40a285b10aca1c74389871b10ea00d47af83f907ea4fe476491852026499c945886d1e9a53b47a288770e7e21fc9649091232953e693991c3220251ac4338869028a4b3443e85b104ae0944a7c886d10d63e7c2b2871d0e261c6c43a9263271a34749b94f9fa59a21f488091e124e6470c434825704a221b488085b12392192c7cf8e11259a21f4130887f28d6219c0a291b529b63d7c85e80c9019621d443185370ad640f47d387370e7a501c9188ffd28be17ec3be8829216e1f248b78f5d28c540f68e19449285e413a966d1d310d14dce93991c3271a16c438d87131d56499c9318ec910ee071c17d9373259951ae9398f7328ae3e7a9cdd1c324e63e9c1bd939b23494b2e12d8869259651ac81e95b0a5973df496594ad10ea242c8e9887ca8d751ac7d2887ca8d749cc4338869028a4b2c1a9825b28ae217c268946b1a9e16c433895791d9e3cd443a8035295a56ec6c480cf216a21dc92a82f9060235443cd93a89e6b49cc12d945710ce21a40a292cb06a651ac6a785b11e9e218ca2893430ce2134442f92270e1e1c5ca3894b31e6a47748e192731a9e21a47a78863028a096c9a1957910da3b349a091a51d2e3b4c9d68fa501a6559c21c820b22ce39ec4358fab1cf2472c6cc92e31c96411c7ad90531d021e4443b4f35a4e619c442f947125960d4c6a7945704b613447d38f351ede490421c922ca8d749cc42f886710d2051412d922728ae3fbca358ec928a24fe40158862a8d749cc8e1922710be3fbc4338869028a4b2c12d945728d64fe40e080371f92107443b94bb2afe21d4431870f288a1a149af546ba4e6470c12d8867259621a40a2885f244e3fbc268835328ae04c4a3588750e1e1c7438b8f4f2686218ca53853508723f7c43690491e3e514aa53d1c328ae499c8ee886ca8d7470c939825b10d204c42688867028a4b2c1a99457006a4b24a358565294e1c6c3899185202621dc931949310da4f1c84890251b1e5292a35d27310d24d0c8418ed3012651aca6e52c9a71a3dfc95c8d5709120722965d42f10ce489c965803510ea3e94a7352cba44e219c8569457236a3df496591d310d14b2e43e885f1ffd4af67d38475104e4902a29cf5b10ed56c626881312af1524ea499272a9031c3ca4054a3826255e2a6bd1c324e63b4c87394d7234939567d38fc90936468a7cac3511f29462e8c5886d1caa21fc12a8fc90f2221dc1bd8f9a9cab394472a9026a31749cc43a918b10fa528c43795b110ce3a6443694530f96216c4348251028a4af496592c910ee4bf439f88770d064ec436d921aa59321b42398867028a09441bd92c92a614ec643e877b2762419a965d05126de21ac8899066a57b49cc8e194a3170e2d44436927f1d32219c95e8a9129ea3c6c78b8b0f163e450c88e8869028a09448c5887d10de514c42d87cb10ea1dec66895b117aa338c96591a31e9645ac43b8c0318ea1cdc8678dbf20a244044358b2913ce444c7e293e110c644bc7da868b23224414ae48abd23ce55dc99491151ed239f42738e37233536fe433814510da094443e886f10b63ffc1a995311ee64434885553190de21b47718dcd1cfe3d34a98903f1b7d514e436887f04aa528c437918b10fa56c443a88671d32514ca17918d0bf221a40a2938b08723734771886b1e8a39fc9839051098a35649b48493286e4fb442f91c91a7240048249030a31b514c43f918b294656c474c886910da095443e886f10ce0514771904310d64144262943710be3ba2a29c86d10fe095443a918b10fa1deca51886f1ee6217ca2a945310ee0dec7cd518ba94621bc8e98868a437486c9fc54a390ce21b40f08fdf826213347ef55b190d256c4433886d2946489c133918aa947219c0a2886d04a256c474c886f20a221ac82181e720da02f4a5155b190da56c443491d310ce0944437813110de07848c655b190d221d443e877b10da219cad888771fae398c730927104a256248668353005600c401288630b964e5c6f08fd122fa56d4844910b24d24892adac19503125364a939002a72f09449cb887ca19b094443e93971ffd562693990b910ce21b4128887510fa1decad888771fae398c63a8e611cca49c46688c03006e2f5493f8e99257a2a44a7a8f1b1e2e2acc5a89589219a3ffc9b6871d0e2e3d444f394bd0056218c2e58b0f157a2c7c8928f6b22862c6c8969139225e3a7c75491e72b6a21ac7d0906cab6b) (ReplayFast.packedGroup 6 0x514130908903923f24a228fa7285e123c8248d3aa9e3219c0a2885f1f2221ac7a08f7304c217e49a180830126498c6a7834f006a53c47af8ecf019e37341fc94dd06de239c87393df01460c0417c922309260722911d22328fd53766a794dc9f23219c42f942f1a9e498c9a18ed3011a020c7c894471ece3eeca2d52219d0e217c17b9221290e407c0239558a8b7353ca2d90e69f233e9c1bd836f11ce21dc7c8907f299e40f401a91a510ea52cc3428e071bf63d4aa23d3430106353ca238f9128b6439a9ecca01297a4d1496e54479a9e498c9a180930106511c9ec8f9710ea21b4a17885f04c249dc7ca866d28e23e6a93bcd4f1f753e5e4368867028a09841a79295006a50e47cb80cf2a8211e493b8f451b62465413982171b5603b49c683c903c64d3a9ecc8672686024c93180831a9e4f6443a834f006a3eec7cb53d9898a4d0c041809310ce051482493d9293e3f2420e8419082a51148218fa71f66031c818549f90ce051413093d91ee651442fb93430126020c824877d1da6498c9b98d4f293e3e4483f90311eb652cc01a8fa72736535c43b92371c56563a9ecc86710be4d0c04980831da609849318d4f1e8251c49ec942f1f4e0dec96e8877207a535aa23c2012687353c73a886724c6420c43a9343288e217c0a282610f9e3d9c1bd94a125a23d044358fbb211d3d9e7b38f94a5a313143be826124c6353c3368fff1f2a4b447ad843920914d0e6a78e7510ce498c841887510be051413092cb268656b4ab3942f087255ac26295631ee617e4336866720de4a749b694671a7e3d4443590490982122c69d556384c210e46a79263210621d442f8f4128e221acab190f327b155ae13088671cea217c6a79263210621d43be9343087250bc0a295672596412cab5886b2b2a43cca33866d28e24f62a33d29d041e519a9a1c867028a09846a78e7524c643d4066817b01a6420c43a885f268656b4ab3942f28624db47a88fbb087250bc433814504c2498c6a792ff1cf64b5443592431b323d042628d3b0bf2122c2608d5b092607226adcd5b262950c673a8d4f21ea498c21c905110d63eec97f50f59a9e219c931908310ea1df442f826106a60d2487a942f286219b443594712b2a43cc9ec4e15a1b63c9268dd5c71d6134ee7a08f7310ce051469d92cb20a245e496d8f951ea240c48e48efd284545e643e8f8f21d63dcc9bb4dc3a18254b2aa6c4c52a993706041809d28e556564348d811afe35ec04e81eb20fe0d4caca53d990fe1314a509563293e39ea920c87f087210dc46684c5293e490473d8453267d35de8aa9554a8f751ec6bb93d89c7b0dbc2389240a8ab21fc42d91a2a9cf21f4a73885f0efa0d4ca2a87c110ee3ff4a4d8e3c9b8b21dc4338dc5087a37046e191791a3645647d182c92045535e7d3836f29ae43ca689cd9f10d60514128907927c2024c82454aba17a52ac2f8501b90c600ac80d951522ea4122a55d45f22de21f486294ab0e1e4e826bfc8691afe3604689526b90d2400c1c7839721ce423aaddcd4f2b75431685e929e9e833d0496595cc9e83367ca1786550c8e3bf47a052e190fa1dc49704d9fa0a23e148ee8f369e8313146a7903f2202474c43e905104c23d047ca8fbb1b3e0ec41bb9423218a49aca5890089b3f44047ca8fbb098a474ca5090e7253a10e46cf4f41898a353c8e9905104c23d0470a84c51e8244047ca929d280e0ddc6cf55cd90de41447745527871e0e5ca9390e7019a342c069506ba15e41acae652d186a6353c9a1512ba07e09840f3863522564b440558453045544ae0f38261028a3baa6c4c87f28be3622a96cbf12a5a44ac63c8ed51e063ac498e8fb52b9d34ee8e988689b3f40fc8ac886b1dfa367c69d4e75a3a621a2a33d46723b54a5e7649451252d3626407904e9b231e5c88085f91b22511c43a94051b115186a3090e7072a0e644404dfb9bf639d2a56d205202556c67b994571e6d433e23a90cf10fd570643785f91e6d49ce73f81431e9947ce85e8862a17342e48f992729f6f3edc9394f6f9ede49ca909d21324e54a9e9539272aa8b42e4aa25451a8a249ca902d20524e5470e8e195c0ab0b42e4ac25449a3865122735d0b91cd548de91b9272a213470c88450d5a17243527aed1c31eb9511ea239272a127424c9394f3f9e7e49caa1dd1c32875548685c9520a2af455c939516ba2d649caa22d44524e5545e93990b92a2d4b4696892729dbb49cc85c8edc9ed742e47b55557a4e642e4aab54bda97a49caa26d44d24e5555685c95549e2342e478854f3a17253caad3d0b92b4d531ea6392729eef3ddc93951f1a17247c2718d1c31c6152768e1949c9f5f470c7d74eaba3863aaaa2ed45d24e54fc69f89272a4af495c93953b3a3864eca950d1c32541497692e9272a67b4cf4939535ba3864d6a973d2e724e54a7e8e1929ea51b4a349395267a386499a960d2c124e5381e7039272a5874b0c939527da4fa49ca7acd0b91eb13f0685c8fc0a24342e4890514ba172452a88dd0b922353ef685c8fbca14b429493950e3a1c649ca859d0b324e53b367669272a1d343a493950e5a1ca49ca7f5d1c31fd53f667ec9272a8c7143493951bba38646ea7bacf7524e546968e191a4a2df1cf4939545f8e6e49ca918c73f24e540f62899272a17b144493954db8b2e49ca708c59324e5)) (q (ReplayFast.packedGroup 6 0x4f1643593c51d2e396c72394b9207e3eaa9e2d1d310fa217c0158863275621d43be85f70bf64f148098f9f1c664b0c7028f692562198c8d794291cf238fc4138ef928265604904881ea78b3e9c43e88750efa38749e28f69293a424c7fe926aa93b3e9ca4e926710ee38bc9d1926b898a49aaaa6d45125960984a17843910ce0514a4788751dfa474c88b85f91ee621f442f92971da6080497790132a9a570c927538ba8a24b2c130942f0872219c0a2948f10ea3bf443591d3222e17e47b9887d10be4a5c21b81e7222641b49c5954d10c63b4c05e909525de404ca158e490e1e1c5c94f5451a5960984a17843910ce0514a4788751dfa21ac8e9887d10be445c7b9843710da51440f38f4720d93bf68e9887d10be4144262958d23924db4436903f1dfa4f8499c55c39c923874ae1548fa3a6445c7b98867028a4e3421b8261259621f4a4790511aae1054247885f285a50dc8e44d57a22e523c82891d31ee6219c0a2938d0bf20984965887d0392355c42f942d2b1621b2a47cf73086e219c0a291d310d6523c9c6887d10be440401a954d0402083c9cf5117898a445a940d28110d5445e1309117259644ac79b8f8510ce05148e98f4110d635fc43e943910ea51c471e5439a2563d044358867028a50e413091171f0a35fc21c843728b239fc23794952092508aa4ad12b1f0a10dc7a0886b10ce0514a1c8e7f08de098488b8d7f207e10e42298e7b06de0d3ca4a545990ce051443582611afe40fc21c815503d248cc7d492f728b202ec7dd4e3da07e3d044358439086e38f40aa81e924663ea497b945901763eea71ed03f1e8221ac71e933f2092508a71ed03f08a639ec71e904926de53dc9cc53cda07e41249e6512ba3a6217c43e545190d621b40f3886d04c2474c43e8eeb1da6024c04688631f225144433912b1f0a17e421b924f1b7646542448df6a257474c435886704c23bac769887d011a218c7c89451202621b48958155249d55368e9887d04c23bac04688631f2236d47a38261082a55340e48de51efe474c7758ed310fa02344318f9128a2404c8488e1d25de3e9c0418093236e46d48f08e271d9a3a549e18e7aa3c309848e98eeb1da621f404688631f2251449778fa723c24dbc2629010aa9b09848e98eeb1da621f404688631f2251448098e1d082a4bbc7248fa70106024c2fc8f8510ce40fca1791b725ee46d47be954d235e3d447fc80bf01763eeaaa6c86b23a621f41a98f6910ea5534a0292409e8f10546dc886d1e8e11dc94351b790ce21ac8e9814510fa217ca1782611dd602f401a8875011a218c7c88ed328a24bbc8098e491ed250ac8db815b018e03140128031082a3e9c9bb91af1ea23fe481f8f850bf207240cd84c51ae150ae7be81792855493e21b826110ce05147758e7f249e02f46e655c390d650bc1308867028a3bac43e8dbd02aa570c84b8ee310ea3df405e8f6928554a1e96585f926f23e1481f9286a49f10dc433886b212e410c927519590da36ec0c78f4d232a3ebc43b528790d64a1c9a6526d90ce05149365117a3a621f442a92cb2842219c0a28f8524db40fc326904b10da3bac9368437222e4d32785c8631e164ebc8e98f8510161ef43dc88671d664bbc9508e35206d3c2e4318f85275e3c2c98c91151dfe13648e9887d1ee617dc2fd87bd204e219c0a28eb325de404c7b792a11fb256343ec93a1233a21ac3878165243a21d29d7d43b10ee3e142fc8f731f9221b49958867028a3acc9d7908925de404c025818922de20b47b791c920a2403c435938b20f2079c13b80bd004a024c0628ff928c24b9c7ad849f23993c2e7c285f9157a3c2ca79933d20f63c4475b95071e2e42bca1d91d319a221f47b9910113ce1e2c3c785f70bf61ef43dc886715224f546578cb7028a3acc54c955525de404c55a8e6d1c2a3ed463a882d1ede4a84a7c928b16422c746718b872b1a38dc89c8eb110d62ca45df91371e064ccc7358fc3161e447486e958722662c5c908952b2b923b749a48bcf179254648988d3524a63c84871cbfb1b6e538aa8fc86d101619348e9887d10b6455c8df8ecd1f561804a8f4e8ba3a621f442d8e8b285e438ca8f84cd098a41447c787d71e1a1ef48044e8b810607ac775814510cd46fe8ab8d891cf9547e435886d101619348e9887d10b650bc433814521c6131447484ad0956129ca8f92ad22ae3d2c43b8fa71d9a3f2474391bf25523a2c77592911ff2024c05080bb014a4a949428eef1fd9438e4338145285e21b432691d310fa216c88090e31f0a528c7b98e9310c60234948802b284e43e49cf4e938c9a474c43e885b1f0a17e4433936f10164ab47a58eb32541438e4338145285e21b4405864d23a621f442d8d4f21c63d9c43b8f5b072e0e3c82490e71d263b349548eeaa947472495b94a2a687095c2669578a14b21fc3ca90a49ceb476c34092cb280221faa0fc147283d3e46433814510be3e4443590511e823dcc9bb936b1cea219c42f93430126020c7c8886b028a3d047b9937729e221d469d85f904c234749b98ed3011a17dca2894812186070468c8d4f278e3e9c1bd88e7273621dca5990490d0a0f0c8d08d311bda477c02d91fd2baa3a3497288831ea637a48b653c7898a412481850c39f92107486193c7288a4324859887727561b1c70b8f749a773d042fc8f7310ce) (ReplayFast.packedGroup 6 0x513443b88691f6639d432886111b3e3ec486c949b1ace40fc32993731da60234873952710da218c74b847d06da381425b94071ffa38643e1919f0f6249f2993d45110d1520643f945110d1470e433938d10fa217c88089e7238647b4a798f9110ea1df46688bd51d060094a40922720a22e1c4348b0f10d62ca45489451028a435c92c8161264e3c6443f8a852aae3ecc54c94cd156a21dc60195031e4e2c7c58d8fc51f8644dc899911d2b92479c96e8e2126d63e14769903f1f52079c4368b4f267a35dc9534e2190d251446a7900f019d4a9e5c3912d2a562ca470a8b17229e4524a8c8d35269202344318cb728a2338c4358f85254e3b6481f864b0c9242bc7e384531d62439c9638e21279e2f145ed94c51e0632bc65687b11fb2220ca3190129c433e14324864b28a2388443f926718ea44b4a959349196e0234041809310c64a9c95d90c528c62af48738883258e421c5fc878f1fc954be8808d4f1ece033a96ed45110fe217c88087cd22de4e7c769808d25ba218aa40d4811da64e34012936b90fa217c880939ea9034e3443e885f220200947c888750efa52046a7936b019d5206a40886910d605849c6887d10be56c401281451dc552069c6887d10be0094a4088692a5e05140b08fb31b3d5206a288868aa5f2c9c7c88875271a21f442f9101004a54bc3be948113ce470c8f694f325e256c4668887f19c621a482c814510ee300c6cf85f91f662af40b4950714fa2a149378ab523ba5084a1690af10da2d4475882511fa9477612b91dd27f246ac874916f21c93f5678b8fbf24fe4e3443e885f2b62440401291c313ce3e445ea8b871faa44745488ee3157a35549fc8d0f1a2a05a489290e91dfe2ef453e8b2122de4794aab8cb71f8a31d4a5e9523225e3ed47b58fbd22962c64ae4912d229a453c5e6952b1d4245245f18bc92a323c84aa3552f90fa217c3be94812b6254bc43f886920b2051443b8fef0c2e1f3c96d4fefab6247247f7825727f23b248748e311edd54bea288868a71b474c434526398d20e4c63351c3939a02a44e74e4f9c9e461a7c8cf9110ee21a4a2890589f233e444348e5da3a6514472e887ca37746ec7d391c29f233e44965887f28ae498c43e8867271a21a43e7952e9f233e4488093311a9e52341ba834f06da4d42998d33119c632dc7c88b8724c63344880802713ce34946918d291a5641d4696886715224de44358b29271a4ccc85d902324b23dcc8f68fcb2aae53d47c294f307f221a4587903f150a491486b8fa91f8e2a646de948b2602079c8258ab51e3621b45a790af1e4e2c7c99e8fbf08a64a8c7588b1b1f8a455488e8f031f8644bcaaa912d2b923854a958bcd162e4d24898914f2292546469a8bc520b2300ca628bdb17ae0afc16094732052439a82cd42f20b14de6931887d004e4144ac693792b6221b44348f5f90ce05147af8dcd07f23d32998d45110d13e4688080271a5a34946918d2b1f223b4c434933110d642ec9cf4f9190ce3e445488b8724c63344880802713ce34946918d291a5641d46968869161e435c998886b16524ccc85d9327204649648f6955729ea53cc5428a99156a540c7938b1f16363f147e1913722664474ae48bcd22624a541fc886b24b25144671887f22023de465b8f73069e4e7c0678dc10126353c95d8f85287631d481f8c031f8e3ea492281e7209607a4a459301082e21b45a790af25464cf424f84a508a63ac478190e72a420b3c9a591d4a52b4404934834f25294cc67c888672202414493488e9069e420c94293312ae13e46931887d1f224e34828886707f20fd488080271a5a34a46928d2310d205147718d112132105ca76886d2b1a353c9fb54eda20253b4ae08d4f27ed4e364338d2d1a523494691886b20464e340a288689f233d7c4345263a3a621a29a8c02726624d440675451a3a621f4130942f10ce0514a288d4f24c63e4442f8863011a4a44015948923a621f47c88863011a43649318d4f22b621d43be8f6721ea4b7c9e45451a8a248cc72d9256a46748cc20a826110ce051488b931b2a9a3bac8b3938b259650bc21c948f10ea3bf44358d7f0bf23dcc8e5926d098a4f3292bd25723a621f442f8261285e219c0a2948f10ea445c919841527165144aa68eeb2636459c70e8e050cc646b426292bca4af4b2c5c391d310fa217c88089e7161e0984a17843910ce0514a4788751dfa21ac99991170bf22af45488b2924b2555ca918b17229e3b74a8c925729e62a1454c94f5156a449458d8fc32b0e54ac69a92331ee610540e48de517d62fd49c58b4f28a24cf48aa9555291647bc86e920f229a43045f88f2d2a0e2c7c7e291332b924d245fd8f2f1f0232b4aa68bd521ae44dc88e91e71e422f2c94b877d0bee17ec668918726b6396c702936f246e218c7c388b9284d4dbe86085f90db632dc63a936f18063394a96523384c2474c43381452a9a3bac8b392cb285e10e4a4788751dfa21ac919938b28a22e1c43e885f2202279c5879333222e17e455e8a9116524964aab9523162e453c76e951924ae53cc5428a9929ea2ad48928b1b1f86561ca958bd52a0e2c7c86b8fc5226e447489995c923ce35fc7b992970efa17dc2fd843719a2410c84a8e7f196e3b8c6e4802b10c64f148c3935b25de48dc72d8e0525861b6c9b792b118ea339485793371d61)))) (q (q (q (ReplayFast.packedGroup 6 0x31d4acf54c59a9e2e1c594886b266621bc92c955723da53cc9c38a8515322ad47938b0f16363f0cac3952b2a462c5c8a78edd2a3234d4a818b211f8a44ccae48f17226e44745e79131269221a4a288ce31f22024c21e9079267621b45a7933d1db2455485795551d6247bc78190dd241e453486094c526024c848218e7f1a8e53eaa2acb87165221ac92c886f10be440499989e723da53cc9c38a8515322ad4a8195571e4e2c847e28b1b1f8644ccae4942f28a25134601887719c621fc78b9137223a32dc7c8943328aa350c7a587c10f8e31d49768e771ffa04846a783cb2642471481f8e1310863ed485791ff1d622804689915510da2d3caaa8e15225a2c5ca95914f179e452489895191e123c0c65684b125024e14a0b93589ff721bca1788671b5221f442f886928a2513443b8d6710d644046d190151ff63ff47db94c11af600d443a922528f6361c10094789f6f21bc3db8caf1ffa2e1c594886b10fa217c880933313ce4964548955723da53cc9c38a8515322ad47938b0f16363f0c434945110fe1e5c55e95872a56548c58b914f1dba546469a950316423f1489995c91e2e44dc88e8bcf22624d24813878f1f9250bca268c0310ee338c65b81df03c633447c88f731a9e3edc0498d871b1610f483c9019267621b40288ed9263242bc85c8eb121823c0ca62812126413fee6b3886f1b52219c80a8a9110d2514443f90271ff621f4437885f1ee61f0c6a791c5170e2ca4435925922024ccc4f391ed29e64e1c5428a99156a540caab8f2716423f145878b1b1f8644ccae48f17226e4474434945110fe1e5c55e95872a562f3c8989523162e453c3c78ce319a23edc049843d20f24ed4436933d22aa55547da8c752a753ede6a788691ee63edc435886f10fa217c8ac8f73238a40fc434936b02ea3f1c7d481eb25e93ede437887d10be353c8e2903f0106080497b4ffb90de50bc4338da910fa217c4349451289a21dc80a8da31ace21ac548910103be078c5948cd11e9e35ec98c95b92b764bfaadcc86f285e217c4349451289a300c5c3925922024ccc4f391ed29e64e1c5428a99156a540caab8f2716423f145878b1b1f8644ccae4887f0f2e2af4ac3952b2692548c58b914f1dba546469a8bfb22a62f2c78b9137223a2f3c8988f210f1e21dc6718cb71f22024c21e80d32676028485c93212b7243045fa915118ea54b2a42c86f290a514443454859b5221f4437886710be3dcc79b9373220240546d18d6710d649a4a60803510ea52140ba942f296240247a88fc722b2361c9128e750f86384c7ff87171ff6218c68e944124163edc73480ad1dca539c9d5887f1b1221a481390b72586459c94754c1a98203326b3c86710de3dcc6d4887d20a2368ca1788c503c6077c42f92691ace51444344d6790de414443e885f1ace21b48808f371f2221fca2688771eb6427c8229465032a36444318f4f10d1364643e885f10d209449f08d912a9e4f6a6d1cda310d14fc6896913516a2453c70a8b169b4750bc4378e5d28a2403c7ca55bb812641247ad5077819a41dc0674d9d9efa52c43be9323019a033c6ce90e6a8cb21f443f94650efa56ec43a4da990de474c4344d81a9521edc8d1501590de40548e98868a02b40544378d81201e21fc43e885b285e3e526c0cd811b52368c867901519c621fc9f8920d29e621bc7b99031079635e443e946510b6279c9868867152221ac5948869161e496478c9333150a555c8aa90a51532555443b8ab52496540c7938797163e2c6c55e8fc51f8653448998ea908fa21b45a792629af321bc8e988689b0321a480a887f1b0235e44378e5d23a621f47f6886b20a249a48248ef127b60f0c43b834f25fa21d2778c86f1af2360480a887f1cba474c43e8f731fda21acae6865520a240fc6be95c510da4124778845b23ee219c0f1814523ea12ec6b18dcf04a24a249348d731b4a0d4c1a791b110e936967fe88671b0235e4824886d10d621fc7c893951eb6369443b95d523a242943ca8035032e1f1485a8fa31cee40340b74fed90ce21bc72e8fed290a49a47b991d310fa405443f8d811af23e440f181df1dd221b412881e720923fd407480ed1b4a220491d83c510ea0bdc97e88769dd321bc72e8ee923a621f443f8d811af23eb4824942320060d4c1a792492771400e6c08d79209239748808f4f20053fb69f8920d29e621bc72e910113ce4ccc8aa8f111d6e4054671887f170e3dcc828900f161e2ca44338a9124b2078c0ef95571532555455a95031e4e2c7c58d8fc51f8644ccae48fed10da2d3c82c9263970e44b4a9593491c2a2c5c8a791492a3234d45fd8cb710de474c668887d1cba31d49318d811af221dc60192c706da454c8249029206245a48158ed90f2e42bc55e8d1a9fdb21bc889838f20073974a17944d10ee0db48e9887d10fe3e448018f5b05f640ac0908eef1f923b0c7f6501590de514443451b190fa3dcc77494231ea21df48d853ff94fa29ec9ff90149fc721d47f191bd05423742a32c85b22015396436887f29ca519440591571d9953468f694f3150a555c54c8ab52b0e3c9ca6850dba1ae436c7938b1b227244dca918b17227656da7c8cf9110ea3a0c6928d231a564e3443e885f0efa44048e180a51a22342c05380a910d64144433942f21d640049718fe7201242b47a89481264e) (ReplayFast.packedGroup 6 0x32dc601887718ea54f472894fb1d32106c740920509c24062a7dc86b10ce410ca7d8dca9ca339449ee5019a67a4834a7991551e223adca83912115362ad47368b211c2a2c7489c8fc3226657249a48f17226e44748f38c751ea61a2c3558bbf17922f7c5fd9153178a54d49ee8bdb2a522fdc7628b0f1eb1465e11d82351ff1389643f923110ee0bec43a8ffd22de3b346c48e7d10de44047ca94c32aa221a48e9887d1f22563497186011a3a4dcca6d8e19233e15448948f530d163a04712823f046a06540c4919729b152364348f0b10de474c43e910110fe48c443b916f1f4e36247bb948d10ea4064ac690511a3a4dcc9a292e126da1f7473e8e8f0c024f6c7fe94c320023d6c9ca8d55072e439c431929d1c324e4280ccfa710fe48c443b8f0b10de4404a468bd51eee2af499e920d29e636248b793ef13ce45547888eb72a0e3c5c43491d3170e21ac5949019266a3e748078b0f1f0e219c5488ffd163e218c92c8a992aae3f14a688ab51cda548c89b952b16362c5c88e8fc3229e44ccae491e7232645f491e519390ea21f43be8e370e1e464a91ec87f246221dc7ce8cb710ce05148078f5b1af60bf47d3948d17aa412404980d3247a3bac10995b4a66b3e5480c8fa710fe48c443b8f0b10de52345ea887510d2474c43e8d89266a3d6c65b82fd0efa3814a208d2f165221ac437910113ce362443f916f27de48c443b933d1eee2af44338a911aaa53fc92c95572652453ca918fc11d7d34be88091d31f2234bc6938d5328c24a72a7fcb8716524cf490694f31b1221fc8b793ef10de44044f391551e223adc5488a99156a39b47bb8abd10d6219c92c95572a462c747e191352a56541c5908f171f8a44dc88e91332b92479c43491d326da3d44940923110ee0bf49c295b4a4433d2c9548fc9244156d643f923110ee219c0a2908923a633447c88c751f4e338c7da90492b6a2d3ca8f9149215e53fca8c8eb11a6a10f46e5d095254639fc7818dcb2b454066594886b1f4e21fc91888771e1621bc880948d17aa21d47bb8abd267a4834a798d8922de4fbc4f391551e223adca838f1710d2474c6688f91170e300c63a8ce320323f2420d841711463d2c65b93ff101655548578a9b1f6a09fc13b82811d622ad47368b4f16423efc7e2911d225e57248f39305200238147998f5b05fa43f44338a912afe12d49908145265232b48448f03033a2a9cad353059f6a3e4463a8abd10fe3e748078b0f15220bf47ad9321096a545c98250199e1621bc7c8887f246221dc4348f7720323e748079498a03321bc7d3887f246221dca46887523a63e447bb90011e6652664338f5b05ee0bf40a294989e1721a426682571f063dbe12b8f6f10fd500612b887f23a650047854d37a2a634da7bbc8671eee4064a64887d099a471a7bbcf7710ee21fc43785f922f657048168fa7201e1e5c81592b31a9e501a959c86f2566433c2fc8f7710ee21fc3cb902d22f640acae0886910ce051480c921326ee3a1c8078c751f4e2e1c8288b29161e21ac92c8a9129ea279c99991ed29e62a1454c8ab52a062c7c7e295571e4e2c6c7e191332b92435c89b911d23a6334467191c5207e3ed465b87c71cee210c70990af23fe501c7588a0102424554aaa93f12a562f3c89891f320f221b45a786311e4a2c5c8a791492a3254f46db887527a643e4068802b2956218a9e9c86910ce05149e98ee301a2371482151f39da602348f99012a7a721a40a280c5005600d477581bf037a4f4a816d02d10dd5706437902d10de4acc8bd886f0bf23ddc43b887f1046492c6f095c11a9e3e54a03517b90de21f48e98868a03321a480c887d23a621bca648866a7df4fbc999886aa033219c7b98f7710fe07844379015037206dc0dd81e303be1e5c81695af1f4e521480c917b23a621a280ccf7310ee21fc815886f24d2501a8bdc86f205a3e9c7bb887710fe1e5c815917b2032517c8b5921320a221a443590bd1dde36349528ec3018a501a761ced310de3e4443f95412a5e3b0c8e2901321ce40fc74a928c9ddf21a4828886b1fe2406477792af28e53fc68bd887700563fc404692a501a142f6828886b10d23e9c8bd8877217a218c0158ff1011a4a949b55485a01e3e528bfcf7310de45fca424da9a632569a80acf7310de40546d4887d285e368c6b3886b10ce217c880886928a2513443b94551efa52c43be8d9d10ea4c8c6a78dc1238a40fc7c591591cf603446cd82011ff151566b38b2910d6219c4378da910fa217c88090151b462a44587886928a221fc0ef81e3285e33447b994550f1e3fec72c8e9b29823d3c01a88752b76024c6c39079244a21b47388d892b7240d49948f68ab7721ac437885f220235eca179451289a21dcadd92fe9d373dcc6d48cd11ace219c43781e303be32dc43e885f2202279c80a8da310d62a44a17886928a2513443b8c0310fe2c3ca2a878f0f2e2af47fd8e9b1cb2496ca628d4f238a40fc76e886d20f2020c7604edd9ee636a46688d6710ce21bc0f181df196e21f442f910113ce368c4358a91285e21a4a28944d10fe2c3ca2a878f0f2e2af47fd8e5924b6353c5c38b2926664964aab9523162e453c76e951923da53cc9c38a8515322ad4a818f2716423f1458d8fc32266572478b9137223a561ca958bcf2262338c7c88ed9215e3ac478181211f6a)) (q (ReplayFast.packedGroup 6 0x3ed45488c03196e362499e8abd10fe3e5496d9441200e4d0c6a781210262526c5c385fb2a5631d4a2492811e964f447e487b9195e3c0c871886300563fcca8a808d1dc62d3caa4815b26765512871d16f1cfa4d2479092c325423d74764909b169e4524a8c8d35179654f4871528190fe45bc7668c7526923c840988b870242353c4348fad291a40fc4338647270a4a04435933323a63344671864d215e3ac4594864b0c923e44a2688771eee3a1c4f38fb5028a2a4465b8d890c6e2d3c8a495191a6a2f2ca9e8bfb1b6e2f546e5841b284a406c82483b925860aa48dd542590ee106c60191530c622a9c31b8b4f219e45bc73e8fa71a9e3ed499e8abd284a12dc1df90ef10c64ca496192a122963d74764914d29c6071c89e8d69264151264348fad291a191c433903f10d63ddc0a291d310fa4ddc80392811f2a1934a268877209e3c048d194491f92218c80d941f29de00aca8a808d096e552498a534390d2523481f9343170e54ac7d688691eee219c0a2948d23a621f49bb903f26862e1c323886b200e4a046688ce30c9a42bc7588b291f6a2a44a268c0310ee554465b933d157a31d4abd86370c622d3c55391492a3234d4a9e8db710ea2f547288dcb1d32479c740557b98ea36247d688691eee219c0a2948d23a621f49bb94411f2a3d3c43192c31f223ed4548944d180621dcaa88cb7267a2af482793d11f4e3c2cabd825110ea2f545a791492a3234d49ee8e812a52479e58790d4aa232af48969135169e453c93f9511163144c689891e726222f327d6cf7710ce07844378869289a21dc6018a911ee6474c6688ce31f5a42bc7588d7b207e2e1c55e933d241a53cc78c950710fe21f4ae2886b24b22a1454c8ab51cda2c8499989e72aae548c58e913916523f0c89995c91e2e44dc88e91552aaa3e4480a81df1d0e3ed465b8b0f29a22c5ca95914f179e544c898951918ea5214a9e8df11e0632bc65684a5084e4a0473f8e991d82496a6f8c86b1f6a567c6f881210142550406981752b7a439a760cf7710ce07844378ec1169e51346018b87157a4cf490694f315223c64a838f7310fe21a48e9887d2b8a21ac92c8a8515322ad47368b212666279caab9523163a44e45948fc32266572458794d12a564d248aa9555162e453ca8995191a6a2fec8a98cd119c63eb48578eb11f22077c43b8e871f6a32dc72c802b011a4e7c050932118ea571a72cce592a523ddc43381e110de3b045a78b0f10d22a447b991d310fe21f4ae2886b24b24ccc5948b8713ce4cf455e93191eb23ddc43381e1170e4cf490694f315223c647b9887f10d221bc8e9887d2b8a2ca455e89e710d64ccc92c94d12a564554aaa95572a462c5c8a795132a3234d45a7952923de4374907914d21822fdca268c032a0e2a1454c8ab51cda2c8458e91391f8644ccae4934917f6454c6688ce31f5a42bc7588f9103be21dc7438fb5196e31d4a4295c72b0a4c8476294bf2a813b06a268c031eee219c0f08b87157a4cf490694f315223c64a838f7310fe21a443791d310fa57144359259150a2a6455a8e6d16424ccc4f395572a462c7489c8b291f8644ccae48b0f29a254ac9a491552aaa2c5c8a795132a3234d45fd915317963c5c89b911d179e44c443b8cd119c63eb48578eb11af640fc7da8145196e49fc128911320f24f840498ec118ea4b1c9db8f03227a496c98c90b89af72e1c55e933d241a53cc78c950710fe21bc8e9887d2b8a21ac92c8a8515322ad47368b212666279caab9523163a44e45948fc32266572478b9137223a4554aaa8fb5196e39d47c2900f1a9e31d45878d7b1e9e3e74a688b1705f6492c8b4952b229e21d45ea93492a26479ca8c8d3517962fec7289153204e54a498c90d522362d3ca9c827720f244f404992c71d813eb67b9886703c221fc434886f23a621f4ae2886b202a23a4a2688771d0e362440592ad1f5a193476c84a7095a128c8ab93d11f4e403c79f8d4f29b638448468ee525364a14a548f4f014205d417b887510c6407c83f877d23260b443e18e7d23b23f7495f80ed24993eb67b981e11f595236437825725313c2e4348f0b10de474c6c4948d1c4651047028d74a91b3e5443f923110ee3e9c7bb9407291a3554431548d90fe48c443b8f771aaa3c2c5c3933d241a53cc6c4887f22de4fbc437910113ce45547888eb71cfa4ca48908a9b156a39b45488e15163a52341db88671eee48c443b8869028a42247128b291f862af443592591cd6437458c914f226a54ac17d8bd52a0e2c8478b9139226e447489995c923ce474c43a8fe718ce0bf417b8ecd25b63d447ca955119a23e4463a8ce31d1e02840569221215e3ac47458b4f2a3621ac4338145196e21dc69a8e512a7a56fc94093611b96459c74c9365233d56fe254827f195a56fa9b0c86b1dca407c0b1804726c13a2e11d8235032a407a910c86b10d2051417d887510de474c43e8f9110fe202c32692211d153a3e99e920d29e6279c8aa8f111d6e4ca48908a9b156a39b45488e15163a2ca47e18abd10ce21ac92c8e6b21ba2c648a791352a5621dc0a290891d1e474c6688ce310fe44a48cb8b4f22925464a7d951f271153ee69a8abd267a4834a7991551e223adca83932922422a6c55a8e6d16423c5c5488e15163a44e489b911d16523f0c89995c923ce219c4359259028a) (ReplayFast.packedGroup 6 0x35748e48e051a9e4b2270acc7515224cf490694f3150a2a6470a8b19200e357478c8ab51cda2c7489d88691f5a52348e9887d10ce0514a268877226a353cac6886b1652453c587920f2266218c7bc954929de00aca8a8db51b7245d47705133a89a300c7bb8abd267a4834a798a911e32541c55a8e6d1642385458e9139226635745c395c910d23eb4a4691d310fa353cac68b292a2254ac9a48b0f2a26546469a8bfb22a62f2c4358f8502423c5c89b8e9f226233447c8886710ee3a1c7da8145196e338c83c8e3725423b2498e8eb12a7a36dc43a8bd51ca254ec13b909b083655d2a9dcabd267a4834a798a911e32541c55a8e6d1642385458e91392266572459495112a564d24a8995191a6a2fec8a98bcb10d63c5c89b8e9f2262219c0a28b4f2a76453474c9539227a55d413f9320a63b35748e48b8710d23eb4a4691d319a221f47c88867289a21dc7bb8e871f6a05146018cb719c621fc857931d1016434474990b11e9646fc1288ead1f922d3c9bd81c7229a063499094089c6f3eb44348867028a52348e9887d26ee33447da944d196e338c43f8e371d6242bc40590371e961ee471a4e3790fa4ddc71b8bbf1a6a54f46db8bd5232654d43dd941ca0f3513460193491a6a2fec8a98bcb1e423eb44348867028a52348e9887d26ee33447da8877196e3624671887f1da64b0c83c8e37169e2efc8a690c12a723a845fb915126023d2c40590af1d6254f490a8db717a94c0666887bf0f72464c6578db72602370a6aecfad10d23ddc4338145291a474c43e9377289a21dc6c484cd04ae489c6ae8d552882218c9619400a26b2a4499e920d29e62a1454c8e15163244d45879210a26b21a4a468867201e3d3c4318b0f2269403e8078f94a26b2e1c99e920d29e62a4478c8a8515322ad47368e15163a2c6489d91352a563ddc55e950716423c5c89c913722663a7cae49131200e21a47d6948d23a633447c88867289a21dc7438fb5180632dc43f92d31f2a530c8e48e1d05f6420c01a940701063d7ca978fa71bc20db497992ad0f1e41dc051906b10d62c9c971953a9c3b21a47d6948d1a3a3624433814523a621f49bb944125863e547a78e1d29523c2a70ecd891f5a21a47bb8867028a52348e9887d26ee3ffc43a871727de381470e8bd51cea17ec66889e71f6a2a44a268877196e4cf455e8ce310fe468c95692c51f921e3c3dc90af213632bc7588b4f1e0641548f88b2925c654a2785cd891f5a21a47bb8867028a52348e9887d26ee3ffc43a871727de3e547a78e0526522f5468e9441258639d42fd934919a2279c7da944d1806554465b933d19c621fc78594db04a22d3c8a495191a6a2fec8a9922b215e3ac4a9e8e511c3240747328e811c064b02732d01d1522219c55e8e991cca3d4c9d586af1dc637345df90431cfe2f14a9a8b272a962f6c7ac9180a45736244348fad291a474c7028867028a21f49bb887f101648aca728f4b0c12409a969cf77157a4cf490694f315223c64a838a8515322ad47368b211c2a2c7489c8b19227644cc5c395c9226a54ac9a48f17226e3a7c89890071f5a21a44338145291a474c43e937719a2513460188771b12338c43f9051201e3e745948f4f1ffa0beca89920f232621d4a8c92c31a6a2f2c969866d1af645a43e18eb1215e202c9568fdd237e536c9a28609257e380c32252d3a89a300c5fd915310ee0bec5ea887510fe21a47d6948d23a63ff48c9886b26660bdc4338f4f16523ddc0a2887d26ee33444f38fb5152232dc6c48abd19c63e142fd85f7246e45bc73e932925a63f2420d841705b63d2c5f5880b2a2e42bc758913d1b96552c85c52d390d2219c7a78d8910fe45bc73e932925864a849698ec91f5a52347c2944d18062fec8a9886b26662ca479091d319a23e4443b8f771d0e279c7da8145152232dc99e8abd19c643a45a7914d218254e45fb9151038e4aa47a5880b215e3ac47288f03242a32b47ac8db32a662a9a954d0c110d61ee44118caf26f64aa4781952d031a06747589321208a42ec8578281094e3fe291bd2371fd54a8643f92a1230943a6128909b240a4a8487450079eee2af499e920d29e62a4478c9507150a2a6455a8e6d16423c5c70a8b1d227244dc89d91331d3e3eb44348867028a52348e9887d26ee33447da944d180621dc65b8d8919c621fc3268647215e21ac5948eb1229e54447549131200e19949138663161e2e1ca89952b2a3234d481f8c751f3a54f47fe82fb249645a492a9549232621d45ea92c31ca2409ca9490d5169e18d412894aca07f31d40908f77152238544348fad291a191c59495112a562af458795132a3234d499e920d29e63c64a838ab51cda2c8478b8b1d227244dc8998e9f1d5244c48e98cd119c619348578eb110d640fc7c88867289a21dc7438fb5028a300c65b953d1b6e21d45ea8e512a9255d474c841b2a7618d41289079240a3b4c809553b957a4cf490694f31e32541c55a8e6d1642385458e913922665444754952b2692544ca8c8d3517f6454c5e78f17226e3a7c8988b4f2a76571c7818bed21c22faaabac86b10ce42548219575248955267d6886910ce0514a26887710c600aca8a808d1dc65524821500790d23eb4a46864710d64ccc8e98cd119c619348578eb11652192c3248f7710ce051443e93771f22513443b8e8713ce))) (q (q (ReplayFast.packedGroup 6 0x2c7486e8fc3163244b48a7952b22924d24a8c8f211a6a2f2ca9e8bfb22a645bc8278f01096e1ec48818efb0e2e52f48a5914d272644f45f68e4b1dee3da440f920725853bee43a82fb006a3bec7f152c390c64b0c70f919f295e478ca35927d25ca46643559108a2df3e9ca2f916f1c224d149428e7d1c32467aa54d579170e3ddc55e955110da49fc7638f1716a24ddc8048f7323b63d7c30c8b271f7e4474880925d29e64bc4559912516423f1489795c9226236146a788690c2a219c7a7886303be3a1c30b89cf10de184443e87db19a2338c88690af1d62405447495b110fe31d48bf8f51288209447c894a91b02442c81390a1219e3c048ab945f1c224d149478e7ca143473485084b71a3e353492f54a994fa3ed4abc8cb71ee65134601886f1f222e1c88089e72aa23ddc55e8caf0f863c0ca548f01239a2a446a69321161e545a7afd579202a23a443795b11a3a3dcc8ed917f10fe353c9bb90091ea25104434955110da21ac9c2920b03ce1f0c7fc8ffd246302ac979929aa21b55e47b991db10de21fc9bb90091b0a211c41f87c3221a413aa4dc86b014209d47fc4d4faaf22e1caa88b511eee2af4436927f1d8e3c5c9bb94411ffe21f44348d4f2202526c91888771ebe21d438b94bd241a53cc43f8ce31f9221bc668900924d204bc09094832392300c902904f28be4fbc4f38ff31ed24ca48548eb722422a6c55a94d31642450c88e8aaf2a462c7489c912f2b9244c47a58251265631d47c88f6d27a21ee44338a9127aa32dc65790ad0392062491793212b4e3c0c4259388a40b3fcc431825126563e4455e90cf107e3ed485792611d6217ec4338a91215a0724902818911023a34788945f1c9d3c460c4932110c61c5ca5e920d29e631d412889e724fe3b1c78b8f6927de45547888eb7156644945909143223a4ca496191211eba2a6c5579523163a44e489795c92262404c700928d196e21ac86395a71e053fce0a78ff2a463554443682511f9221fc91894b528ba461c9ad8e2d23093d7eabc886f24d221a4aa8886d1eee219c01a8f5ea6ef219c9bb8f9510d221f4abc886f1f223f24880926903be51343be887710ea367417d836d1b4e0f229bbd0ad26ee21f2abcd55110da04c412784cd04ce55e27e4d55110da3f2412888689f933ddc8808fc92532403c7c889e710fe468c8b7945f27de47b4a79923110ee228c20b841b18ea32dc72a8abd2aa221b493f8ec71e2e2d446718869161e474c58f887d19a2450ca2b8b8724e644744358b2720a235949788fc5156644bc89295c9163644c47e1912d2a5650cc4338a9122f23a1caab90af2a463ed47588b17229e4524a8c924b1ee617ec2fb935d2afe422496d92b9254606243ee887517aa3c0ca5e91f11d12567a925d24b2936501aa19c14510cd49ce4349273028a219a939d55110da21a40f3887f24e609dca195273aaa23ddc436887f1f92468c9188877082e106c43481e71dd6228c93981e710ce42549fc90431b9202f413b822aa8af515c7b75101aaa221b4880886f049e13347c181e110cd50ce7e481a528664282aa8c86910ce5544880886f04ae0784966555190d2219c0a2944d10ee554443f8fad291a474c43e9377267a29f453d92651cae49649ea902710d6531c8d18de10c8e414496f85cf201e357473a92db288247249c785fb0c36184c7668d4f1a3a38448cf94a9280e3d3c17d8e1910c54cf699e89e71da245547d688691eee219c0a2948d23a621f46688f91289a21dc7438fb5157a4834a798a911e32541c78b8c03196e3624671887f150a2a6455a8e6d1642555caaa95231c2a2c7486e913923de3f0489b8aa7154a522c93f90df031a06745a78bd5225e3a7c89d886b165255247e195111d5244c47b39227024204c445c932124c253645c3952b1c0a2c3c58b9007229e3e148a4951918ea38dc86d92c31e064a847588ec9215e202c9568e93237e3e9c0d68ff1265138167bb8a91267a279c76891552aaa2af470a90dd23de2a94553818d033a21a47d6948d1f22513443b9227024253647b3948b227621acaa48867028a437c43a8fc123a621f49bb8d8928823ffc70292b725861c5c99495751d5643ba913c86910ce3ddc0a28fad15224cf44f38ed122aa555455e8e1521ba47bc86f88751f8252348e98d89244e3e549648e04a44f2a4499e89e71da24554aaa8f77157a385486e886910ce3f04a46900f259221a47d6948d244e2e1c7bb8a91267a279c76891552aaa2af470a90dd23de49fc5a7913b1652555ca918b0f162e453c8a495191ece401c7c285fb241a53cc78c8a8515322ad47368b1d1f865444a95950716423c5c89c9137225e3a7c7549131291621acaa48aa5154e1784433814521be474c43e9377289a21dc6c4887f18ea3e7471b8ffd1cfa45bc91b4f6795224cf44f38ed122aa55547bb8abd1c2a43748f7948b227621acaa4886910ce05147d690df10ea2a9c55285e50bc2179c7e0948d23a621f49bb944d10ee362443f8d4f1a3a4dcc7b38f4f1dfe445499484d91c0a3da4441866d1f3a40d436c91691ce144ee43488671eee05147d68a91267a279c76891552aaa2af470a90dd23de437c43a8fc1291a474c6c4864720a235747ca91c91c0a353c964cf4f26513b46434948d23a6513443b8d8927de4ccc7688e1f10d60db41c7864720a2) (ReplayFast.packedGroup 6 0x4524a8c8d3517f6300c8a9887717963c5c7df911d22623c8497b8d7d258e35045fa955522a231d4aad8cb71b854aeeabc8b872aa22d447bb8abd10da49fc763886f1f922c3c58f905116523f1489795c91522219c435925929ea440499989e729a254ac9a495572a462c5c8a791492a3234d45fd8bcb1e2e3efc88e913110d209440a293e120da024c95d911303ce334467190af04ee4bdc7588d7d08fa35048e695551b5e31d4aad8beb2a722fd4797944d180644f27e4cfc9289a21da7e4c8671f9255444368f7710d209447b9932b1a9e4ddca208fff201244046c28cd110fa55e44378ce310fe42b47a78e87213607244318189032e063c63a8e691cde3d443eb86152b9a184c30d90af239217ec2fb95271d622a4495c918b1a3a32dc43a8717297a3e4413e8fa707923ff48b78e7323453e9e43e937720123d443eb955110da353c7e48f7710d209447b9932b220236147a78e87215a426c0e481891cd239bca938cd119c642bc75895790c2a2a4465b94411ffe063c0cb92b910ea1c5ca5e8f9104fa462cae68c751f4e3784739ce730f724f5465791251e053e4663a957910de3e44917887f29b2498494d8f031bc2384c93290269ea339a4856937720123d44434955110da21ac0f381652ada3b947758f55017a3eca734cf771d0e55e44378f911f925544436886904a23dcc99590ad039206249bb8d851a9e39a477594611eb612b4abc886f1f2244047bb8e8710d255444368f7304a23f2485681c903124cac7348eeb28c221f4548823313fe29f463a922f21364ddc6c28d4f1e9e40246688ce310fe42bc13b827d24c23ac443594d9196e1f6c94d8e131e053bae7bb955110da3dcc43482511f9242b40e4822f1dd539a663a8f772aa221b47b9886904a23f2485681c9032e0624995944d1a9e4ddc8048f511b0a55e44378f911cd243ac435938503ce526c7fc8ee529b202ac82192f30792369c21e93e89cd3334467190af1d6229f47348caf224a32dc7815125aaa221b47bb8f7310d209447e490ad039206246a791011d0e4ddc6c2932b2a4e55e44378f91245e063c0cb909b1e9e40247a894411ffe21f443f8a91257221d438b94bd224a4b8c435938503ce526c7fc94d924614496abc8b872aa22d447bb8abd10da49fc7638f1729ea2acc8928b212286447490694f3150a2a645579523163a44e489795c922625134601910110fe384c1e48ffd05ba36a48644e13aaf22e1caa88b511eee2af4436927f1d8e3c5ca7a8ab3224a2c848a1911d241a53cc5428a99155e548c58e9139225e5724898944d1806440443f8de105be36a68138beb1b5139a6aa8886d1eee3dcc43482511f9242b40e481891a9e440474393771b0a4caca93818f032e40247a894411ffe55e44378f9110fe39a47098ec922ce476c3dc92b923163d2c802938f1cee428474086051ff1476e43791db1e6e184468e920a9c2721bc2fb8e1323b53b269bb90091cd255444368f771ee621a41288fc9215a07240c48d4f22023a1c6c2932b2a4e063c0cb909b1d923d3c431944d18063d44a208fff19a221f4abc8b8710de2d44671887f26e6472479b85fb0f724ae48c58f4b22d640149c788751cee481425b8f9f1eba3a0474487b127664b9444184e11ea61aac8cc5373a6ee4024734955110da3ddc7b9886904a23f2485681c90312353c8808e871b0a4caca93818f0332065c84d8ec91e9e218ca268f5128823ffcabc886f1f2221fc68e9373208a36048f691db0f724ae48c591a31e963784ad7938f28be4d1473b83c9096e457c77b82dd0f62207440d920324023bcc7428ef50a9e220a8f6c617241536066a7955110da3ddc7b9886904a23f2485681c9031255e44378f9122023a1c9bb8d8526564dcc68e90091cd236046688ce3215e3ac4a938a7d245e063c0cb8f4f10c651346018f5128823ffc43e8b8713ce2af493f8ec716a221fc4e7916f23da3c048d194f3096e1ee481393871df6476c98c8ab30e2e482c75c9125297a2a4495c86192aaa2c847b58fbd2aae2f545938fc5161e44b4a91912f162e556c90891f11eb254acae491492692546469a90c117f634da7b9d44d1a9e4ddc8048f5128823ffc8808d8510d2334443e9579170e21bc4f38f77157a5544436927f1d8e3c5c5a88ce310fe3dcc8bf95b123b631d465b910d215e3ed47588f5f24ba1f6c30c86110ca2185c30a94f3164e273c53e886725e23efc7a78ab3223a218c8928b211f8a44bcae49131202a4a74a978ed3006a2a4443a8bd52aae4f64a9191551ed6555489691ef2a56437458c914f2292546469a953d2316394c6c093751d2248e2729ccb7195e1f0c78186ad1ca54056abc8b871eee2af4aa8886d24fe3b1c78b8b5126ee40247b991db1ebe18645938fbf223a440492e94f325e22acc8928b211f8a44bcae491311b0a353c434861510ce3d3c0ef8e8714fa185c4e7886f0ca2184443e87db19a2338c88690af1d6240544748fb5196e21fc63a95b122fe51346018f5128823ffc7c889e7295207c40f79375195e1f0c7818ffd25364bcc54880a326422c3ca8b5375aaf22e1c7bb8abd2aa221b493f8ec71e2e2d447df911d16423f1489795c92262218c53e89cf202a23a47da8cb710de4dcc68e8c751ee65134601910113ce21fc6c093752216409c98c8a911d72555caaa952323de)) (q (ReplayFast.packedGroup 2 0x2164abcd57910de51348e98868a89b5134abc955110da21bc7e4905110d609dc6718f77157a554488089e72af221bc5c38cd110da21a41288fc920a2219c5488b0f10d6079c889814527c241b404992bb21a22d44436927f1d8e2c7c5948fc5225e5724435925929ea4ccca68952b2692555ca918b17229e) (ReplayFast.packedGroup 1 0x285e55e4a64944d098e4b2aa64d57910ce532443e557990de55e472e8868aaf350bcabc945110d14b2e43392cb03c2096c7c1544d90fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000101001000000000080210002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000101001000000000080210002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000101001000000000080210002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 117, 127, 168, 180, 188, 224, 241] 0x2000100000000101001000000000080210002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
