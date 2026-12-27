import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a64d276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be35c4f897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdedb624c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x145683286)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e003fe)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd1d9c244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x11018f) (leaf 0x153ea028e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13e8cc)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114621440)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe3dc024e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14be9028a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10a60d264)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13de74282)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122e3e272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf05d9256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x15deb4566)) (leaf 0x2023fc7d8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc658523e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13d84a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x111e1c268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe0dba372)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x148689288)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x107607262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x13ae6e280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb5d64234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11ee36270)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xecdd2254)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1498e2)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xcdd94242)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x134e6227c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe65c5388)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14f69728c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10ce12422)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdc5b124a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x141e7c284)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x126645274)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf45e1258)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x161ebc296)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfadee25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc4581300)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12c651278)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f89b)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110e1a268)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdfdb836e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x146685286)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105e04262)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x140850)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x11a804)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x138840)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeadce252)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1566a5290)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf83ee)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c6b8c7)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x115623444)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x128820)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14d69328a)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133836)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12589a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13f6774ec)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x124e42274)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf25dd256)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a)) (leaf 0x2023fc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12f82e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13065927a)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14968b514)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10960b264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x124818)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xb7d68236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1398c2)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d53a8)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15b6af292)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x152874))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x122814)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x136e6627e)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x118e2a26c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1422744c895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xb215429845) (leaf 0x10de14426)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdd5b324a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x142e7e284)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128649276)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12d82a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x14c868)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x72064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x107147) (leaf 0x12e82c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc357f2fc)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13c8c8)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdf5b736c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x145e84286)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1318b2)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd259d338)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13866927e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11be3026e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x11318f) (leaf 0x148860)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(pinD h 47 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xcad8e240)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e22442)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14ce9228a)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ae0e264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x13ee76282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbbd702de)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13a844)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf15db256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15e6b5568)) (leaf 0x2023fc7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 6 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfcdf225c)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12f65727a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17a2ec568ab)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13583a)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19623445883) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1328b4)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f280)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xb6d66234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15a6ad292)) (leaf 0x1f63cc6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xced96242)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13f8ce)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x117e2826c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x15069928c)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdcdb224a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x14267d284)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13b846)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xf55e3258)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1626bd296)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 41 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfb5ef3dc)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11f80e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12d653278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f636c5d89b)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11161b268)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe05b9370)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x144858)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744d895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x106605262)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb4d62234)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11de34270)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a824)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1576a7290)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 24 5 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x130830)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x121892)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c6a8d3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1368bc)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe5dc4250)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14685c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023e440879)) (.fork (leaf 0x13e25c4781f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10c611266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1428d4)) (leaf 0x3dc3f8780ef1d43385706e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12c8a8)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120810)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13165b27a)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2043e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe35bf24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c516)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba15426845)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x109e0c264)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb8d6a236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12b826)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14a8e4)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1035ff3fc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13766727e)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1378be)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x152e9e28e)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3544e895)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10e615428)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12681c)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x143856)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12964b276)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xf7de825a)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xf95eb25a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc357f23c)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13c848)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee35c5b897)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10fe18268)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdf5b724c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x145683504)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x131832)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x137e684ce)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b62f26e)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe95cb252)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x11218f) (leaf 0x1546a128e)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 5 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x150870))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xff5f725e)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xca58d240)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba354668c5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e2226a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14c69128a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10a60d418)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd95ab248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x13e675282)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12363f272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf0dda256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15e6b5294)) (leaf 0x2023fc7d8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfc5f13e0)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc6d8623e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13d8ca)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12781e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x132834)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x108177) (leaf 0x13ae6e4da)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb6565234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xed5d3254)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x16224446889) (leaf 0x159eac292)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xba1540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xce595242)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x134e624c2)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11762744c)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x14fe9828c)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b9))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdc5b1360)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c4f6)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf4de2258)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc576)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfb5ef25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc4d82302)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c4f89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a432)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe05b924c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x146685508)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105e04406)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1408d0)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1388c0)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeb5cf252)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x14224447889) (leaf 0x156ea6290)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1005f93f0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x121812)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c668cb)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13683c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1288a0)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14d693524)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1338b6)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x142854)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x125643274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12c828)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14b866)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12f8ae)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc8589310)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x130e5a27a)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x149e8c288)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10960b414)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x124898)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb8569236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14a864)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122894)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x136e664ca)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1478de)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdd5b3364)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc157b2f4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128e4a276)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf75e725a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14c8e8)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12e8ac)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc3d802fe)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12be50278)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdfdb824c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x145e84506)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x105603262)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xea5cd252)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x11518f) (leaf 0x1488e0)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d88b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xffdf825e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcb58f240)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3946a8c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11562326a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4781f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e41a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12581a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x13f677282)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf1ddc256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x15eeb6294)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 7 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfcdf23e2)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xc758730c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12fe5827a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x108e0a264)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x13b66f4dc)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x11b806)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x139842)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xee5d5254)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x16228448889) (leaf 0x15aeae292)) (leaf 0x1f63cc5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13666527e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c728e3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11862926c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x150e9a28c)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3345688d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdcdb2362)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d4f8)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd578)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11f88e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12de54278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da394568a5)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x1ee37c6b897))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe0dba24c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1448d8)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x106e06262)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xb5563234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11e635270)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x12a8a4)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x157ea8290)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762744d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1308b0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xcd593242)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x116e2626c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe65c5250)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1468dc)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b5))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ce12266)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdbdb035e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x102a03) (leaf 0x14167b284)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x125e44274)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf3de0258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb296)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 41 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfedf625e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x120890)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13e84c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11462126a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe35bf37c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14585a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xea1942a845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x109e0c416)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd85a9248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1418d2)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb956b236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12263d272)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15deb4294)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x103e00260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb155b2b4)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11a62d26e)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x129822)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x10d18f) (leaf 0x15369f28e)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4f897)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x12689c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x144e82286)) (leaf 0x1f63dc798b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11e88c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf85e925a)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1656c3298)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ea718c26f04d6360a717c08501b938b613982711b0538ae32886d69c53096412f8d869c4f31ac63d4ddd9bba2b8a712cddd15c1388e6ee8ade9c43377456e4e1f9bba2b6a6d5cdab13ed38766d589f49c3736ac4f94e199b5627c270bcdab13dd36de6db89e89c2b36dc4f34e139b6e2792708cdb713c5383e6db89e09b5336a44e54e0d9b522722705cda9138d38266d489c49c0f36a44e14e059b9a26ea701cdb512c538066da89609bff36d44af4dfd9b6a25726fdcdc1128136ee6dd89309bf336ec4974dbd9b7a248a6d8cdbd1241371e4898dc71b6224126fbcdc7120137d63f883bc9be71fc41dd4df18fde080a6f7c7ef012937b63f5804a9bd707f42f888049bd30fdc2a14de7892a125c40b4de5900a179c3a787289bc7179c3a7860e9bc303e43fa4ddf95ea17ec57b4ddd95ae364456c4ddb939a12fc4e74dd98aae15642ad855d1b12190c32388169baf053c3fc4dd58fde36cc0944dd3810a01fa6e8c8010486328c1254dcf8fee13bc43984ec9b5b24e449d8da787f21fea6d4c9bf1b1e27026dbc9dd13be36ce3fc8125024e1ff426488069b5f273442589ce9b5727ac6cb89ec9b7310e406387fe9b9726ac4d4897d108a25fa6e2c99301ce26526e6cdcd134a264c4ca8dbf1b9a370c6da89a51b8a254c4b189751b9a36d46e089a51b8a269c4c5898d12fa25fc4b889611b9625426dfc967108625a26e2c9951326252441c894a9b9b37346e28db512ca370c4ab8dbf128e36ec49b8db91b5636bc6d98db71b52369c63c8c77118d369e6d388d49b5336a44714db79b6e23b26d9cdb311f536be6d7890a9b5736ac48d4db99b7224a26e2cdb51b8637046dd8dbd12f225ec4b3896912c6254c4aa89491296250c49889231b8a36c46d68903120a23fc4798d0911e13716489890d121e03a46e24dcd9b6a370c6e0898f132225f44bf8dc912ea258c4aa8dcb928224e441a893a9b9325fc4be8967107e25a26e3cdc711de362c4784dc79b5a23ca6e2c4690fe936d64ac8d9512b5370e6e08dbf128937066e08dc31b6a36c46d68915122e243c481890511fe23cc68388f09b8736f44924dc19b7624ca6dfcdbf1b7a36e44934dbf9b7624d26dec91d1b26247a6ddc92b1b1a24b26dccdab1b6a24626d5cdaf1b5624226d7cdb31b5e23e26d9cdb71b6623aa6dbcdb71b7231dc63a88c49b73369c4694db79b5223826dacdab1b62241a6d5cdaf1b5623da6d7cdb31b5e23a26d9cdb31b6a31d463988c29b6b369c4684db39b52237a6d8cdab1b5a23d26d5cdaf1b56239a6d7cdaf1b6231cc63888c09b63369c4674daf9b5223726d6cdab11ca36b46d78c6f18da22f26d7cda7119536b66d488d89b5736ac6d68c7118de22fa6d6cda7119936ae46d8da98fde235a6d3c7eb1191369600488710015368e004886f00153686004886d0015367e004886b0015367600488650015366e004885b001536660028827000d365e0028825000d36560028823000d364e0028821000d3646000881f0005363e000881d00053636000881b0005362e0008819000536263f887ed1025361e3f787eb102136163f687f1101d360e3f587ef101936063f4800a9aff1f9c0054d7d8fca002a6bdc7e3001535e63f0800a9aef1f1c0054d758ef2002a6b9c777001535c63ba800a9adf1dcc0054d6d8e12002a6b5c60d000d35a630580069acf18240034d658c0e001a6b1c605000d358630180069abf18040034d5d8bfe001a6adc5fd000d35662ec80029aaf175c0014d558ba6002a6a9c5d1001535462e7800a9a9f13740034d4d89b6001a6a5c4d9000d352626b80069a8f13540034d4589a6001a6a1c4d1000d350626780069a7f12ac0014d3d8952000a69dc4a7000534e621180069a6f10840034d35883e001a699c41d000d34c620d80069a5f10640034d2d882e001a695c415000d34a61f080029a4f0f7c0014d2587b6001a691c3d9000d34861eb80069a3f0f540034d1d87a6001a68dc3d1000d34661e780069a2f0f340034d158796001a689c3c9000d34461cd80029a1f0e640014d0d872e000a685c395000534261c980029a0f0e440014d05800e0e3c0024d03800e0e340024d01800e0e2c0024cff800e0e240024cfd800e0e1c0024cfb800e0e140024cf980060e0c0004cf780060e040004cf580060dfc0004cf380060df40004cf180060dec0004cef80060de40004ced86ea0022675c371001133a6190800899cf0c7c0044ce5858a0022671c2c300113386160800899bf08440024cdd841e001266dc20d00093366105800499af08240024cd5840e0012669c1f5000133460f98008999f07c40044ccd826e0012665c135000933260998004998f04c40024cc5822e0002661c0a5000933060518004997f02840024cbd813e001265dc09d000932e604d8004996f02640024cb580fa0002659c07b000132c603c8000995f01dc0004cad80ea0002655c073000132a60388004994f01bc0024ca580da0012651c06b000932860348004993f019c0024c9d80ca001264dc02d000132660158000992f00a40004c95804e0002649c025000132460028023000d323e0028021000d3236002801f000d322e002801d000d3226002801b000d321e0028019000d321600080150005320e0008013000532060008011000531fe000800f000531f6000800d0005) (ReplayFast.packedGroup 6 0x3c26184831510293c1e320864b1b113c1611588089e07200c33d88a70cf93c063fa847b1a5611da77fc1b5037a21642cd4efd8cee200a77dc725100939e634d8e790d213be625084a3102d37c63a8874d0e961d3c6c4849b093a205a694cbf90ea62fea76dc6d9111a1b6a74ac31110113b2e3ff81e11cb53ad61f684569ddb13f4280881699471fe41298e5704a2053c66b8cc71b0d324e3da87b9100e398c3fe4c97992e324c6c58031006e3284651803500663bb475a8ecb10161fdc4008e9510113b2e3fa8eb510163bb401987f7006a200401887f3193e324c64a8d8b0ff23b2c76d8eeb1d4203fc3fe87ff0b7e16a440487ff06c60d7c37684370e06165477b86d49d2b1fcc74a836306be0d843ff86ed085616a4694870504a534a63ff87f90daa1b5c3088d291b0a395c2708df10b253bde28f851d1dbb18446c24ef58cde18443694eb59d6a328c64b8c9304a53aae61c8c3b1d561e8c4014eb59dda00d440080310fe6202475a87051d86324c65080310fe600cc3fb8eb50ffe16a42148eed0fae3bd476e87fc9deb1ffc2dd85210b293ad664a8c93193e00c43f980330fee3ad43fc87f501fe3b6c77581ef0ffa1ffc29085a91d8d3bce2d485909de31ac43558d889d871bb47614eb7909a054a776cc9719263bb465182529d1328cc5244e9b8d36220434a4ea181fa1fd2776cc95006200cc7768c97006a3b2c6518c9f194200dc6c98c931b163a8474d88010fee202c74387f31d123aec6a087fd1012095417182d3100e1ef475b4eef85a6202273ec67f100534ee16988089d6f17ec3a14e9b8fe61fdc40086ed1d363adc40087f710163a1c38287fd0ff2103c69d8e7d0ffa1ef434985fb04a934ee403815305de095274dc7f90fe6200437687f51dd603fc0f787f70ffa1fe4400880b1d0e3a6c0a982ef04a93a6e3f987ff0b52200440387bd057a39a421b8e7d08b221e46c485f70d261a6c20686631b0a138428e85989d171a6c44186989a9706d43ff4eed80661fdc01a8801192e3bb43b5830510113a4617e88149ddb3a846508033193e32546498031006e3b2c3fc80351b26362c77687ff1dd61fdc40087f31d2216bc3fd4e918ffa103c3dc87f91d2235046a58e8b0a9a37c42938e729d231fe47488df11cad352e6a587f69d231ff420787b90e0a1fcc74887fd0f721fdc3358e8f1d3634ec2a44e919abe1a5c6c48d330dda3a0a69dcd3d1a753bae3fa81e101fd3bb675087fd0a4200c43f980330fee16a465080371b26324c6c587b91dda1c1421485bb081e3bac2a48db31d1a03cc23e84851b12357c7488e8e9ddb3a843fe852100621fcc01987f70b521fe47658c9f192632543fa80ff03de07847634eeb8ffa1fdc6a08d4b0aa13ba625984ac9dcf202443383049dcb201c3da8e510e853b8e6118d9f18493b862598d849cf334b473c4ea18ff232846498e57109a3a8276fc7ff03b23a4a76ec7f91cae21340a94edb8fea07a407f4ed981fe1fd276bcd890bca19fa76ac7011cb13b4e3fa883701f13b463c788a10f293a1e74388089ce339c420887f49d9f2d9c5bc4ecd978a36745e34ec5988a3b12765ceb51946325c64982529d93154c3fe4ec78ffe10dc3e985949d4f3a9c6274ec59d4e3132761c36906da10ac33286d69d5f3abc4014ec18e9a1d2c40b4df18b8607943ff4ebf88561162640c745100d37be0ff85ef10093aee75d87f69d6b3ad44044e7d9a6639f26a5cd4b1a8e139a75aceb501e231f464384111bde025c00b82051946328464b8c931916320475f880b04aa0b4c6f84e7d9cfa36226a0cd410fed3afe38287f90822362c64082551cae37c410081531b66061c3fe85c70f723984348866b1d353ade75b87f29d7b10941f14ebb9a9a35242734eb98972362275bc6ed1d123a0a73ec8011cfa359c3184eb58fea03b46508c931cad3ace18e812c9d6310dc3e986d69d5f0a0442f82829cfb34cc73e4ead97f20bd45fd4eab98720d0c61d4ea98d5a205a753cc491b42312a74ece9d0fe935066a08d4309cd3a9629585291b093a8e728878a9d1f19b47474ea182a61fe274fc5931142166274ec477110a11e274dc5250a463612741ce830fe53a663f985a90852115a74bc43108ad3a561b08e690ffd3a4e3ff81731ce53a462708d3b9a7613a2747c66b1b093a360ab87f89d171ff42a9889f0a953a262d787fa9d0f1d9416588049d0b34d46a38d889d07115c44284549be337c4740c5fb100d39fe69b8d889cfb358c6c44e7b8d3222cc3494e799ad63622734c7f30b5239a273bc5eb0f3a1c9273ac1b70ffd391672288029ce706cc3ff4e718126104c3fe4e6f8ffe07840dd4e6d83761ffa735cda105260d52734c7f30dda10dc22b4e67843608546c14e6581120fec4014e638ff2048c6eb4d5f8d22357c34b4e618ffa1ee42a44e5f8f421e3272ec5f90d21396e0dd8855036d396634c88a90d2d395e0a887f89cab202c3cc87af1ca7202c3c988b50f1d394638d871d1b09393e3ff836102f606ca726c45b0fe5392e37e86ff102d390e34f8e429c931b9436f88169c8f09d413b8d829c8b38cc33d8e438d463622720c45f0fe538fe04881929c770b4c40382cb05c620143d48e3a9c7b040c0828d869c7717a43a787269c73194c32b8d849c6f1ff40cd884f032d38d61688719100938ce40186771ac6)) (q (ReplayFast.packedGroup 6 0x418c5d682ad175d418e3748802a0c31c1415e87f4a0bf36341f483e29be33634053809100fd3cbe6c68f2e9dd3363c7744f159e2a202a77cc74b0e9a3be46f84eb58fe610bc75a505d9b1a3af282dcdc70b91378e6cc8de2a0b30b4c40550578fea329464e80fea0ab1fcc22c887d1c81414e369888b0db53b4e7698ea09d3f3a7c3ff50518aa21ff2827c54d0ff9413629e87faa09714ec3fd50498a9e1ff2823c54b0ff9366e6cd85d4a08b13c43fb504384fa200a820cd910bb5367e6cf877aa07f1c9c402503d8e82201a81dc749100d40e63a18806a06f366430750358e7e201a819c747100d368e6d18372a063037c3f9502f88ae1fca816c4550fe540ae22c87f2a05316543ff50278b221ffa812c6791005408e6d987f10995408633d8802a03f364c1ee4d9d9b3a1c2a80ec6391001406e31b8800a03309ec401501784fe200a80ac2811005404e1428802a0233674163500f8506200a806cd9709bd402e6c6807ea013036c3f9500781c21fca802c2431001400e6c5802ea003054c3fc4fff848220027fecd9904253fee17988069ff3367c1914ff7829a1fda7fac1470fed3fce0a487f69fe3052c3fb4fef860a20227f6cd8f09593fae0ca87fc9fd3065c3fe4fe783321ff27f2c24b10013f8e12488009fc309144004fdf8e5220127eec72b10093f6e27387f69fb313bc3fb4fd78c6220027eac4e90fed3f4e39688049fa318cc4004fcf9b461f7a7e6c78f10153f2e3c9880a9f931e2c4054fc78b2e1ffa7e2c5390ff53f0e39188049f831e544054fbf8f22202a7dec78d10153eee07b87f49f7303d43fa4fb783721ffa72dce5b0ffd3ed623e87f49f6736341f14fb189021fd27d7c4770fe93eb623f87f49f5711e43fa4fa98b321ffa7d2c47b0fe93e9e2c987fe9ec3163c3ff4da59b4a0dda6dfc8050eca3c6c77d4f8f808e011440083b50fed382e7058f8f136626d44d589a91b9636fc7c789b31b9626a44d589b5091a1fd44ca899913063d844b38db912d136fe3f9810b0fea264c4cc89831ec236ee4b3844712d13e3e7c78dbb132a264c6df8dbb13263e9c7c78fa51ec226144b58dfd1e8e36b46fc8db11eba37dc47e882d11fd3e9e6dd89931f1e1fcc4bf89831f4a3d826dfc97d130636fc7b04fa592ce02bc4b44fa383b606f2778cb8d1de22e3a7d0c1450fed3e7e11182291b053e7606180bf1b053e6e3fc81211bad3e6636888ab0dad39de73b88049f2f0b3c6c14f959b4a0d741bb4f9381f61fd27aecf5d122136ee6dd899c9d573aac61f4f919d5630f27c7cdbb133d36b66d6893c9e8f3d1c4a64f8d8c6a20027c5c7fb0ab614f27c4cb4904c22d2a7c3ca7f0abe2a027c2cb8d0d4a2e3a7c1c0911f031c043fa4f7f8dda3bd436986131b093df6400824319b609127bdcf05044a1b4a7bccd991b0d3dde55e8dc715753dd65468a8f14fe2a04539885714d53dce2a487fc9ee3091c4004f6f8886163a7b6c801049620ac1234f6b83f209f27b4c1550ff13d9e350869d102d3d963f980e31056037a730c7fd081e39827b1c3a70c65371e6e38f6303de1fe27b1c5c30fe9371e3ff81df03ce1ff42e387f49c0b1ffc0e18d4a9b8b05f40bd8d829b93103c23b4db59002346c69186309b870a3c35288029b830b2c4024dcd9b160e72700c7fb0a82224429e4e03896a14e26d4c7fd098a15642a64db78cba19646c24dab969209a45a54daf8daa22bc3684f5f9ebe36bc6d58db71c1a276c6d48e031c0237346e08dc31b6a26ec4d489bd12ce37246e2896912ce26ac4d489391276033422687f29b8b25044aa8dc512d2259c4d589a91292252c07284630fe937164b1895112c225dc4c58dc51341380670089711c0a372c4c34e039c0a372c701898b134637344de4daf93f2280a7afca17142a3d7c5028daf140d3d7e70689d71c2a38746dec9f9140138367068dbd1b76268c7af8e03131936f64dc8dbb133a264c4ca89b71356211c4d44dbb9ebe26244c38dc91ec337fc4b64f5f9bfe38044b94dff9bfe3d7c7b08dbb1b7a3d746e34f619b5a24fa7afcf47129d3d763fc890f00c624327adcac91b362b2a7accb031b322c127abcb111e0a2c4a7a9cbbb0e062ee27aacf551ea62014609876718213d564008f551ea62014608876918253d563fb8c110636304a7a9cc111d2a304a755ceab18763c6c61c4eab900a3aac61d8f2118713aae755880a9bf7316c6d18c5c9ea3318c6d28c649c0738044bb8e031e8e370c4a94e019c023d446d68dfa9ea33d1c4a84dad92721fec49d8dad1cca1fca6efcaf715ea377c10088069e9f064c3fe4f4d8ff61e7c7a5c4bd0a713d263fc815f00aa395a7a3c9491ce2252a7a2c9a91356129424f8d889e870e8c22b4f419002184c37683a50c65331e3fc814f198e054279fc8010dda20041d786110c653cf6405879f0a1a1e4a79dc3a909e13ce640086350c720eb46ad8d889e6f0fc42a14f358a7e1fea799c4bd0a7d3cc65fc82fb17f53cbe33083ed07c53cb66d98e710a8e064a795c425084e3612794c8050e52229c3954f278cea200a792c5370ff53c8e0cd87fc9e430cfc78d88049e3f0cdc4054f1d89d61fda78dc7ab0ff53c663fa847b1e023c5e2438d889e2b1e7438687949e270c1c18988149e2311743f94f0f8ffe05bc1b481db03653c3605880b51b053c2e17082df1b05) (ReplayFast.packedGroup 6 0x12f47ed4ecb83863b2a8adc55b1b11456652e8a72a2af13fc7ed51558fea103c34b8d5f1cfe3ed28a9c55b209145461fa8680a29f156c2039048a29b1fcc40083ab1f1a44c4691887b1e21452e1f58fb2a2933bec6a48fd2a28f0e846e651459f6222047d251438bd645067e88d1f20393b5e4018e451c860fd476b513f8756121c788513d8fea12142028fb4a277200c2f587a91df944e640083af0eca3f4289bc40b1f6544d63f986f3075e44ce3f983f70b5e40ba78dc7ad1e36200a898cd231a3e40aa698cfc51a623cd2897c7f3090a0fc4726512d900a43e4880512b900a0c5c3fb84bd0ed23f7287dd0fb0ff944a60c181851bad449e05980b71b0544962d1910d0b35448e6f581fb1005448637086f11d81447e4028fdd21f2346c88ecd211fb53fa64008317008640127f5cfeb109a3fa27fbc4c520a13fd63fb8ff510923fda88dc7a90ff544667b088952051445e1d28dcca22b1fcc77c90f907524152889c805102e3b043af8fdea22316dc2e08ec0a21f3c047d28d2321f1443627184e11b09442e1d38dcca213200c1f787a9219d441e22187f30b4a12141f886ed1c99441640287a90bd640fa774c4e11dd1433e40185eb219d440e3f983f3090a3932880c8051fa63f742f384bb1b1135967ee8d651df5412e25d904aa1ff1c3c3888d84a1fb178482050fb8806156c652cec911264122650cca1194a401a87cc74f21ef1d446c450f587fa417a879d06505920b4c402879f1f79369e6d387f2a1e3371c0ec90289d6f1fe475b8e56a1df087405b90dc9f2f0b347cb50ed83aa07ac40a50eb807202dc80150e9a04e166c0b985bb0ff9439e0bc81771b0543960e181cd2051438e16e82db1b0543860ad815f1b0d38c64018f1b0f3e20144018e31053a3daa86fc1d9038606f278dcf1b0686201286ec03b2005436e21e8fb2a1b30ac437a8802a1af08b41178d82a1ab1c5438b8d84a1a714343fd50d1a1a21ba41568802a1a31bbc4004deb9bd617b440050cf90061b8c77e50cd8c82098440050cb8fe6044c04390309b5b2f4c5d88daca1932e445d050c796de2e0a862cb6f16fd430e5a68b60a1833d5c59c50bf964a2ce27accb25167d3d6e7ad8f58a17b2a1454d50bb950a2a82837d06d14dd41de52c8a6e9c3f296453a4e079c0e2922835d06b1449386e5058a249c4341ac50f4f779416287a6efcddf1eee2d3a6efcf571bbe2cea7abcf571c42386c70f8aec9eaf3d5c5934e21a0ea388483b8ab2a0eb41cc83a8a9ca0e741c48398a86a0e341b48388a70a0db41b48378a5aa0db381c8368a4a9c0f383c7038a349c1f41ac7078a209ba736346418e2d1ba541ae70b906b141942e663f8c7d1b160174733802ea16f3634058808502e201fa75ec66d07d6363428d840b1d7942d638383c6a1671dbc1e250b18f8a1332857c7dd07813aae3ed85049bf71f6c3274f55857e01326ffc36f03a138367068dfe9e8f38344cc8f471eaa26c270bce0d1c2e37ec4cd4ee39dc63aaa7a9cf531d5541ee771907aa15b3d4c83d50ab97ee3012854cbf51809429e5fb8c02a14b2fd460150a397b22fa2850cbd917cd427e5d48db0a13b2e2c5ce509b97122e7284ccb8b1735425e5c48b9aa12b2d9c5bd509396d22de2848cb4516b1423e5a38b5aa11b38245984ddd954e3772845caa91bb9422653e8a90a10f29ec548508594fa2a4a841ca5114c93d7e7af8a40a1033d7c51f4dff9332385a706ce0d1bfe25ba706c96b1309389e6298e269c1731447134e1598a6315a70ecc5118ad41fe83f8a289b7b41fc5134f5fa0fe3d7c5154e199c32283a83fd07f1b7a387470a8e0b1c1a276283fce19142541f670c8a109c4f31547134ea7988e3a9a755cc371d5541ee61a8eaa9f2330cc7c8507998623e42771cc0f1dc53d4e6068ee29ebb302c7ae4df7981237da6d8cbb71b6137e65da8df89d9b2ecc7668f53177d3b367668bca9eef2cdc6efcf57164538265798e089c232bc47084e1395de384a7accaeb1c353d5e70f8f571eb22ba46ef8af89eb33d645834f579eae2c526eecab91bb9389655b8e249c472ad47114f5b9562388270fd0771c3e3d6c5578f77157d3d6e7ad8acca0ef2a6483aca8320e729b4838ca5720df291c836ca311c0f2874707d06b1411385e4d78f46a0d73d548358e171c1e27444d68e06a0d727e44fd4f55932e37ee4b589809bfb23fc6fe4f5191fa37f2713ce271ea237ec6304f519ea231a2713ce271eaa37ec62f4f559ea2319a771cee318423d5460c4ee39dc630aa7aecf5d183e3d5460b4f5d9dc630a26fbcdf7183a3d5460a4df79dc6309a6d8cdb11ea62f0a6d8cecd179d37e66fc8f53178137e67668bcc9b5b36b47a98bbc9b5b3b345e44e099c1236b46ef8b009b5b3d645874e099eae2c72708ce111c12377c57f4e099eb22c32708cf571635384e7098e111bbe2bf2708cf591615384e7ab8b189c37386c7098ddf15f5384e7ac8b089c373d5c58b4ddd9bba386c7bb8ac69c373d6c56a4e259c4a386c7bb8ac49c373d6c5694e239c46386c7bb8ac29c373d6c5684e219c42386c7bb8ac09c373d6c5674e199c32386c70589d51c2538664fc89fe9e8f3d1c70c8e111c12274a7a3c9f913f937f66fe8f471b5a37e46d88df71eb941a626087faa0cf0ec47c787f2a0cb0b6440382d10e262012831cbaf175a))) (q (q (ReplayFast.packedGroup 6 0x3da293cc061194543f630890fc99cf338c6738814a3f720146c290d523f549de3089040a4df49bc3fd527583d2375a939c4430fe939a63f983af1cd149c638687b50f2d3a3e3868e8ea4df14547a64cb99bc232e47dc5069823641a4402526d815e111c3fa4e8f8f6a3a3c3cb526ba03a45046b38d88a26f10fc89b518da31a05d43fe4f17890a3c5a802c80103f20c3480252698fea3e9443f8faca4cf20040fb8fe4a4cb041c0848814a4c71fdc1868805097a1da47ea52618ed21d947f7821910013d5e165880a9b5b1fcc2168e4c9d47202c3db8ea29c33383470b91ff132536fe40285e11b7d3ffe4008fff10c23f8a667ccd1199e395a8dcc7f9023e056c8005025a1aa43f28f2c80323ca40928afd15f183646e28afc80518362fcc855923922bd37f66fe8a1b0ff21fdc50391a71c32288c51b509f9836457a7a9cc1b1ea5418e831909e9ea33d448318dac9bef306c6fb4ecda0c63b3283ecdfd20f93d6e8c58f5aa2df37f48c5916f1eae2cfa709d18b1c2541ce6fe916f20e62a82708d18b1c2142368c5908c9b7b37f46de525f9bfa3862835d16f1bfa41aa83fcdfd20fd43068b78dfd23164302837cdfd22de41ba838cdfd22de41c26efd16f1bfa462c6ef8b609c4345bc6fe8e20a0eb37f48b79074a4bb45bc6fe90731535381e6fe916f1c0d383e6fe916f1c1d385e6fe916f1c2d38366fe916f1c1941b66fe916f20da29d2841d081210542b660d90ac9dc7306c771507b983641ea7aecc1b1eb9428e7a890a2a1433d448504df9a0c637e26d8d063175636c292dcf5117a949667a88bd6a4af10bc2198d849bdf1be47e74deb9bd637bc4015255900e048c7f352539eea294c52e52518ad2159c6c4524f8ff6141c2ad8e00a063401c4149030a49b40944519020a3971e748e5524b99ba361a78ec7f7208a223c78e51e78dce479a924c80104be01047f14e659cca1fea923c80b0a421ee47e45245880e1a52921c9ab091a26a2920c70d21f23f7291fc36906da1b5a905d0d52416361291ec7ff247707647db523997fe30046948bed17dd48de2f48d88a46b1fdc1d192338b5e3f52918d16f1bfa286c703522f862e3fba916c7ff038639b2915c25b04ba2052914c613244f1b8c36952258ff20764911c1231ed1488628685150ffa05d490fc1d91cd9487659a8b5516ae486e7c48b3d24332c7c5945217945a469c27e87f6a42b2d445a98f89163e42fa909cc1b17e646dc855907b1eba484675390791d8a4832907d047112e3dca8c6c50f0ff546462ad8403209d3d7e3a982f9100d482e402879d2363178c77d50819bfa42048d88a191bb6482c7af51b19b7a3d7a6edd1a714093d46404906517a137f64e68dfd139a273c7a88ddb0ff53d4608d87f69bfb201483489cea2df45bc6fe90671ea145be3fb916f1bfa46c43f983b31ea145be4008f51009237f28c5d18b100645bc8c88800a0c72ebc5d691d720c6463440051d7a3ae1fca906cc591c4d482e70c907ea41310fc2048fb2a32b1ffc05581e12329481e0e4917f1f8948160298c972005480e3ad87591b11480615482af10293b2e3ff80ab1d9547fe4d5810b135147f61508298a3f7178477d51f9817602e436951f7887e11046c251f59ace3574349514fa29e1ff28f9c05d23e1356e6b18d5b0d3547c601c9002a3df345c6908faa9a1334246838faea3db3ed468a8faea20320144008d892202179c6b4901ca27f1fcc24383ab227e47ae43d902aa2a71ff42019152a3d312242458816a27f44fc3f951e787ee3bf28f2c87d1cf9412e79a887b2095478e3fa848508063ed28f0cc9700a2400a7d0c801203640741d991df1f414176204905c9d071fcc2d783af1d05412e3fd855920953cd63fd855909763cd28efc7671d2b3a544024d619f1a35847e851dd8766400a8edc7f900be1fe40918dd6a3b316cc73a4d479f8a351c82651d7a3ae1bec1568800a3af1bdc40151d5807a400a8e9c7f5081e3a727aacf55025d4746248848f102d473e3ff81c31ce947360f087f4a39347243fe51cb8e1a3f328e4c7b71fed460e8c1901ca38f103c2aa51c584c6361a8e1c091216d47060469170a37f1ffc0ec8e72a37b39c47a751bb881e1a428dccbf32156457c8dbcbff18023ab45f58beea36b177482051b3945a05b45174f4794363dda6e5cb81172538367068dcb1e8d45fe0e1917f0ff546c67a88f8f1bf946be5a891ad96522cf28d5ca2d09f228ba8d4cbf90eb62fea8d3ca2d02c628ba7fac7f71b0e438401f8ff4a34b1fdc25b84f91fb1468e5ef8beea34339c47b9519f94aa29728cec1e11ce9466e8248d451ee534ce73e8d331df9466611382211b05465e0b781711b0546563ff81c31ce9464e5b68b70a3232b946f78ae6a31f1ed41a78806a31b2eb486c8baea3172b946f58ae6a3131a6c6968690a30f29fc2b38a80a30b071c0e08814a2ef155c8bb518390ee406a8c0c4bb0ea23f0a7fbc7fd0ab23fda8bfc4bd0fed45f61f78d84a2f726ac4d48113022a361a6a4cd491e6945e63fa81e11f7145de2ae8816a2eb2dd48b9cb85172d45c6040900aa2df2b948918ae6a2db1ffc0f08e72a2d7017c87551699a36344c7d54e9383b63a4a68ecfd51a3a3f628b3cbe322cb2fc45ff5163881e1fd28b0cdc31b0d457e8568f5d1d4e41e470e8ec51c153b2e76587fea2bb) (ReplayFast.packedGroup 6 0x4d7c555507fa0fe286c51153a38ff61e7c7e253a18866445a9cfc805097a17ac9cecfc3273722dc77d53998ea2200c87c83f31c894e5e24984991b114e5620791eca727335466c900e9c5f1fcc6c191271c5d4e4628a82d310154e3e9558c7ca71b201481f88a51fb94e2e28b87faa713018415c8250a70f05840ae8814a70b0fb47d953838d2222b4349538186d206f2999c7fb0f4216bc28c9332a6ff2dd45ff8b8517e22e5c99292a4a6fb281c70d87f7146e28e48d38a191eed4abe6db92ae9d273a4c3ff537b9a8e36229bccf8517254dd63fb83a926e93aa63538ea8a3cb17a48f253779c8636242fb869aa6eb345c78e53739002178489c52378fe60fcc2428f10a51b20143ce90f924824a3425c9236a6e30b5416b931ea6df199438086d0a6db0e8c72050858ffe352c4208fb6a11342248428a7f150229dc535885714d14dae402879f1df53826371865b0db9428e3fd879f1a6134be8158d2f205d3a7e74f8fa725c6202a6bbcefb1aee3f7a90fd21f0ffd384e3fa89931b763832887cb4916963e243248800a2231fd4888910ea4b3201476088170f4a40fa77fceff204d418e83192589b6336c492c50a19b624282711ce231c2536f66de8a3aa0ff41fc51e5259a4b2428a8c5d25917c93846708918b1c122cca9b4ce11165d4d9e7088b2c9bf32e9c6fc531f81924c7a9b2d26d085a1fd29b1c7c3069e1ff29b0d26d088e1fd29afd35f0ff616cc0e687f2a6bf1fdc2d887faa6bb49b422287f4994744943fd528fa51e328a98dccfd26354c167239304a5d717d497552a391424a8a812ccf7204949069208804a417482c4024e318f4238c289bc65107de44da99cc6f326714cae16f932aa4c70c5c93152558f721ff43da918f24a946468c887fca3e702a48f9522fa45e20229adc1c3039245fc7ea504ba0961fea8ecc5a523b1374e21485b709123e92895c30d2255436e28983ef21b5437610f90dc98fb31f46e951f180b647c29acc667226d4af695e87fea49b493440153578a160f9c1ff8fb2a23344643ff53558a2212c42708feca6a7144c1fe83e721b53c869718f210efa3c7a90bd217145d386e83e8e1aa6a3371c2dd8e5aa69f1b9c21586d6a69b3efc9a5c36d10113e4e3fa808f1f254d262f18680a627142c989520fa41e1ff29a3c1db0ff94d163da8fc0a6871e847df53418f723efa99fc2d505ae360a99ec5151f794cee05e900a9e1306fc784533987ee4cd299bc3ab20354cd62f587a90d014cce2588fc4a66317ac40051cb901619543da91caa657202c83282d526554cbe3da8806a65b1fec1fb85af1e994cae40393298f6a394a993c6d91db639d421d80bb0fe54c965d28df8a6374c6c40253238cae102c72c532180be400a98fc0cb1b054c766b08d88a63743e425d903ea63312d47f65317900e1d3c2fb9038a62b202c1b28f1ea5b71fec96d8fc4a40f1fec2d884bd25b6481a989c3ef25854c4615c8298a61f03248054e2b8dce38aa6dcc0bd0182360a936d26d1b721fca986c5eb22714c2e83190a0a3e302a48f853099a52201a97ad2f51f0a200a983c0630ff14c163348e2d10061c04981c6e70dad4c063fa8f9310623b62766cb9324b7496c5d18ecca5ff16a497752fd84324b347bd52fb945a3bb451752f9821e12343fa4feb9fd61ff297bc7f31c9a21cc7884d4d9a9a362297acb8d052a2e3a91ccc8f191a26ac4d4917b021e1fcc92187f4a41b20145ed8bdf17e642ac8568ea7241a3b1483c92391eb94bce33487010da14bc62dd87f4a5df3e9c44e9026a5db2d241338b4aa5d743fc2ef90409ea32d2c1328b48a19343247a852e98cd21b4276ec6131db94b9e03087f8a5cb1ffc2da85a120514b8e1b387d90ffd4b86085849f0fe53c6e78d87faa5bf142c206914a9c33386421d89691c1a26544c99243015625f470b4e198fe625fc93689691c314b7621883eb0a164b0a818d0310fe54b6e44b8f24a5b3337c6c352d78ffa29a47c392d594e62a22919c7f7075e48ca969c7f312fe3862968cf5d22cf49648b352cfa0ca2022966c6e310014b2e36d88870da1479e8f38802a5931ee43fe52c7900a12e477d52c58cc6199c6c252c38cce10347d952c1900a1e7c92052bf88864aea7baca8f1eea29a453952bd9f6e20f473952bb8cca1c047cc52b98fe616bc9594f158f6a3c5295bd0610cca3e6295ac0c12005489e32d92269b9b0e8c6e652b38fe61bb41d7902aa563196c957c6e70da53a4686886ed1ffd3cc65fc8bfb1e623a42956ca7f24a22a02740c2011d013f864008f7110ba3f827b5d0d10dda1b9c4008f6b100541a683484bf0fed4aae05380a91b054aa686886d6a54f2e5c5ff8ba517e237e4952d25917c53f3e2d387611f9d4a8e77a86d30c263a92950c85d20294a7e1f98d88a53b0bdc3a98806a537112c2248d84a5333ee441d8fbaa52f43443719014a52b1ffc225928a9bd7178c6c25123a24637ac40052939006404c41990169de71ffc8868ef2a51733cc677928b0ffd3dce2dd8f72a52301841295289a512201293cc7f924f24a3e3fc805904a632a472b4ed380ae3b4a946c8050f3a1c349444da78b4a0fdc8174e659cca369a945c5a3221a409a944d03f111e3f4a943c5210f6e1e5a942c5150ff54a0e2fc9040a50336a46c4527f8f3e1e5a93ec0610fe949ee3fc9001105e)) (q (ReplayFast.packedGroup 6 0x3e44762548996a2511c5b854879692098c5a55215a42a511a77ec79d1df9320687c8c80a873297ca1c5485a54e427aa41cd991e8950e653492d714e650e2a40ca9f1c4551fe4be87f30fea264c921906ea8fb4c94852947ba54a2fc4a3ccbff28ef3d7490851afa35e511a83ad0751eb5459685292a522ca427aa3ac2ff0602361aa39c3ab1f1951c62f5879d1a65480e5fc920317f551be2639318a1bb016c05490dca8db075c6f0546b807642e2a34c5a30ff5430e6838d84a1b7102c86d50c1a182377c86194679f122c7aa32d0bf2185518e284850b1b09518667d8e43080a3b52926c6a32499517e94c87f4a67b202c3d0933ca8bb0b2c4054f4b8ff61ea47a54e8594fe3a1454053478ffe463428693471ce5516e1d4848720a946d62fa91b4a8b31ffc062916ca8af3c5c82a52458d4649129c2c51f270951566e392bca8a71fec3d492db897a4b6a6b5c8050f5217a46b58e24a8a310dc2158e930fe9346e68d8e4c9c070fdc3d48e02a35f2cd44008b211f1246ba9c2c40d270950fe1fb943e9ad735ac7e953c58caa4f1290acb3516562cf490a4efd8bd63bf27dbd35f1f6d513e4028cfd1a0212ec9205425900a17a4a12518fa31e0d2c7e0544d91023ec2a25c4c51b1151262f1940aa87b36546c44c97992e50f28b7d1dd205d48c621a83a5205d4176285905c9b77178c8f350938ffe06fc0e98e74993f26a491c8c9f1b0d41e683c8ec4a85f10ac38086d8a69f1944380934ea85b50b4a179092a2bf50bc8af4ddda85a50bc6ee520da85e4832909d42f242550aea158dbb2461427ea17909ea18750b486153a5a85636ec9d2916ea0e736eca159072a12b50b484a4ecfa85a3b3a835cdbb20d543066dd942b218141be6dd942b20dd41c66dd942b20e138866dd8e20a0eb36eca159074a4bb36eca15925c9c0f36eca158e069c1b36ec7064e89a8563a22836d42b1b7641b2841d42b21054206a15908114a2299a753d42f1d4d3b16a178ec4a88f50b45b15445a856293aa21d42b14995106a168b64a87f1bcc89d543d809e400a8adc55922b53eee0478fbaa87720041518fe89bbf50aca168dbb166a377a908d42f20f64842901d3d11b2a480aa1cca8b14aa41da7fdd3d11ff550de25a936aa86b50ac6dd8e211d12376c7035433a0ee42ee85d8e22a863202c3cf933ca80317aca00542fa85e201c62087bf188550be6209363188550b65ae866916bd3dd653c8f74a09b0fc47e2cfc51a93393443a8e409a9f353c6a44e858abe068c3fe4fc59f8a3a148265021900619443739020a857290c8c68a44a4a71ff45358a7724a543365a490cd16954b465cb92d0a8534a945f854279a0633fc87c82cb10095096402874f1fa54ace8f485ad2565508e85e8f5aa843419c02487f6a83f1b64685902ea83b10d437686130da9506e402874f2511445e10c8f05222e2002a0cca7f03422a02a0bc7ff03b60314739541583b6070c05583610379504e8c688a10ffe0db49e64e0f9b761fd44ca91ff1c1d504634a88b10d254e2e8ef8feea4db0b2c40453ff886e4ffa820cd85258a4102969cdbb0fea264c9218e0e9c2f36ec70b92d29b77259c4b48dbb24da1fd29e3ca5f14e64f1a8c6d18d27161ffaa07d36716813c9e40186f307ee3c9a93bc66324ed4b4699292d0a81b2a5c2c38a94a81714442898d84a8133c34702540790120d847b84e179c2e38349218994a80b20041d286130dda406aa01c2cb1011500640186e31cf94ffe2d48fa69ee30c5c7f74ca78c3a187c8175033990222a48194c9f993e329c7b853fd886a445a9fdce2315122a7a9bfccc91b0d4fce9f98fc89c4b1b9c712537b9f164dea660d0431982404a712c3f70d01388e9d28e229bbb4e948448a791bba2a348468aa3212238947679367212e2d049858b55214a2d949bf909e9eb74e947ad53f9a74a3892845d3a521154fde9d28ddca1834e948604ddfa74a377a9fac7b90a1a3f229f9c89b1f814fc621586ed0db94fbe25d8f16a2bf2fac403918b17e2457c8558bdf213e2f746948bfea6671fec1fb9332a7db1ffc0ec8e72a7d7030c02d9002a7d30ce419d9386a7cf0cec6d153e58ffe0d849e64ef78c263bda9f1c6650f2d4f861648808a7bf063c0c48dd6a7bb32b46588f4ea7b70ebc3fb53d990161e8432a8fcca2cf0894773509396522d0c9eb908f16ca424c5ba9097170a4c2c5cb90a5264a459c84f53d79686487272fc80b0cb6397a9eac80b0fa619947e453d3885216942cd519f951a3dd47c3919ea7a34a747af8d86a0cb41944045251a4a21fea9c1c7bd081a4e0a9e7d1df061a3ca29e6c7ff247a20f48df53cb945a13fc51753c9a30e1fea9e3ca8b14a641da7e1d1df061a3f0a6a6cd1d1a9a3f628efc31923be200281ec807206a22dc81e53c38e024f0a8e2d1f7257536ae5a48b4b1b5647129e2c79d24e14a8e951852925354f0e8fb8d850c261b62822d04510ee3f62834d0690ff54f063fd83ef0a363f129dfc59f0b56205a9ded0d10dc63fa294fd29f10054eee6cc8d88a773390c9bb84071cb14ede2058faea76b1f4c7529270a53f4a7c72251e590061a7c8f253b39c5209529d8c7d3250d4afe3e992bea75f023c98053ad84ae20c412a53ab8a32146c6c253a996923c1c5a553a780c20942881c7f903b2398a91bc7f3246e21cc88153a5955a) (ReplayFast.packedGroup 6 0x3f5c3219110aae3498477d4de78e961d346f3556fa60e01847d7556d8f525472ab5ce8104a955a62d1940b204d336e3718edd0db14b5652e92d529013d1e70d8f47288537262dd8dc8a75f1fd408193ae99ab335466d93acaacf017c87755658a2a168cab0551b94a62974a8d87faaac73efc45d8fbc9f271fd40818f92aac3409c4448fc6aabf1694aaec437204d556e54493f89e6f156c79b55599c1a385c4ca9557a99e25faa77c7fd0f7a53baa82d3672a09555667e84bb1c15554e3f983ab090e40aaa87c7f30866543a652cca50ff955461d5902aaa9f1fcc4bf8e0e9feb32247fa4f27915a3c9a7facc8719163fd2aa6cb552881552ea118f870ff555263fd906f1f0e508a7e8c3610cb6202a998d3311fa1551e3ff817d2a8b02f473955439b5636549d452d794ba4b5aa53cb351f12529a713c80b0a1a4f62753cea71c4d55066e2950aaa7f39c4a2f553d94e6528452e5529aa521feaa16d367285954ee3d4924ca97742eca5d9072aa734fe4845524d87ea4932a9bcd3324d639f2a9acb711b965372a99cb931bf1542e055950aaa631ffc98f8edeaa5f1d743a58fd2a62302b49884e09a0c23822a96d369168154ae5ca8df8a97b52f49d453c58dc61f4c9e24df182f237c2a94c3f70b4a351a9f3c1cb27cd45463519150aa4f36347854ec991063b22a92d0ff21fa3612a91cf9d2621545e5c38b81172e545aa7fc79d29fd54861f986a30d01537e98594deaa3f1fcc1d58db51e2145be8b78d82aa3b361487f84b51df5546e70f94ccaa33178c941543b90020874a1d4e0b8a0e456c2a14fed895e3fb2a8bd0a11726545a70ece1d1c15545e6fc94dca98b36e4a6251759d9e4d9c84b8b4126162d548ba94dcaa2b4b5ca40551393564e5c4d45511874a3612a87c7f30de60e946d3550d842e4c42701c7fb0a221694701550b83865312a84ce0d1eed541e2028482aa0b2d04a81cb55288940965be90c4a47748ec3ff52a39bf236c29e2d3c5254618442fc9024aa032c7ca7d54ff8e1a4ec2a7ecb87172d53ee7ac9447166a42faa3bcd0119f64a7a9c2c42f270942ae8c5920d17e23ab45ff90ab28ed425625d900c9c2336e478687f5269e1fca9c7cc83190a4e3a975ccf319ee4baa845d08b1c214fde9fb8e10a11b422c8464e15a7ee4232753cea71c2938767538e1ca883510484a54f9a8822ddaa22d44116e936f66de9444a0ff41fca2253f9954a4fe2a21ca3928853f167e287f2a76b19949da54d3a9a6202a88bc435222d43a68c690e8a5b34b643ff4efd9dfa200a7b7cf6f0ffd516ea2d87f2a68f14549a35471a8e2200a918d2310fe551469b09450a82b05cca0a54f79ee2202293ed0610e0249f412954f585a620228b3d16710114c6e680931aa56f0ae495b502599e64092a79d35f039d53c67828614a99f533c3ff52098cba4822a37c71128dd41761f5905ca8d702a4a35543fa87e200a6a4cd490fe54ff630993fca06740cc4034dd39ba61fd2a36c51d0e22131c7744df5a60e37d27add3070fe20ee26f9d3071be55356a6a8f5aa5a32e1496852658fea4994a368814a78f29ac92993c729332a8c54f93f929313b4e3fa81051da553be2638f72a97326ac4d494b922f53dce3fe840f1ee5471e3de84c7238d53b677c8d9d1d813eee9af81c3204d539ea73925a9e5b201c819903b0f7e3cb292ed25d1eb551d6a3a8bf8a8fb4c2c5cb947ca5f31fd497c8fba99772a54a404f4f9e9e32ec7f354eb951242eaa66d4cd278d53a65be8ddca9cf2e4c711cb7d170140de72190f9206e3622752cea5278941ce8398e229b4f369c3f954e58ffa131c284904ea16742cc2e554e38ffa483c7d784c71e3334346c2544d8fea3c5ca268f18a9c32e149858b9729bf4c94a6ecbeb100e20145ed8d2922c9536e7219338a9b33a2470f54619a025182712c7a91c49535e3ff81db02e639caa6aca5324b951ee5f588071a521c7c8528bdb28f5534e9d593d8a82f1ffc1b29416a9a338a47f14ff3a2b6413aa0bc173282d40de2fb85e9206d45d6a2091752649372e6e58df89fe33fc44148ff29bfb37f4a21537da6fa510aa23cb53288d533e21485bb25b15336a5d8a88a9971fe450d91a71bbd384e7098e17232a25f2a64c3392629531e4d58111135152764d589a9293a45eaa62c1e10379530e87d8ff71b1153062638f2aa97f21fc6d454bd9b2e36aaa5dcf8714d542f685e8f5aa97336649cb54b78ffe4af472d80b51b8952d63158b1ea96707a47dc529983d24a62a58d06122f151e653f8a81255a068c0d08f78a4272fc490990ab17be2f7469494789edf16ec7b754afa3162fc285ed48b217951be284946ea95b2c844008b351f1251929bdd37b1a37346c817549b940e1fdc3fc8a1b234e526aa55c7ff1e1a3812a54c7ff01723812a53cb3d293d52967098e1723e625f2a51caa327f14f465fc93d117f54b6628385a5205150b6617942c995332a496c54a1946e510a933c25924cd48261f79208a93f2d44a23549d9b2e4e5a82fc3ff20bd379e6f390f8a9373ddc7445499a6ce388ca1652098a1648227fec2591ff951d6a3a8bfaa92f13143a884bb292b15648065493a13a2e5ca48d30b264a4592a42cb55212e51049858b75214a2e14a42548f9d12297aa46c7f51326490c836548b9d1241da762cb491696443c32288169f23)))) (q (q (q (ReplayFast.packedGroup 6 0x3c346a6928721be1ff2a30c86924c1419e40588050ff61ea425e8ef720ce4d3c22186510e021fcc86d86d720ca21a4169880728c246c4402958f277a1fec3d484bd0b464984a2bcd1d1d71419e40588050ff61ea425e85a306be419c1fb8f4b0a26194483282d31c76201c8d887fb100a168c1fb8f4b06be563ca2b88050f524e7ca3095aaa8af498421488050f5212f477d94530bc6515c1d1940aa0cf202c1af88050ff61ea425e85a32b1e1fcc32890db20ce4f1c83294612b5646c68869261236156aea1d835f100a12f49308d1d2b554c8e3809518a78f202c69d8806a0cf1fec40287a9097a17ac3b290651df549564058fbd1f82463492a541b900a17a4a0d4e0f8eaa47a2a7fc65b29fd37ae7679096a8930fb497b4da79b6640e26d7d061057236ba94cc2a31c8e4c42a8cd1ed22a94efe08e8d86a03b4e1c7b4530da3e6360a9c2c6512aed3bde77b8f05270a1f4c40582cb100a086498687f3203a1ff41708f9f05a6201c8328651259a41847c193bf2a32018494c4ef78fa6202c165880505a6201c832888d0fa21f343fd85a30f523bdc3f986e707ee369c88a8f4b074651249444ef7a03a4e143ec87d310160b4c40387fb059620143d4939f10023dc425e8e3b0ffa2fac8328b9f1dee43748ff8f0b1b1a05e4048938f24c22dac3288f8516fa29ac5298a0524be41fc5308a77210642243fd88050f524e7c59084bd0b4634a45ed8c070fa630bc3ec8f291df6178c8868d1d1a9a37ac95694611a6225fc54689951c1e419ca06906b211a510c9e34ef78ca21f643e9880b05a6201c3fd82cb100a1ea49cf88011ee241943fa90db24c23bda7d8d1ab2796362277bc8050ff61ea425e8efb1dee3ec29dfc80510021d942f5957d0dc61944446870128c24efc991840b2ae6390c6da9574a773168c25e8fd8a8a7201425c87511e51546640288010eca17acabe87f5111a518438093bf2646102c721957323d940769c287d310160b2c40282d3100e51b417090650fb2194480e8f0504323e7c9669519100249846c686b328a6361280ec7d310160b2c40287d924c24072a29c5eb1ec540763e9880b0596201483287d9203a3dc43fd85a3097a1ea498994531df63bde2f1910ca03b4e143e9880b05a6201c3de865105962014a369065111a200437185eb2afa40743608ef71dba4ee482f9383075a44447408fd70c96095280ec8010dc6194480e8edb1f0301847c050b98ca21c0466d4ee183d23e6a833c9950fea2814328906723fe50ac744897f23561b9c94f4eb58e1e5462833ca05132a383450d8f76a8a720143fd9453097a1ea41fa8f291aca3532966cf0504324b3476d5385a70a1f4c40552c7900217ac3ce933124d60e9c86a92c6a70b08943ec87cd0fa2223436686bf0d92419416982cb05c2201c4029385052e391c9308d8b00be400ca8c90672662559c3f985a9222a3ad47708f28a70b0b2c40282d3100e1b2435f86c30d9a22343e887cd0fb24e1416588050fb2498417082df224e0b2c40282d3100e419436486bf0d9a08943ec90b90572560c8fe88010bd655f488d9536a1731b34364906505a6201c16588052a321afc3fa94612b56450c85c95672a4e443285cc6cd0d7e0b2c4029143044a1f647b890651f614e163f985a9222a4984165880520ca3ca425c8225059620143f9930d1ee20b4c40382e105be4194a8c93850fe616a4a2d92372b554e163fa806105723e74a9195ad270a1ff40f48fb91fde024411d90b91e154e163f985a9270a1ef4922910d2b0a4dda7d8c7f5100a1fec2d184bd1f61450e8a188009bd71fec70184bd0f5248d46f591e6ab5f033c080530d90021bcc9868800997b32f46c352458f7a4912ad6ce81271156ae402911b1d7156a63d4939e9f633f543fd88050f523ca477d8d650bc635342028d3107ea15cc2c1940b1e4a341c69a8fb0ab4f131c9aa4eb9900a43e47ee94251d71569691a8d84a8af1fcc2d494569cef1d9425e8e76ab47202c28a87d31cbd4e7e4028765273d56861b48feeab3f202c28a959d8f42558a7d5cfad11123eaaacdc8050eca12cc38b8e769f871ee464981e90ff94d0640585212681563eac7880b0caa3f0c832933d0ff556666c1805f1cc5565e0b6959582ce361a7e1d58f0fa6202a71fc1e91c7d4d0e4058515268551f60b28814a7af2ca49eb8b43288a423c5c29441213a51f278ac80b0caa3c527b1c8010c263d8aa4cd08d29314e6e9cd8fc2ab2706749155591a24e0a8c14c558f8ff6448c83282cb10d220143d484bd24c23bea7b2ce7118f932de0f48e62a62711249894ed98fea3d246638e571c7a361c09d8ed9196e3d92abbc70108863e6280ec8010dc6194480e8edb20c249f4abb92451e0d460e8c18800ab1b36cc6eb558b9e8e56266ed94a0ab0f301c7ae4e8d82ce3a32ac2c3a920aa348478e5115a22a3be41f992f6ab070a8ca915047a08e413c44e87fcab030d14789557f88961124a92557d900a12e43a88fdeaaf7200476e9138aaf3301ca6e55779d020942abac3ad090634647eb55738d3a1f443e688050b6e15cc76093590ce64a229dfc8010dc63b6c3088f990fa220143b28cdb221a12cc7948d770e9643e41d68fd71a4a190c9df84f2a22320047cc87cd059620143b286e305a6201c832930700c2017c7858d8d19b612cc79490f9075a) (ReplayFast.packedGroup 6 0x452ab02c7ff232e46fa878d3531b0949ce0f4927321e1482e1f2920aac072014386879f225958061868dd0abff0b3440455fd9bf22e4c5ca8f8516da4312afdd0651f7957e6386934499bf0a2c66f53a38ff612f49d585af274546ee3de91baabef365c77855f599323c2aaf9d0f91fbd445688a87f2a6ff3da4a4c937eaac7558c40555f18ffe55a688695689f5b3c5c7d650b3a0b642cc6f955ef9a0657a278ccd3d1e3157b614f829b270d54de8919042a2c32e3c97a91609d1325fc3f989930fea3a24a158a2d145e46aca9b94b8abd712e49204fad8d161a347d655e98fea3c5c6c484051f59579e28a879f1f9557963fd879f20953e2e7c587faa71308949c455e380b2395aaf0c7f7096248ca6d3c7f50572018465c501990060a8404290429ad744fc6c44ce782ba05ac6e74ce39b0e43840b68dce9f170fc47c553a1a7424c1c6eb4feb8ff207649dfceb71ed201649df54999ed232746eb54399f4e22647b055df8b4a40ac72683ab2bb70fc487c50139b66375a9a0d341101532a66608ca9202546ce4ca88091ee21fdc5168a2f236646ac9e5816b2bb636546c48fef1dce3a54aef906510161fec71dc805097a1e7c6b255df9dce20149018fef046e2c845ed8809046608c46ca8d8924724bd450d8e0d20fa41fc8408f710fee28147a38a632112301cae882d317d62df4aef81e903c21ff453487ff152a29dc8cf8e3b1c5a09b419990dd173e30bc4be9435287252649e08b6cabbf20146ca8d8905a6201c3a78231046608d4aef83131fd60b4c40390650bee1ef481c8db300c2375a7f5c7fd1fd60a446718ce72b020aec6d24feb900a419474a8e3b10c638b4198832d21ba3fac3f986690ff632fc6b590189c770b4c403874f20ca1fec25e912b1c763c6c66055dfa0ca39c4045808f0ffa577c78582d300b6400c40380eb0e9e17dc3de8da71bad577e832880b0f72577c0f087ff0a424f52aefd0650cca357c83080611bae09446d982ef262d577640587d30cca4d069a088b9248d576e5168a2f2a6e38a2aecc5152baf1e7c7e6558186925602aeac7ff1b8a574e6dc916caba30b8440455cf85962022ae6c0851be1572e25e879f1fb957263ec87feab8f1ff48bb8507194957165c3909d261642948568ea720f23d74ae1cbff17e24a9499291d79c462e6274ac7691d29415682a8e41205639948eb9042ab831aa43578816a78733cc6778cf1278556fe2f09282ab7b1fcc376913eab7746340b98e52ab73202c28687b71ca54eb67c28b6ca99b53343fd52c7ab065202a38c80310021b8c402879d0eca5004a3892c6a4ff145493f53af83d24eba66cce652085337e1498f12a5271c0472e4e7f9a3639fa66accd52526337c66c93acab6f12f49b55527997e549aadad38f261b3e7c98655b382b604747b45171811645c2ad8d1431b11479e3cf90d50f2d40c60429030a4e31e7c93853a7a56e4e9a938c66524e14dde8008db31d6e37663fe85bb241d35a683387f89a9f34c46a78d889dc31fe40308ee09abb35746b49038a67b4cf431e8dd89ccf360c7339320a03b40743fc52a190064a8480b55279006330c9509526ab1741f43fc8a1b1446562aac2ca5d24a629e48cf52db8ff616bc96d52458fe60fdc3738e4caa4f330c65f9016aa6f059c3fc511b9b0a47dc88555839c2e41f451194a114be41b4a6687faa2232ffc908cf5d24214e0e1d7876509e5417e1509310aaeb144c7d955218de654826dac80906123fba8bec4b522f955ce16a8808a78f3c1480d4d2b9a563292a5dd071297556ae535925ca9671fd404894b29fe33fc43fb53bda0ca0b2c7e651b19b06435c9f5544ba8961552943c7f5132a47fc710556585922022908d07b242241e43ec8e1ca41710047d951099006197488451d7854a475aacaca2d145e1fe48d995949f7339c42378fb8a4df202c3da93d4a1a746349f690d30ff9419e0af80591d6d3b663ff931f232e4fb2855cbed2156201a7b6d061057244f29e0d3c1043220043fd90652b460b2c16988072b5356a4402533da2ee18fc6ec533190021d9499853c19dee4f0440587fb20ca195499e502d8fe61bcc1d7902ca8af202c3ce9456a7e33b749f8501f89fe407aa2bd0d51f794f0616593c0a8c31fd46f094611c79414e3718edd20a54e7e3fa8e3d1b0e022c9805461a8c24a426d7d1a51cad3e5615b83491f2955c6129946199ae0942aaec5a92ab93d2e7408250ab1b371cac6558f8152400a9e0c7fb27824194ad153c1a7821fd403088050ff61ea425e958f09c63d2c283851328161ff42f181e91cc6201c87f94611df53d2eac788050ff61ea425e85a31e960fbc88685e320ca21a4ab8558f900a21a493082d3100e21a483293c10fea018440287fb0f5212f42d18ef71df6178cac785070a22502c3fe8d8b03d23c2c048929b1b5e1fec40287a9273e3dc44004daf9faa48d46858daeab1f20143fd87a920ca12f41698807273e200417082df10d24f043fa80610b463bdcac78f4b1a620fdca2b87f3062e43747b692ab2a8209647e38dc71db136be3f98daf28bd3a3608e8e8ca7834f043fd90671dee1954832933ca7831fec2d188050f5212f483393c124de138c2709461241549be3fd88050b46419c93783f70fe60fd43d484bd1dee55941b092610caa419416982df05c20cd471d8f29100e)) (q (ReplayFast.packedGroup 6 0x201c9378f050b4a201437691072b7a50bc36a90f90cc6162c2be87cd0fa2596c74e930720264b149d083a524621fe472b8db32056058c819821920d23c8444893630a6a4c5c8068f16a0d344b49c68d6f114a41a425d91e9230636243d98d5c9d3b1fd4380880527fa3e9474e92c50d061a3498c84b509864e34a2687a51bc618fc8f45013a0264c62b30d66110160b2c40455c1ab822e3ab30d06526ba59840588cb3019232ac05e87f30fea1f4c3328701269e1b5c4018f6b250a594ab30d66101963e5c4045661acc219943e9935d0e024dbcabb86d71e0a434464a8808acc31fd40608f971011325616682cf1f2e384464a900510053a661d78e98a8335064a5c565fa8323de4956565d87e23522b2dc7f7221a59663b284bd2465520e91c91ab29065652b2bc169102959561f5902eaca73c6c19e8fcaabc71fe40af95e2abc31fdc27095e0aca33944b06564f87d64d62839c3af1fa942eea158a5320ee385c7a3951b0ff642ec8398e85255a3664aca5519898a5462b26ca1b0ff21fcc4be92432869592e992925b1b6242aab24c8a51f19348e7808fa51a463622b23c4bd276159169378806ac8743cc403564184323b9ab1fca530ff629cc70f8a6b2c7b5564a4d56319d0a58c2888cbf1214e4442b1dc1f71fc548767068e17132643744be4cb78ff2016c65b53d7966a2d048478b6d1d9e2c7c4008b2927ae487459e8b8d171e4bd4a2286b12b8a58e65b894bd293d58de1b092e30ffe110c88c56359dba1b528eac21f23a940b63f991350b5e0fdc442902cac670b2c404539b9d2a4e6ab18cf87255a1ff46c994191b0d58be6778edd22153e560ee8f94a8ab3764a2a920ea92b12dca4a562d816a00ec9905293881e1ef494954698ffe4634a349560ac571fd420787010b76110c7da543da35650f4aca56298cca5832b13c17325af1fec52992d69b47071c6d156259de2364c8b056239fa658868ef8feeac3f3dc43fb560fac1e202ab0ed0d52861586e9629050ac33394493754338ffa29a47c39432ac2f38e4a6d545790161954a2b560fa1aa1e7c7e5509fa13e201cab2960eac2b020c045900aac2308bc8f8560fac1e1994b08880aac271d94adb5611a13e3bbc4035341914a406ab07d60f213e0b4c403560f900a583c3fe858d2681583e84f85850b1a583c0b9844b08921fec40596112aca201ab08c80521aa1e7c7e5560fa13e201cb0782c91009583eb0785850b1a1fec224880b089643543cf8fcaac1f4d741b090df28a21fca84fd35d213e0d84b07817321be51443f9524f8ff60fc4927560f88861ff484f85890fea1fecb07817b02fa5844402843728de1fcc9868d9125355846165909eac1f427c1b087f52a1610dc3f94e4785c2391a84fc5850892202c2258e5124dd3df6400831700863df2954c29d2551537e5ed8b87213a475ca6f55c396e22e1c84e930b214a570c84f55ebabd63622699d18d1a6556deadb8804ac1b1ed49a2889b1f91582e6d98dd6ac13496c704d02517294a363ff9197279934ce19a8fc89f070894752510b89c6442a736d3610b0a39b29d8c7f7221a3f5277ec2d3101143664048f7127821fda913c2d710113a96136905ea76b0fac6a45223a4461fe28bfce411a925086a1088009fe31fdc08c815b1fe14f161f383fd1f654a0e0bb81791f3d502681487f91b8e01846eb5363a6c61efc403533185960b4c403933105c20cd416f886928120b2c40282d3100e4a0c9e25409a8121ffa998c7f72b521fea941c22505960b4c40392830caa4cc4308917f05c20b7c89382cb100a1e741698807066a21a49da8e04a5071fdcad487faa2ff19541128613266134b669b8d2d1f554cc617082df224e0b2c40285eb05a6201c19a906510d24cc43fb8e0522fe1f4c9418ea4a2ff0ccc19a82e105be449c8bf82cb100a21a4169880720ca4cc43fb8e05244e43641508efd1cca402c3ce87d32762112c3fe8f830db94cc6ad487faa2ff0b8416f9127059620142f5879d066a0ccc83288690caa45fc17082df1b060a8c86c82cb100a4cc415090d9059620142f5879d1a660b4c403928d05c20b7c3fb8e090ff14cc699887f722d61fe28bfd2270ffe38143fb8d4b1d0e45fc77d52278532489c22182b90fe94a364028765075a4a32704d16b1b05489e91382990fa638226decdbd145a41fc92f8a07140a21445175583900209843264fa1900e1ff43e083509bdb1fcc40083b31bd94efe9df87f8a2373b7488d54bba9761fea94cc21725315666acc87f8a78b196c9e2551daa3a2012839ce0720e5460e8c18fa09c0f381cac152c79c0e4b1a7e1cfc30ff155566829554aa3f547c40055cbab962012913c7d3244d32de65b87f8a0cf419c3fc53afa75e1fd2ad9d5b30ff1414638795beab4356844044fbd85c22022746ce8d0ff14b3611292ccaabb55743ff4dc99b921fd2aafd55f0ffd3dc67b88808a7cf0abc9f3552faa5e20128c0d181100949369268802aa7754ec40154779a0651da708d31f1c215006a0088029f97202c7e588b31f7950e6a1c87fe9da33b4440555cd84e657328b8c0a722e13b263fe8ec920a13ee66e38fb89e9741847a54fab9f561fd2977d2ef0ffd45ae113916aaac355843ff51f3845247ca86dc65721b545868b08b8ca68b4d144054c8b9916321caca4c8d99223234aca56078ce2) (ReplayFast.packedGroup 6 0x42445a08ecf290933ae6758dfd2866526c70689931c2e25f43fb91f31011350ea7792c4a03b20142f3874f1fa533863de94cca5ab1ff4535817314a62a5496a4ceb90120b7c6fe8cbaabbf3be4aef4cbb9b8a32ec87392d69b9f288ca505627a9464fe4b138a949fa73f4c40254338ff6294ca8d9481286605cc54a5017985e0cd46164ce797f234a41738804a8931fcc3738431289150967068e17132a10ac4bf5315901609b498a526f8e1a49ba75fc7f31e2e3afa9ced39d10095806b0088009cfb200c3288e7c995717cc2ef90409ab729dc546561f8eaa1d5c40b54d1a9a22002958c7d3256137a63d48de8a0773c2c404543da79650f2744cf771d113eb67a090fe99d30fdc2304c99a67e326473155f58556200c868865b0dad501ea0388089a174d8ca61502ba05620226b9cf172cb93cf63db8f3ca80f0864a03502b84323dc2a7bc21929ed379e8328db305e240e26bac11d02b63da2791cd11201934de6888f689f6b1fd42028fb51a6e1a4a7d2d0ff262d5836b06880aacbb1694b2e52a19b6606447b95073a0e61fda973d2e72c154c8e3fa85bb081e4c8a6afc40f0e02357a69ec70123754f5e2d2924ea99b36248ad84070aa952362ef8d88a3371ff42dd840f233559363fb83af1fb5464e7c291929fdb130c7f64f7b8dda1f4c3328f7aacc359843fd4d1182c613e43fb561b9b0a3b74b0d4e11a60e36cc6eb53d3940a0504503563b84b258eaa68cb8d25ea3bc413c8d9729a15986b3088089fa73f4c4488fdeac6b15948064c9b8daa22c43695661acc2326c28a880b0a2614442c381b126ba0b8416f931f1b723c343fa87f30e0258d4400831704323fba883c4bd09e558d63769634acc3326c28a880b0ad616042ba858720ca59840d8935d10120b4c17082df100e4c7c6dc8f0d0fea1fcc380913d0e0220143fb84bd0a22441ca0592c50da2355c9308fdf1a3a43e2883c7f7097a498491a4c9b99361fcc05a80b110123866785964299374194b308bdb100a06c49ae8c9b1c3241f483f9081220e2e7c4048c072c860b4c17082df100e2fac6dc8f0d1a521fd44c9897d2486593cac58a6321124f4c2c58e1124e230bc6888663221a1fe450d964d0fee281c8d38a5f291a3dd4a6693f9211653dc58f936716fa294ca5d93d69a23162c3fa964f100a55dc4008d111a7a3ba4a0387f69a23162c3fa87010da23444abb88010af644f440388090b4a20146c28d571fde53dc8ef87f7097a55f47ef874f21f251341d48d171fb54f4e404964305c20b7c6dc87f52c9e3c341699107193616948329661100a06c40d5935d27a64a8437688010dce434440482e105be36e43fa87011b66326c2d281b103564d747d282e105be36e43fa8701035a06ac7914fa59fde498c2278fa5260e375a9e9d31927a615f43e687d11aea1fd4380857d227a1f443e688071012169440286b7258a1b147f78de723be20048a683a521f24fbc8158f8d20661e946b991e89aeb1fd4380913d100e20244028fef23be35d46f388010dda4f0a6bacd850bf243f440094f724c61fdc1d484bd21f24fbc7ec8fdf20661e946ba85df23d236247d293071b5d4f4e40293192c9e1c0440385a527a616dc2e08d0b258a50746f388009a1720242d2880527e21b5c36888010dc21bc48908fef29ee498c89587f71a1622443d295f52225379e4048fef29ee498c1d187f6abeb355c6c25643a0ca202c93787d30cca590a791cdb31e4657d4ac652a190120b8416f8db90fea593c3808f0d05a6201c6d99107193616948329661036206ac9ae912f2542202417082df1e1a16949ae8db90fea0b4c4038db31936598440281b1035653bca3784c31bce19a43288ce91bae1fd4897880905a6201c832930719323c2c9ee93631f5a40ec3a790f91e2e56f481588010752587a6f3c80905a6201c2619661100a12d417082df1b721fd4a778f0d0b4a4d7489787011b66441c64d9065036206b40d586d70afa1f343e88de70e7a1ccc7f7901323be4c1c7ef8d5b28994a8695087331fde375c9838c991b923c2c3fe8cb319564f741938349068a50942be86d70daa339c9625425a3be1fd440293d31f4a1f343e88487284a4fbc44887a51fbe47a48918d75202e410c6e78ceb19c24072673cedd1a16498c40052a190120b8416f8f0d0b4a4d746dc87f5225e1c0416988071b664194b308805036206ac0d392a1260e32646e48f0b27ba4d8c673903b0bf217dc6c293fd1002350c404857d0daa342c7964d439f5e51343468d43264e342c7b88f1ca54306ac6eb4f2da4c63fba673c7f50e021d443a790f91e2e5134815857d073e4b1436b4fad8fea17dc7d64ce9900a202416988070ff212d4a378db320ca1ccc7f790131ed2477c6748c9919ce3f747ef8f0b1e36448c65593dd202e410c1a4834519c233ac40a4de78ff21fd44038dd7260e55bc7d2944d1bce17dc796552794a652ea883d0650196032488393711011441e403926f1e1620229f7d1df225644b44005145a28a1fd2a12c8050f5250949f78f289937202464d82d310161f4c33290f29937202464d9065100e441c05e8f0b24dd441e403880919364194b3081ad03564d740d3822524de3c2c6c680b11966441c10c88009e4732ac6568cb326ba375c7b49499260e37249ee8f23064e3324a9392a12496410a883c7f50e02))) (q (q (ReplayFast.packedGroup 6 0x5cc0ed87f91f464374069930101223c2a9fed5591aba202a7d3d2c52aed4fc6308946b8cc64142a18c437152a59dc590943128d62654706907d20fe298c80293f72946294cac2546b952a533c7a68a1b1b793d368028f4ca86350c46fe85a52b1638344c9946b27e214447d385110ade11cc9fe92c49f4f3e9c27192c4a7e31694813928b09c24b12a35d58b1c1a264c2d2946b0a26144438093f0a8d740a4a35846f229551ae2d29027205251ac270847527e150c64ca8e0d2b154a2e219928aaab35564404866520ca14543e9943124da590aa18c805286249fc69d87b5100d55664049559143636f43fc87ff152e0da405c969b2d325a5c869958b1c1a385c90e8e13132625fc502968f03c2497c52993f71cea288c53094a301ae528473793cb2cbe4a347878a8d2bfe38c453b88051e6629ac3dc915b0cca357aaacc8090ff259dc59090652ab21ffcb4d933127420b24403962906da59029d0d5590ff21ffcb4c969b152e419450d8dbd2cee2c8440296130f3e12f43b285e70c4218ac9c693a12cee2c84402955910121fe4b4d90650f3e4cc428687b91ca54e863fe93a103b24fdca5195f52b16383470b899312fe5094b4e85af1e22353cb4a9156a6631ffc832886905964cc4170833306560b7c19a88052c26200c78693cd1a961e7c89182ab0ffa33649035559901214543e9955905960b4c4029271100d556628a96431011591e3fb85a32c8d56e638695b8a86b286c3fc87f5132a47fca1a554b952a286c6de87fd14d2552caac93f72b16467aa12ca97143636f4b4793f714a6528c53095852b1650949b74e8992fe385c744569d8a2a1ffc0558dbd0a1a57d453587fd2442294c0e18a61140a29dc92f8a8d1446597ca50563d943636f46fe9005152a4fdca5195f52c7a3fa2b4dca1b1b7a37f45319005152e4fdca518a532b095a6654b8a1b1b7a2654b478e0d27ee562ca518a6314a65612b4bca97143636f48028a6327ee528c5299584a5bf19b496f56958faa40aa64ad08919293d369fb95f5294548fea5193f6992b32549fb519fa33e528aafaca6324a551ae4c98e0d2b155a4e706907c9fd3298c52f8f74acef59dc54a8e152742286c6de5677acee497c83f8fe92d2659dc92f907f210251ac3fd8a5314c2422484695851e8e57d491f4fe9932638347a3900514c6423452995849cdf1ff45348f871ab557d6afa8e0d132a1fe40f08809278234ec40188071e1657343fe850725ce1ef47b955f58fee57d47c38a8d1cde2022b2fce8519164f2cb2f55f58ffa1fdca0a8808a47f202c28a9643101139bea0a8a6914ed5a4eb3b925f20fe420454b8e152112294c5305677acee08644045677940a59dcb498809140a357473785150ff539beb2187faacef357440553a1a10242245298a60a00b42045319088a33f298c53b919ead231fd44ca91ff20d55a4eb49907d20fe420454b8e152112294c5304f3d9016419499f8f97100e3cf4402569390125a4c40596912d26202c50288091c1a264c70b897f132a010c50387f903c2018481593c120ca200c15587011d86324c332900527423b42b48d6911b7a59dc50c8e0d132602ac50281c31cde46341b4836d284a385c4bf8995140e1c04761934f0cca48fcafa8fe910061b5c0fc84511e9a2012b49cd5d14095a4654b8e152d1f4204b479088a8d751ac83e907f21025a4410d8a952c5a1fe2b48ce1521125a3e5298a60a8d73834a358992aa9729a43fe9081210e42247c38a5514c141c6838954aad1b1bb421b8c9aa08b41143fb568b8fea0ae4b44557fa53617e4abf55ab8c3e189c76d4da583da0aec6d2554baa9656aab44c7f500c252ca724ce491c963b6ab43d239298e3de47a25379a18e4de2b42cdc703b24462987c083011a09bc0b8930ead0716b46cd4ed38fea02ac769543ba24617aca1d56818e023b6aa0ccf8f00863f529e4c2d310153f1e7e3888d1f514976a11925d27925062704cb6d218e3822b01c8050f3e1c34b018d89114a4c6a818c7f3224e40c2b3fc7f3075e34bab3ec7fd0a0e16ec87d567b97f22fec3ac929d287a1fdcb3cd1a70ff142fe9b084371ce5511ea238b35217d4c461519310a6fb1fe40309432a94b1fdca52937cabb31ed4aec5677a0fe36f492f907d1432384c50256758fe60fc47344f1180c2395a97fc7ff086e4bfa8f5d1eb1e2159ce40284b5220959c6ae68f0aacdf4f04ae88e2d100559b63fb8cf319de1d941d393b0acd70ae4062826d053159a670e836d1d4d599e9ae96611ec145768ef830d062e20143fb85af22b949466829250a07f4194164903ea01f1fe40308dd69e671fec2d78f32a687202c32a9342997f0b7c7ce5467966a423c848946726cd444695291109987330c65f900ea47f1ffc70b8e1312fa114c91f56659e1a598e6c18f9f00724c8266bd389044a0ae40308cd704a54e869d08804992b5614a51523394a65612743c7f71d0e48ca6bacd750ff1594e69890f8a50b0b4c4034f6b90d23c7a6aec80910d240aa8c1c671278941a66ba87f8a7431e7c3fd538ba7162022a1bd43710093a760b187f8a49717e482055f7abee4582ae0d5c11719423e8478b35168146668cc8ea49e3b294cac2532780c209427bbce171eed3cb60918dd6aaab16941fb87a92aa9526e21b92d8a5434d8c95054338ff2048c93a5485a6ce) (ReplayFast.packedGroup 6 0x344c67456bf859620226b8d0351ae235fc3b652a7a14a540c95352e1a5c25972b5ec4bd2705554668a9550ad774b7487e56b9ac9e43f2b5bc80b0e1a579a6fbcb8718fd3e467c88c071bed5ad68329622ad67448cadb53198e224c62774c7111dd15ac667e8d011a0a580ab57ca972cc22a52797cf2f07da1a2434053498cbe1e749a4525799e233cc92b56ad8caa1e5a640c2cb05a63204402550d84da0a74a8652a396fa3e145c08b9717264a8ab55c97d20dd5aa61548f30a86b50d45ef56a79de22e5aa22cb9723ae4bd4b1c521baa06486ca2252a7970a4a9c90856a594e63e8a888cb9726164c948884f97a94e540263fd0c726f22e646fc90a12221591683282c92c8958fe54a87f90fee469c6fe948f2c7e3e8a71fce3f0ff953ee58f8f5929f65114ae14c83990631fc7cb56a38596590a7f8c7f7061e3fc2b0ed61d10155a8691c9594a76b16949da569f9cde2954ac2558b9652562a674c5a519d14f5e9eb87faa1fb361496285f921f9467e3768d4923d60e9496283eb2a49481e21592baad2b36443fc897f12fa4374962930310063b84ae68d829ae735cc3f9569da846597ca6a542596563d627c5cdc70b7639ca7dbcfb71f15574eae987f4a6f34de470455f596e22dcca328b6d0dc62c829d0c80910d23fbab1dd63b10014e563fa8701088616ec9ca5331a78245ac3fb4f339e0a089436a519d8ffe02ac8ce504f96da2f6ca7d8b7123ae2e0485094dd1bf22e4c7048b8d171e4bd4a3286b129794126824958d209d38c68ff906b241a528caad9627152a29cca858a051c354ea69d48f89100157fe70994409e1f5424a45568fa88a384e59a8b3ca43b41dca115697ac5a360a8dacedd236a3612b4cd35f0b46352aa17c6ed285d32769128c9d22055a6e40284bd0f4e1d8c9ce5495a1f2362427c9494a08f4124ac690469b8312f46e050738fee1d948394ffb8e6a3fea93fd475021a3cc2a10c3b3284148ce404836922cd36fe70b944314363dda982c7ff018a078473950ab97b62e1484e930b100a2fb45c091d72b8a4c945fc8bfb235242ac7afcf5f28693e8e5298fa30ff53a1ea4594ea9f474feca408f8714d6522a9fecf1b0f3e3c7a915c345069248aa6d3c7f505721fd43fc8da724f150d692d962517254fde3fc806103c2331a7a6c7f51326490c710520da942376c7065213a316484c906556fa916376c83b500f8ff207848074f439dba5a3297fd2ff0ffd4b5e3fb876525ad495e92b85a91e853e067c0956ea5e350249789028a7734ee43fb551ba946519a7f4d52724a5470e7d78d0d28714bfe88692fea5af0e9cb234c958ff60fdc3d492daa87f29ccaad4e898a2a21a43ec960ea8631fe4a1896771642556440587d92056573c3fb8a05100a497c25e87651d1238344ca943f28622024aac880b0fb240ac5028e891c1a264c86e821921b2200cae68f0aa87f286c69d8a23100e4194a50967d1bca3ec2706ce0d2886286ca844e89a8621f648158a0524be3a2454a952714a6420a793cf27100559e670d948f2cf22812793c5eb0f523c9ca1f5083a106325291fce1f2a4e4224737923eaa73387ca93908924a648fa809c711202541aeb49906aa88b2d5ca2254f996ae53e2a20cb572881423e5aa94f8a6d34da48475653a6d22d0a9b3d367211d562e9b38b42a7f32a2c9fc5481951652026decdbd14c140c66de8a62a10336f4840507fa0fe2982a93d07f14c5387e83f9080a85750ac70f5077a85641da70dd42b14bd385e70b8e1aa0fb385c83e4e0d9c1a386a8d9d1b30fe932ae6558d849c0f381ca93539ba7362012642cc8520615946b28880a9f2f3e5c404566b86ca59aab0cd619101552ee70394baa5174a2c3ff4f3d9e163cf2788cf110ff14c4610b93109def0b2c40455f9abf2202aa7bd4f71011526ea4d87fea30710fc8c1526fa4de202aaf3d5e710155976b2e87f2a4cf499c4005641ac8220227e7c7a71f9d584eb0988049cdb4634736546982e651a2b16c21b2c5958be678962eac5358a440553f3a7e6202a8f5d1eb0fe53dae7b5880a9fdb1c447f64d33a0ca34ca75ac6531d69494667e92509d1359843fc943110121f64b208e8928621fdc2b6858b2ab2202cb3b8b21100a12f43b294191dee202410c93212cdd3bde3fb88050eca20242c3856d0b161f6410c8eef1dee4c848328f0b100e200c7f7958b1e361fec25e8d1d2ca63f72ac5c2ab010a08e48214e89aab235744055431a86255646ae880aa00b1c0496286dc9e8f18bc3168fd4a86350c44bf8e17140a286c83e907f1e8e40143fb8e89286225fc70b907d20fe28147a390050fee562c3fc9559101654e470b907d20fe28147a38a6314a65612a9cd5391012437496b93c12cde3c2c8e188029d133a247f4951b2a71562ea18897f1c2e41f483f8a952b163d34aac8d5d10153d363fb8a051e8e3d3428385bb08864462ac5ca951c2e41f483f958b200a4fdca5194351fd141b63fa899523fe41b2a18d559101659dc5909431101210dc9fe8fa32cc21fe410c87f706c24f0440182ab20ca0b2c16f82e1100a12f47438fef047208fc9908e67260a3634042910d1b7e410a7d1d3fd140a497c83f94312ab2202c40483610fea26540558e0d1e8e40145318fa30fea02ac1b087f903c248cc84595392c4e4b5c0de80d3260201849ef4fa38ffa)) (q (ReplayFast.packedGroup 6 0x331c8b08b3516fa25f4aa88df3216a1734b6992450ca24ce46aa8e432aaa416ab69c80b1aba2c7c50d96931446483481891a70b4a202477b88051cae058cb5e8a072a12523c7ba94a3281e34a45cf8bdb2bc6331c6038c2f21022db4767909726160b4c5f594dd2da64c94a3c8b971bba2e146d596552435558677e8806aadb20142f5956caa7f58fc90d4d818ea23f4a674c6ed086e201467485eb0f52194499c96cd9c86419498d514b8fea20248f9880b1aba2c7c50d90311eea528ca078b9f1dee2f6caf18cc722c2301c6178ecf212e4c2c1698e1929ba57349929515172e486c5c25655a4724b1a8b7cf1b2259598e37684370b4a5a3465c8f431e0a0b7c1708d8d07d6598c8b7555f901238ac40596db1b8e4c1c3fb955f2caa20243fb93c110065b6c1d787f51c56202c2d284372296089475286ed205e59fcaa883eb2d9a20241128ee6ad9b201483990f90af215ecb66514b8fee10dcb6d83af0b4a452c8398765097a15e468684e11a8a3f6c9628f431aa63e6496e8d80a2972024715880b05962012b2ac2d3100d4a2e782968caabf16943ec835f06c25a34aaf928b086e1bb430884e1258a4434b2a8f9922964184a9f53a789c23d0a978cfd31e3654dab68d49f242a4334b684da7844a369a65cd35d2cc2409a715c7d310125b6c6e385a5260e38ac2dd87f5197215dc686857b25be3dec97893a72ac221a47449645100955861779561100d32e64048437197138ae40496db1b8e4c1c3fe8e2b0aee34347bd8f2d100e55844348c931d7a5862649d3071b8e20247158f2d100e563464996db0aee3dec68687f51eb64adc93c93a7216a023c97c8e810ee2517c9da8ee51ca235c2ab0cee724e22012715cdc7260e2024b6d85a51c56558421b8cb89c5720242d28e2b1cae5b546498807086e409c7bd96611dce3fbc40281392d6e05cc77f556188e23b0cab04cb98fea16948138f7b256e598465c92789c5720242d29073100a10dc7bd8ee69b3b294c52e4e8594a6297294fca6b14e65b0c9fc508fa11e3bc28f2c43710061ea432886e72aaa4794674929e9c8b0a7410b95229aa354b490d4d77a7f6597c7d156cb94d65b2c3fe55e796525a3a9f1d48f2906386a655ccab1b115b6e6e3930710125b6c9f187d920ca21a4af38c93101540f640387bd21fe17e481e90390e961db2953ca1b210240c48448e1521223b3c84b930b0ffa3fa473194a3100e2faca078d29254d595e5c68b8f2bee0a4c1459656ad4b523cb525535a14246bca9a4fe397d630bc5ed8b3510023e248488b6d1d9e200c6038b210ffa3fa4a51940f2a062e14ae1909d235e4c2ca6e9325172e2e345c792f5051e56545298de91953523ca6c4d39851e56526bed3631cf14f8eb6d8dc7260e4f8c405879f20ca324c72953e3900240ac40096c1100e4f8c9368809043a5b6c6e385a5260e1fdc25e8fbd2782395c9308d7d100656346638fef1a8a0a74136906505be3ba4a9187f50b8211c4235964f1daa3cec67985f91cba37d485a87711a72202440087310eda44ac7e985011e36448c8ae8ca91fc534e664083f11a7238027f1d4211fc53cee3fb910d2b495b3e2d28d151a265b3c79d53e3adb6371c98393e3100240ac6bb53e390161f4c3cf906519264f8a6bbcd770fa630bc2bc87cd0fa22004b6d8d5116da5b0472288071a522fac40496d91436371c2d293070fee28149ba84bd2a12590472b926117b656349dc92351d0a41946a985011bea0efc85a8dfb0ee21db4819874f21f2448477c8ec12b063aa46ce508f89ee57026bbc801205635dcb6088072db620246e393071afb198c33387f7221a12f49309013246a4b126bbc80120562024b518bdb20ca5b6c40096c1100e49c46178d5116da39146948beb086e2e7c6038b212db2286cb498a23241a371c2d293070fee281425e9509166a3e2472b92611a8a3a1436b86d10de21b846878df5215e42d430b85cd29e217e46ab957d1fbe35dc73c8d7d0f7a444c77685b72772423c2bd8a949d0b202440082191f122cd45cf8c0716422df450d96d92d26288c90690312102371c983906108e249f494791b325ea3a1465c948f2d5e3772b64d40f2a062ca476796c89a8b345c6898fda9aa320249e0902b0fed4e6698d8e429c8b201c21b88090b4a200c1fb86e70f5219446748e4527323c0caaa84bb0d421a742a18d511a8a38ac3e887cd102e4194b518f291ade40ca715c437269e38ac6c0cd8121655b6e40496a310095b664ca847313253a3e3cf8e8ea2232e1488856d7963e2cd45298b6d29164fe4a33940f1d9e3e8c594921b167a53ecae19423293e521cb1856d58246375ab69cb6d163e286c84096931446483481890891c2a39bca5193671d9e503c53487fd234e331c72b81632d7a281ca84948f2a2a2ca490d8b3d29f6570caa4949f247236aab68cf452a915a3eb29968ead9b20143b284bd25163bcc87f96ccad9f0fac23056cd8bc23f7ab65ca5322b237a2b2ac3af2caa57c2b64cb3d293e570ab63d33f10115b165358a730ffa556c9fc965f2d87294ca454de99f46597c9fd508f900e34a45f58a1b210240c48448e15212229ac7f4905b2946354490b940f1502523caa68a7327f62ca459e949f211e37a4ae1cb6d2b853cee68b87f7221a3cea839d0730fed5b061698808a0e712f48394ce99a2a) (q (ReplayFast.packedGroup 6 0x37ec858877120461db4ac14e8f9b7e3ddc74750af900e2014694925f2a123834747d5391fc53aae40088090432201c71585a506c20b2ca03938b20ca1fdc6e08d4529da200440494070fee0d8410c906503b238449aa85a5271637046a282df1fde574416588052cc2201c9838eb71d56162c3e887cd2772498c91a850109fa50846fa8e67077e42d46c68dfb0ee236143b685f92b053aae40481d9260e375c75b8801280e1fdc1b0821920ca38449aa81730b4a4e2c4018dc11a8a281416f8fef2ba2301c16588052cc210dc4038e2b1d5634342c08e8f258a37d48578617209609cc7339421046a4574ab5927d0a0213f468892e90dae53c437886e11aae496473c8fdea09730bc4008307062620147c48219086e2e7c590880720963674380964f2596328c6ab8d59273655f47ef8d7d27f9367650d8b7d03b2497c70f8bdb166a2db440187f5132a367497a965724f233b46d24d9daa1238346ce90311fd2422484696c5212245d2755c1d9260e331c75b87f71c224d540b985a5100237046a282cb100a598421b8e2b0b364ee4931923509fa05b4a10940b258a37d473383bf04e63aaca59870125964aa46ab92492c2d52ce40087f5296658548308d8725524922a76c7f70ffa569c28388050f7a4b747fb914f1e76362487c85df1fa5560e8198c810e9e1d348908ea92b06392ca764e798f7639e2825c8070f7a064498b93fd20965332ab0cdb12425398ea47929e9c574c1c6e38e2b0a0e1ff473188092ac25b6471588070a2a202c1658ce8aac338ac283880310125b64403851510161ff42b8856f0ae6144c28885a51e865174ab0880520e64c1c6e38e5702c65634112835f0dda3b7497c8465200a341c1db846107e214b429890f9201a4e2c98e52f9844a0d7c3fa8cd72b5a0ae475290e125f2467aab0c5a52db238ac2b7851510162024a2e88051aba41cab6cce2b10022024b6c93c10fee14546ae880aadb320047c48b211c5615d454a96d92d26286c511920d0a0e3fa4a518b35281e2db4a818803100e5584694953926ce55346e3930710121ff47cd82190a2a30bc4058a6b0ade15cc2d28b7d170a42746038d5d0fee28149ba8dc12a1248445cf835f28ba09b414e8bdb05be548c3fa85c10b6e490c63f8c8b2bee2e5c85094dd1bf22e4c5c08b712d9646ba908c8011aba2814a8487f7180e2e1484e8b6d17d65a4c511920d242220046ae8a052a121fdc6038b6d100608645f588072d26288c906830d03f23a145398d77235e2dc48eb8b81264a36c4909925b17264de45c68b8f25ea57dc77894ad051e56546449601230e508c64f82ab2d5548465ed930b2b8a42945b89211235e2ffc6bb8bf114e64a94a479325191632348b08b96a493200410c92672c7650849314c7f97b654245b68beb100e30bca478a731aee46bc5b891d7170231fc85094ad29ba53546fc897d17262e345c795f70d521abc92491232d3641948895617ac2e1d2c7e95561901238ac28a880b059620126c1ca731aed5a2e3fa8f9d2d16360ab0bd617097a55f47e9850321f2365467156179b2e059c2815529aa925402701ce032a52585a6f7c5a50f961e6c6f756498dda341cb2494049c5738ac405880910d2371c98388092ac216ec3fe8465111238ac40596db1e660894b5c8d5d2b1a5b54773938b100e201465c85792632419440285a52c9e1bb467490fd1006362c68383b71e8209b470c91eb08c2448c1f8916f203132e6715880b2d72357458f95610b7629ac8d396d914365a4c511920d260e371c4048e571e6608947f78141140e5424a4787fd0b4a222409c8cb90af658fc5948a95166a3fa494f940f210240c4844908d28ce0b7c6eb811d1ad24584b6a88071dce3e6c9218c07185e5b6c5be8ce910062db41368ecf212e54fc5c2904f29aa25f48b5912723fa386487382b7056631f49f4818d1e3d32e665c902721d24e02b5cc8091b8e4c1cab085bb0ffa38acb6d85a50fee517440290731a1a398c27090652d72201a799cdc7260e55842dd87fd08e216dc2e08c071c5630bc4058b352db62df4b6c8a1b2d26288c9068b9f2c9e3ccc6ae8dd72b1a395cb6a8d69163e047477b8163100e45844028bdb19d22db4a0e857d0f9a2a5495395431d8a12ec3a896349e672224404880b0b4a3ccc2bc907305962012799c6ed2c9e20247998f4327165782a0ecbdb100a1bb45cf8dc72d1a50747a18fcf21fe4c6425a857b152a4a9c5a48b4b221e191430c9258aac32024715880b10d220243fa8e2b1016371cab08fbd197e369aab0ce2b10165584b6d86ed086e2e7caaf8e2b10163bdc5ed88051b8e578c9838cc722c2357458f8e57234e301c6178b3516fa286c84096d92d26288c9069031211216946948ce910062db4b3185790af65a3454a8f051c2a3bbc9c58fef20ca2fac80e8141140e5424a478f752946519c8a59551255a37745a595430c323602b31d6db1012557c715880b1dee33a45b68803100a4c1c6e38e5702c6357458f958d234e2cd45be8a1b21025b64b498a23241a40c484485a52d7a4c645039509291e3dd484696630afa2a54a5194672296286c84096d92d26288c9069031211238ac405955f1aba2c7c8d385a52db6202477b8805260e371c72b81632d7a281ca84948f1eea4234ac693192cc615f454a94a328ce35ec37684372bc6) (ReplayFast.packedGroup 6 0x57d43fe93071d6e058c92f880720ca407440290af10160b7c58f8b35185e2f6c5b6880303d2375cb418db309761d44af9900d1bee14d42338ccb1a9137de4ca8807215e30bc4059307100e497c70f8e0d2a4e422458f8fe9211a469c53587fd1a522fac50d8eb72a1204e4a478a731b5a5b5aafac15b22c2264ca848e63281e4d9c7679097261653749928b97170a486c67596a525962a52b5ec7cd0fa21bb421b95dea6e716949b9910d2d7939ae98381631d6d48ae3fb92612af5332eae6930cad071ff45be9682abe733f4680912cad0741a475b95432c4a04e49538dad952a3db60b992ca9e774c1c0a08eb6aaf71bb43fb965b2bc21784abd4cf9a15e202c6ae965b20ca33e467985e10c22492a6cbc8092d461454165880aad475a8c40454ed8a2a202a888d0972bce4442b52ca6b2d49478e2628554a3cb386c6ed948ea4db264c70687f524864b4cb62d6931fd2398c8d387f7140a386cb6254859fd254e4a519484ad2b1f641b49028a51320143d485e3251159ae9f49387068a3c7ab61d6c328453aae755966b2d2a202c93691e510093aae4009695101635744038eab2d2a202c8f187f71c5649b440288091b8216941af92611a8a4194a7651e3900e3aacb4a966b0fee202c4008e2b24da2014a3688091b82169410e835f053a09b421b930721b23ef49308fef1a8a419416f8eb723c6365c96e8f3aa3c7548c3fa83f123c63db424286b5053256446d6566bad2a202c7558801042e59ac755969510165a0c1af8808ad072004755829d2d2a202c13682172d06286c6868a6b0ffa30bc5f588071c5616949838809180e49b47de902b21b220145ed87f7140a2db483282df1fde4e2c75b8d29097a497ca918313060e351451187f513264834a9392532be620047c48b351436420492f8217053a09b4a91899314464834a939089164242348488ecf0fea490c75b84370b4a36546818f6d0532094cac89571251e5abc12d8e2912fa44bca1e81d5294643b46648ccb1c0e535491583391cd646bcaf394ad2bea2e3c6fb55f39b2e502cb27910cacd7200c404835f21b137de84c8df69b2f201440090f922563f7c78d91230bbe33046c48d971a2238a48ae94211ffd5a0e2d28e2b1d5610dcb4a880b2d06200410b966b1d565a542d28e2b086e202cb4188011d560a74b4a880b04da2df440387fd2be649245ed88051f12085c59a8d071b1633cc6778c2f086e2c8471585a51012301c7de902b24c61fdc50293752c8e568486c875f0ec6497c83282df1e162a547d493ff16da286cb4595231f3654e43e886bf0d86264ca939253212244f4a8494a31d9e43e4a079503170a42748f4928922463744afb96cb172e54d2b35d0d910055a0e1b28e9ea3d314cc3d291e908c14926936880a9f3738346df89932b9a25f2af9c7fd2d2a202c21b8eab1002201c71585a5260e085caf988051f361f643e886cd0d921b0c4048c071f7a40ac3fb8a0526ea4364401826d053a4924b41826d0d9a1f6421b85a50b0e0764b30966b05324194809938b0fea3db46d7964f19555a0e54a8fa928160b7c9759523287a20047c48b6d16422cd492f89931c1a549c92994a3281e540c5358e1f255a421c70a90911d9e1fd49218eab10060a74b4a8805097a201c69482170ffa10dc7158b7d227a2e146c4909d14365a0c63f4f9b9d565a549838801042e169471584370b36502ca1c81d910160d94b3088091b22395c6638f9b2b4240ac9c590d924c61fdc40194211b820a749248e67261e338ab41c4f509121584b4155f3a4da202ab4ac8070fa65a54b148e3510115a5640390af24da2012755ceab1012202c28a96429d57202443488091d56200410c90d8ad9353acb644df5a1ba59c2698c8051a6237d2965c1d92cc206f2857c5150fa649c26fdce631f0e556a755c8091002201c71585a504323aac6fd87fd29361f646ae95cf271641943fb8dc11a8a53b26fad0f927dd37ee400880904323aac6ae8a0524be200c3fb8dc1180e2df454a8f89166a2db421b8b9f1642201c71585a5260e3adc6fd8d0d274213849628e95061a0c4c1838d45100a2f6c6fa85070a2a144c2bf940b185e43fc857835b2cae4b2c92f8a1b144648346df899513261c04b4a52cba54e07a43fa8701259644f46ab95f2a15f200410c8d5d0fee4e8418684e1140a2df421b8807100a34a450d925f173e2004857899513261c04b4a8e8e9beb3aac4048801043235743fb8dc11c564c1c75b8dfb1a1a16949d08e951a8a37d485a8771061a201427092c5086e201c81487d121624b748869293207a1fd46d99274a16320047558809043235743fb8dc11c562e7c5be8a1b260e3adc6fd85a5086e40a43ec90651d8e30bc3e687d1100e4e8418688051a522f6c74a8d45060e0c4c502925f180e2a547c48b3516da2c845f58a6b216234346fa90b50ee2138496293071d6e286c5118c0716fa2cd45b68803132a264c380964f08da07a48868e5d1cb2375c2fc93631b663694b2b92a7294228bc90b85011d521db464050b1aa1238347f4953929464244a078ecf2a062e14ae1909d235e4c2c6bb94dd14e64c94a478b97191a46acb124dfb900235743fb8809043210dc4038e2b0b4a50e474f8fa90fa21f34165938b0a0e144428988051a8a4ee491a8f3b234a419428084fd1bea17e41df83c3216a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e22875c80b0f6a4f628dacdb72369435e78590d721d53aae40287112ce54e269c48eab100e38ac2d28ce90fb22024b4a8e9f1fa20d84acf4e9f8fb2169474f90291a1a14442898edd255d5a561af94ed2d2933a667488089ef707640e1966102e606f2ad1cef720ca568a674d3891d56201c6748ee71dee3dec4054cd3a60e36cc8005199985e570a695c7fd0a0e34aa763d3571b0934ae2ad8d2b2cb93e6ea6c8fa2ac334c1c6d98dd69a172014896901d1a164ff29c4d38910161454b0c8f9b1c56169440483691d8d4e26b0c8f9b06be2022768d44716e149be511920cac335864403926f1da23e6c40196190a264e24b2787f49da3202c3cf87b50cda1c347685389885e0fac6c68eab0b4a20247de938923321bb4669902f284246c2937cf9b22ce2012a48c7fd0f7a3fdaa70cbdb16fa4ab477893fb212e54b490d94e09ae7340c6b95445966a2db459495e7167a2e14a22909d292154f6a81921b219a521c9fd943d2a79339e5fc8ce728ea0b9466056199d56201cb0c85111dba49bc404946b2816596c6c58f9b0a2a200c7ab880b04da141c3fe8eab0dda10dc4038e2b0b4a4c1c7de82251aba4e2c7f7906505be3c2ca398f412d16448c3808eb7027a335c89e912d1e3614cc80c9230a4df586428a880528ba2022b0cce2b0b4a201c7559619101249bc37684371f36200c11291672716419480e914f100e58649378e2b1d5616944048f9b044a4194adf965b1aba3fbc9c59167086e4c1c73594b11e76525c9278fac9e7729ac2d28eab2c3238ac40388091f3608947f790652b7e596c79d8a0724be387c8b3938b203a1bb49378d5d260e10dca589473255a421c58f91a705be3ef459a8c07215e30bc5be8b6d1006286c8338eb71bfa57dc09c813d1fd242347b68a952946519c767909719ae264ca8496a51652579c5c28a53217a413a8a7c7fd0f7a453c7fb8d892aa23a949ca4cd784da3e7466b91b121c205e4b0a54b1a4de1b34814927302e64b2c09c8e56ab7f184433195beac3320148b38f9b9d56201c71585a5260e10dc37688091f361f64b468d0f0c22502c814966106c2202cb0c92bf0cca581c7588e7129613e6e7558c0710121bb421b8b9f100e16949838f9b1b1a33dc28983eb25ba593c33387fd0fea482cb5181e9100a42bc9378c2f2d9e20246ae87f71c32437473456cf963e419416f82e11c323e7c9c58fef203a5b3c79d930d205e508499096af2be95b3e2d293070fee0ebc25e8e572d9e3f6c6888d889f3738ac2d28eab1f36141c40387bd1b2e20143768cf91f1a3aac4048d97100a38ac2d28f9b0a0e201c67c922b163e2cd4857880b17b6301c3768437173e200c73596bd1e0a08a49418c9b26e6281c92f8e1f100e1ef47c38c2f101634a45be8b6d10062fac98390671d6e37f40ad952722c2503483282e114a638b452e8f211e6a550c6ee8a952d5e076486f960b2aa236b2b5eceab1012201471585a50a0e201c67c922b1cd642bc40593071fde3ef49c591291d6e419416f901d02724b2ca4d8fc71a1a43f426384b52d7a332cabd87f49f1b453c7fb8f8d1e0a3eb4452933720ca201c3de930721f236242fb93171bce49dc2638f191bae36147e3964903c2359c3fa840f28214cde68c93369f5b201437694731b12179c7d6901ca8e73464a394f8d900e1ef42838e2b1fee453c5348eab101220142d28cf92456469c8578c2f101634a45ed8c070dda10dc5cf8beb2716419416f901d1b1234641d59551272a3e348f88edd2a8251b4a778a95140e265450d8dfd24be5424a93923f291e39bc53996d69b5b4c5ca66540d831606446eb557ba72a40368ad91c6ad7b1ef428386ed086e1694aa896bd299a456c8064f9b9f362c7c75588090b4a365c402957b0a223d0c2bf9073281a3b743fe8807215e30bc4058c070dda2e7c9838e6b26e636b411195f49b5b200c75588071b2e2014857880b1f7a55ec28885a51e8615fc839906521fa362c71688091fde0c549c58b351f363b748c687fd17b62db49838eb71b5a056c7a895432cd657cc1a493fcabeb281c92f8b35234e1ff45ed8b7d16da200c50d90671d6e37f40ad8fe92a724584a519467281e3b3c84b930b29ba4c945cb8b8524365a94a848f77132625f47708cca9f373aac2d28d97100a55ec2888f430afe41cc40390af1aba202a85bc1732cc2437a6d6cb1f0ffa201c8578c2f101634a47558c070dda2e7c5be8beb260e39ac75b8fef26e604e40af815b140e37f48b0925f1b5a5212abdceab10121ff44038d97100a42bc6178bdb180e1bb45cf8b7d16da200c9838b3519f22c7cabd8f05045248ac8d38e6b26e6281c92f8e1f216e497c70f91a7100e2014857880b10121ff49418229163e2cd46178bdb180e2e7c5be8b6d100607a41708e191c5a3e6cae695271fd225f4844908d1436419c8348f7722c2398ca0793671d9e425c98594dd264a2e5c5c29503243636acb5296af2c2942de3fa899324865a0470686692a4e3fa4844908d1c32286c75b90672a12056c8b08e63281e4d9c7679097261653749928b97170a540c90d8dab2d4a381c0468a95216e25f2abdc8071d56365c40285a5101233e458f8b350ffa42bc617880b17b6301c21b8b9f16fa2db49838fef1f7a4e2cabd91a71e76281c92f8e1f14363adc8338dfd0272549c7f49089211a) (ReplayFast.packedGroup 6 0x2df4b52952d1dae47ccae68f0a9daf2dac76b8ecf2436461c84b8b85172e294c83b9423242a2dc49518b81172637e4ad19578ad6b19443808ef7259a5ad2989d02f100e55fcb1093c10fee39aca4b86e30bd61ea43f9865126263b5c8a8962b21f2362483282cb05be0b8475591b519964f0c3fa4d199a32344c9e3902b1fad55feb1093c10fee1ff4283902f100e55fc81788070ffa1ef4b1093c10fee141c2f587a90fe64c1cb1586e30ca24c4cb398d151a32345c68993951b3647cc83282cb1e1656fca97938f1ce241242ae951d0ec24e2c72592ccace71ff4b109313260e40bc40387bd2d0a4f043fb85eb0f521fcc87c906505960b84adf931b2ce6588c6c4929b04523e7c8fe90b91c5a45c43fa557f9cfa346468993c10fee17ac3d486e32626419416595bf2a3a4f1e81593c7271539f62f587a9100e4c1c6878e430dc639f2687c7fd2922525c6e381631cad5476a8e8d0f0c755886b1087f70b461d9425e8d452cda55fc8e38803205e201c3f99307251e471c380902f100e42bc617897f2c4228143fb85a30eca12f46a2966d1b7e55fc5cf93071d6e419416595bf203a502c6038e11152a55f46c484051cb20b2c59a8b6d12fe41f49508a6b1fd254e4a5194671d9e53845398a5314b93966ad586692aee39649a987cd0fa21a9c3568ee8a51f1fd4ae681e91dc23e7c83282cb05be3c2cadf901d2556502c9d793211d6e4a3c7c790612c8e55f433384491b1210047d94ee9a21a3bb49dc55aba7fa5a52abec7f70b464694688957d09c23f6c96295aaa5434a840c58dd69c231fdc25e85a32cda502c22187651a8a07647088ee91f4e3614962858b278a46946c45621a38e40bc40390af185e469cabf8b9f16da200c6948beb12fe41f43f99307166a3dec54a962119fa33ec68a93a913560b2c16f82e117b6332c4c9939520d63adca508c072056056c58f962516fa5212b10c7f32afe3dec54a91c7205e201c8578c2f173e200c983962120ca0b2c16f82e119961fd44c98c0720562c7c5be8bdb166a469c5b688071a522fac4bf907d0fe6286c75b8d692bea288c0ad95f70eca5284a42901d1fd254e4a4395432946519ca4e8d011d9e3884b529444ac431fccabf8f7b152a39ac59a91c7205e201c85791a7173e2db44018d2917d625fc83e8e1f0a0e1ef4acf94972a4e588416f82e119961fd422185bb180e40ac58f87f50e020b2c5ed8ef11f0e30bc5be91550cd23dac529833b067229746ee8f5125da43348769619299958869839620a20f168c3b29106aaff1ff4283902f100e42bcabf902f100e1ff43de850710061fcc16f82e11a4e09cc334930d0fea4e54b3e919b1abe3622693c2cb17b640bc40391c720ca56fc17082df234e1ff43de8b350a0e3e1c5348b6d100625fc83e87f3260e349c17082df059641948e3902f100e42bc61787fd0f7a141c5cf880317d61fcc983967d081e466c7b98a1b26ee4ea4b0c815b02be52e4685939501de56d2685c97f20fa469c51194a12a4e39bc3fe85bb17b62cd470f8f8714d2421c2838b6d1a521fcc68594c30eca4e2c6cc8a07180e40ac7cf8d871eee2c7c8b8948f211a264c539909120de556cb644d278fea2654b4891ff2a164c348b8938f29422a546c68e712a4e48fc8248da91cde286c2ad93a91c624a1c848948f1d9e5454a96921b23fa456c68b8d131e462e7c54a8807215e30bc53487fd1a522fac4bf8a072a92485460395c2aaff1fdc2d18765097a51b46a2966d258a55fc69356858ffa141c203855b208d349e3fe87bd1eae4194adf901d21fa3b1c6c492c31a4e36a2791c5a30eca443488351fd9b324c5c8708cd2a8d730bc7ab94dc9d8f4b147635621831606446eb4d0b8ffa59f428385bb1a153ece1f38fb2a38f471c3fe87f3205e201cb1086cd0d9251ac7de90af100609b482f87f5044a4c1c7f7938b05be449c8fe82b3056e3c8c67792d71d6e0c54b354f23900642bc7ab9065203a0a84136930728163c8c13683152cd63ada791c7f71a9e168c25e8f1b1a8a54dc6c2910d2026371c7915621844a58848e387fd0fe6200c11282a1205e201c9838fbd2d0a33bc6798d8b25ae3fbc75b82df1c5d3c8e0ec8fc6aa6f4d4c9ac8d891cca54dcabe4e2f827204f471756859f7a200c8578f5704da417c3fa8443044a4c1c7f790652b7e4074a059685044a09b416f912723fa0adc15983152cd63adab42c7f71a9e168c25e96851a8a3adc6eb8db31dd243f4962935326b2362487c85351e45471e401962ba05e201c3de87f304da417c3fa840f0b76141c11284430e0242bc9ca8f572c561b249c59065203a456ca8c8554ac5740bc40390af1eae1fcc136905f2c564e543fa87010886089415091c70f7a1fd420785bb260e33bc68691c326ee4c8c2dd85072cce1fcc7dd8f7b02b6057c8658f7929854c8e67992d6a38f4e2c136905f272a1fd422187bd081e16ec2839065203a456c2aa91c7098a4b14991502f85a62022b40c6512d01366e2ce85b50aae366a957d49f288e4334a43943d2a91567e83e94a11436288a74fc97f0fe647fc53490ba9a9f1fdc2d18765097a35149c68d651a9d450e3d485eb22921b8c328914322a2440282fc22520bd5a569c68d651a9d536e32894da99d34e2416988089e1f1fdc50291ab1e1d38aeb609388a0371adc80d5389886e)) (q (ReplayFast.packedGroup 6 0x387c529907f211205cc54a8c07173e385c67e8d172c66544c5178a1b22522c7c5118a6b1c2a5624ac28a5d14e65b5c8178e21140a4c344c94e17973e58846ec8179066220243f99283231a5a44773938b1a76201c8328f0b260e34a48778f7b16da48346c58bdb0652405c5f5897f20fa294c83f8173152a301c9568b351c2e58846ec880925064c1c7f794a502823adaa52d6211bb205cc54a897f20fa387c529907f211240ac58f8e1502f205dc40482df0fe64c344c991a7166a4a0c8c696911dce4e2c69d880720ca3c2c9838d2921de3dec5b68bdb202e2fac6038a0719d6529459495852c4e594c59e9369288253ec50d912914d6497270bc7f7140a12f470b8dbf2b0a589c8418a1b22523adca338f7714d64b54767952d2a7a570c380957d242a544ca11948b20ee50f466a89929ef7362c98387a9266217ac7bd912d273a110c25a8db721ea54947a58cdaa1df20249418ee717b605e478590171a762fac4bf907d14a641fc0b98a95180e1fcc4008b2128623e2486c902b21de437401d880316da1fdc5028b9f13260aac6df963b2b0a589c50d912926ce3ddc53596cb1d9e2ca4af395c3293e3d6492e8c8d2cbe45ec90e55378eca4074962953721f95626ac48dbe9bb31ff4b4888092c4246349838eef100e103c38094ef0f7a37646d98dd723ea0edc9ca8d4301e646ec9498e811b0a4c9c6c682291c3147d6b108eef100e4634b4887fd260e1ef42078dd91b66375c0d485bb29de1c0422194c30bee47d481596412cf947d640085e7241a3c148dd944b23ea3434683901b1ec148369c58ee720ca40729ddd3bb2b2946665cf92bf23315a46b10899512fe1fcc83e9691241a549cb478a532b0a589c0b98a95210629740bc87f523fe301c404918d260e5a9c9418d190fee28142d184bd278250ac4018b6d1bd23a949b48b9f1d9e3e0c40487f32c4246343fa968f02f234643fb93c11bea200a7c1c801163e1d945948d452ca634ec4038beb1a5242bc6179065059640745ed92ad225253ec535921c9a3320248f98e18ad4f25fc3f98a1b250d4a0664595f6ad1f5884983968f10024a044bf907d132a1fccb48920d2a4e39bc70f90892c42589c845968f163e4d9c3fa880923e65a9c68c880316da3b3c65d8f83260e201c3fe87bd2d0a42bc6178ef717b6301c4038d2917d62c7c4008b7d28894a063fb85a3097a1d946a2928105a62022940c80710021ff43fb85a3097a59b4a3687650ffa1ef44008809231a5a1483282cb21fa379420692809f073e0c5cf4cbb90120b7c65d4d19ad4e201c4048ef7234e25fc83e89950fe65a4490695271cde387c84496212c4e422cb478b1f26ce20043fe8f8714d21fd48ff8c07231a4c1c3d493c11a321b8c2f594ff140e33ac6178b292ca657fc32891511436343c73e93a921562cd4a3295011fea0cc45b9905f29bd3fd658f95011eb253e2b53c2d310115a3e404897f20fa26543f99691241a549c7378e1f21125884b13908b0ffa3e1c53487f523fe301c86e90d920565744ae7929916da28145ed8b9f14a6386ca15907729d64da476790e1152a508c595968f2d82201c5f58d29215e30bc90a95c2a1c320240be8f0a9f7352447dc8da8a7d3200c9c393e921c2021c1489014a9bb2fac5ed8b6d28ce579c7678b85213a4c2ca6e9445264a3404b534fcf8dd63f3a91cd239297942ae5299074aaeb10041f39574ac972e045c291d7213a592c8558b931fea458278ed5271e3a589a8b2d325185e4592b10d62110024c4c86cc80904324362950d48f14363882989d62110024c4cb19c809205608643fb85a3097a4e2c6a2502f92fe286c7bb5671991a52e292ec97f1eee1fcca45925ca62758849898809100620043f990af2ce22df498990af2c4240bc3fb88091006200410c96332cfa4f245f58443185e2f6cae88f89166a301c4bf8a051b7e34a43f982ab16da2c8483e930705be286c7bb92a104da09ccb378b9f2d2e362c01d8a9529a2521428385bb28da512a950c8091d6e200416f906504323fbc40193c92c66574425e85a31a521fcc155943112fe41f495088091d6e200410c8fef06260c1c16f8803279258cc5ed8b6d0fe650c459a8f8921223b3cae8897f20fa43bc89395911e1631f415982b727be595c7f4909728d62a547b681c1230a5604a6452a1973e4a847f18a952d5e0764b4b91c1198e02149d98ca12726361ab38c7f5132a4374b38902f2c4220043f98c2f16da50c459a8f8921223b3c50293131a5253d45b688011f122c8459a87f312fe41f46df952723fe386c7ba87fd1f0e29a4718940f2a06200c9888b9f2c662f6c6038beb2b86286c74f91aea543141c95093fd1a6151ae4008f89166a301c4048b6d1642528ca079503170a2e5c850946b1bf22e4c5c08b712d9646bab3ec8090fee12f42d187fd2cfa141c2dd87bd081e51b487c94c3194a49848328d651fa614d42ef935921864ec2817d62120562002a6fcb9f29bd512e962840f0f7a4a4c6af8ec722b6512a988c26d26214c4eb608806ac435884404557fa7be517aab0d25b23ae4c94ab05621ac4255fc7bdd3c10fee34662f586e31a3155fe3f9957f2c424f043fb8f7b152a25fc5038dbf20fa4c4ca9c8fe92946519c53591a7166a1b8c2f587a9205e201c7c28651215e454461790f92d6a1fd44ca954f23fe) (ReplayFast.packedGroup 6 0x17c05a8eb71f5246946e38d8920264b1487854b590121f4c40582cb0fee1d9425e90651bca0b4c17082df0fb2168c839962112fe34747ea8a0524be264c706952724a659b49f8940b1a5229ac3fe8701100630bc4468c071e16439c7168d8d2b5643f49b193191fda2df46c49513080a34b47808e1b2d8a50442be8a7321161cdc54a8d771fa652d4a6e5677a8d21f4c3ec87f710124f0440190e30ffa4ddc9f88d5b0e02202c2d184bd2cda1d940308ee12b9a3e7cb3b84e11dce443475b920d258a41949a991a12af959de3fb88092782200c3e9880b21c61ff4ae68ee11f3e0184a348765097a168c7ea8f8f2ced4dde405880905a6201a871cd5b0fee20243e9880b111a51a42d184bd2cda1d9428396370b76103c03090e30f7a51b49bb91a12895438e40487d310160b4c4034d5b8fee20249e08b6d10061f4c617880b0fb2301c502925f28d21d9425e85a3173e1fd44ca80611c1a356c3fe8ee103d257347cf8b7d21c634a4763858b28663b9c75b8cc7152a2fac16f8df51e162f6c8d092ab163e325c9d795f71b562cd4a424ec7a8d21fdc2d184bd10121f4c40593c110061fd46ad87fd2b9a3b847cf80610eca3f547c79676a1c7201c65b90e29ab71fd403088090fb21f4444694690fee168c25e966d0eca3f3c2838d5b28da4fc47638d851b1a4b0c2068e9f0af24cf477081e91d6e4f7c7cf91a128be3b9c906906520c255f274fd4690fee168c25e966d1ab651b49f88d851b1a1fd403088090fa6202c3b28fd51f1e3a7c7708f9f2ced3a7e6ad8b35140a497c4ca8e0d2a4e1fd48ff87f70b4651a4839897f1c363dd43b284bd1a3a3f54b36946d27e222349628d290a0e3e1c70f908910124f045b68a1b0fa61f645348e9f287e457c3e993caa2bf3544845946717d63b3c8af87f710124f0440187d3185e202c3ec8c07140a2e7c3128f472b9e086476d8bdb24fa570c8d9966ea2bf2c7c5948b3d16da497c4ca8e0d2a4e1fd48ff8e1b1eea387c844943f2116519c76787bd185e301c5cf8ec71b0a10346d493a91de2527c84c8b71170e475c992906322be496c5c98b7d170155f6abe8d88a67b1ef4283806110121fdc3b284bd0b4636a4823920f267a157429a8db324f6468487c8d890bee179c9068de30e5e3c1410c926b1ada1ce47768d9ea3431fdc1d69156acef563c785566facde48526adc8090fa6202c1698806a1c7573487153cbad82202a88ec7f7075a4472b37c7f523fe26545299074a8d351a440450e3a1c6201a86ec7f51fd71c04a525469a8d23fac1698806a8d3202c28a9642ac6f1fd438094a52c6e33a66748dd89fd73fac85782d310153fae40090af101635747f5554186c255027f5cfeb17d642bc4058869180e1fdca34946d0f7a141c7c38061100243749e088030556281492f84bd0b4608648578c2f10164e2cb20966f20ca0b7c6fa8f0b17b629a4b428d8d010a4bc43a790f91a9a4f2c271910d14364b149498a23132a5284a849527291e356ca1f9677152a07849738dc50af6468499d567796da2c84400967726ce3b3c6948b9f2a2a2ca4af394a72b854bc69788fdca8d342bc40587f72782200c3fe8df510013fae3fb90af10161fd43808feb2c6e353ca524feba15e202c4348a051326286ca848feb0ffa38343fa84430e021fdc9e08803097a168c4008219215e202c6948b9f1a9e57449c582df28d23f8c54a96af02e615ec7b24fe38fee4f044008b212cee281492f8fe2a8d3200440595d1140a264c50d95090ffa38343fa88030556497c3fb8219164259dca3494191fb258ec7f18a952d5e5a5c13995969fd71fdc9e08801164259dc50289931c1a497c3fe87f508861c0440190af101634a45cf87d91a9e574416f8fe3152a5abc0b9857d1ecb5a5c7b28faeab2f4704acb8fea9fc7202cae78b7d1fc552963fa84431b914c366928fdaa05f0b2c112880b20ca3b9c28a879f0fb23f2aa1fc7fd14d23e1ca1f56d7869236927bdc7f307563deaa88c4b52a2158ce87c8fd2a3ab016c8ea4d17991a522a6d1c30b06820abc6d14dcd89c6373270bd3892c4154de840908914a636f2adfc7f523fe2654943956ea21720143b284bd0b46463428885131ed63b7478d939d0bc2502c886910b25ae0e9c73584f2ac6f141c2dd96369f9f1f347e753e7862a4f9aad8c805100217ac3d4938b241a4604ad850e58a0e16ec8724d4f9c56588286bce0d291e286ca844c99a7ba32626c1c8050eca138427191faa3cb18a489f5589a0fa288cac48e2123ca360a6cfcd9f22ed405e02f8f0aab27564c71453bba3564f2c9dd4d738fe610a46808d729c27384ca7c5239935612944d456d194d21ff490a949f2da2552468092389ef712948f54c8fa1de519285dd0bb1c0d41268ad9048a4a32a049288a7e992332446478daaa1df33ec67e93a89a0b340c68293a8990f321c6448daaa1774f2c85d55d990161c34aec5691900e43cc40556219bb2202c3cf85150fa61994afd56c3ad862caa6ecc8091bb25884941817702f25a448c687f3260e34ec773938b100e4194198832905be3c2c6948d8b21de3dec401901721ae0a848938d4f0fee400c44885a31f1e3514adf953719ea4ec280bc7f32c42463440496911bb24a0c773938b1a76201c0bc817720ca3c2c9838d2921de3dec9068bdb05be405c5f5897f20fa))) (q (q (ReplayFast.packedGroup 6 0x4e9c7a185bd132a281c6fe87112d7e5a4c86b952717b63dd4a1f9515281e2ca4aa68b3d293e384cae28b7116da1ea42f586511c4a54bc7b3559f966a55fc03087fd2aba1ef4b42850729224ea4b1b954b21222a54a748beb2bba357458f8c07215e30bca3491ff14d2286c8d38b9f12fe41f4acf95271cde528ca07954d25423e149c293c1132a281caa492c7165648547fa946521322dcc5c391d7264a418c909925b17262df45c052a1aafe01843fe955d0f7a5a14283949127522cd4b1b954b212257746ae8b1f152a25fc83e91a72b3e549c73794a3281e5534a748beb180e42bc6178f8714d2286c5cf8b6d2a064a84207911921c6281c0af815b1eee4584529963f2132522ca11921528ca2dc47048b872ac14a86abf80610ffa55743de96850a0e52449d48b352bba357458f8a9512fe41f48d3959f2a4e39bca51940f16da540cb1b954b21225534a748beb180e42bc61791ff1f0e29a450d8b9f132a4a1c95095152d862cf4a4f8b71170e475c84e932520c6484c92d8e0928ca508c529948aaa1747cca8554e98ffa0b4caee54918ffa525ca4881631b8e3c42aaec7fd2bba0b4c40353a78a0e4b749d3955ca233110c2dd9118aa170d84870950aac6f51a43e987d910162024b1b93f129d21fd43808ef71ab6194437190db27864b349c5956c9ab71f4c405880928d255fc50d8d5b140e353cb1b8d2921ba53a43ec90b7152a1fd438094a51bfa469c4c995092d4a497c7f4948f253e54e49b48d691aba2c7c59496532bfe0b4c5f58ef717b6301c4468b9f16da579c8cc8d23185e33f4afb949316fa2e12691cb35167a527c5a58d052a86348c6e39068a9d355fc3ec87d31016437485b8a952c6e356c503925f1bfa20246038c2f28d22e7c0f494e91aba3bdc6b480611dc241a458f8bdb22c2419416f8ccb10062dac3d485eb0ca21b8c8a8931b166a4ea45be92a6a9d343740f4957f0fb21f4c40590b7152a58dc6948d5b140e497c6fe95271012301c6178a1b2102469ca348b9f1f0e357477b8d6926fa3b848348f11163e2f6c5f5916102c6525caa182df19962dac793897f166a3ddca4794e8a1bb353c3fe90dd0fa6202c40482e12cda2facabf880914361f643e9880b185e356c6fe96370ffa1ef4030968523e64204503925f2a4e42247378d5d163e423477b850728d24fc46948b9f25563c14309938b166a0b7c78595411b1a2a5476e956d294651bc5b69367281e15e476794912752570a955d66d17d655fc4048a1b0fa21f643e9880b185e356c6fe96370ffa1ef4030968523e64204503925f2a4e42247378d5d163e423477b85071a5251a47e78b9f20ca0b7c785954125563d2454a949129464ea49b38b35281e5534ae187a90bd6194437195b12a5e4b34b4090610dfa45dcae38ec91ce21a1c6d9945f1d42500493d81ed021604249f3816302c2366c9328da11c91570e40482df255647cc78580611dee2f6c6ae8b1f180e200c5b68e2d010a540cae1949f167a2ca465d900b16fa39c45c290e32926057c0ad91609e93029c6c6957f111a353cb1b87fd0f7a0184b42946927e2371c2bc85bb1e923c44663946f02c64e7c6c294971b32451ab36c8090fa60b4c4055147a28e3622b1bc8090fa6202c16988069a9f1f4c40587d919d1356eabf88090fa6202c3ec888d28d2168c6ad93f11a9e58bca0596372cda58dca348d5b27e22234abf88090fa6202c3ec8d4f2c5e502c3b284bd0b46371c2bc93c11dee200c9f3931902c605840ae8141027604fc9c191071fde0eb483282e11f3e4a0c04282732b560d141a48327270e480480a8ce520114c664048f691cae3c446d9805f0fea4c6488d8d8d1e1559b685b8fc7221a36341708f0b1f3e017c7f781411d6d58dea348d5b27e22234abf88090fa6202c3ec8d4f2c5e1ff4b1b946d1b0a36348f98f0a9ab720243e9880b05a6201aa30d06128c155fea34957f0fee20246ad94690b4612f4b3687651f9e59dc85793f128164d5c3fe92731fda356c3fb85a328d212f4b36967727e2502c9ab87fd24e620249e0880300c257347708f9f208a13847d392c525363e64830945f011e49e2822c7f710124f0440193570ffa57342d19469097a1d947ea8f8f2b1e3c2a7f6c7f50e02110cabb8fa70cce138498c8fed0e22404c89290451a3a36cc98385c11ed23d5c2809695203a1e946c491d1080a3eaaabfc80b2bba42bc95f87fd100e4df43fa5357a8d21fdc2d184bd2cda59dc9f888091ab658dca3680611f4e4b1494d8f9920c24d5c0f4957ea6af356ca3487f70b4612f4b36967728da2024b1b93f11b0a4b1494d8f990dfe1bf4a059357081a4b0c03087bd0eca3f3c6d490470aae14d476090e3234236242f390650e5d438e8008e571b66371c907567790120b4c403558f80c208a4ac74d5b8fa6202c3ec888d0fee51a46ad870126ee4fc4b3b90e30af244346a793b6a1c7281450d967713265424a3487f70b4612f4b3687d310124f0487187fd26ee4fc4a0595371ab6202c4468765173e3f5468e8f8f20ca0b8416982cb1bca52d43e987d90fee20249e087fd26ee1d9425e8de50b4641ccb10897f1a3a281492f89931c1a549c929966d27e2502c6948a6b0e0230bc4468c0704323e7c58f8d8d211a43f47f68b7d1b12544c7808e1b2d8a15f45398a951aee5372a5ad4b52642) (ReplayFast.packedGroup 6 0xb8413691270e020a6422190af05660adca18916b27ce3c2c873966b238231f47388fab1f5e371c7b493bf031a36647be93fd271657cc78b9397190950c6aee87f5219e200c150945d044a09b422182df05c2449c38093911c5641946ec87f70b4612f4a188fcf27e21d94b178de52816353402f90031f1e3f6c9d88eb71a22199c9a9905e9a9b1fdc3fa8f0b1a9a36342e087d1224935363fb84bd0b460b7c40190650fea3c2c8738d8d010a31f488692f11ce235343a5874d23a150c6aee89932d261fd416f90cf05c2449c40182a104da1c049c88e2b28ba52945028e0d1fd21fdc25e85a3215e30bc5be844305a62db48328dd9100250c47c495671e16439c6c68085238231f47388fab1f5e286c2e085b72a122cd48488ecf200e2c841128bdb23be1d7c3b192672b42301cae09595152a425c73196a52bce46bc5b89516a00f4bc43a787511e2e4e5c8038f8f1fb64ec4690866321f234b476a557fa15e202a82fd1a11b1147468e88faaa8bb4e44857945ca723201c16993912c855776aee905f219e55fcb088dd903d202b416f82e11c8e3c2c0488df1044a0ae403095af2a4555feaee93c10fed417e40586550a2a1ea43e995faabbb433c40195dd100e417c857880aa0bf09b482f4cb787e23802aeec803219e3764aee826f196e4cfaaeec80320be433a6ecd0cf0ffa37641af95dc9bb337643fe957f268640bc3fa82d31c2e3faa817d57f219e4f043fb943b205e08943fe8dd926861ea415c80611d4a5a143fe957f1bb234ec9a15685900e1ef4b42933110021b8cad8929127164e748c084b51e0e40dc7eb83a11c7244ec1f78edca6634cc41709298a687202c3dc9342aaff1ff486788031d4a1fd4abf87fd1dde5772abfce171fd53a961128ea52bb93766867836b0ffa1b0caee86bf0d921b346ec957f1c5652941128ea5100654ec86c95a32b6155fe3fe95dd05a6201a6ecd0cf0ffa5774361836b1002559c7de9299294a38ae7158dd8a19f202486789932d2655fc8d38a1b14465284a9394692c6e1fd49c28b6d2aee199c33192bf185e202c2218dfd173e42dc6b48a952a1634a4ad98dc7287244346038d5d140e58f458f9509291e3dd4a5193671d9e47cc3098edd2d7e502c87f8b3517b6503c1698beb1fe245ec6cc8c912a0657145b8949f167a2ca4abd96a4a3e751a4b1b90cf0fea4e145b6957f1bfa4afc40590b72aee198c33384432b66371ca1c910d2c7a357458f8a9513265a4c8d38a1b14465284a938a072a12523c7ba94a326ce3b3c603950b1a5235a46178b9f2d1a47cc86787f528d24afc169880aa3e72fac7f8916123e649747358f1923853fc64c99693234e286c51194a12a4e281ca84948f1eea528c3fa84430e02056c7f88eb717b64c1c7c094a50d065a945be8b8f222156cea858d292afe37f4a3490cf0fea4afc40590b7152a35a44c99693234e286c51194a12a4e58dc9c28b6d2aee199c3318c2f08862e7cad98b352b9a2fac67486131dba5afca0590ff2be2301c6ae8bdb140e58f458f9509291e3dd4a519467281e3b3c8bd8d991922540cae28b71293e2cf459496a5272a16ec806517b952a5a4c51194a12a4e5424a478f752946503c5ed8d2922f6361c6ca96332a0657145b8949f167a2ca4b529557258d58ce5a590ef0c361864b194ce9a19e1fd42219637193651a4b46897f2b9a2fac59a957f1bfa35a4ad991612a164afc40590b7152a286c84089932d26469c51194a12a4e42249c28b6d2aee199c3348663185e2e7c6038d5d163e38548f993071cd633a4b0c8e5723863fa4a519467281e3b3c9f48c912a06475c5b8949f167a2ca4b528f77140e57c41d38f22a7d3202c1ab835b21a225fc8b090b7152a200c6178443234e45ec6c393e91c42021c144925d252e3abc503832522164a528e1c7f508861c0428387bd272a103c2dd949723863e94a6651f3a2c22a543fa84430e02264ca5291f3140e542492e51f3ac5e57c2ae6d469219e1fd495f82d3101549765b690812d26288ca50952721122c7c70a948f1eea528c9b38ecf14d65a94af38b2923ae2dc4a808a5324b9542ea3490cf0fea4afc40582d3100d42de1b090b6a19f20246fe81e923fe58dc50d90812afe469ca348b9f219e55fc6fe950b215e202cae691f31e15433e4018b6b22123c9c3d485eb0ca21b8c7c2938512fe433c59a8995250e41f49be806120d23b849e0906b16fa510ca478807140e549c7ba906d215e4fc478a90891bf630bca0a908b28ce58fc7678d51212e2e145cb932520c64d7430990ff22fa301cb5f910528f63bea9aecc9b0db64d7483096891f3e51828ebd09923ad4a5694a9568a3af2e1c8eb932520c6539c909550b9bfa4df44034dfdac6e55fca3487fd2bba37f4a8588089bfb1fd438092bf2aee4e14a528c2f16da33a440489932d26198c3fe85070fea110c33385bb224a37f4a938e6f1f0e286c8408a69210e469c5039509291e50fc845840f1f021c04a5290e5173e0d8454a91c32a2a301c6ae8d4326d2201c76791b916fa2c7c5038a690ffa2a54a678f6f2a2a25fc78c8b292bce3b24b25855916e252e4a94550baafe1ff4aee950b29d22fac3fe95dd2afe357458f8c0700c255743de96850a0e52449d490af185e34a459a9637234e51a47e78b9f152a552c848959f086e4b74972949b299e)) (q (ReplayFast.packedGroup 6 0x202c286934ca7eb202c33293f4a69b202c33287b92699591640587b92c895ab638696aca7b3202c3dc93d89a2f40c492956458caa3efa887c7fd16922d2c8778d05221e191476594c2ad5b1e8428687b72d59450e83c9668a9fb4264a4f930b214a2dc485694fd228542f65c68b8f25ea0a3c3559595217948565029509242a591468b9422a10f2dc49928b81210d4fb63ff816f27d94b469858b71214a527c8568c8721de3a9cafb92d0a2873a9c9929142a14f42b485351bda6c646f285ed63121794f9640483071fdd373e6e78dbeab53433c3ff95a902e64f944045593833e564aad4d5a91002357486787ff1cb60d844044e5b8fee396c3fe87bd2b1e103c86787ff2b522004b1691690ca234f44049641100a12f410c8fef21c241949e7873728a956a686787ff2b5205cc9f28808ab5345a472d958f219e1ffc3fe840f0f7a56a4404966506c252a4702945526c2131c90490b8ab53396c8b487f72b520b2c40451699cb6563c86787ff10061c04404836122d21ff420787bd252650c472d90cf101245a43fe87bd2b1e103c3ff8361100619a4a5b833128aa3e2c8b68e4ea86350c440295d1219e1ffc40483612cca381405a80b11e1557463fb95d10fee563c72d90cf0ffe20248b487fd25261ef42078361286220143b284bd2d3210fc2208d6323ee43fc9af84c729ca4074a2a915b02fa06948d090171cad5a66a1888052d321fdcac78e5b219e20248b487fd25261ef42078765097a4d6c87d84410d8e1af46b191f728c634f46af935f098e53946d4919122b60eb47ed86cb1a4a3ce287dc7f726b612f43b2958f1cb6433c3ff880922d21ff494987bd081e0d8438090fb257a51546e381e1098a131ca8c91ed0cce1adc96294e31ec634247ea85e7298636242978fb50e6e1cec7ee56998fee12f43b2958f1cb6433c3ff880922d21ff494987bd081e0d8438090fb257a51546e381e1098e546433392c529c6362c6848fd52d3202c479e55d1897a4984400962d2ba20aac83282df1e16438478695d5010a51547c596991e52131c8f7873721f247dc7da5665901205ec0be82df2cc943ee3fb84bd0eca396c867880922d21ff43de958f081e1ffc1b0918d02f605f47cf906505be3c2c9068f0d00be438c87d87f7097a1d943fe90cf0ffe07848ce92e71fe543ee87d93512b1a3fce9af8ff2a863396c867880922d21ff43de958f081e1ffc1b08ee70452088ca188dc50cca4af4a2a8dc703c2393e2638e4ea6b7563c72d90cf0ffe20248b487fd25261ef420783610e0258b4ae882df1e164384aea8f0d1b1a51547c58d4b098e4d6c8fb94e2a1f71ff4207870121f5358e3fe936123ee4d44263920ea9531ffc1b294a8a4e34eac93852938cc64a4a87dd1ed100a1ff43de840f21f6530c87c85f71fa6358ca0854b7ab1e1ff420790cf0ffe20f405593610e02396c33482712a32371ca5b4e4f8ffa103c380929323ee54663fe87bd2a32483a765c5b90b8a205ab0fd61f1c8558e65c692f52c71396e69d8806ad43522cb50956ea2d31ffc0b993e4a3df47bc8b48fda99bf2e3466f8b8ea24f50a46949126ab1f563c72d90cf0fea3b2c3fb87ff03c202ac4048e4f06c245b40be82cb05be56a4b4b8800ab1f3bbc4034e5b9012433c3ff83610fea02ac8b681e11cb6438419483312b1e481406a80d101b2410c80a930127ee337465e4d1f9a3e4c329adc76526b651bc1d3961aa9db53b47fe55a5a5ba5692a76c287051a2052b22d215293e508c78795429fe746847f94c8f991e4312893d0a5224d50d65f6880717fe30045fc8bfb23522fbc17c9434a19f433c40288092c8a0b2ca764c89991258926eccb7d1bb1429e8538ea69b9f376c6e74d93ad223a9ab2bd6571b2651f2831d1731d9e4c9484c942920c64a94893516bad223872a18c2cb101541ae7068ddb20d558e6af38b2921362cf498590a528763874b488f5d17fe50a49929173210e2e3c5c086b12c71459684b917326164592893d43b17fe449c70e5143a852450a893cf5d2d214b4696890789c5741e470e4ee39dc642a49528ead17d53bee5ef8efaa8fb2e345c7916105260a2ca3e4dd9a1362e049859087214a4c9485694291d4e450e5ff90a6a1b74c2c99290a5285242b45ff8e1d214f3d7483c518ba316429aaeed18b17e54a9695290a69df74a945f9545d970e2e6284dcb852135421e5c28b989c3f387c8435081a102421a844ce1f211142b661690aca0f730b483d5079985a41e2a1dcc2f21594bc6617907aad2330bc83c4d319a621feaab1d5632d21404e28890129e533ca4978524ba49636127fdd3631ff5438e75b90e2a7c738349f156cbad961feab22c2cb2c89581e2189606a5af33bc96b4da386b2368a6e6c4331b99495e92b87f29f8f3f1c3ff520584524812880c2c9101150ae70d942aa307146c8c1562f889658ba70dcdbf1c3552869dd92c69f731ff43de8fb8a19f433c404506ba0d652828a4d149220155fe7679098a72343bca4f508f9de213d484750cfa19e4e441b5835f101614543cf90651f954e469c8957f20ca433c9e087f728761ea4112945d27163bec25a95dd0fea436c8a193c120561fda8a1cedd228551769c893c10fee40ac400557f85960b2440588070a2a472a9c8d3912afe517486782252722200c15090652bba1fd46ec8e2b05be) (q (ReplayFast.packedGroup 6 0x2c7c3ff8a9527123854b178a071eee523c7ba94a326ce503c7678d3d1ad21fe43ff85a52ba61844309940b24e641a48b093771a524f245f58c07173e2db4a6787f51e22058ca4b95432a062df48b24d3dad4a579c5be8d3ca27f1fdc50285af075e12f43b28f771d2e4ec4a28920d20ca0b7c54b8e932cfe3ec470a87f5132658cca47924321223dd49638ecf2946579c96fcb7d1a79479e71693fca51721a440454e59a522012ae9c6ed2d1a326c3ff936506c246fa898c80122621fca6c7cd8f0ff220243ff83610fe6200490786ed2ba63c14a72920f2ba63c143f988010dda10ac64d54e58fea45b49b28c9aaba720243fc8d8f0ffe0d847de82df2ba61fec40088091b1e1ffc1b08eef100e48343fe87f3241e10acade915b08561ff437692dd19361ef420794e51db9363e3fe87f31002483c40487fb1b1e21a4283866525ba1ee49458cef23ce20128eec7f30dda363474b8f0b00ba4772a77d2dd1e85363e3fe87fb0a0e1fcc9078a6912fa41f47c38e1f173e20245b68b1f10021fe450d8dcf25ba5a34a93969f180e3d0c782908d1b1e21a47f7928b1a764e2c4028bdb100e0b7caf094ef28da469c3fa8995140e3ddca47943f26ce3b3cb688a9503c2531409c8f10ada32cd458f880112fa1fcca8a8b292bce2cf49e796d128b34c2c5b891271b4f388c9924f6b86720d147b5520fa41e2024112835f0ff620043f987f91b4e51646d388090ff2483c112835f0ff620043f992df1f7a3a8c777938b20ca0b7c4039531203a35cc376913f2c0551663fa945900c21bb42d284370a2a5984814937d1f8656344038e352b5a40d481c9167271635fc4028def2bbd369e40487f9241e369c40488031eae2014907835f04da416440387f9044a1fec40087f325be3ef48f18f952b424e2c83282df2a624c7c6b992cb0dda44fc89690f927fa3f4c1a285e11d32396c78451e38ff220241af8c070fe6483c96f8b1f12fa41f450d8dcf2a4e42248f18fe9211a29ac92188031eae2f6c402826d20b2201c1128b6d0ff620043ff8a951ae64e24a51936727164834767906516fa56f49f892ad225a43e49fe936322d2264c7a6967914e658bc9fd87f7140e2ca4af38d69234e53549e795f71b95369e3fa81e91dc20b7c7ce8da69d331fcc3fb965b07d63a62b17c7f30dda1ffc2d283af2c5e3a5caf851698ff207a403095ad22d1421e50d8f4d13262c7c4be907d0ff2373ca9390891fd24234a5193671d9e29ac3f99243100e34a45f590870ff22c7c8d396a52bce2cd469e50878fee2814ac48fb129aa2ca484352dfa6ca10a48df51e3a41e20241af9059100e1fe411287fb10021fcc7de920d05be54c421b85071ae616ec376913f1b121ef4207915b23c5483e4048803241e20043fd92df1a9544c61d5914d22624d0296fc7f50ffa09b41af87f30ff251642d2843725be334c97792e122ce0cbc3fb880527fa12f46c14cd38ff21fd406281e11b4d483e40487fb100208941af8d3b22ce3ef49c592e1100e419480e920e9a9720247ab88050ffa08941af87fb10021fcc6a588090ff64b844004d4b8fee59643fc8d3b1f7a201c832920d241e1fd4a2c84e32b4e3ee696e961aa41f1ff43de82df0fe61fdc1d785af06be533c207931f0dda3e2c90784c51d7d4b861af8eef100e1ff411287f30ff23ef47f7920d05be4b843fc87fd100e1ef4a67840f263e3e2c9078db3098a403c7dc8d4b0272334c38091d2a5c31fd415c945900c23e7437685a5086e141c6f08dc703c240a27dcc4372712513274bc7f307d63a5aa63d173298e41dab2cd6590fed37863fa87fd0a0e37847dc92e11ef63622984d30917b5582686396089c47388ca2e53cf96fa426a647d533191e54aa74dd1732a663a6a6e5d1731b95400680087f89b974284a808dcaa433503cb1c9367243134f6b1c93ad22c958e658f88012bce58e48b24dcb96e2372c893500182be01648005087aca63e5a7fac7f30fea490c4c9897d14ba41ac3fc4eb9a0ca3ae27cbc8071a522fac7cb8ff5213645949858f85210e449a74dd0a1224d421e5b69086acc31fd4b3081db1b4d430650287f7163e20048609465191a46acaa151bd8192032c7854e938ffe36e47495063abce2df48314e7b9cf646f474d51b792fa264c7a6956e9e1f28144be87f31e1e46da8b4cde71bad57269a58c832325563e1648808a5671fcc21592b3102d4e469a59640a57f10ac95f92bb0ffe4d2c77152b1a2ce3b9c78292b09d333a643f94e139c264e44ac7534ba6965722771d2331dce22d491ccf05285d464e8c98808a903383452e897d0fe629cc9fd948124a246da751c2cb10114a2e773916725154d1632a93449eff41fc844509996e24262677ccf119de10d47bf4cf599ea148c75151939f3e3b9aaeec4352bb9396e159829b053142665c090989c27384c84d90db1cb6464c8b955dd88623942a82d50522c95436062950c9bbf25f43f987f51326377a7a6c97d1e9a1fca90cd54d2bfe3e2490c5127900e2fac8935099a64a2f7484c8ecd214257726efd2431bbd531ea6392392bed50d65ff8d2928693d7695290a91a522fb28dbcf4520ed35262428d48a6133ab49844c8f991e57daaeecbdd100a2f7caee91b71eba41e47719668ab1f426c5b68e5b21b62dc48b9949f190e57da72dcb7d21362e04a2e90daa69b) (ReplayFast.packedGroup 6 0x101c3fa8061208d51be3f987fd25ba141c40086ed100a22343e887cd2bbe16948988d1b1dba12d4a3784c7271a15e429a8ec8aaa70b4c404501da03a0b2c404504d8fe633ec681904ca03b3d5c93887d3203935ae6b98d6aa03b40747ab8801100a1fcc3fd8f2704da49c49718809044a10dcaa99059100e3dac2d287f91dc207a4b6b920d1e224e2c16f88010fe61bb4a9186cd2bda4f6c8a6501d9eae1fec938880920b2089440087f325c64e2c3fa8d73086e201c832901d2b7a3622aefd5df0fe5554e7ab87fb100a202493887f9044a4b8c40087f3086e3bbcaa987f505721bb440385a51f7a018490682df1f3a37843668dc7226234ac6c45553900e1ff43de82250a0e1fcc2d285bb241a1bb4aa994c29eaf1fec4008f5720ba202477b96b105a6201a82ecef720ba49c497188091eae1e143c387fb100240ec3fc87f30ffe514491e91bf03b24d7caf287f52a8e030478555e58fe61bb44028ebd285e56f48978f051dba36249c585e7286d40ee82e927125c61fe43ff903b237d41769388f570fe641743c495e52806201275dc7f7100a4e343b28ebaabcb57943fe51539d2e3b728a6cd2f229a362282ed27120ba202497187ff22a645b43fc5153818202f4785505d90021fd43fd92711eae41748a992e30ffe3b8c3f951538fe63c143fa87810f121df49718eef22a6201c9069603085656f282ec7f50fe649c47ab87ff20ba20049718ee2a0bb1fcc40092711eae1e1c3fa942f100a1fcc3fd927125c63d5c3be87890f021fd43ff880922a61e1c3fe905d0f0a20047778225100e414481d86ed1f164e2c6b094c11cc1454e3fe91531b8e3eda6b0c8010fe645346c490f90bce358497595110e5d35261f88d489eaf20247ab87fb0fe6200437693390fee16bc81688090ffe49c497187f91dbe514495c967f2792350406080bd1e15350640087f520ca1fcc24588050fee16bc25e8765223a201c87c83af1fb61bb488f901d0f4a1e9c75f8d4109ee40cc6bc92b2a05b202416588090ffe49c497187f9205a45b406080bd1e1540b640482d326721fdc4028a97163e25f483e8a051b7e549c8448e150ff639bca51936710021fd48168b6d1d9e1fcc50d8f7713264f8ca8a95e7279e2ca421586ed0b5e1ff4207870124860ebc74b92712cb2301c5ed8a690ffe4b8c40387bd27e2538c7c5903b173e4c2c89393251c462dc49578b3516794ce63fc880926721ffc93892e322da030405e8f0aa673500c3fc88010ff649c440487f526724b8c40287f32792301c54b8b1f12fa41f44c9924320d6549c8448e150ffe294cac294a326ce46fc8d38b7d17b610acade903b173e3fd44038d2917d61fcc3fa924313262c7c400897d143635a47a695f71f362ca4b2995ff1f2e459483891c92bcd4e6640287a9273140ee06580c920754ce65be87f50e022f6c40287f30856490c4c987ff10122a5c93892e30ff62c7c4be907d0ffa29a47c3840f1c3e385499c87f91436469c8358f4d266a549ca478e6f2a2a528c59493672ca657fc1698c071f2e2e7c3649519237a3e2a99cc80905a6201a9ccc8050ca217ac9cc9338a8b34f3ca2c53359e9a3e1c3f987f52486264c54b897d2846294cab751c9a3922db264dc8070f7a20042f393171e82131cb5d51c9a05a281aa5fc7fd0a1a1edca5f91c89d372f6c74d8804a4e3500c4009271100a1fec3d48c9b2a1e1fcc2d286f307ee3bbc40384371a3619449f8933528161a7c7e24c9b8ffe326c938941729ae0d8440454d78ffe1fcc9a787f503b6535caa380c11e162022a0bcc9b0fe6200493886f30ff60fdca0b87f50ca210acade94031dde201440387a90bd65b3499a4c9b8ffa1fec64d92712d5a500c40256adad5a3bbc4034c9b9936500c4024c9b8ffa1fcc40092710de61fec1fb87a91012194499a869f19360d7c1b087ff0b4a10dca778d1b096a382a64dc7fb24e21fcc40086f307ee194499a85eb0ffa202464d92710ca220042f587f30ff61ea4a908809226a3d5c40085eb0f521bcc36795d3228241948a45135a26a4b843fb4c9ba69e1fd464d9365086e45b43fc4c9b993648a498192fd0c223bbc342868728c6201c6d48e432716547aae9c22506be4e2a938c80924e22024ae98d8f1002483c77a87faa4e30b2c40251838fe61bb48c184851dba47ac25a86230c3e4daa77ac8690fe61fe477a9365086e46fa77ac7f30dda3bd43328cef24e24a12ae9cd8f0fe6200490786ed173e20245b687fb163e25f483e87f91436373ca9390892ba63c143088c07166a3a8c4028bdb25164f247de937717d634a489f8803241e20043f988091b1e1fe4ae9928b26ee3c147de93c90ff6184c7518bdb100a2cd460386ed173e2db4a288fef2716483483282df2c5e421c3fc81d90fe6514440286ed2d7651bc74987f903b24b2c2bd81391d6e3c448b18f809d2748f4749935f02721fd475b8f692b7a44bc02f819123ce44b2843d087163e25f483e87f91436373ca9390891fd242340ec8801100a469c69493c917d62f6c3fd87f3259604e40a18a531e22281c3fa899324da490c6b99367281e52ecb198ecf2a064b7a843ca97247a3a4c9af87f5225e2df4843562f90121fe494587f31002483c6c795d30ff61844751880528a2469c9bb8d2927922fac5ed8b35180e25f483e8a1b1b9e549c8448b9f16da))))) (q (q (q (ReplayFast.packedGroup 6 0x46347e190651ca533be3f992c910021fec4028cef0ffe4d3496487f50fe610ac40288010dda202c3fd92cf231a19949e1964f21aa50ba964c7fb259e4634b2187ff259248cc40252c98ff64b3c8c6964310161fec3cf92cf231a4b24403870d0f6a394a964c7ff10161fec3cf92cf10164634832932b1ca64b24797c85323b6465a83bc97d0fe61fd44c9924320ed46de50d87f90fe61fd492191b6a8b32db4a2c545790161bcc32a879d0bd6515c771842f1e5d3b8e4058ee31f9149a62439268a59f4b3c4044cef90161e7c28a87d30dda1994677961d1d623efc3479606a59f4b3c8b4880b0ff61454b214dc3abee45ca86dc97d1b7e29745398b7d2136436c8b98b8d171e3e146e186ab2c624f3c4be87f31c26436ca6394eaa59f4b3c3fd4f3f90021d942f08f3e9dc722e47df50a78ffe0da49b8543597024f3c711930b264a50a48549435214d48ee8329628a59f4b3c8b487f3100248ec3ff87f903b2202c7718ec30fea201caa290652c513b0e1648808a5a3201c7568bed180e2c7c9198b9f166a4b42967d16924761ff49678ec2a71b202c6779650a59f1ffc3fc81e12a8a4b3c9fa518390161fcc77188009d8745a4400923b0fe61fd476187fe9dc748cc95f4ec38e02202c4048ec30ffa419477193f4aa8b1ffc9a595452b914b465be92d09bb3386c53952d196da2ca4af38b3d279e4b446ec4e13a81e2db459495e71c2550be40586650fe61bb4402879f2b7a3af4903942f27861f243e78f050c22460c76e93ab096a394c9c687b1271650dc6b2861f1b12383c8f551cd8856473485f523ba2d2202c33287f310021ffc40287f90dda1e7c9a6923b0fee16bc1d784bd0eca3a5c7ed904d03b242fcb3f92b9223a4904403937d260a488c3fa8d1127864354af2504d900a45a4405879f0ffa14343dc90651ca54d3640586650f3e4d2c9a695f90ffa201c9be87f50e023b0c404523ba2d2202c33287f310021ffc40287f90dda1e7c91d880b0f3e14343dc90651ca548ee3fe81d9247642fc9af904d0ff248ec33287ff26fa1fd4912813910123fbc9b89238a09b201c9f887b50e1a41347e685192756454c91890f90a624e32826c7f30dda0fc4826923127554c1640287f70eca12f43f983af0b5e1bb43cf930520ca1fd471d8ebb1d7d56e6405879f2b7153f6a8194fca7a32fe49e882e91e9d4dc63ff9371237d40768d387f6a75b3b349d696089a9335243f94e13967a384a8b4d169059620228b4d169173e1fec80e8805097620048328f5724e2202416988070ea24e343f98cfd27322db45f582e112fa41f43fc8a1b1b9e549c84485a5180e1f443e687d31e4e46a45ed92e3163e466c5be8f210f4a201c3a88beb12fa41f43fc8a1b1b9e549c84491a924a22c7c4008d3714d63fa48468e87163e25f483e87f91436373ca939089100e34dc7f4908d0f4a20049f8875117d61fcc37691a924a233f49218e99234e419cafb913100c207a475b8dd71d3a36cc84a85610a6a2cd47628e6914a642445038a5d1d9e3ddc94f9504a26325f483e87f91436373ca9390891fd2423453589931e9a44c4b62942c9d0f1fd403081e91d6e375c6888db3145e42542b08535166a3b147348a532122281c52e8ecf1eee29cc94f8e872c713c8679082731c5a2cd47cf805f27163fbc75b8d11145e525cb268fe9028204f48468a0726423ddcb578e632d4a48628cdc7f90ffa141c3de94971fee466c6888dc71e221fd28b4d2710ff6407440284bb100241947ab880905a6201c3a8938d0fe63c9c1368f2126c61b0c3d28cfd27322db49f887f9271225f483e8a1b1b9e549c8448c070fa21f343e986ed24a24b8c58f822522d2201c26295ad294945a63fe8a6b1fd245a48468b7d0fea264c7a68dd324863a64b628ec520ce4d9cafb8ecf212e44c459495e71d362e045b8949f166a2cf2898c7f912fa41f450d8dcf1e9a1fcc3fa9243132659e453994eb14a646daad6d5ad207134de3fc8191031634dca4b501d90120b2c80e51538fe6200437683ab22a644c280ed01d0ff649c47ab9553100a200440393f10fe6223437685a507e2597469a92312816380280ed0650ff23d5c938901d101225f483e8a1b1b9e549c84488010ff61fcc40285a525c62e7caa99041100e4fc4376888d0fa21f34aef8d2917d63c9c5ed8c070fa62c7c9d494db1e0a3fbc9c5920d166a3f4c7a28d6b0bd6329c30f87f5132a2db41f5964703d25b5c0308e211dba469c6da83151e22404ca4796570282162c7ba8a07152a4234a5192c72122418aa6dd3a91eae49c480e880905c21fe44be907d1436373ca9390890fe61fecaa98801100a16949718b9f20821bb444688070fa62c7c8988ef129b636245b685e7241a44e47cf87f7140e469c7bb948f1eea42348b28d8d100e17dc40085e720ca1fcc3de93170a8e131cb0d94051ace50428b2ce6326ce3b3c40288071a522fac5cf8b1f17b6301c59a940f2a062df48b25041a0ca200440387fd0f7a1fe46b9946f27522c7c3fe8f8712fa41f45348e1f0ff2286c6e795271cde42343f988051002201c9f892dd2cb6469c9c487bd17b6301c40487d10f9a1f4c6c494db0bce483498b8c9b0bee2db478284c70eca1d748208a07222e50147bb85790b1618f4a478b352b8e2a54a1f9091081e3b3c4ca96d09ae71ff42838d730ab6) (ReplayFast.packedGroup 6 0x4dc69b887fd0ffe201c8ed9457101636649a588071012086491787f722021fcc3fa90a70cca1f243e787010856489c37387fb265a0fdc2d792450f061dfc68d941f0912122ca6992892c3e4d22913d457101636649a5880726e2200c3ff8809043248bc3fb922722021ff43fc910320ca076409193e500be0b54acc92231fde4e2c8cb9605196632b4189923d27ba38dc668834d068e0bac1748815054e53b49bf87fb2d66330aa76c1f729d93f2e3ff8809244e1fe4881805f05aa3b62853d371100e1ff440487ff0ff2429c16a8f2ea6e3201c9b8910110094dc63fd880b0cca1ee483295d790161434aeb4d999b321ffc40387f326e21ff47e5934f23b61fd29b8cd99100e4404402880b0caa3b8c3fd4fcb8ff6201c7e587f89b33201c8808d98a3b71fe4091900e9b3336643ff88070ff2048c8078d990ffe1fe40ec880723b6515c7c48b3512fa41f450d8dcf2a4e42240918bdb100a202c9b88665173e2db454b8bed0fe61fd44c98f4d2486481cb3c8b211eea3854a519091281e3b3c6038c9d0ff63b8c6ba8d990ff2301ca2b8f8916da1fcc40593710fea481c5908b35152e25f483e8a1b1b9e549c4c98f4d248659e47ba94a3281e540c8448e1521223b3c5ed88050cca2e7c5f68ee314d656248d78b7116fa50d26baca6b0fee281c5398d752d8e469ca6a8fa322c205c45958f5927a253f290fc171243d3666403910110161ff433288050ff63b8e40587b90a1a3b8a9b8c8070ff21fec7e5c8090ffe0da440582c920ca20143cf8fcb231a14349b887fca2670e8c899506ba0d61fe28eac0c123a93a5e3f985af075e1bb474b4f0f9e1e3664b504c8f96fa323a646cc8d23565a1aa2bd4571dee200467787fb27b2543c3f985a507ee1bcc967918d100a10dc68d87a91c05515e67787fb259e463440587a128ae4d2c8328fcaa8af33bc40593d90fe6515c21b92b0a8af33bc40587fb10024f64a8787f3259e463440287d328ad4f6640487ff19de1fec967918d27b205cc0b891cb2b92419472f51cb99de4b3c3ff93d902e6463440291cb2ae63cba8e5d1cb100d4f669ec82cb259e1ffc9ec817d02f63e7cb22836d0ffa1fec3f98cef100220143d485eb27163bbc403939d096a3d047dc53d999de1ff43fd92cf231a41949ec56458ffa33bc3fd92cf231a591416592cf0ffe1fcc8c687fb19de1ff4b22817d02f63e7c1b08801100a1ea42f5938b2d764b3c8c687fb19de1ff47779644ad77201c9ce84b51e824194b5d564590161e84b224cef901233bc1658d6b28061ffc40288010fe61fdc1d787fb0b4a1bb479f8e972cb535ae677886928061ffc67787fb259e20043f98ef7100a35ac782822525065a345cf919b1dfa33ba8cdc807233641026b5ccef0ff23bdc5ed880528062a5458f897d20fa286c6e79527211238548d38c0716da4b3c7778fef066a0b7c6b5806121ce1fe46b580610ff620046778eef100e4834967833520ca500c3ff8ef7100a3f3c5ed8a95163e25f483e8a1b1b9e549c8448e15234e1fcc21b86ed180e16945b6918d0f7a44a478e8d73233641249b38d891e8a265476783ab22a651bc710967923d6131ca36902925ca128c50396d10b7a3b04ad68b9ea1cf1ff45358d1703d2439c75b94a314a6375c9e98141027a4d9c0bf8f7719d64fac7678a7f29162ca4af38b9f28465404a2c4d6b99de1fe477b88051dde201c3fd8801241a0b7c96783350fe6500c3ff93891fde2a5458f897d20fa286c6e795272112385421b86ed180e2db43fa8993248656f43808d6b255a52948cd8f1d14d64b546b490e726ce2ca4af38a532bee017c76793cf236e3adca1193d32a02532c5b890c716fa3a6aa01ccef280643841658804a1c31fec3f987f70b5e4b3c0bd817d1f3e05cc3fe8855231a20043b284bd0ff2593477790e1100e017c3de920d256a1fd420790e31b5213fc6c4915b196d4ad63fc805f201e4fdc95a80c1192e37547aa8deca80733bca0187fb0fe64b3c67781730ffa20140bd817d1f3e21543fc938b20ca0b4c78588071936017c3de90490fea078495a8f11027a3fba824c7fd0ff64b3c8c688010fe610acade840f209133be3fd92cf231a33bcb2187fe99df33bc3fd92c926964f848329628a5934b24967816f02e2464c67753e1a7c2201a964d2c9101619943fd88010fe61ff496e8e1f0ffe10dc3e985a5248e3d0c69f92ee9c3f2c7c534897d20fa1fec3fe8f871c3e578c5028dbf2a4e5a7c84687f7259233bc8c189950fe64b74405866510022db49678a1b1eee4f8ca1f93671d9e48ec9a5934d035e4e345ee8a972a2a4b4291dcb6d163e29a44be907d0ff61ff47c38e1f2bc628146df95272d3e42349648cef230626543fb87f314363ddc9f1943f26ce3b3c3fc87f503c2018472b93f7259e403c66292dd101619945cf880124764e34adc87d3180e464c54b8a53196232bca8a905716fa2ca4af38b3522c22cf48b99215213148ee67782c9100d578e9648cef16da1fec8c189950fea29a44be907d0ffa3e1c70f8b9f10164b3c58f87f9143601840f08dcf2bc6395ca93969f02ba4234164880717d648ecadc934b0fa657246038bdd152e32c46578a53294639d48bc8eeb14ba4d9c0e2813b057649fc59a95151d9e281caf390daa653202c386932899df1fec9678cef0ff22014030880b0f3e)) (q (ReplayFast.packedGroup 6 0x16bc0b982e105be0b4c8329371053a09b47ca9531263e4e0485793890532509c1598fdd1fa63ca4ac093fd224639946678cd126c639a402f824d1ed23c2c7ff8de71b1a50842fc93b09a932e7c6a487fb0fe616bc40293712582428c9b583f1090a1e2428c8f2b1aae4dba6a4cd49152e5abca3c8b7d20ea2c846798e972bc2586a83ac97d20fa294c83f8dbf2b0a3dfc8459369280e2db440495e72b16583476790751b62322c6e14d4992fa41f4529907f1b7e56147bf915927f2422c3f9924321764da43fd85af280e2db440493712d3a594ca81960d164248346a492ad1f6252ec7e8560da8925094b0655bd92fa41f4529907f2bd228146df95851efe29ac8ac907727f2422c3f987f50856490c4c987fb10121fdc6e085af0ffa0b4c5f582e105be4dc44028d2917b6501c5b68cfd090e56f459093670ff2286c0ec90bb24c2579c68e91571a8a395c7b4914500be04742bd8ed92c4a2a5c5cf957f2d3a52b49859449218e429471195331ea557a66ae9456a84f20249b887f3284e1d44af451578fee0ea48ab4f13a6e242bc19a916cab0305cc40494572b023c4c19c9314a8f329fc95694791aca52648f08f1b030238b478f560d9c4651046d84fd1a88252247118db0a4d31fd46a29268a3cb4dc4402870d0fe616bc6a491e4a80f1fec4049371280e0d841b68fd120ca5832a03d4070ff640848428809228638d2842c7fb2042202c3d086510fe61b9c1fb9371100a57e438687cf0f9242142d78ddb27464a2475a86cb22294216a2b902b0fed408681087fb100a1ea4a0387f30dce0fdc40490850b5e370464a8f250ffa514468d92451a6a3ae2842d45720561fda68dc7f302e6514468d935fa6be169484254078ca21fcc3fd937128ae1fd4a03880b1d7a516c3fb8ddb1c564e44b28545ba056515aa03c7f30fea1feca03842b28b61b9c91b9021100a1ea475c5407a8ae501c3fb502185962022a0dc7fb26e2200ca0d880b0f4240849a5906526894086a2b88032836202c32a87fb0f424dc43f983f70dce408471993471bb657746dd9345272220129a3d45720561fda71ac80b10124dc471a934721d5506ea0d87f30ff6200c1fb880926e21fe40f08e730ffa1ef4165909b25ce20143d48c950fee0b4c83291d5262e169484f850726f539cea0d87f903c220241b0880302e639cc404945706c240aa739c7f7278245b473980c11e15506e40188090fe61fd4a0d88090fea200c3fd94570fe60d8437386510856086416588050f5251dc6ae938b0fee419488f541b9016506c9a58369269d506e404945704321fec3d087f307ee4dc4a7b8e352c824e2c3fb88052836514c99995b71e2e178c7954dbb90060fdc6dd93a2a54b50a4952907a9c571fcc21587fb0dce376ca2d92370fe61fec1fb9371100a1c3487c92892745450e8a182cf1b7132364ca8a1b12fa28147bb87f70ff232343fd50ada14a42b28a1c2cd101132a64be899320ee5a72ac3cefb2b0d42b68569325195259a26edc7f30dce376a8c5d18b20f73dd483d9142ab0f561c7158beb1d5a5392aeec7f30dce1fec9b895dd22661fec3d087f307ee16bc9b8871b1ca24eac6a38e7ea95f52bc85490ad20f23a9a715d18b1c55561ea5790a9215a387483cd0791eea561c98491a2995332a483c4e2ba15a3dd47154eb9a6e2201440492611d71475640482e105be1ffc1b0945723aa5752654d4291ee939063f983a91c8140c689091eaa2d74c2c992916aa6134c245ee4dcf9b9e40c282ad26f206145aea1492a522d539062438e40a93f2df4a4f8e23170257f29ddd457042e0a743f993bb2b2a12140fb90552c75407e6458ddeabdf33ecaf7501d94a63dfaac4d06b14d61ff4ac4901d2d4939ce3ff817d017a39ca68fc7f71a3e35141d4901ea90725f450d8dcf0fe63884a418ca89bb710d48994f0f943625f45028f771e1e1fe2a47d07d20d6549ca478ddb1c354156a1090549e6f20149b887f30a1a1e7c79b92c0a3cb4dc4a2b961323ca580aac9c7fd1c520474ac98fe6a23f201425e87f30b5e4dc47ee911f21f20ea48f5536d8ac64482795c7f30b5e3af4795936d1b094bd67678deb2bce2e345c792f51a725a92a24d4251da1323653587fd12fa373c3f996a5191a562273fc7f30dce10c473f9448a1371b9c3f94f91966a46b27afd429215250ec75396911eea561c5fd91a91ebe468a9b8c8072d824dc27a9d609295e3dd47a996691f222ff484d902521914bc67ba92f11b2545ae7ba92f122d5516e3f985af28b536c69928db1214a50ec9d29668a8832df4a20552b8fea1fcc21595332a5657dc86295bd2959423683e906b2a4e422470d908d29464d9c6f58ecf171a2e3c97a95e70d6252829d2d4291eea5a42a5dd4bb20e22cac9d24cf1901633c467a4dcfa0fa373c3fc526f8ff25a4c93755879802561a83dcbff20f54bc65ff92f09eeb2ffcac3509b97c22fbab29cb2b2ca550ee603943aa15b301c8564f53980e3d4aaa6d54d21355106a20909a9d9f3b3c84d4e1b9c363dd2a47d48f1ee9511ea2394f8a93f527c5b94e8b9d1639ea96bc2c910114d169a2880aaa1b0d94a86556faade1fe2679ccf325ad38868358a1b1c4259e43fc94d91bb650aab21cdc3264944ce89987f29b77200c3d486591b754dc63fd880926e2202c28a9642a6e3201c9b891011009) (ReplayFast.packedGroup 6 0x19943db850d1c4e1b8c89b93c31ca1522e4c987f5291659c4ab74ee39dc64fb4402932923b6201a994d5a910161e7c33288092652504cafc53ed9dc64fb48ed8806a7db4fb4ad490652c514fb677180ab219e20241b693ed03c24af40b89192a6534ca44054ee390123b8cad4880b0ffa433c8ca866506da1ee405581e11a6648b2771d5a910161ff43328ee30ffa56a49fa95649dc7201483295d6a7eb4e4483293f4aacb1ff4ad4880b0a1a1ee433288092aca2db43d093bcaacb2df450295a910161ff43328a1b219e2a5cab28ee317ba3ab4ad4880b0cca1ff4ab28ee317ba4fd459a923316fa20045028f8714d2286c8ff90cf152e33c49c6871b12fe47146df8dcf132a5a7c6ec94a327f635445298a05132a37649fd9233173e2c7c3fb908d261656fca1190c12892431c9d68e232bfa3bea756c80717da3ab45298b3524661ff47c38a6921022c7c70a8dbd1d9e39bca8d5565aaca2c7c50d87fd1f0e29a484090cf152e385440480ab03c20db45298dbd1cde528c9b392bd201e33147738f9f195e46740e095a9166a48cc9fb806116fa368c50295b917ba375416488089bab2fac6ea8ecf1d662fe45fd835305fa0bfc7d08e3d1b4a3cc40805565aaca201a798c2b51e613bee40494af1df62fac756918aab3b202c32d959ca6531e7c994538d9016199496e938cabaf202c3dc95d69d9f1ff47c38a69173e2c7c400880b24be41fc73794a31d9e4fec8ac8e0d1c7e36fa767c809281e35448d68ecf1b4e4c2c64390ef2c864a9271fc97f257e2652b02c12320ca0b5499f91972c0a38fc1b6918ea15b540c98591732159501e40587b90cca4194aeb55e990124dc43fd95e906c20db48329628abd31fec9b894572bd2501cb2095b91009501ea2b96410ffa515c404821926e257a440587b50ff61fcc402879f0e1a501c0ed95bb2c521f3c3e487f9205601848e6938b26be1fdcae58e3b097a3be472695eb1a3e395a726c7fb26e21fcc1f88e4d26da3c926d3d4411b4d501e40295d926e257a4405870d0ff61e7c6948bdb14d61ff4a2b880904323e243da940716da25f483e8a5320fe1fcc3fa8993248641acac28b352106528c84890af2b7610ac3fc81d9205646fc9c587f7140a513c71d91e520ee52045908d512a5a46b4a2094891c46428450d969d295a431c64c8beb254a323c644953299331ff4404937102460bb464c55d9abd2202c3fd9371152e1994aec4da7a61652246d392a4abd3202416587fb10124dc4a2b87f3100a086483282d305be0b84af487bd1efe36e48b68f710fee16bc6e087f903c2018493092e7262e403c9fb8f111baa455c095915b1bfe3fbc18994c5199e53caa62d4c51cea46340be833127ae380473390f91cca08ec7944f719012515c10c8f70a2db202416f82e11efe36e49b895e90f7a0b4c83288050ff61fcc0b981db25ce4c5c3fc916d23b24f5c710880928ae08647b84e218fee37049308f11292b455ca4a4f7f8fe61fecaf492dd1f0e4dc43de880905a62fac832945704323e244028d2917b6501c5b6897d20fa294c7bf907f0fea264c92187010856103c83595850ff23884aad908b1b922a5c9fd936927f229a48db94232ca6540ca9887f70b5e370493092691e6e3fbc96d87a50f4e583440290652bd254c43fb87f30fea1c043fd85af2836515c4048dc108560b4c3fc926124d208647f792db1e363cdc502940716da3e247c3897d20fa294c83f9243132641acac28e212ab6372454b93fb27f229a48db94232ca6540c7bf908b26d2286c5f593711a522f6c14e826d16fa5534b348b210dda08e466c8e82acd31fec7c3940716da294c40494491c462e0485090a5287659a4b488f75285257f480f952aac1b2e7cb068b210dda4834b2c93f12c9a0ebc95c94e31d7e122c27b8ecaaa6353dca2b53f98ff6202416995e90fea1c043f9842b100a41943fc8dc9081e4dc43de945704324fe43fb85af1b8249849348fef25b61e943d3953116421bb4906964d075e4ae4741915b1d7e122c29984c509ee3b2c2aa55318ff657a47c3897d20fa294c83f87f30fea490c4c9906b2b0a201440482d31c42556c7bf908b26ce4fe43fb8dc10b5e1fe49308701085649a479b8b7d140a286c5f582e105be4dc46948bdb280e2db454b953127f642345cf95e72b1636c4b069173250241c26e4c7f32712372296dc7fb10124dc4a2b87f325b6576c89553f9a9ee515aaf4c80905c20b7c83288050ff61ff40b995e90fee4fe46dc87f9201e46fc6d993551e26202416f82e11b721fcc3fb85af28ae08649b88cf323ba586a789cb2114a629ac4be95e9140a36fc8ac907d20fe56143fd941b0ffa05cc8328809100a1fdc3fc926128ae370410c93f903b60b7c1708db91e261fcc2d78f1122ae51e4aad8f7f21164d9c7c4940716da5b5ca818b35281d5b5e40493f90ffa05cc17082df0ff253140308ccf28ae08647f7941b2dae337c40287fb1b723c4ca868b9f05a62fac9b88d2917b6501c5b6957f1b622df48b953f994a629ac4be95e9140a36fc8ac907d20fe5614a0d87fb28ae20243fb8dc10ffa05cc1698beb05c2419410c8f8926e220146948bdb0fe61fd44c99077248610ac9fc95bd0ff2286c0ec92612176352440487f928ae08647f788052bd21fdc93087fd03b256f43f987f508561c04a0d87fb1b82))) (q (q (ReplayFast.packedGroup 6 0x4e24af74cfd8ff21fccaf488092912477c9ea87ff0fee370444685af2d824e2467e94829b931fd438096c11b9133f63f98cfd19fe34742bc944ca907515c9a595e90ffe1fe486c8b6d1f122a543fb897d140a286c7bb899314a6520c6bb87f30fea490ca4794a3111a1c049ea87d32d8237245358ca92ca6540c83e8dbf2a4e4224845936927122fac404948923be573c5ed88051b821f443e685af26e243e484785790afe13842719065228a34c4b278cf31b0a3f4c24587a51642177c97d942528924ab46c494411c46377c850949f2351423e9ea95e90ffe5b045f588092912477cae788050fee1f443e687f32cb24ee4590908f28ae4d2c3ff87f921b22db4af394251da2388cabf937127aa573c4028d2917b61f4ca998b7d170152269a59457101208647f74e4584da39129ead3d52bd21ffaaf7c7f31a0257ba9eac80b0a2a4dc43da906527a946a64028bdb23525222643d6532a065094a2494411c46321aa99d0a12a65373e6e78e1b29462df4a07950322e64c94a148f5f1eba46b4a1d967b258d54ce85295332151501ea0387ff219e1fe2b3dd67b1d4d321e985932529134294854d42928763a9e7ba96911c3b38749a58ea69ebf45cc99294291ebe42a45c0943b29123a9c64390ef2d22480c7ba4f919f2245aea8194892882388c8b552f596da579c535880325ea4c2c852943b1c3a5a447ba90bd28513d7e7af942917f23d74978515d87524572a03d4070ff133ce679961aa17b4c948b98e23217a5122a03c809280e0da49de87fd219e02e4ad4880b21a648cc40187a10caa41947e68fcb265d501ead4880b280e48cc401865b277a1ff440490cf2c5a4f341b693910386487c83296c727e61ed44035391a72220149de87fd2c0a4ca44035605940a2024a03962d2b52202c91988030cb64ef43fe87a1219e581491988032b52202c40493bd280e4f341b6928d1f0a2df45f6925f1f1253dc590939117b62014aac8b9f14d62dac8678a97269e25fc6df952724a6528c9b38deb26162cd4a07950322e64c9495294af17f22fec766929d0eb22e04b189489235a45649fd56058fea02acb02515994a64562946d3bd0ffa4e449948804a79b501c404962d2b52202c9198803277a1ff43d090cf279a4a348c6932aa9ef2024ad4880b280e4e449198803100a17aca7b836d1cda1fdc8328e76a9ef4194a7b96130fed4e46a0395a9101648cc40187a127224404403906526894a96404930b2549501e9de87fd280e201c9948b1f219e2a5c9de95a910123b9c1b6923310062004a0388071016196cace851920a62654b49901d1c2a1ff40ec86e30a363b748fc8a5320fe46349168a051c1a494ca5193670db641847c98bdd100a2fac5cf87a116d63b4c5be8b3528ea3e149268deb281e52f48564ee7900a4ef43fe90cf1dcd501e91988012b52202c40494072212566c1648808ab37566c3fb91cf06da39b28e7c809277a1ff486782d5239d39b60e19233277a1ff440495a91016200c32d81d90f4239b43fa80ab2442558a736c80b1cda4aeaa03c805059220229ded3bd2b52501aacdc8011006196cacd8edd28e14ef691988032b52202c32d88050a1a1e8440487b9277948cead4880b24661e7c8679651017220241b490d30cca57ecadc88071e5e56a4aeb92329e5f3cbc3fe5233aca248cc4025651aca256e440388092b52202c86786652b1e070c90f90f3219e2024b28958f2b52202c7cf879f06da504c99591cea1e75b1c05a922121e539b6220843f1cda583aac7d58f27ea0aac7cf87f7097a3b8c3fa87012b52202c332879f2c5256e440396510246076440490cf043258b48fd836d06ba0d6483282d5267e0c0c7e09255231e465c90f92671e9e564c7f08fe5008203448918d87207e3334664819f1ff63fe40ac91851d02093c808828b1d1547ee40482d52519563eac78f9f0fee12f477187f52b525944adc88070eca3cbc8fd558fab72563c40353f59dc63e7c3fb84bd2b525944adc88070fea20043b293f51e5e47ee405879f2576110421f960f0a3247ea797c809219e0db49e682d51e5d4fd640495b90592201a7cfc809100a56e41648806a39f07648e780b5251958a6b1495a92bad58a6adc8807100a0b24404521f8162487ab28d5a90ffa501cadc88072b1e2012aebc80b0cca4194aeb55b9ab7259449948804aca3594440095a927224194b145651ab7259449948804aca3202477190cf2b721fd4ad492331dce0db4b2850539016567428d9052aca3202c95d84411016199495d843f2ca13b9e40493cd1dce05bc0b88f9eab7356a43fe95b9100a4fd452995a910163b8c3fa87fd100256e4402923319e21f24404836d1c4e2db45cf90cf152e264c50d90551cde528cb49926f247e2c7c9b38da317ba1edc2868f8714d245649fd958b2bce52fc96b90651906070cae48beb059a395478694ab196a443c73a90931b8e078c7308db320022cd48d68da72d52339aa5fc7fd2b5256e44029233173e2c7c8678a971dc6264c3fa8a1b20aa39bca518f8714d249bc8ac93fb2b16202ca5f8801257e25fc50295092916508ca1294471c4e2db4a248e23264a2f74b49923f26ce5104985880906da561cb0487fd1f0e29a43fa94bf1326286c50295092916508c58f8b3521825194682951299e3202c332962919e21c6c8e24e279016) (ReplayFast.packedGroup 6 0x4e22abac6672ae9391672087f3086e4d2c9ea94571c8a1ad435d95ef1b9a3642722c7f31c820fc421b85a526964f54a2b912f24ae1fd46c8d5f11b223912720ce4127aa3574a2b4f91973e3e42720d3d5101221a43fb88091c82200c9e087f89c831fdc4048e4127821fe2720ce4127aa1fdc4048dc12b9e2014b2c880927aa0b4c83287f900c21fdc3f984370b4a4dc43de850724c24b740f092e71cae4c5ca4a52dd8fe61fe4404934b25ba4dc43de93d505a6419403087f725b24bfca048dc72b1a17e472b93171bce455c87b56598ffa596459095e9274159663fb87f32cb2138474b53a1a8ae4f54404821927421fe472081e927aa573c40287f300c220243fb8dc10b4a4d2c9b891df1cae375c8ab90f919e61ef496e92ff0bf2379a679d45727aa573c404880526e239041698cf312fa41f45028dbf2a4e422454a8e151f7a0b7c7228b9f17d642bc6948bdb14362db47c48d17191a528c9b4958b22d62cd48d64cf38fe64d2ca678a9528ae4f54ae7880526e239044048fbd05be39145cf90af19e539063fb88091c824f043fc4e41a7aa2024165880505a60b848328e410fe61fd43fb843726961fe49c48dd31b9238b49798d8b24c23f4c6ab940b2c9e57a47794dc98fee4f5440482cb100a0b4c3f987f92712374c21b8dc914364dc48578e41173e515c10c8e691cca3fbc9ea8809059641943fb94571b82477c9218f29047a2c82734c7f727aa202416588050fe61fe421b8dc914364dc48578e41173e39a45909243a6e24f5440482cb100a34a41698beb17b6490caec8a94a4871fcc3fa9243140a25f483e8dbf2a4e264c70d908924da422c9b38a6b0ffa2db496987f728ae3e24ac48c8714a632a2720d3d510120b2c40282d320ca515c14e826d0fe61fdc6e082190ff24e247208e651ba63ca474a93a09c831fcc3fa8a0512fa1fe49ea84371b9249b453587fd10124dc41658805215e515c3fb85a5043239a472093ef2741374e3fa87010fe6374c21b93710ea21d3c87c944d1e2e0ea42e09030a7df1fcc3fa9243140a25f483e8dbf2a4e264c70d908921162c849b393d510120b2c402937121f2286c8329457053a09b45b687f71b8216948ef93ef1fbe3c6c8918cc1277651fc703958b2bce5094b4e95d915295096590880926e20b2c4028d2905a62fac5ed8b6d28ae3e24a1294492882388c85090a528763874b488f75285252b4a4f534ba696515c6ae93d4a6974d2ca2b95e90ffe482caf487ff27aa1fccae7880528da4f5c3fb95e90ffe51b4b3a8b211a06365467d8d010ff233f40309457269643645b688090fa21f3444687d3152a4f5410c93710fe607a4b609389291215e42bf84e109c6331c6eb92c51c5236cc93e950719c225f483e8a051b7e549c8448e1514363ddc3fc87f31a02340c7a28995291e528c9b393d528ae202410c8fbd0fee16bca418b9f00c24dc46ca81e9198e38a4ab5927d2d822facae788051a522f6c7c48a6b191a321c8c494d50f6628bc97d84e51a5d522667e87f903d251b46ca8061101252248ef945727aa573c40287f71b8257a43ff888d04324dc43f993b9246a3a34714927d2ad643fc93195a70f7a101c9628690a4c757a43ff888d27aa573c402946d0fee20246e087f32912477c91a90ff28da3654a2b88090ff233f403081e926964f54ae788052912477caf487ff27723a3471487f30fee16bc93194211b8248d4b3a8b2107e243645b687d10f9a22343e98a9526e25b2c77c8e4d25ee1c8435b86b9224255d49258d530a223ea29ebd3d70ff9482e40190d90ff134be3708d2eaa0f340c68087f31e2e541a87fd3710fe61c3c38890ff28164b1490556cb8fee25f45028dbf14363ddcb658a5320fa549c8448e1524a6528c9b38a6b27aa5b045f58cfb1a064ab440491df26e2515cae788051a522f6c7de87f30b5e3e247e9912329063a445cf912f190e26547879422a8db33f4404948923be515c9ea95cf100a3ef43fb8dc12bd21ffc3e8888d0fe616bc9b8946d19fa2024a4491df0ff24f543fb8dc10fe616bc0f4903922ae3c4281cd3712696515c9ea87f92b9e201487c95e90ffe1f4c67e81e900c2202486c8fbd0fee2a543f9903909c2375c16f8e45173e3a5c5908cff19e540e69b893d52b9e201487c95e90ffe5b04404948923be1fdc6e087f30b5e48d481c95e9152a25f45028dbf14a61fdc50d8f772d9657a454a897d20fa28146df95272b0a528c841934b28ae4f543fc95cf100a1fccb2c8b2126ce4dc43ff87d32d822fac67e8d2917b6286c7bb90d91f7a520c5cf8b7d25e951b63fe87bd25ba51b41d4915d22ae591c69084fb24f617e468e91eaa8db1ffc3fe85070fe64b749b887bd1012477c40287d10f9a22343fb934b21f251b42bc9065221a3fdca468fd2a8db4dc440290f90ffe141c3fb946d0fe64b7440491df27aa515c6e085af277248d4ad28fc721fe4b146c885b527de3f4c72287a50bbe355c6c484f71c96205c37086d89a3b44846f34cff8f7a4b746f385f9221933ce529897d140a286c7bb8dbf0fee5b2c4be907d2a4e420cac294a326d24f54b608beb26e2573c4028d2917b62df497a4e978fee4dc474b8cf2a0731ef496e946d0a0e569487f8fc70bf2151481c54839012515c16f8e4499fb1fe4af487ff111a4f543f987f50e0237243fe96c119fa)) (q (ReplayFast.packedGroup 3 0x286c7bb94570ff243645b693d52b9e2f6c9b888051a5242bcb608beb2aea43446ca89951c36528c9b38b9f19f63bc49a58f89166a503ca81957f2616373a6cac97d20fa549c8448b21152a38543f983f11b2a4d2ca2b880904323e2424294cf22fe494cb1d94a32b2a4d9cb52958b1f2155d69b8945727aa1fe4ae78805215e34a45ed90d916da202450d8fbd12fa41f45028dbf2a4e422472087f72cea2c8454a8e150fe610dcaba8d031a023d141f88d950b4a4d2c10c8f89225e495c3fa89952be2018470d8663166a528c36b9091281e41847c895712b2a4b1a7dec7f70ff21fcc21b8e412aea4f547de8e451a76) (q (ReplayFast.packedGroup 1 0x1b9c3288f0305962012a2bc80927aa21a49ea94571aba57a44be907d140a36fca9390891c821fdcb3a8b21152a38543f98d031a023d142d284371f7a) (ReplayFast.packedGroup 0 0x7fb280e515caf487fea8af515c3f98e4107e24f5440488030d46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000000040000000000000004008004080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000000040000000000000004008004080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000000040000000000000004008004080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 86, 99, 110, 174, 206, 215, 219, 234] 0x40008804000000040000000000000004008004080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
