import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc798d3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1348b8)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe7dc838e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13783e)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13666527e)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6a054)) (.fork (leaf 0x17626c4581b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12f65727a)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b8a6)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11b806)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f280)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12a824)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1388c0)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10760740c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x10f1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcb58f240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13365f4bc)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125643274)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x102a03) (leaf 0x13de744e6)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 40 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc33863)) (.fork (leaf 0x1171a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e460881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe9dcc252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb155b2b4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd159b244)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c124e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1722dc5a8b3)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x115623444)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x79072)) (.fork (leaf 0x14227c4d88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf1ddc256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x141852)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12789e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12d653278)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b264)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2246)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13a66d280)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcd593242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf5de4258)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126645274)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10de14426)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x142854)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x107151) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x10d1a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1298a2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x136e664ca)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc024e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x114e22442)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x73066)) (.fork (leaf 0x10f19b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc8589310)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13065927a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf0dda256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13be70280)) (leaf 0x3dc3f8780ef1d43985706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe0dba24c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13583a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xecdd2254)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11e635270)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1328b4)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x123896)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1408d0)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x121812)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e604be)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125e44274)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10d613424)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16228448889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeadce252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb255d2b8)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1368bc)) (leaf 0x3b83f0700dd1b43504e05c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13d673282)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x13d84a)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e280)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea3545a875)) (.fork (leaf 0x11018f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xce595242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126e46274)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10e615428)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc70881)) (.fork (leaf 0x16e27c4b817) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x108159) (leaf 0xf85e925a)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224447889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1378be)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x114e2226a)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x72064)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf05d9256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb7d68236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b66f4dc)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345688d)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda19422825) (leaf 0x111e1c436)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12a8a4)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11de34270)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x132834)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x123816)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x140850)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x133e6027c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x104a07) (leaf 0x13e675282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11be3026e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x106605262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13e84c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1418d2)) (leaf 0x1181ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10960b414)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13a66d4d8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118629450)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcdd94242)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d82a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d88a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645488)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 33 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xea1cc32863)) (.fork (leaf 0x1101a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe95cb252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13766727e)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b4558a5) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11562326a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf15db256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8d6a236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13be704de)) (leaf 0x10d1ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12781e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1358ba)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1de39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13625449883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xed5d3254)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ee36270)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x108e0a264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd45a1246)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x139e6c280)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11620c05803)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x121892)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44486)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10de14266)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13f677282)) (leaf 0x1f63d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 33 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13c848)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x138840)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x107607262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x116e2626c)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcad8e240)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13d8ca)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6d66234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13ae6e4da)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11518f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x118e2a452)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e003fe)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13f84e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf75e725a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x134838)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3932776c2df0ea6228a775c8a10dd6386c3774ee98426083c7264ea583d23a92773c219042e3932772cd171a4d3a5e74b8b689dc73a5c5b34ee19d2e2d9276fce9716c53b7674b8b609d1f3a3c53c4edb9d1e29da76cce8f14e93b5e7478a729dab3a3c5384e7d9cfa29aa769ce7d14d13b4673e8a669d9f39f45324ecd9cfa298a740ce81149d3b2e7408a4c9d933a045254ec79d022922762ce81148d3b0e73f89ec9d8339fc4f54ebf9cfe27a275ece7f13cd3aee74589ca9d0b3a144dd4eb99d0a26e2743ce87135939ee74389aa9d2326747488e7b131d3ade748898a9d6b224432a4eb39122140a758c88d08d93abe448843a9d5b223c01e4eab911600a2754c6cd1d4f0aec1474ea5853e0a42751c21f1c993a8626984d511693a7e45186350f6a1d9a74ec6350f6a19aa74dc0cb11293a665c0865317053a5e5ae8e5b16bd3a5652884f514a539de15482949ce304b444c4d3f912a031c69f80cc9ce7120c039889c9d03290c72c8a449cfb297c5308e799132041c084889d0a02229273aca7b14fa3a0e08e88989d1f29b47308a6e9d13285c0608a189d273a4c5148a1714323a247498e8d1cfe28a474789dd13da27fc7498a2b140e2842744c9f111b227ca747ca19142e274c46689d49d273a4c7478e7f13de3a344f08e8913a23a144e08e831cea39e473e8e811ce639c46928d2312a139c6738895e9ce739cc4b64e819d0225da73ece7d130939e673c89949ceb39d44d24e839d0626ca747ce7f1d1a3a2c7428e87140628144f889f313da27744ef89d313aa27344dd89ad1d1e39ec73b898d131e26244be8db312f53a3e4ce8997133203147474e93940e2852748ce9112f239544bd4e919cee25f2747c4af112939fe4f18e5f13c93a367458e89139d3a2e7458e8d1cfe39ec73b899f134226644c6898f131225f46d8897a9d1b3a1c4d74e8b9d0a26f2744ce891d0e3a0c4d84e899d0a26fa743c9a71cba26a2742c9b51cae26da741ce751cfe268a73ace791cea264a73cce7d1cf2260a73ece811cfa25d2740ce811d06348c690894e9d0739c44ae4e819ce625aa73fce751cf6264273ace791cea260273cce7d1cf225ca73ece7d1cfe348468f894c9cff39c44ad4e7d9ce625a273dce751cee25fa73ace791cea25c273cce791cf6347c68e894a9cf739c44ac4e799ce6259a73bce7512de39dc73c8d1b1a32251a73cce7112a939de73989629ceb39d473b8d1d1a36252273bce7112ad39d64b28e73911e2582738c88b12a539be0048911001539b6004890f001539ae004890d001539a6004890b0015399e00489030015399600488eb0015398e00288c5000d398600288c3000d397e00288c1000d397600288bf000d396e00088bd0005396600088bb0005395e00088b90005395600088b70005394e448888d11613946447888b115d393e446889111593936445888f1155392e00588890011392600588870011391e00588850011391600588830011390e005888100113906005887f001138fe43d800a9c7b21e40054e3b90ee002a71cc875001538de438800a9c6b21bc0054e3390da002a718c85b001538be42c800a9c5b1fc40054e2b8fde002a714c7ed0015389e3a1800a9c4b1d040054e238cd2001a710c667000d387e33280069c3b198c0034e1b8cc2001a70cc65f000d385e32e80069c2b196c0034e138c4a000a708c6230005383e31080029c1b187c0014e0b8c3a000a704c6190015381e30b800a9c0b18540054e038a3a001a700c51b000d37fe28c80069bfb145c0034dfb8a2a001a6fcc513000d37de28880069beb143c0034df38a1a001a6f8c50b000d37be26e80029bdb136c0014deb8932001a6f4c497000d379e24a80069bcb124c0034de38922001a6f0c48f000d377e24680069bbb122c0034ddb8912001a6ecc45f0005375e22e80029bab116c0014dd388b2000a6e8c4570005373e22a80029b9b11440034dcb889e001a6e4c44d000d371e22580069b8b11240034dc3888e001a6e0c445000d36fe22180069b7b11040034dbb884a000a6dcc423000536de21080029b6b107c0014db3883a000a6d8c41b000536be0038419000936b60038417000936ae0038415000936a600384130009369e003841100093696003840f0009368e001840d00013686001840b0001367e00184090001367600184070001366e00184050001366600184030001365e0048401001536561fe80089b270fe40044d9187ee00226c7c3f5001136361f680089b170fac0044d89873200226c3c3970011361616780089b070b340044d81859600226bfc1e3000935f60f080049af7077c0024d7983ba00126bbc1db000935d60df80009ae706f40044d71837600226b7c1b9001135b60db80089ad7044c0024d69822200126b3c10f0009359608680049ac7042c0024d6181de00026afc0ed0001357607580009ab702040024d5980fe00126abc07d0009355603d80049aa701e40024d5180ee00126a7c0750009353602780009a9701340004d49809600026a3c0490001351602380049a8701140024d418086001269fc041000934f60028021000d34ee002801f000d34e6002801d000d34de002801b000d34d60028019000d34ce0008017000534c60008015000534be0008013000534b60008011000534ae000800f000534a6000800d0005) (ReplayFast.packedGroup 6 0x4062749ce55084d3b0630085a50b3d3b0e44d858b1246161a740c4eb0b0539f644e84fd0b4e1672747c8951d36232c0684e9184de09ac459506ba0d63a447478e7d1d9629747408ec31d823a4c7458e8d1cfe28fc5168a4113e2281c74489f1145a270c05588929d13272c4ef8e8913e627c45178a2d13a6275405f84a711293a264f689db13d628045088e8914493b0676089fb140e283a761ca071d8628445138e9314813a4673a8a86a0d72a2454b4e879cea2a12765cecb1d0e3a14513906b1d86284a743ca3d1d0a288450b8a19147628bc46d8a2c9d0b41ac5038a0ea0db3afc4fb506b9d7e3b044fe4ebf9d7e41ac8368e851d0e41a4748506da0ba2722835d05513b141a68348895132e10e44cc5069932e403c4cc5067969e39945a85065971e398c5c85063973a19c45cf5061a0c2225462c82c918ad418662b873d18b1407e80f88a3197a1f5c65d501f99763fd465e4f6b9ed6339c80a8ce49ed7228c7b58ce7203e33927b5cf6b11513aee6838e6d1a11417e6878e6f1a213b0e7608a011d86415474689dc9d833b0482f905d1d75417e82a89daa0bb270c44d89c51e5a224a73ac89714f639d444f852514f93a665c18e99114a07645c0505b82c6227282cc89b105a415e2798582a0ab274c73989d4a0a72f345f08be317a62f545e388f7177d359644c812d1aca04c2828c1d103de0702827c8a31c3238543b0504d8c661a42825c7290e4e22d2824d01f0fea0eea823c5a90b4e3c32822ce211ca5410e35486a31c32410621a8e52a07f226c279889b105a17f42c4503d8b12226a81dc4f30b1140e664f8359194140de450889b08d2160c81688151bd61bb281ac89d112a11d42608de90b3d40ce64f834d194140c681585b91e9940be37488a0a05b160444d502b8b7a1704786502988ea394a813caff1602171444d5025984630947d5871f1141408e4548817127a207a751c21b1d4540860b5889ca03f0f1480a88a2a03b0edc454501b84be35e4132501983ae0cc280bc53d112d3a0e7418525113d405641d889aa027040c0b1501181162252807c03b113140361a183451ca1402e04780931c99402617982f11c99401e39e8894a00b1af435f8e52a00722542618ddd097d400637588a09fff0f0c16c83bc9ffb1d8c4514ffb993e1ee46504ff98e3a1c847294ff78796072c3af831a9feb0dec4534ff3914a073c1a18ff18676237c19a4fef9dda0da27f6caff02ee2c027f5cbf90dc62fea7f4c54d0a9222d27f3c54b0aa222d27f2cced07d233ba7b5cce519ce3dac41888a09fc733b41f38cee9fc3227c30185710bcd3f7e38a87131ca53f763498e0b0d193f6e46e81329fb31eec3df88b49faf2ac45634fd5804a224a7e9c4750b3d3f4645284ff1f7d3f3e48a84c89f9b033c44a4fcb8de622827c3c2d31f0d3f2645382e51f8f0e1c7d94fc58306227a7e1c35b11653f0644c8f5311be3c6a7dfc8a5109a3c3c7dec7a712721eaa7abc37f11653dde7bb88969bdf37bc7ab4fbb912a068c0684fb98a423ede27484de9f6b229c1b3890506d53ece1b388a69f63333c7348cd09f5f23940c14f59913e06747ac4fad85b20eea7d5cc2304e630927d4cc9f19421f0c3e28e529f4f22540d480d09f4b394c31986f29f4721247a64fa1903624c44104f9f852623ec1474f4f9e9e229a739c0711ce622527cecbf718153e6e6318e6718c93e366788f8c9f3322540d180ca9f2f08741474f9585ca0eca7c9c8fd07713e462d1889c9f1f0b641da4f659eca33ea7c6cf6519f13dce7b988a09f171ecc3d888b49f13211c41f88b49f0f0f0c1dd4f858f5222927c1c63b11413dee0e58f7a9f03169c2d14f7f8d361a5c3454f7d90c2211c303887c9ef718fc4514df9912e14f46fc853a9eeb3dd444b4f79914a1e944a287a89eef37fc6fd85389eeb38046fe85389ee708e4476823a9ee3394c786866d0c521a327b6ce691ed93dbe64f834719413db61ba833f06fa0e6a7b5cce50796339a7b4c6950d321a2a7b3c68912761a1a7b2ccf51cd633da7b1c5770aea393a7aac6d11ea93d8627f88a49ebf179449885ea9ebb1abc3e8868a9eb723fc1484f59913e052c79d4f579bda14ea7aac6cf1c9d3d4e09b88989ea322742d1892f0b353d3e3ea87dd11460b641b44f4d8d5a1abc45a4f4b8ca622927a4c31d11da0c7a7a3ce231ca53d1657f817116013d0e350893b0d3d3cc63ea87dd1e62228a7a0c8970a721a2c6ff8f0c9e7f18ec41587629e7b061444f4efd9dfa228279dc181113d3ce619b88ef06713cde7098e4e9e6b39ac1f74f338cda18b43444f3185a20db2797ce531e1a19143534f2d80ba11ac4504f2b913204141c38e709e53015c77c882f11413c9e44e884f0b313c9672c856909ce137a791c10506613c8627f8e4e9e3f39640a58157113a13fc26f4f1d84e209b47284f1b8262226278cc89b0d5a1abc2c1858b1052209445a85b91e2f16dc7864f159136139c2c185f90bf622d2789c6a312721a9a788c82f106608d2787c7550eae393a786c6b10d56394a785c89f02a6048c0c04f09885e1ac43464f0785a60ef2782c2e51e070f6c1d94efb8e123bea780c2a505223bfe11382291c993bf677586ef1df71c347294ef980b2160a77bc0d501ae394277ac89d07ba01b40b14ef387ba0eca778c6c10d8a393a777c2250446)) (q (ReplayFast.packedGroup 6 0x474659f8e969dc72cec77151cf96723b8a770cb371dc1429659a8ee0a0cf2cc476f4edda39a3b748338b2f214a2d12833d06716a5473658c91cb9606472657691c795ae471656291c3955e3b1654d8ecd9cea2a2a76aca3320a939d680f8e751daa3b3452a8a311d8939d673a8a7ea03f286c75dc9f514113af64c48ebca0bf261c75e4ee59dca417c75d8d0ca0bf417c68a4ee59dca407c75d8d0aa03f417c6894fb19f62333480f8cc29f633ec466b5069a0d2332c80f8cc0a0d33ec466a4eb79d6e332480f8cbe9d6f3ec46694e7b9cf641846304e7b9f3631b275cceb920c2317a75ccf9b18d5417682e906118b541767cd8c669d8f3b1c82e8e99171941768328b9a9d8f418c5d44ecf9d9e3b1c74c8b8a9d8f41945cc4ecfa0c62e9a768ced11d9e3a645c44ecfa0ca2e5a768d06317493b6676c8ed11d322e1a768d06517293b668318ba29d2f3a5c76c90a516993b668338b5a9dc73b8c76c90a516953b668338b589dc33b8476c90a516913b668338b569dbf3b7c76c90a5168d3b668338b549daf3b5c76c8ec914b23b4276bce751505415682a8ed71d9e3b1c52b50559cea2a0275ecebd20aa417475c8e7b1d6e41a28e0c4f7113546fe17588a505be1d3445151bd998a425466351bb8ea213ac2b4911ca08b1cf41648894a09b16942d485ab0b4e394c825904ca0871dbc3b890430d3e37048224ea79caa128424f8e4d112a07dc75351b99cb2046407f80f0a13f308c6129025213d42ce15190b2a36f0a8c450882b216546d672b846508c146ce11082bb20ed401e14a82c3200d414672d9050a363395c042806900a13eb645483c31f5946be454820b07860eea8d6c0a3028e067c091818a9f6f39647db51ab9cae01b40284f7d9cae015c10680509fbb396408b810101e138467088fdc9cdf39bc7be51a9a0de183a8d3d06f03653a767318e9c9e0b3c144545075a0ea229a8d2c26511de099a6a2c8951a8a350406851a3913e3f144708186a343226c2c589170b11467e1dc88a89bdf37bc44b4f499e92228a7afcf5f113d467672f8082a3370ee44545199876622a28cbc3bb1151465619888a4a327168444e51918b3a22728c7c587113546362c2889aa317162c44d51898b3e22728c3c59b11393996732861aa30b150c44b5183846a22828c0ce5b0c4d39a673487f2a2ff1d94451517d8f4a22928bdc7ad114945e63d388a4a2ef39ac42e51759cc619aa8b9c7a3114945c63d588a4a2df39b41fd516d8172224a8b5c5e7113d45a62f1889ea2cf397c24d51658de222828b1c6ed11413ace73c8eb2a2c3396c0e0515f9ce62244242515d8dde22828adce5d08a5399e7338744a2b30c6445151579cb203c28aac2331141454e11b88a0a2a308e4450514f847a22828a6c23b1141452e730851ea293395c02851478166224a8a2c0bd1125450e05a8892a28302dc449513f8176224a89ece55004544ee0998898a2730c844515137863a228a89ac31b114544ce18f88a2a2630ccc452512f86762292896c339114944ae19b88a4a253398408a5127825e2262892c36f114d448e1b488a6a2430db4453511f86d6229a88ece5909bd446e0b3889ca233059444e511782d2227288ac371114d444e3b388a2a2231da4451510f8a7e225a886c539112d442e2a08896a21314ec44b51078ed6228a882ce6d10e5440e40d88a8a203207c45450ff902e22a287ec5e9113d43ee2c1889aa1f31d8445150f7904222a287ac81d115143ce40c88a8a1e3032444a50ef818e2252876c3b5115143ae0c3889ea1d3062444f50e7830a227a872c4c51129438e72b8460a1c312fc44a50df898e225286ec4c11129436e2f5889ea1b3130c44a50d78bc2227a85ece6f07fd41b61a4834f11653d4644e85a71ea13a1621888969d933b247428a37147228bc5168a071126037450b8a1d141641b44f8809913e53a167428a17217a224c5038a0b20da27c404689f2a1ab067c0c54fdf98463f7c61250d384ca3c74137826b027e050c45950d1915221342b89022a03322941f288a5020a4062867c0a1013a3932866c2a90525432e44c811901fe39c2864c895035200d40634f3f9e7e228a863c2dd1c99431673783fea187033444a50c186de229a834d06913353a167428a209ed73dac67550bf9ed633a285ece851445417682e89c6a0ab41544eb50bb913a01bc0d4905aa173228431d872b0dd542de44d8469216b226c2d48586a1672284154863b0de542c65e9820117a942be57f85ad160142b644d85a709da162a855cc230e1e3092854caff0b5e2c02853ce631ca142965a1906f1681428e5868b0f15fe2c0457988e915d542865e986b317a9427e38c88b4a13b39cc036909b8b32227284cc28f11aa0a5a84bc5f30bc542563f183891149424e0828338a1233bfc1de500fa01e10e444a508f914e0ba4846c38720e9422e789833911de0cda844c2150529421e234872b210b3c348268e52a107028c0c55081826a226283fd06f0c06226444a8391007239c283ec101113141ee4148825116941e61038294a0ef0a54478828ea0eb0dbc4798366a0e71c2c38388b4a0e31b0c3638f039e0622a2793c89d09023c9a837d06f20e206c444c50718c122252837c89f0342069c44e860d11293a260aa81531c9939fe15e82bf112a3a3624084be9d170cd445250198722) (ReplayFast.packedGroup 6 0x4c5660d8c30a627014c8a4531198364c3e6188c42a593229c0f892c8a61b3e748e99207176e483c5e5921117c248545fa92f9180e329c60d8c9718623214621930b9d7231da984c89f03464c1e08d8f3a9b87370c6de90dca60b3c3472986450d514c0e1518290a60318d43464dc5a212371488552ffa42a31dc97c92fd990a4bee64b8ca6a5f347948308f6523ce3b6c7c68ec8a5ef0cfc45952f58b52394a96dd2db11494bce0d288b2a5e30a3c0f981ed1d114bbe14a88f505214bb656e8af2a5d7153c88652e9a4d6229a973c68b12661a32972c46721c54b8e453838725994b8627990f8a5bf16a48c452dd9be2468296dc33f070244b296cc5a908f2462296bc09705460a5296acffd1bfa441a969c42f0d16373480b52d19c0637dc8c94fa58c76371e3448dc70d213bf64508efd1df611a47d252c9a592229a967c47d21c54b36453811b1f654b2e44f818d032e439a964c11b071a3eca963c89d07ca041485d5015907a405445052c5a1f6379481e52c3914649dc94652c19146225c27987d922214a5e7899296a4fb49f444e52bf914220e485c52bda3320f7444e52bb8122025472652b98be64a742f652b7a12a447a95ad095071a1a7a959cdc922194ac60a8814f24a14abe27887cf21f14ab644e884d24fa411c78692ab89fa464a954c8a1039209b48a752a78c7243e2952c0e901ce22ca86bd0d7124e45aa951c62b0c824602950c2bb01160a627decfbd11494a7e7e48898a53b148c2908e4ea53710b474952998202455a94bc8a5020a0f9480c86a70d4607641c99194a52b228c41c863b22fd4a4e2908fb6a52342541c6928e9f03227427e8f80a51f394c78686470d514a364519107222218d42788e529c3b444470e8ffca517411c786928989e24632758c8a124e23ac2943c7490e96393a942c62f23014a0e4508469231e37ac8ae52818236225c2f98e8321b549fe1bc926aa4fb11d42d4927b9f2224948c45279827204fc78e52778f6a1edc729527588e246d2939d1bf05a20b94451882d21e549c602e8892a4df41bc0ce916aa043227488b88cf20413f6e44c8fdb1e3549b60f4809524ad49ae89188e32229431e16d90c6a4d306640d588b2a4cf07148b0526583aa45827c3cf871151498e0a8814f1c9949860e39160a4bf03fc8ab525d85de0bb4726525b85c649661e183bc9fe33fc44525015a02a0f2c4514fef8e8e3fbc1bc88a2a4af009c08f913ca4ab12748715253855e1cac450525183ee07e4726524f8e9e1d44727524d8aba226a925c74f2493192c8c05247986230cc7d59245982e2fe46015067914a0d041e9912ea28b224c8a288c922813b8676e91f5161648d474b8b1f1dc241948fd8af720ce2ed491b9203161a3b445ef92391f3a2c8c5f98c05239e474c5db8bcb17c22fd46039209183a483c61892111886485475c91e518ee3d946428ed3192e3b946538f8d20c2479a921cc7f1929490663f8c90a0bb31cc627905ca47f30a461d523d97fe306291dcbff182548e65ec8beea0c7418c5e15237975e2f0a768cbaf1791419e8338ed0a0cb419c8325235960a2c6a8e2cb05164147368e18aee9dbb2b645774ed995b22bd2762cec5158d3b7e5468aa29ceb39d454e51dd951a2a728f1d1e123c630f28f0d1df23c230aa8efd1db23be30528edd1db23ba30028edd1d923b62fc28ecd1d723b22f6a8ebd06323ae2f12831d0631dbe3b6476e8b72a0c7418c5d84edfa3963b7c8e68b32a39747248e58b1ca393471c8e48b06a38f470c8e38af0a387470c8e28adaa3873b148e18ac89d8b3b347628ab29d9b39d47668a9e9ceb3b5473a8a8ea12f046c44f8121212e225a798cf31114d48ce72b808f00ae05240284fd19b3e366c7e84fb99cb21d442ba8fb89cdb17ec73687290fb620dc43952318c261422917c73f087d48b643587e8a45721ac392522990d61962913c86b0a0d48964358486a44721ac21e522190ce155290fc86708dd4876433872e9ed70e541024ebb87e606d280fc3f1032941561f8802a9d973b2c50e9055203e28d276acecb1daa3aec50f4fb19f623daa8f4cfb123d147968f291e8a43732746565219993632b290bcc9d1955485664d8caaa42731e4645521198f23222907cc471cf548366108c36a417307c61b5209984230d2903cc1f186948165fb8c0ca4072f3c5f2520197a22f928ffcbcf17cd47f65e88be6a3f73b1c5dd51d5a3aa2eea74bcb271d2d47e65948e96a3a32ca48e851f795fa2c428facafb162147ce57e8b12a3e32b3c57251ef95a22b9a835d06b157d3afe8358abc9d973b2c75f89f89d9727d45064ee599fe3b92764ccfd1dc93b4e67f8d029db733f468151eda3da2a9a743d1ed154941ae8f6906b15513b5e76b8a90a3db47b47438edb1da63b247658a5aa3db3b5c54a51eb9dae2a4a772cd011dc93d966798f649ed7338c7b551e999c23daa85fccdf217d479e66e90be9f6332e47d851e5996e3ec2834ccb520d1418665990689d6f32c475b4e7b98aa39ea75ccc531d713e6e6288f9b20c231727cdcf9b18d1478e61391e19822477e5fe91dd97da476e5eb91d99782475e8318bac9d8f2df476351d596fe3b1a767cb7b1d9d474e5bc8ece9da32ddc7684e9996ea3b42832cb711db1418e76e906320ca2dbc74c8b84a0cb41945c95063a0c62e8274bcb3d1d2d))) (q (q (ReplayFast.packedGroup 6 0xe1c44c4ee18f12440a8dbce91078e453a980cf0d2602394a7a8d195225a073c6b58e509bbf225444d889d1bbe16a423a900f1f2239e489d4ebf914e4eb40f88ec1112e227c0fb81f915a6226c7448cd903d22efc44e933105460a1492988a121724e4499b934d09da169c9c7903d27122a242338ebf114e0e1c44c4ebf9d7e046c44c4ebf9656227c04b8f3d114e46f46579331224a1f741ba889915864dec74a8ed723da2ae45668ae1140e17ec75f91f12752323c44e85a71cc23dbc15188a1268a2fe492982a7053a42bc9a390a117563f8c574905f113e025c4f88c6f18722fac58b81a50346065c50b88b325ee3b2c73583d3225a3b7c7f98e79156a4c9c7a8919315322b2c7628e7310922b748d28f4d15e609e4348868b184a46dc316842d0a6231f47278ee10ffe3c9299bcf0d266d359e8ca912f1abe359c9288f1d27614d4e822825726a54ed69568f12a7672fcc97fcc0918364bfa9d8cd4b04c54ebe7868e530c6a1a429d4d3a911394eb69989291113d4eae3a391029fc733bc7f1884d11494a4644d889d012e426414890450546228444b939124d6226444e88a725c64b34452929127532134955526b8546228415288a726aa49aa99ad3350d214d563589354a173228445187d509e618ec85c8f3f0d12119c216924ea74f0f6c1de4ddfa73a377c9c453a586ea22ca983c89f033a4c1a6efcddf1bd243729d1c24304823fc29d0cc9924364be49cfcca719523dbc6468c92a62332147f88c7704a63ae46079310a71b3c3435186a9086a4a3c9c688a4a4e34e4485a88a124e23dca745ce7907d21e6c45281d91d154e766f18ddb21b94e6e555814515594e6645280fd068a3ce29cbcaff0b622c029cad2f726b94e4e54c91dca723226c2d4846927114e3e44d85f90b4a46829aecff1225a09046af935d1ee54e360ec92f71fe14e2e6018c1718594e2644d918d123e463a7e9c89d1e1a411c7e9538788f6426a765ca071d954e16185912ca70710d494b53819d0a450a9bfca991d0e2aec5508a891dad4dde44d8e5d1ca616a49bb918c9d7b4cbc44d505fa0be3a1475e4d4391364cac2d384ed1a864634796916ca6fb2ecc5e3537b9556151c556530b914a3f8c6048c1b26154cae44d85a709da4cac8c65379993e1f3c65053779e5a45b46a19142a6eb228402d82711ee54dce611827b18494dc644d889703224ca42768dff22154dbe6408c929d174bdc745536d9db63b22999cad515b937966f29332a6d7119c927536983463cf29b3caff0b662c027fccc231ff230926f2cdeb1bca4572985d20d248e483c9855365a31237d484d5363913613b42fc903ca69f07548ca53438c5a4602760c89d2662227c04b884f114e3b04453934311353b0614a8291208a0aec12b825303ee07e444a8e891e4e4cec240889b1cf246242d48e53260a191484a8705232a1c443f087df0f0e440c412889d10523b0445a53438546228444f8097105e4d0c44c811b269d4c2e9088c4326964c2c6425361914a44648968341201a0cfc0b788b2a6bf051c0a48e4ca6bb3524726526ba4d62262788c8a7212a3c44860535b81ba456a9acd355112d3fde35189370d493c4684a86b11cba20bc80a882d1142228c96b82a31fea411444b8f091ef63c448a78d4900b649446af8d5d1fee35fc8068e51114a35ac789900f22754d5e21a86a2a6ab10bc3ee92e6a6a710d479386a71cf219448ca53519bea380c7bc534f913a227c99d889503463cf49a6c89b0b4e4ca29a5c8a5191e3dbc90a8c97194e4be29a4cb6b1ef62db29a3cc4b24a631329a2cb6b0c7a2db297bc34125ed4d0e15192531df94d0631d876ca67f2bfc2df8b00a5e3063c0c688b2a67b138488e533b909e12047938df523114cc644f809711524cc499d88a9113e025c99e82b725e14cf644f88a902aa054c9988da51b4e3c34453925121324b8445292e311314cee8cc933b056e0a3c0f888a6a6770f6445283d7079e227c04b8f57054a0a440f488a69eaf36946d3889f012e3c349708295053a0a9c9298897085e1a2c3ee8899114e227c8d1811b031a3d5c89252e1a08a0aec789843511294bfe9069247241e310c9088eb925fd4c5e2d29316a6474c8c4525331913e025c99882b7051e07c44535331913e025c99882a5052207a44535331913622a4998919907ba22741ec88a510aa0f5c1e790ed113e025c80a92ab114e225c97092ab11320a8c4509253054e0a7444f8097114e225c8d1811b0322063494188b3210a0dfc3ee90c0a5c30a5482282bb0562225493e8e53251e425444c91a30236063c0c690c111660dd43ee88a30c6a1ed497053398c661a4470f8fcaa66f394c8428633266b244c3475331a6622262999d33323114cc6454889f02aa054c04b9331208a0a3c92888a6a66722842348de122b94cc644f88a91136052c0aa8153012e229c08d925125963ecc891909905224b8c84a838b06fe364415d82b105462294459889511420f3c93e9197251e40541df88a30fae18ec27887b721f14aae44e85a725554cbe2798896a077225c0c8903b11354cb67969142a6573cb48a153299136064481e84ed112d4c9e5178a2d01c203947285325a23a393a991c1d51fe137f66fe903ca6334c6444a5321871e42f298fce531df64c763228704a6373a0c44b5319834643ba98bc5ab1169) (ReplayFast.packedGroup 6 0x226285cc3bf07794dae44d819111463af482c936b1e7d4a4644f809726620a4415188a1252220bc44d5291913e4a44998526b899e133445a53ad914e48945df9331113e025c61c93ad029623940a3814919b2494484c829105760ac415c82a50546285c44b926b2172046c44c50b995a62b0c44d88a7112e3a545448ed723da417c4f88ecb1dbe2aec5668ae120d647c492988a1105e42e49a290a1268e2fe45d58fe5237a32bc6378beb162e227c7d991231e7a42546c38ff5032202c49788b2d2506281c5168fed210a3b348fb934d26524dc42768899156e3a5c5758f771bea380c6da90fb25c62b2c8fd8af719423de423388a5191a2b749018b0d0c9e3c447878eed1f8e2292788caf31f3a2c8c6078b09239e2c7c8e990a5176e3a645e58bb317c22f1c5fa8bdd17e63c4497f53ad914e48945df91bd195e417c998889f012e27c46378ac318722fac58b889d15d23f8c9d68e25114a323484581f703f207a47448bab19b2226c5699347214220bc41690af11422fec63e8fab25ae4d2415d8895142e49f495692e11d823ea454c8c0f112e2a2474a8ed71d964dfc7438aa123ba2b348358ab723de2b8456591f515ee2b745868af316462c248e88b1f23f63b8c901930ca1174cc49d6889f012e0a4415188a1105e226a788d34118f938969d688a7244a4cc444f88971c4a397493581e911361ac4417882d202a228445192d705464dd482282bb2552403444a8e51086a1a8c84a8f1121160d846b191329c4b4cc49d688a7113e2fac7608c0f1c4a046c44c4e25912e229c44f8e25113620bc4169015114631f46b383871131359e574889d113e229c0fb81f9113642bc5698ac31d2a417c04b89f111424b5c15d8a171d9647ac8f6906b23e247d444a82b9056241140f4934905463eac5fd90a1268e3a2466c8bab177e46f46578c6f18722c5c860837706ea2a2476f8abb159a2b8457b8b0d164647448fd92031f3a481c90792111ace06440c692f125ee3a441e98f731e6a352479685ad24a242b46af912d109a49f48c98799251d359e9a48fab21422efc44e8fe3113e2cac79e91cf23a62edc5e58be117ea301c60d8c3118863ae463b8c85269621349d4927d251e1e6444c9193032e16b497b8e911bca22ca712d2e3113149ae04b926b052148960f88e3b856e42626f2c3d31e694eb644e88a72662227c04b93ad03e207dc0fc81e91d12226c44b8de50d6210bc71d8897114e4eb40f48de5113e489444b88a7275a37940f886b12662227c82282bb25c2225421a86a30d4e42549a98e2503b2229c84a81e9085e1ac472e8da9113e07e40fb8e890fba4d543458e1111423ad46b3922907ce21a487a8e391c6a218a712d0c102362262912d2d711424d549db90c10236226271dc8a525c2213496b8295220643d4450925325ce4d547ae87db209e3694453889f012e449484a8e3b201e10d475f8e8f01623cf271dc8a1113a3c4c7fb86a51c761e344319193213621a42d585a5244a22d4712873522ba119c8af504f8236226275fc4351132068c44a53b7870e22626f2c897113e229c9d681f703f2226c0f48e8903e2227499880971bca229c44f93b7023622629dbc8a72762227c9db8191165a22749a6818d031e4cc445393ad03e207a40fc81f71d12225c75f8097052a2a2415d889505720ac48228ec1181e226c8de8caf13e22c5c89287dd209e0dd4978935d24fa49c41209066a6bb0f4c15c82b125ee0aec50b889511363a5444e90af15a62eac61c8f0d1ca6398c9958c7d140e226497b9045268e33648508bbf15d222745618beb271a3b8482f8ecb23d647b476f8abb159a2b8457b8b0d20d647c48fa8b2323a2473c8ea920318de4d749cc9345264e474c7668bb7156e2f2c5658be115ba2fd4579920526162c245f98b1f17ba42945e38e991765413e9a68179113607a40f888a3207e3af482385a91ca64c048278e1d085a1a9c927900f1cae350a6f2c8a5109a4ea4881904325ae39dc4508de5266d410e45293a9113a213482282bb112a49f49da928f208610dc3c393871f7d3b864268ee0a657226c81f83110b5a3cd4120827920ce191c74e4d439ce2357c92853b7913e4cc445393ad03e207a40fc81f71d12225c75f8097052a0aec15c82b11d82303c66c8bbf18722fac58b8f3d276e42845d5889d113642bc5748ad315863a5482f89f1142e3b2c8f591ed15123b7c55d8acd15c22bdc586906b23e247d459191d11656473c8ea9203268e3f8c45391bd195e31bc9bd84ed0b4e4ea46a1932b156a4d8c9c4903d191e3a147558acb1e5a17ec0168add22da3aec5798d711612469c58f8387214a449476787dd176e2f2c5f08bf5240a46dc1bb837511664bdc73583d3225a4d7473c92e71f46464a8dbc8a318f64de497f8bf317ba2f1c5d98e9916d618fc5b653b7a7620aec44a82b90562411445381f703f2226c44e8097224a1f749db837706ea46dc9c885a908ea49f46ef91891ade22641f39394a36f07a40fc81f71d1207c404b8f0d1ca646dc7429381228235246b8925111664bdc6af83d3225a2134770928ea36f4b9c34688a10c6e22640cb91b711654ede44a889b113a228c27993b71cbe36b42d4847524fa377c9bb91891f220f9c73c8f50a76f228c0f48f0d1ca618d470e90f90d1a1d1c3e693811a9249446af8f38a763)) (q (ReplayFast.packedGroup 6 0x4d148324e99a68a3a628e4ce9520be472459051d3a68a474a8fdd34523f53b5e74a8ed6a3db3a548f651dba0be4d1474a91db1825475e74a934520be475a831d05f1d2a4d1483151cd9d2a417c8e651c79d2a417c8e351dfa0be4d1474a91dea3b3417c74a934523b22fba73ad05f1d2a39d28e5ce9520be472a9e4d05f1d2a472458d4ec59d2a417c7624ecd9d2a417c7664ed59d2a417c76a4ecb9d2a417c76551c39d2a417c8e18af4a3e34cac8f851e5a37a47927d8d1bd1f6147a68de91e8a0d346f48345061a37a4182909d349242548469a492109d734d1c75c4e7ba68e312473d53c7a69231d29e2d34918ed3dee31e8f7b11414f0e1f08383058206b485e53c18206455a9dfce4d1d464ef60ea825ea22f041488b53bb9142393c8db862d20014ee609181251c994dde8518ad315b945062e185bf1ca54e564528e5324ee191c7c24ddf8fc63eca7a5c1d91e953e8e3269342a2bb458c499915ca36f1b243658e4e9d9f0e1c0808e70a34f21349d5c82b275535c644a808b21853d4e44b91851242405a893d12711c63d4a75dc8a1040e3c747b95363914e0e3408f8fb29e5b3cb444d4d43915215c442790fea0f30a8c83c530b91420a8c7b9538b91422fec7d5938aa4e322741f2810522314d7693b87471f79457e44f8571113e3f8430189270bc148a63a392772221359e44f811b033a43a26b1cca719523fec6478c92a61b327c7358ca09dc7417c74a8a991d8947460829080a16342c45e38bab176547be555854b112d3a1e8de8c99273e486c8f4906126ff3d948f38f8d1fc53b068c3892921354ab68229007052e024492853878c0615bc9c3508b8cda19bc7274e258abe226a97fc5a908ea4642776c7b906ae2292788c1e91ef30a947adcf5b05254c462f9889aa0d718c47fe532b9d2a2a24995906aa693229c63791bf18e13a5644b8e95113546f68de88a6a68b4d149a488a0a68f4d1c4494fe39a0a3b92995ced723d93b860c88ebd21f54e3604b93029f0f22a41ec8f869cd71f3c3e68e529d63226c44e85a91d624e227abc14500663f02758cddb231140d644a889d08ea40d484d84371e414aa69ba92a91ca14abe95788a2a43f18a475ac643230145c651780dd145936d66da91709c23228c31a86911c4243e279ac2a305314d4e3178ffca6734ce445052d9a5b222729dac84f10ae465a821cdbf1b924372827c4e722114b7e44e847525bd3f567ea802f22794ede15b90451e1a4b8494752899136169c9444d959136169c278903c9b0f1f5c994cff511454cc60e393309bf743ec6fd918ea663074c8b053ad913e025c45393ad26624c1c44c52918c9a393a998c8a7113e4eb499892912652361c6ca812324a24edc96b88a1105e226a6cac8a703d2365482788a49b0f229c44f8d87023622626c3d331113a4eb494893291b0e229442688a7244a227c04b8fc5031e063444d882f105a40549d488a111464b5c151904505760ae4821889524fa4ed494784370d3a425489283751d223dcc8a7805703960c4c92891811cb2455c7278e79270d361e453889f209e048c92893b725ae2284417889aa76f025c142889b105e40544508f7d00ae09148a8504f913e025c7e2818f031a226c417882d202a228445192d70572226445082a3114e0e1c89283751d223dcc8a7805706263f749285329914e4a440f4889f275a4cc4994904f114e227c44b81e9244a4edc45381e90d62227444f8897208a0aec15882b9050a4b846c3889526a610d435186a71e6a229c0f48d8726aa449408d88989e6b3cd408d88989e6b076444a8435114e227c04b8897085e36a46d28fc52182064479a87dd1146384475e90591d6a443432b8dc9243e437423d8eb0a76f4b5c4509355276e046c44c53b7914e4edc860504f914a413c6ca5329914e227c994811b11313656453889f012e225c21792250d624b8496b88a125ce1f6c14a92531eba4d5479d90c11d7e36547898f571cd64dac44a930911314dae39d8ea10e6a4ec67f4915aa3ab403479c531380c24c4a6dace1922e54ca6453929103d2227444f8097275a225c91293311f8a4d3444d9329208a0aec15882b91b6a2c5c44f93ad012e3f140c88b2d15d2227444d90af15a62b0c45388971d2a2a2476b91ed20d647c48fa8e97244a4a440f490a117562efc82f933113e20aec50b8ecb1dbe2aec5668ae115ee2c3459191cf23aa480c9d8934d0322229c91281e921422eac5df8beb268a42dc7fc91d31ca62edc5e58be117ea481444c88a703d248949a68191216e3c346c390c10fba4b9c216936b05620ae41ba92f107a642e40c7818d25ee0aec44a9045268e025c61c938d1dc23fc4896825304a204046079251240e3df49078bf9180e4d344539225032242dc78682bb112a0ae4158818d031e4d1c8de8caf18de30e486087dd25ce10b49b592f706ea4bc41e9932b18fa484485c889919b24bdc8228fe318de4e34770931126954ec69d8828505720ac49a688a721821f7479a8899032207a44518ebd258a394c98086351c3a10b487c8747249e1f3472b9251020244ac127912c9b6b22544529043109a49f4881928f212a43043ee92c306ea4bc49b8c3cf21714ca69a68191012e4b5c14a88a124a642dc99b4f359142226c0c6818f25ee0dd49788e9107a60f1c7b98f351e5a16b49c44d87870e) (q (ReplayFast.packedGroup 6 0x442aa60d4a5191a229476c8b09163e42945d98bc717ba2fcc6018c17185a50e47638c9724363b7491a9065246e48e491d923f1906324c65490611f623d949b68f8d217e3adca5fcca3194a3fec63e9240a7d7327c65087c527d552f68c2891322155066a0c889aa977226c233856b21f552e62f885f7116952de7318e52a7f3502c9fc54b588fa4382a59ce791f7152c64528105281d52be44f811d1eb152b62b4856b1c9d40165e9900517a952ae27f911ca95322640ce811b1e55529e03782bb04bd52965969475165547b68f68a991541528e5f5822117d14fae64f93eb1941528644d882d21f54c969279324a93f0844981549d914613cca4dc63b293343e44a08ffca54f228c41c85a90b4e49dc9538e52a92f40544159150a92b134426b8e529af30a64153829d116535de6bb8d79229935fe6bf8d7d2299524e2ab85650ace227445483db04223e52791c8a507b63c8a8bfc8a322fe24d488854918ace226aa47c49d093e393aa46c6710521522e08d818aa88f3a24a239156a913301c6538c1b192e521e6189453282151f610382b728f93ebe44f8faf1e7951f60f2947ca90b37ec7295483a0de06748c45481a87251fe6168c2f2156303c91d547d853e0a5aa3dc0971e2147ce09d81431e3947de8fb91f315fe2c0457b8aeb11d22ba2a3cd0092331484e451882d1ff93a6644d882d25894f1604b944122d14d869b0889ca09f225c72a913d1c9e3a148274ff59fea228a9b5c43526d54a2e945889a9cf739ec9e252119cf64842852d0a51d3147b68f68abaa78b4f149094ec7a78a321a7cdcf9b185231028f1d05d268a417c74a91e2a3a7474c9a28ec7177951de8e98bb8a78f474c5db4f9b9f364f1a75ccc451d71513e052944ea8eb225c2fe889a9ea33d4445254159126035ca0a913ea74336849d0535da6ba2292914d22911454a0e941889aa66307b41079330a8ab0dd4a2a54038d86500a97fd2ff11393e8e3368fa29d9f0464767547383223af488453aba75622a28d3d1a711514cee99d889ca5c30adc970529f9d064a7a960c37925814af62b288a90ace155c95e524b8d9e492aa38c56308ce495292bc1eb24ad507616a81d524c149fe45381e924fd424e45283db21254f560f382e727a940ce64f8ca1206650729f5c35f27d5414616d8209038e4142874d0e9113d4a661749298a2bb45744505127a24e22629c3d387113943161c581a52189435e86b889ea8df15842738521223951b62b1847108c649528f7d1ef15593b7e8f58edea8d741bc30190e6a8d3225403190c29d833b0444e546781460a52a32c82f21e9518e42790f4a8c30b9c1748e4ca8bf1594879545da0124582a2dc82b1151516627390faa8af22a4361884b27555156451889709e61f6479f545398863ae2a28c0372279513e0538e4ca89b13ac88e544b89e6226aa24d06f1e793fd689a913928323fd48845403905e1574a01544785c20b8c726502d913640b487d5445913617f4279902d1dc1510e04d809f1c99510604c8892a87f225486188c71f99483e9079210a87b3fec452543b985a50e69e38c3f1f3550de3e48ca09fcf2aac7f38aaca86b38047294d63914631ec6408c99243647947b28fe31f1a479c6b19060a867306c987d30f1d7150c67b78fa9114950be5e988f717a948fe91f905ca85b22a487689012335405680a889aa85722540cf90c2a05b24a48165429913a2ba4857942795e62c22a12c8a5070e44ac477940c9e8b02949284ed59126281c76a52fda0c24f1497e4fed9fda3d14459512da32a35ec896507f914613bc7fe507da0fa41fa854caff160242a42da88b4a847228c4169228a0db036406d906d1ded4e961bb93a4a1472c3c8518ae915e5508610583dd1ffd43a687488d31e75507e0a5814d21fd4d9e1739264a72f4e5c9b38e52a83b0d4c4595013913a0f948094fc38136505a81ccc9f194240e47e1541b95fe4504580541989ea225aa0bc06b2291505604280871c994fae1a3835d114a39443e193eaa82730c46538c43192e3ae4a08d3c51909503e45283872329503645283872259502e1aa87b91149502645081c9280143c687788d121e14a6608c9298a80f226c07a8897280b17cc87d51c19146470487c5403909e208aa00c8a1229e23248a953ff9b3a36649fb889ea7fb180c84d53f5a7ea228a9fdc06f04c93cb67968892a7f339ac72e8e50a7ef17cc94e9168a7eb45fc4909106a7e715c44268822a7e3397413b8e50a7df03d444b889b0be615949f6c82f21f54fae72e8e52a7d320b441153e7913244ec4639080a7cb4b1473551219d0644829a9c8a31c9e493c9a953e3a0de464a9f0c89b0aca416269fd3db1a7e406c72853dfa1422f729eec2a3042a4bba6e3c6911b8e387c7294e259c4a053444e53db912a035403290c2a7b322a40a58ef29e6b081c04b82b71e694f5e06c80db11654f5610481d524cd4f4e6bf8e50a7a301b47be4f8f91520f0c7c74ed59d963b548b88a16a79f3ba498153cd893e148c21b929aa76722848aa88f9230535ce6b98d6d1e354d267308e52a743493c94251bd9ef6422c8c052f9a5f246f49d052f9914646f464c921b1ac64be29a3d1bd268e4d245f18bf517ba4eca9a5d1bd26954f2e8de92f8a41f4d1c907505da6924d1c82e4eb7a37a3ada7cdd3471f3547ae74a91eaa0cb) (ReplayFast.packedGroup 6 0x41da9b6d36d1d6e568e85f8f8ca6931c849a455a19dba48d2acfcc172b3b2f74aa28c02aaab20acaaa530f98364c3ca51559b981e2bdc9998b2329de4f1c5798b0924022f2c58f8be1214a54fc5d99205268f2f1c9a35599a8264f2aacbcc031902305ca1d53d3963e42926a9c2691aa64f4aacacca726ff41849bf559380de4322ac8d44f0315472e8e59064ab1f027403590eeab1b4854a0892fba5f64f2aac5c35d06be3942ac4c08b1e21561e1119366a983301460b947f298230b2ac2c4ff2899560e032943ea4af00d40439256ab03523c72784371d2555fe0cd8e9aa06313b42f98df9221610b46ff94fd234140ae8159030aafb13b48d0557b80de43c2abcc5f3113555de41b8835116955d694d8e4eaae7393cab8c47d28e148e691b9238aadf08749d6556d8ab2156c727556b8e1a4572ab4c6390ed953de15894f6aacf22a41089506a0af226c41c9056aa6f2bfca928b009adb3cec6b68fc4a5074a0c72954a5a94a477c60790ab247d4a8610e82a5254144de89c9137202a54daab2c0a323b1558e44f80a326113bce10e8ef2aac316ec45a555fa0de43a2816c89b107213cc8165557924a555a740c8391d0155767449198a49318c4924555baa4a39427c5c73b0e6a3e2a9a5cfb1217e4d2aaaccc2304ee3092aabcda91b5a553a9f8cc23184a4dcc9f88ff8aaab18ec80055538c6219348c055519c32417aaa7c8a524ee45ec7de864709fa394a72fce5f1ca5552e15d954aaa9b081c752554b9d460a3a872d0e51ca54eee2b4856b277542e61e890b8a0c7418c91c51e1984609d46124e958f7a1f0445a54d99e1a536282fc6a5122a1aa29a2c1971e79417645483bf079a465a8f1d23f294a53067d58bf8a9873f648ba534b9eca3e349b654bf914a323464994bea3cf479c7c64fe3877e0f044594ed5843a4892a48d4911da93f967f28fe2a9cb3f94a7252f99fca3b1c97c934b2985528e7f294a32981548ea5194912a46478aa52d4a32922548ca52905d268a417c74a91e118753a5ea518fe51d2d358e7f28d62aa933f9497c4e879fca3a1a9a3d4a31fca4d1a771d52329223b8aaa3cfe526954f2e7f293caa473528c91c51c9a922548c8e45205a94648127ced4a31f39476ea5194912a4652948ed5063a922548c83151cda922548c8e651c7a922548c8e351dfa946548ca4894a523bd39d6a488e74a3975244a9191caa7935244a9193c89d8b5244a918ec49d9752447654fd7aa463f5a8e1d5232922470a8f8d52323e14caea91932b159e2b9a7b2cfe51ec93e367f28f8caa8b528c5f95543aa462b32aa0d523159554fea518bf4a1cb191c94789150d493f3e7e790e4aa7b1ce421b869e9e2f22a41df83cf232d40c68188f171e9954ee454919711ce43b2a9cc29111ae0a5a97ac5a725e954dea0c90faaa6b03e48ab51d985763e5a6c6d1591b1a44da6c5c8a311520efc8cb8d8b2271475ea9194a32922475c91c942f23b14dfe7f291e926fd54ce7768e5f1cd554c61f294b0aa5f13ac909552daa4652445448ec4aa570f7c7f955299dba47168e290a4a8bf22a4416945eaa4f4054188863b220d47ce1888315230550bea178bbe9fcb3f948f988a519da21546774fe59fca22728f9cced07ce33ba851caf9214538167029281113149e693c91f31d2137f67018dfcaa4b16b40ba889caa472b047128ac2a6ef22745758af726ed548645483c3042243b2a8fc097054a0a42a8ec8a9043a0f74a7f551b915208447c754ff915253fc8cc5519a18e448aa8bd411192d48d691a9064a46701b41069232aa2b2bfc0b98b00aa270af404582929d9b524444a8a1922e23b32a88cd87223d543e45382d924fd54361ee90baaa173b54a48c9f1288227caa62cadf15e65312712ce252922227aa84d3c71795541e1e182d91f1e239c8cb55058546540e0458294aa0301b412f54ff920e4072a7ec5610ac6393aa7dc4810e0953e608c811f1dfd53de14e8292a69309dc38e9348a9eb09c403291a4a9e742945848b1e9ad335a472854f1a87232028e7c25f11f2098287bd0f721fd52169c59438a16b42d4a424d55a30635548a750a5a94a42928f1d4a523c53a5ea5291f715f23a5c58691fb1646480c8e78f9d278e481c5e5920f17c248545fa948927954196a529064a9df52948e751f9a94a47e2a76d4a51d2d475ea5291d6a0c7529483151d9a94a4762a75c8a1105e400287bc92b21ed4d269a48e50a2833cb4871856b113553a6a7491410b4e4082a74ce53228216a481054e7839a4582a72cc8d114a3b1c64b92f9243632049e58c7d1ff6329aa71c89f033a3ceaa70c0a1006a44f2a15c06f2855537e082833ca9bb13fc73c940f1131354e1348d5304bd36d6452884d09fe36d2a6dd307113953667898ebf251d535e454882f0d86440aa6ac1f1071a3ed27f1cc03183a4834907921523ca3d947f18f8d23ce41846538c972822514c618924729a742ac6075333961a428c8579332a9a3226c82391a09ec30f741ec8f6111394f8e79e8faf27c5533e9b98ff91cba4032a66c8a90ae2218442490f49b8f3c34842842f25cd379e6f386e50dc2371a776d40b1dda39428dfd1bf114d532e8a0889a9acf227c6b388d3260d5326555854f15594cfe99f889aa98f2f4c35b8bd4a98b2c2c5698edca98731ec64053f99dda4fe2a1acdc5286a))))) (q (q (q (ReplayFast.packedGroup 6 0x47fe5df920323fe2f4c5ea94c717961ad49e393972d072c24a774f85a2f624947c256818d62417ab00c89d10a65802b13d3c72c4d59e65e59678acff13e42729324acfb369c2789394acf722540d1958eacf3303cb3556779ce649ee93d889caceb0a741588294ace72b74acd5095a12a229a766c893140e3b32b38cbe12a7d478e91a90af1135476e8ed91e2acdf226c8e690af246959b63008f4cacd72eac8508bb317c254fc9a3559b977e2ba444e8bab2b3559a631d8688accf2efc8509238a61f2efc850920317962f84a9f9207241e4c3ab32c2a52a714a860f492a0acc70a741598294acc34944ab2565fa08e4642a14cadd2851521e63e88a324123074a43565d857641e2b2dc5712205521e9079486acb3081c15196578576022c14a55199e2207a404880952a31568657495a11139551e03591a49dcb217c2fa90fc9ecb3d947725487a90e551ab2ad21518064f2c60e9412a6db504460b8c97185a4db2b29cdc91cd1594671285652331593e16c949f25624962b26c67122454c3eaa1930ea4af495c78053fb843a4feab25d251257646aab24c2531f2d591e23d90e0ac8b20e4ab555d7a38a575c8e453fb85764feab04c8952c1242929a4d349234955ae234956aa82f07dca0b9250ac873c3494784351e25590644f944f1eb158fea3b8bcaa36305448d8563d9bfe394ab1dce4f283244727c8c91b1f2156367ce95432b194fee1ee93faab6322741ee814f2b6158e62ab92f5234156a6a6095a8ac6f3b649415635829e3c12b19c1511e093f3644a80851f994e562ab92f50b193b266ff8efa9db73b6c7645557914a555c9ca5631a62e21148c4562fa8524f4ab16ca2f292a28b2b15c90921d958a676591dcac4f2f2cb12cbe12a85588e108829f2a7158863848704ac3b0874b0e561f9dfe3c0a920cc83192632a48308fb11db6490476450839d12420a952ca2f254a28b2b0ec3d92331568644d8ad3215e5682920d5a31d6e328c6528f6f18f64902a40d23d29013f360358fccac373074618561980624032b0bc2bb2c2558567a58ff0ac2701bca1f4e67a096399a864d0cf2191481676890a12b71459648b9164a6ff3b1c6b18c971ede329c90d937ea3a70adc7cb54479a6634bca2351f9a3f2474aa76d4ed23a547ee8fc91fa9da753b48fd4f659eca3b4a76dcf651db554fea9f9204ac2354fc6045543aa7e301a8f6d1ed2a8553be59294eeaa832adcaa0560f87ce229442a83e9113957d6afa88a8a94f529c44e5479a8f222a2af1d5e311415556aaa88a0ab1f563c44a55538e92554a924c6c124915436a86889caa6354c44525507aa0e22a2a93cd872a4d5356a6a88a6a37b36846d191bca74336749d0560da8ea064aac2c74b2b094cc616a93309e733ce445253cd8cde4f32767cecf113141962b6874b09fe4a4aa0ec20928393ab68078eaca98353049c555efabde4192b05c5ef1e99582615192beac0f0844a82557f912a4f5cabf88b2ac0b1aec35c9316ac0722549eb8d70ac0313fc9fe55d5945e28b4aea9326a5df084415192eea5bb37d496e4e959d2a32829fec89d09024ff2aefcc8d114a49dcaef55ff97f23a5aafec06921dd3a06740889aabf711fc97253c9a7924192ad7d5af193d57e63de8ca0abef2c549e950a5843a540aa62cb0923894a0e94194c4abdb3bec93b95ed1ca5522690a8be1279654fca4451c9a3924292afac3c31dce54eaaf9c89d09fe15648c85561878650b2813caff1602409cab0517d9c0245f2ac6d2071836483c6189453191a22944518c7b1ff6563297dd21525f557c67eb8ed8abdf2b4c9e455a9a8a656a29a5d0611d6e4d2a85fd4111902325c6498ca71946418485f55ed8c9218e48ba554597be5512af5cef7287d529e1ec821d112a529c0ea82bb00de54340a78151219e43249df55e9a822551a941d5d716114eee44d8eeb277637ec94155e79ce646927c6d453287239ec97c536da872329c640906119263ec46518f6526d939865178a2d1cc24c9a85fcfb11d6e3d9485f8ed31f1a3b92af2c2b11165578e234872122b9578623d9470abbf3ea463e958cabbb18cc355868eabb749f49558e52abb3246473e559ba142566aa7fc8a9043a53fa9f1d3e328ea463aaebd0af15d5575673194949df33be48d5557baaf62252ae9caff1602556e0b9955aaba322943da864722f5573e0d490eeab9b22a40a594fea1e301bc0d490f0a72b36bc6d48dad2729565664b8e872436320463e8ffb2b29450e6a49142ab97514ca088e86aa070aeca8155c99d8e325a757d00f1d5d56162ac9584a7bf4f7caa255c7978e56e2ad9c2bb2b655716a7691fb2b35570e6118c2504ea09e445955c1840e3a448d25347977e42849a35551840e3a441344e219c425542adfd0cf23b14ef659194ee9ddb327c7768ca0a69309ec9a44eef87b2393477793bcab7b2ad4aa04fe598f6303c60d920d241e228c6019247182e514c63d8fe52822327c65093791ac60d5c9f8943aab770894ad95501844a5402adccbdd2a893de60f28f789cc33984a4a55b788e646d2adacea124ed56ce035825eab6303fc85d55afab1632828a5c4fd0f6e13c42d3914aa82f433ca0b559997c2481ca9f920f180e485460d9598ab5b560444a55ab9fae2b7aad4ce7b28725392ad3cfd71db956966118c2526e64d2283bc2bb0146) (ReplayFast.packedGroup 6 0x1b24b4355718d8a55c2803d6f9200d5796af29550ac4707a4b114d359a7234d49cd4d3d9a7a34ec9cd5777914a5bec84957758b5a05b2bb9ce91229d5dc691a9666ab27564c44a55e9914631f4af45613ac262252bb7c89f26be4c1abb6c8a507ca3fca9f6c4e727d95dae4518747105a4b0a824d60f20913f1e45382db24fd5a1645488a72d0a43cc45291bf1f8d5da68398fc8aecf17cc44d5693ad26227a6b4d0811a8235a2bb2d68511515d8e3389738aec313ac44d575fa4a2527abaec2a105364bda808d0450e72404414a571f940e224c50b88951fae3b8c5558aad26f65c7caea522989de48a2badc565105a44028ddc89b105a46ec275858f207943569af90d4a25708bc11891389c2f225c44d84f30aba51d481f8dc525e9385670a8e170d1935de0808e4c9aff35fc6bb912aaeb32284151805723055d5ea0c8f48aeab3dec8a64d41a102350473857538faa225aba8c27122a15d36ba688a8ae9f228c279882d1c395d36a3189431a855d2e2b29749905a440aa21c89f1d12510c9845747914e0de416c92e8ae8b226c2b2889b09e617cc74c545da8ba3932ba1c0572361596e454884d2cb54f8679693e09e8f13cc4169110ab9b22a410e95cca0ff41fc7a39106ae83227498b855724f55cfe6538c972822514cb9ecfab18615b2eb65889aae77228410481c522994ca63ec9328ae73361c8915737a02a20b4a9d4d459aca3c6c6a28e50ae6b225406d82b521855b7629096dca17f303c9239453191e229463e9411192e228c90d8f6f217d5cceade93d2ae63226c9f6c5f327d95cbe90a90bead332294728900d2d315cb66179438ae573cb498890faa7d315949f453eda7da226a82cd05911355ca62799212a0b315942f99058ae4f22743018ec09a7f225444e806f03525bc469f5725a8ea17cc9c0900b113d37f69628dfd1ca55c8e44d88392976493ab02c89b231e581485a572195ba4ddc57c9332ae3f04f444c514591264bc48a25283a132224ab3fcd9b2cfd35be8078d6eab7b542c8f58aa12b7a2b7c8e1928311355c7617482e725755c6e45281d505ce54c2b8cc22101160a94b735717994e5bf683096fcae2b2274301933a9bc33cb402b915c9bb7376c6f0915cae27229c1c382e521815c4644a92772b6a10d486c570fa1164922b3ccbbf28ee59e2b86c89505764944143806b287d5c2e11096e72a7207dc8675709840e540aaebd1c72bad560e44a80d52b055c1e57593c89d2b3a5464f57058e7211dc38255cf912a01a4ae75703a37e0b648815347981e4d1aa70ce4d24a25382b80c49d21ad46d645382d1070e44926eecddd23695bfe5d59666adfb47a48f38edaadf70b9445356f98552224ab7bc64d25095bd6172940ea7372aac556889927365aa2b79ce73097643bab78c89d01f642eab77d2bb0546081c148524d9c4a538c926889caddb051480b56eb8c9e1ce434f56e9913620b48c65177a0f645da74dc895201a4bdc018819b01be3a6ab73c2bb05294dfe647937f11495b96a2080971ebd5b8e297852d0d115b06b6088a2acd31f54b3456e1a53a5a228cdc8a521260f6c17e919aa9573c3ca5556df89da4e52b6ec7572239420e0d190829adf35bc73856db82824e92b6cc74711495b5e036905aadab3e7490356d39f922292b68c1af21795b3e741926f1e5544162fb9104ad9b4aec14856cb88ce415aa4ed37b2992394ab5fc5f309e6442a979c19725e55b2694e8dc4ad8f11a49ca50cb8352432a6bac8931aea5b1cb6496bf293a535416e811f1d453de6a859392a93b22a4451882b293a226a6bad6c72d9235d40f888a505a20ba4451863b1ef15b26b6381f1071a4d8c7d981191d455b1e44981f11c755b164178efcad2f1c2cb4b5031a062226ab61cd8722295b0641c949cad7f08749128892ad7b4bc40c556bb913613b48858dff23415ae62769638ad6f13fca3756b582023b3c6b7cd6f22753cc63ea84f31e7d527645187d529393de61c692bb1c763de47ad821f1d460aa48398037227a3cc47428f66ad6722a42b2882f2d095ac61f296b0a1bf437c48e90dcad63075ca6f56af91461f5427487511e7d518e454857128c55ab6452810528195aae08d8372ad5304f472851058e524412b53c353069a22cab4bc7071df610bcb4b546591521594a32559fa872567c616510590be209c882544781e603dca234ec9a342442c6e28ec8a2ef45dc45a56a59d063ed2a2cc56128b1459677e8efb22c95a8e0a791b8aae73bc4ab95073823e41ca899d11d2526506489956a181f605b2b4fca8927255a3e44a803903525a3ab4ec5ff21f95a6e6579060ad3303f4a0656979fd2405a8c3d187232224b444e5437a86e327a755ce851d5544a609c9128ad2b0f5c45955b58f621eccada505b913a0f6c082905aa22f22741ed9116ad2717cca7e9168a84f2b74a1393d2a7273b7c9c995409d1b180c74656918fb2445299ec4fb26795a3e44a82c52af55a367418fb2ad170e349b190731f6542fe60794c1248e50e475c90beabf357e464f55fd912a047c08c8e4d219e57f2733c8a31b5636bc277943521f141ce08c8e4c9b9b0adc14c4dc98a9a3fa46e48dcd20e6399ab44c5650be64e5a970c6b125c158de5698add2c6e226ab43c7551f455a1687a894521e551a644a80d528d14e5e8b4891d21f9531e454874721a1)) (q (ReplayFast.packedGroup 6 0x3b74a8593932c6e226c8e291c92a6e506c731939aa8b3516444d54e78386539a991d26505fe4c8aa9ac0f32a695c663ea90f89beb226c2f996caa6ff514ca1c8e7b26fd41b6836834b06a24f5a6f8cdf11be94c6e98d8fb29b971ee48bf57519142016cba84df59bea40f2b0ac6a71e265852801d00321b2372c72956d7adae22729a7d34f11494a2673c9424ae4b13ccbcc550d913a03fca864fb79cf203fc7268e57253a393c7878f24a5174f4c58497dfaa6e5f7ab70d6e1113d40d616890c0ae2f325c90b9716a773249c88657e38ce23d6ab74d045052937ae44a87391d193c1e1ec8f069f2b0f647ca502f914e046ca6a54a184224962bf3d7e7114d380e0808f389d53028c75457e791261f54bf38747105a13cc31d876d1c065be436482a5054652848178f67085a10bca5692771bd65ba2701d7e70e8e0884279882d1c061f5431d876d0f625f8ca3a85f30bf617e444f8893012e540c7ad82950ce207e40fb90451e1249dc9dc889f012e1b2436587271f12226408d976f249a3cf48379034a7733d9c2168531236e561444c976f11395f8ebf38e030faa1d1c41684f30c761db4a5097e31131528631d87d508d21b5c93b842f1ecd5f8ebf184f31126227c08d8097249a5282bf1d7e70faa1d1c41684f30c761db43da86c90d964a74bf194349c075f9c11081e9052222644498091012a5b046fbd0c724fd5f9ebf3889f1bee51ec4494df7afce224c6fb8e250aba22746b388989bef18ec3ea97e7113e025c6fb8d3103ee3d6cb7c8f67085a2264bf3889f0236380a6fbd7e7113e18ec3ea84f31bee4ee444c8e031caa10b433797a11ece4b9c44e86d7208e5ba2701c8a5070e46dc72c96af24a23ed26fbd7e70c761f544168df7085a19bc7b392e70dae226469497a11c064a2c44e4df79a5e0884bf3889f012e18ec3ea88a50d9620b48db924f2d5e0b446fb8fb70e561b5c1488ee10ce23c2444c91a31c06415c6a4972526013ede45291b72d5e0b44bf3889f1f6e4b8c44c4fb7905a2294bf391b70d96493cb5782d11bee1f543388dc71132380e69497a1272222726fbc63b0faa13cc3b68d29113e37dc70188991f6e5e84971889d207a4a2433885310dae59a2bf3c22109e620b42b285f32fce224cb8c86cb0d924a742b297e7114a13cc41687d50c764f3479f876d264a0b441a38e79284a2262b8cc8950116540cb8c8ea92df219c43ea863b1e124cd43b686ab1bf95f9e36586c9253a17cc2b282210ea2493c4058893278a3c44845842d279a59a444a872b2a055f962169668afc713cc2f9882d0aca4b127e3cf111f8e4aeabf0ce2d2095517e454874728bd5f7e857941b113a3974a8a8e50aabf5c9caaf8ec0a23311e438687049aaf49f49558fd321c9353e6a78d572231397e9bd8e5f27355f7674483bc9f0b3e1445257db829650a644d8ad3285145be0c7916eafb338942b28f029ad335a407e8e509d7722841518ebaafaf361c84a9124afab07dc10d9282af975f2c45457d3a49e517abe8d2d91e195f3eb07884f1f2554a644d8ad3113a2ba48579528a1e7082c87957cd915208444548e891f1d5f2e927882d2ef14c1696c9304af9322941688387273222547f996991dee5f1e0188e8eaf8b07a4b55551f83d2547abd7d7af23b15f0e3388fc8af83361cb8957bf91523a24b1557bd8faa5ca2bddd7af11515ee649a868eaf6f51047ad82a311255ed61bf838b11655ece3588f12a2e75e5c892909522e55ec673c8ec0a3a707c48e957af85ca07dc0fc8e892c395eb61108207234e2282bd5cc8d0ef2323a9abc6b126ad51ce1089736a3ab229416891d4a2db224c8b6913f1d0a51cabd4c42908663a4a9a1d08b26854f2e601973f983a483490792152e7e4f2a914d2291ca55ca6b9488a2af4f3c3493b84fd0f5d5e96a1c97a39f5630b2bd0c89f26be359abcfcf7311454a6e291929aac5722a4b15901caf3b39e4082909aaf37583c1ec8f611f795e6644b929d22114d8e45381f526c55e5e453838705ca4492bcacd75112d5e4e45382e91f655e46a7c8fc89cdf1f84737578facea224a737c73b1cdd474644c838723a158b615c90bcad2b0f3cb4a50e388c611c48714dab9b5a36ac8b8962d11295e363bd87751e855e2e7868f12a13b45248d5889d09fe180c84e578985b20b9445288972d82226abc3d04503fa3d0abc2d1ed15123b5abc1c8a104e61c8abc0c6b3040552ae44988a105461cb2aded44109455a5eb4b8896a337466c45451338a4244ca6e4c5491b91575eaeb889aa06340c444b5165a2ca2282a8cd519114d472676291c8a37715cc8dd4ec59d8a56f26cdcd9b2955538683994e0ae673b14b9956bbad76225ab5ad6b511314b4e96988969ccf399c44b568bad16229ab3ecdaf2cf958e6b1c889aa33322a41089198aeff19c414753e1a6224f827a3cf4711455b762ba96dcadeb5bd445256f78e925bdab73c2212dcd5ac61c896b0ad135a2444f50cba1962262a23cd2b288d3a367468894abf71b14afd5633ac6622a2b1ad635115155aeab588a0ac3b58744544ee59dca227ab22d64511415df684a87e4aef70bbc0a793c09f2722a47c99198aef322a4880893f21e53e867d088a8ae870864ba15551844a055404793129f2322747c89192ade741bcb7951058fb6441286fd0df11294e5e9cb889ead0f) (q (ReplayFast.packedGroup 6 0x7dc839944b05a25364beb8f0d0d165be497388a11ef6225cbf98377070e3c4c8079251020244ec6c48ecf20de5ad472c8f7f307a44d40f4867103e222640fb907328960b44a6c97d71e1a1a2cb7c92e711423decbf98377070e3c4c8079251020244ec6c487992d6a3b3c72c8f7f307a44acae08e4f0c5e3dc47068e5d1b7e375c1038d54a25722841bb906f040e426c0af81ab25323a44187914ea26b22740d4819d0356559c44a84351ee2393ca4790d7040e5dcc3688dd30fee501c7489299229e05741e391352349473e44f94a91d7e227484d8f712b82393a7b4d06f113a570484d513585624e92bb9c8a11bae5dca6aac8971aaa4c44806910d283244d26ebd01507863e82ae0ce7308fe11ec44a82bb035e5702a6cc67103e207a47868f13201e4944767906f11320e1c0fb90732d6a3964a2582d11efe4a3c354964329b236f47a5864d0c9e1e8444a889f1c9e432c0d782bb113a15bc84d8e731b9e375c80a8f690eba1d7c3464f699ed2361c8da4f69a5ce3da434688a12df23dec10391cf2766453c1e9832304d64e948954dd78ce207c47868f13201e3b3ca6c889f0d521e84327864d1e96512c7bf94071bad512e33881f11e1a2264c1e8f13201e07dc0fc88a32896518433881f103d23c34c1e983b289645fc4518f1328b661142198db11ca64a3cbdc86350c8e45d436f88a104e6454ac22c67103e23c34789983d28966112a30d25128c241cc76793b9201e3b3cbeb8e9f1ca636f46df8ebf113e225c988910ca7734a3ca6c8dbd1b7e227c44b87d52772443ac23cf0d1e2610cc6d8928f2fae4c027bfc7950f3a1aa2a2dc2130452516c45057b9af723dfac22ce5703d2228c44c900f0ce2611421a92e1112a563cb3d81a9113e227444b87d51e124194c1f58459146394c74f87d5112d454e80a91531a92226cb15c82d2c55454e8a891532df23dec34758438c6a45d438e82731141512e451944b112d375e33881f12c86225415d8f0d1e264a3c2198899070e60f48078e592532432c7678e4f1c4a41bca6c909b113e39cc6eb8fa1043a0f6412f5841914613a49fa983f8c5e393ac1ec78f0f121aa2c1dc7830ef21aa2c1ccc7b19025522c1bcf4b0c9a54c2a0ec1f728394a5645184eb252960d644b8d9d1b321f5421697989af7226444e88a5070e35ea875d4750be643aa861c8950576430aa65cdaf299560ce6118719184960c645486c328c95c5ea089716b05f00c4069579ba4ee4a1cbcd582d8576086c147582b8aee4952c14d7212779609e5699720b04b17cc44b4f859f0a2292c11c70d2e09446e80781ff1e85586644a8343068a3bdc15d8e8f27b65862781d2631e053efe1c3946103aa0cf2ac5c8a3223a50647a4900d2b163efa6a8c89d00ce354488d4d539aa644baa97d52f11454cbe45196c3265e52626bdc899114a424c7918d7b222d4fa63a393e8a4030a8cb6651fda3fa4804a178bcab0432b4cb90581fa08a0874aff581daa164772c0dc4810e72132ac0cc1e703d657dac0bcd2b1a6657dac0ad0491b29604e0fb81f92bed5e2e338978aa0db3bdc83681cf1fe156669e3920317963e74acc5107914618d43da9106b0232274575814b15a62c54a1357db913e2c5cbed93d2abff494484c55f79d1257dc9319428a1a72254a4796471c9d5fc69de94ef2fb62c52883d107114538be71b8e271c5e22d27ded0952635420602b91489afb22844528e511e3a073c8a78d7d1fe13d466a08f51210138066f98e011f795266a4c88a2a0d7228c3a4906aa857225415d942aaee35dc444c5487992e4902bb8c08b142e3b2c8f591ed2656025c58a8091114a0f9416883872e36041480c92db281a41cc95d8bbf15a62b848fb8897195e43041bc837706060c045448bab25325dec9c990a11da63364b908add24064ef454c977115325e149958ad315c247dc0458a171d965a7cb908097162a4ef48fc88a505a2226480c8bbf2e364aec08c8387113e510444d90c106f24284901810507ca5034180977b19b22a248ee9299060631f45d58377195e2b74a9b806726e64e647b78c8f2f260a341458c39290e2bac0af962d23a25fc46f58c0f21a657fabb8d1dd23aa35040af81990356056457595c315fe30e4a43d0a1177e2eac9e38bcb17c254fc5798b0927a62ecc5e395b92c22521cb8f8c051dba5dc2779c8a924c63bca8d7c8a907b20b4c8d74d5b95ee2c32ae3cbbf2142571a7c3c8a904163e1a6a8cd511ab60992c07c0971125397ea648e5eb01b4a74992558d97564f1cac6580bac1e576aac6cc7b177e42845e592032b194efe8df9095065245ea7c2d2771f09404e80993be9f2b3e544545809ac1e0f7488058079b1e49e26b4cef31151416e21a97b2a00722546d4843520061a82876d01521d9445e44e81051a82445c82d8d511ad160166e086a8aba322943a395d0b007229c1c281f11f654d9644e860309024d92c00c67b2f313e4e45483db1f255ffe44d85652079587eb0f88a8affb18d47295113a01e42547385107a20e248c88957fb89e61512aebcad32bad5fe66c392c2ab1b2f84ac657f7aa2a5752853d515214e506abfac7550c9a46f2bf9d09522495586ab088a8afe3403c76757ef87863c1abf6c6d1259d5fae1e1820b07ba0ef28aac8a1078e09fc8aa57e9913a15c49fe51c9812e224a8e2cee315a6) (ReplayFast.packedGroup 6 0x4a3ca5c88951ae6536472b867103e207a4786983d30763c4c3cc89392a8e10cc44b97732df2224c10f9656aee74cd43168e4f28de226a947d28f0d5210cc32687a11c9e225ca37889aaa43227c7a2811b29522274a9087990fc21f7c49c97f32fae4b9c44b8db11b7a4cdc7298933113645d4bb9904d0dbe1b849f1552191323c34789900f2c864edcb3d55479ca618cc8ba8efb0e3a087c15d9546a97335cca6c8e570ce207c4786983d30763c4c21a9643086e394c3f087df127218cc8ba88971ca61c6c38b81e90ce24cdca5c86d30dbe1b847d194591c9d35ce4508d732a42524c44d55219142512c1688d731c4a5484a6c8d2f1132227c7a2811b249935cea6c8d2f03f22284774944b05a219c40f88f0d11320e1cc1d8f13201e35cca6c8d2f03f22284774944b0ce207c478688991e26403c7ab95cf112e2284786983d30763c4c21a9643086e394c3cc8939223a562c1518892ab9f225404e82bb2b9d3d5ea6c8d2f03f22284774944b05a219c40f881e911323c34789900f113a3d5c7a2811b1b5210dc2198db91b62611c44a928f03465fccbeb91131f821a2c3468327112e5be47bd889b052a17cc15982c11fea405c1e396da9eaf2274a6c8d2f03f22284774944b05a219c40f88f0d1efe3c4c7ab8da906c2225c74197570f324c440f8867103d2512c16894d9114234bc0fc8ee91eae22746d483611132225c741975712721e647868f7f307a60ec789900f29ea4ff404e8d2f03f23ba472b82d10ce20aecac7906f033606bc84d86ff1bae44ccbae8294a26744cc7279285237a44e2a7ace5700d63e1c15d91a529ea58ec19283232b654c4644a8603213612bc98890da9ae7227c7a2811b1ae610d4b218e5312725fcc1ba83771b0a015c4494d85abca0a8c44955e59132046c4508f7304e645d47bd9183078e0a54123824104860ae4af29279032e3c6a6b9c899113e046c6978f4503f2228477482d1070e19c40f88f13201e22540d195631e7a35246a58d731f764c646c2828505823dcc8928d59274a09f46a2558b9142395c7b9827322ea18a4727946f1135447602b8892ac7709cc786963b112e39746de8dbf223a4a4cac5511d9c9e44747a4862f0faa1a32b1dce53308645d47a486292c75447644b94192af24612babce571e1a60f435496431e96193432787a1112a56cc727832325265d5c88e4da9912e19c40f88f0d1e2636a47298435112a36fc6de8e5d29b234bc0fc88a11dd2395ca2582d11efe22641c3983d201e455469781f911423ba472b82d103d219c4beb868b0d1a5be47bd889b2d6e393c3178e0d1bae35528aac6a91e96193432787a11c9e4a74ad99293223a01ac9db83df065a0c8ca0c826722763d241bb92789b53536469781f911423ba4a25867103e23c34c1e983b1b52191c9478799112e455472b86291c9e51bc44d5155a2ea224c139805726153d5ea6c944b0ce207c47868f130866394c947889703e219c478984371cc636dc44c900f1eae228444d928120de225404e8d2f03f23ba48aa82852b1d455615d82949eaf10dc44a809d1b6236e46db8d2f03f2228477482d111320e1c80781e90ce25fccbeb837506ee1a2c34696f91ef6226c2f9901721b641bc14a8fc11eae359415982c102823944459805522a95366a2582d10ce207c40f48f0d11320e1c789900f03ee49448398ecf20de53646db8437086636e46d88895251e432c0d197d7113a227c9738897114244ac86d85f31135536633881f103d222640fb907328960b44786983d30763c4c80794d912725fccbeb8897239e389444d977311425484a49855d226a227a8e7d44b29b219c40f881e9113207dc839889705a25f5c49c87991e1a3c4c80792511d9e41bc72c8f7f307a60ec8e786911e12224cb7c8e5322ea5ad46f386d30dbe3ad48818e4f043a42949d68895280e5dec9c356b583e2536449c81e91e1a19c4c1d91cf289622640fb9073112e0b44beb8f091ca645d434888930d1a2a24bf98377070e3c4c8079251020244ec6c48caf0f325ad47678e591efe60f40fc88a104e6464cbd081e903e23c34338983b1ca645d4450827318462a64bc2932b2a165a7c57191f71fd64774b7c8f13201e3b3c8378e59289660f444c90a1177e2eac0d4819d2ace2254b8f8b1515a658dc769972129de4f4c90193c717663e745e390532b72550c6019209183a30c4a55918104421b3c61c8f73181e514c9f083e5271639ec63e943928223204aa48cd9029e496aa55c89b0be622841398e272df2393ca4790d721b6217c29694ab0e6248ac7b4889b0be63cb4b9597ed231638c4bc14f69840e3dca8c9c8a120de227484d91931ed239cc7279181042a1bd48d282b90562226c45992f70b5a3792895ce250ae2548289ad4a911395dce7128f0d26aa371c729893322ea1b4c75a94ad2c3937961e38de4a39f512ca6c867103e207a444c81f720e6225c16897f306ee0e1c7868f13201e4944080913b1b125f5c3cc8ecf20de5ad472c8f7f307a07e47bd91cf0d0236f484288931ca622841518629040e393c44d8f69035206740d597a12ace22542f9948f2ee6435c86d8dd30fee14b487d51cfa8960b440f8867103d222640fb907329b25fcc1bb83871e1a3c4c8079251020244ec6c497d70f323b3c83796b51cb23dfc97388a1239e07a433881f11132)))) (q (q (ReplayFast.packedGroup 6 0x5406426889d1136200c0a596e1112d593e4539441043a1274426889d100e583ca47908b2d0e5bdc450964f11453e5ea208f9723a6229a7cbd441109608747cb867120f2228440388090fea211c41f960f2d0e523c72c88a72bfe01b4a8091ab04ca226c7a58f2d1bc2578c38c8f1511363c34271918c9e2b417c3ef8f15112d5bc644e806f03525bc46a88ef7305e394269fc895057634fa6d8d06f033a435a94ac11b113135ee44c819d0296046c6bd529391521b0c4278fa0b07f0adc83c4fa3981e4e2abfbc8a3107241aa783c21d1e0d4cfe6c383790d215576aae88a8a9d73cb402b94eb11354f2691a93c9267e5fdabd1cbfb114248f4bd14f379ba63cda924c7492492384c7d15805b00a1a7a8b3c4690b521c348b357b18902557aa4bc89b08d240b2774c89d0aae180c93e540b993e32843e6940b1cbe225abcdc8a9043a465ab85d60f07b2440a81ac387206943be095812921dd463644d918d21f617d4815574391521574bf391a69de734cc6958d2f11524024779523785ca0ef2aa2d5b92a8a50bc91b574d91521b44ba655919a6234bcac8576183ee494495d8057235553ee42994fa9e8b5be49568892a08341047a28d2f03e224e433881e91e1a3c4cbb09743114218ecb859335112d5d868208f4503e260ec33881e91e1a3c4cbb0979b1dd25d8433881e90e8e08a449c8f0d1b7a394c74e863504e6525c44b579baf362274bd8867103e23c4cb7b8e570866393c8328896af635ec444b5743902a1ff43a38229127207a43389743112e1f54c1f929309d21ddc8bf876d11260f0c7bd863b252960fe3a38e571e1a60fc6d88dbd236e393c72992770c523a74c219496b07f1f5478697b10d1a10ccc1f52958546460aba1c05711255e6ebcd8435112a5d0c449579b83d219c4bd888969dd35d8433881e92dee1d1c1148e571e1a3ba46d88dbd1c9e49dc7e8889d2f3605447ff929511355d8633881e92dee1d1c1148e5712723c34450863b10563ba46d88dbd1c9e394c93b95ed1d3a3f4438e889d00da5e6c1328151051646ac79695550d0a5d843b64ee9a5ce1f5444b50419e8a07c433881e91e1a3c4c454874720823c34774907ea08322844159687208222a40f496870c76395c69789390fbe1f8478686712f72393c7b1970b0d221a3c6de8e531d3a1c5c38d86d50fa622d4740889aa0833e843c990411152395c6d88e4f1f72225a820d2e70faa225a740c5ef1d015c2e78696f90da65c2c74e904111295ee60f48671086e36c444a97b92df25c2abb7c84b2e953ba60f481f11a5e07e477486711e2636f4bdc8435112a5be404e82bb052941fe49c81e91e1a19c47298e9d0c6a41fc3719335112d41fe0f48f0d1272394c74e82730c6a34bc0fc8ee911521d1c3388897292f1f5499a96f91126015ca4b8f7320fd3d1672b8d2f03e232bc84a983b0ce207a4bc2932b11323c34789900f21422efc5d581f703f2227c58b8f4502365dbc44e8ae9215222845fd8ee91d7e394c7319563086e510c50b8ecb2d3e2b8c8fb8af71da64ccc90193bd1f3a4f1c5e58be12a8639c49e98bb3178e56e46018c1d241a5cf444d973f24ee4a1c6a288a919b221342ae882d1fa2440c61c8f551f755cfe44d81f10ce23c34789900f307642548548ebf1ca6398cab18d2f03f22284774889903ee227c7a2976f113a046c49c88a32f9a2134b9f815505b25fcc1ba83771126228444c811b212a015c15190812bca39cc3bb955eae7f07c433881e91e1a3c4c807983b212a42a46578bfb1d7e394c7319563114207e40fb889f18fa42845df8bab162e22646978f452ede510c50b8e7127a62ecc5e395b918062274765969f15d25e145718af726664ef49e38bcb17c2550c99591f71da6480c7ce8fa9191a336461c973e9f77514ca42cc0f1cf65214a724d45a50e394c44d8d45220e1f5444b4d45914207a478689391ca63a74139867105b20f0cbf997d7062a4ebcb7c914eaf631f549804e719d965a7ca145443913207dc0fc889f1e8a5dbc44e811b201e510c25e84b70346226c4548e71109a5ec2ab1cd2f03f22284774889903ee227c7a2976f113a046c44a95632886068c6a48d4b115239c46a28fbb2632213473c8d59050a4d74bcf4ebf913234bc44f8f450236403c21a8ebf112a3cec6a582bb263142a633881f103d222640fb81f91a5e227c7a2976f113a046c7868f13201e42a46de84351d7e4b9c44a8f3b2fae510c44d8e251a9646fc4549319109a20bc142970b220542a633881f11132227c08d8d2f1e8a42547868f13201e394c73190a9086e225444995630346352c6b28ef71f7542a6c1d88971ff222640fb81f91a5e227c7a2976f15d2227458b8e5703e21f7c3f08a992f0a4cac0f490a1177e2eac33893370e4e1ca485491f52a163b4c569969f24062b8456e972128524ef49e993c717662f1c82995b92a7e58449048feb151247727f5c89d0fc21c9c39487df11364c5c56990a91872394c3198ff915d232bc49c8f0d1fd6226c44e8caf0fc21ed47ec8c7d23de483c7eb95a12cce301460e8c3128a6577c66d9687295a393c273938e9fd745d477d871b1fd61b4c36f86e1181e3f9c9c48fd72ada5bdcc1ecc7d261d60ee33881f103d222647868f13201e60ecc1e8f7f28960b44a6c8d2f1ae65484a6c8e570ce207c4786983d1e26) (ReplayFast.packedGroup 6 0x3a4c8078437112a0aeca8195651f3207dc0589082adc74cd4b7194d0a7ef224cb2788a6a18b227c86293f6a7bf2efc5e393deabd328bc26c8a2ca86731f4904920f286657a2a5ed4bd112d544e0f89512a2af4114a1f53a7a5624e9a9f7d607114155e6abc941927de5ffc44d857923415c1e6ef90731131478e8f19706a30b226c44b85f309da46846ff91849e0307a47804da98bfe5d0269fc8931a7e593c45350218d5645d2862c8931a7e229cb27c21d244934fe45388991a7e225410e8893123a127424f964f288243140909021291e422c3269687114241e4a4f92e11b52497c95882f301fe455a6d4cd3f112a224ca208f11175643142ed8b15142e3b2c8f591ed2d3e2b8c810948f2d0e228483c949f15a65c849de93c715ba226c24e908b25c241147d58bfb265647dc76988990242175454c821d1872127c7878a07123a593c44e8ae924fa355c9558fd32bb642bc6d48f13243e32bc2548f55145e303ca968d45307940868628521112d431669f889528820874bc78a171d965a7c54c8899093a127c787964f218a4084a40889aa043431469f88951126510410e891d093a593ca47908b0c9a5a1c4509079293e4114970889b0aca408402b93d11142015c151821d07460544bac91511aae4aac7e995db1ef609cc84d53d1a7a245246ab92ab24fa09548208ef8a043510469f889511263c44a479687114241e4a4f889b0aca07e424e908b25c241143268e5b218a39e47378899043a247424f964f2ebe41cc804915702a6053c7728d5725563f4caed87df0eee5f5c789862922ea1a442578e272e8152064498e5909fe227492f88a10aea087444a94811126396427f889d24be2284bc48a171d9647ac8f68ae326ee2bac7b084fb1bda15d473c821d112a408415c88931cb2497c450882f1e225e245fc8bab142e3b2c8f591ed26562b8c8fb91fb0aea368c61c889502a23c7c95897f1162a2b4c7ad93c715ba5be41539087195e4ba46c394551e7e225c5448fed2e625a242f991dd08d2203cbcc8dc52e3e394c77e86751ff2303c7e58e230eda31f498797c3023e41ccac382ff1f7d40861de902124a2427479693ed112d408672c889d24be0ae445097890aea40849745481a13257fc958909d1e5a4fb444b5021905e22746c394551e7e225c7f185f3033240f40b89020a10f2284bc4857525c24ba46c38897210e5cc28b9cf7b28b9497e10e949f25625d8284dc77722e9455e44d85651142422c8ab94192c160f741cf82431aae49f4a0097d72fe60c4cbb5560b913615948458e6f1e1e3ffc1de88a3202a4d4c8bf87d32fae1ed43d9905f2c1637f2862cd3f112a224ca208899093a127c787891d2c9e4314a47908b2d0e228483c949f2136159444d509ba08a226cb4388a1043a426c958925f02325d8292fc1f92d0e2284326821d07ba4ac49e88fff2ec24024451925f0c5e50649098d8722e5426e955909b1fa612bc78950c59a7e226c44a849d093e3c3c79288969a7f34fc45350bd835e0f5c85e5409a8122282921d6f9052934fe69f8892a1d73c3499a4d3f9a7e2284a209490a81309b4a0452bfaf6a54a69d29124a9230aec83c57ab991a323cbd587830d5137660cd81af274954361c590bc9f6f1cac85288929a7f225c69f82bb2882224c83c8bf923a647640f490a1177e2eac7db950d0ae23764a48969f2852127450c91711132281c54c952d2a522ecc5e395b91806226c233882f214a5be495f8c7d1146560c72b81f920120874b3181f70ce230e4857939127d643ac92190c51902599ca404d3faa1a226c857882f1f6e15c4a208c3923a6476410e82bb03f22efc33881e903ee0a545d596f9214234fc449849f1b6622648b890792cc65e2450c9583140e2fe4765969f2852225cb3496c1272231f49f590eb153254b4921952919022ecca1c8bc72b72300c86296672a0348f4a3f50c595a62ba454491caa48732bc8508bbf15a63b2c8f591ed15c245c4b4f9721285253bc9e38bcb17c2550c57491f123ea47ec9018f9d05760874a96952917662f1cadc8c03183a48349078a892396599c91e8c3328a6504490b8c99194e41847d88edb2b463adc6518c9324863234a5283d9162a046cbee90c5210640d41df837525e143ae9bd94c9266d34fea86889b2d0e3c3c72796b7112d3ede44d8fb71136543469f875709fe51bc44b4d3f85b251048ec92b12d0e087415d829507ba226c417806f2a1a523c44988990352584c05694171a7e43ac44b4d3f913603fc8dc816d283216b4bff4fb7ad82225aa86d50d113142ee1519708aa1b510415d950d20f2224aa86c89d07ba01bc453944123b24ac410e950d282e42ec15d829503ee07e40d488a12d0e226c44980ad2186127c7db88969f4f00c47d3544dad0e393ab27c89310962134b0794412c9e513410e8d3f11313be67ff88a2a89b229cb278895109a22741d8814f02a20aecaff564fac9e51342908896a89b593c40487f5128a513445394411b0e0874426889d10121fd472c8899112e1f5445182d925d2226c95892510be6139c77c544da89a593c44c8e591b46229ca20821d2cea1274426889d10062024b0782d91136540492c8f9721720ef445082b9078237841ba9269112e5b84978948a9bc34ba492891ab1e5a4fb444b544d9136228ca2684eb0efa44429f6d3ed1135)) (q (ReplayFast.packedGroup 6 0x22c44952d3914e1d1c4548f89237e07dc0fc92d3224a361cbd783db24c63e4cb0f57af8e8e22a48df8f8925a644946c397af113e1e3c3c8878b0f123b043c897af113e1e2c8c3889d114e1d1c454889b0b52169cc1d90452c0e224a760c8a10c76226c8c3889d114e07a40fc81f70ce23b042d485a7208e3b3cc1d86911dfe433c80352d3914e07a40fc81f70ce25ebc44f874711521e443c591bf25a65ebc44f88a70f221e2c3a391bf1136526c44e9187113216a42d3919f30754b4e45082111e06226c44e9187113216a42d39073024260ec44b809d200e1f542f992d3275d526e0fc81f71152498c6b4519f914e07a40fb86710e8e22a4839811929f2225c72b8f452fca4a1abd7c8a70e8e5eba7c9cf932782467c4509419061e4054a4d57af81465ebc45455bb82020cbcadd8e4ca0fb10b4b924ecfa0de22644538ecf023241f480790470d493e264538387113155fe14e957e9c832bccb414e43ac1e0f6cba5570fae1e393a722c8611c8a390c7208e471f124fa28a1cd4d22853b2e7659541153258a2a96ca891dbd60a68f89828a8533b647df91f7272650a2a76ced91f7e47dc9bb9428aa872f8caa1561197c65842a9fcbe32a7d47f65f09610a8ef51dc8fe4d93a8ee2f329e3d3c723f953be58594eea7a72c2c9e95785af0a2b82aebd78515c54caebc2932aa3db47b45704fbfa3da2b8a76cd1ed26553b8e7718ed89dbb3b8c76e4edf9dc62b7aa85d50b1dbd47aea8591ea9d973b2c76f53338faa4ccabb0c2072ec134c66988fbea22f445c44c4ec59d8a575a92ecd3124b93c0e78188a8b08361048bf50039b4e400a9a1cda3268559fe2b9967ea17b0b1c85e53ed8aea4fb26bdcd7b11393cd60f88f34ab230554ac85035a06a229abadd75b11515fbe10597eeaf5b0874bd657bdaf7a228abc7d4412f1d5d2eba588a89f9f3f3c44a50f7a1ee22a28b3c47922cd446e84a911aa4ab11ec2b79254af0f4254bc356f78cda5bdaa23c117288d57ee2ad95faa997369ca65569f962a542c8f591ed2d3e364ca7693bd2a5a4772999c4f324ee18ec41c876ca4af07a492b565b8e8e596ab92c8970be65c92a96ca99112a28648b8952ca2932c54bc2889d15d24524a8594ed2d3e4cca878c2bb21e15c7e8db965ab05347dcc145429a77a53b2c14d82929d94cce99993bca7ef3b2c8f551dd95c62b7c8515393913a2ba48578d5aa14f54dc69a94c9214d366e2ab8d9f0a42139c6cd4f59a3da364e9958ae323ed4cce5718af726654526574889d265647d48fb90af15aa2b82b6ccd75112d6026c0483e52db15606257979ca4bb497493254879d8e521a83bd5d91aad59a6b349077012e224a83bc8992cd2088483b828f112e229c0fc81f71d125604b5782d9052a452408d91a31ada3cec6c981a5257e088483b8295053a224a95fc8a726e24afa83bd1492b02225c83b88991d063d6444e8a890d860aec50b8ecb27263b5c8f68ae315d22bdc999932b23ee2c5c9de91f91532477465788a705720ac4b348e5927ee2efc61c8c0f0442226c56994292fce42bc56e88932e3e4f4c4518c7d28f64b2cad0947705b22eacb7f8bb527be47f48508c0520a6584460b8c1d2a7e30cc906945324223f140aa92512ebe0a4498d92e317f20a9c1bf95c329453f1645382d925963f149b8818f257d41de15c82b1229259a4ac0889710220884453907702aa226cbf38f251126228c73c8f611dea0b64a8f50779022225cac090770442204444b95812cd245244538e5924a20a4415c82b11cf23d846f6889b2fce224c4519789054e4bdc78f94daa5ef229444c811b25ee503283bcf2511354bde96592f6aa3f4dc444c91a325b64bc2a6dc4ff29b6226277ace7909fe226444e819d1de94526b34822111264524a8f88a6a293452444b88152b020884b34889327da1b5c04b907705765dfc96e51499512225cac08221102a204440393f72cd21b2c364929d1126542c9c9889b1e4a5f9c45193ed0dae3cb404b92dd114e5e24338977f2cea452474996b726462262749ce931532520444c4e939af622728a4cf6102aa46ac8a4889d04a25372b34d581112e203c36586c9113e59a444a8e9323b25b9c8d986712df24b7636586c9112e4a74408881511364fb479285f308d21b7496e90eaacd35b8444d5323914a0f6445392e91f924c8c8394e938116224aac0c8a7236e225c40a880f0d961b24845842d2b02224c7498898ab03227c94e9581112a224c04582bb25423edcb3488a3113e4a74453889b218a17cc45290fd07b241bc9ed97c91131471e8e391e29d27088445391b70d96422c74980a92cea5e246db8897085a39544038811102a1b2408d8dbb031a063c44d97e7114645cc0fb8e8926e25ed48929455274a4bccb4a962ca2e7229c08d967528f642647a792e9259a3d6c15c93a5212a5e1cb7c93711e961a240aa815322e536ee453811b28f636dc6dd80a9085a422c72a95ad1a6234ccbea81f72cc23a9c8228fc91e9e4ba496688951f5e439c95a88a526aa226c8378e152bb556b674490832b5a468a749c897085a229c72a8807102a24f436586c90442226408d889328f6025c7498097114e046c94e94af113a226c9c890fb28ea14cc8d18f3d25ce05540a9906f1e1a494495596d2a1f743ec36b86dd2dc543ee44d918f21f6411c29792e69d27) (q (ReplayFast.packedGroup 6 0x226472d86b10d56226c9fd96871142046cac386ab0d625a1c450889d109a1574aed906f0c06224c04b90e91e160554baf53fb913e4fec6d08d2b03f2480444953fb8aca1aac358968711420f0c1de960f27f65a1cbf588a0a7f7227430195da9b433a24931889b113e3ba472995539c4a3a24931889f113a180c9d45641ac825a1c45088952922224ab20c8950116224a709c8991cb6384cb2088952aa6590444a8e13113a226472d8da11b460844845924b27f60f7415d95b1219e56fc14a95932562505c1159090aaa7554cad890ceaaa72284aa9867123b15906709889d2c820bccba988a127de224aba9c7550c9a3684b349342ac83590469f862f2ea6384c44e88990eaa19346ce8da11b4619b4aa991811142203c403881504420f7444d90972d46554c45083dd1ffe053c9f78892ad475a8c6c397d72f824ba48bd92b10eb6582ab51c66d2aa62284709889d0c5e19343aa91810ffa22647fe941911265a8c9f756418cda225c72d88991c262274b2082f3113e052c8dc94190c5e1d543268d9d1b42368caa9918111421ff4bf587d526a53b465da8ed0a4534e6cad54eb1990252fc9a54f61900620249cb57539c26227444c97531ec2228475893ef11255ece33697b29d6342541798119029e46e489297d728320c5cb7b862f0ffa52629f7ce5b2576497a7b0c7550c9a3684b349342ac83227c08d9640aea719b432696870c5e1ac4450905f0d4a22546de96232ea61a32709d6f72cd222847098f6127de4b8472d8eb12576224a9f7cf612dee59a44508815101e226472d93ef112a48a46a39307113e513c6f6951f02aa5d7c4494d4791325bdc4078f6127de22549148d470442384c70687fd2cd221343aa864d2f4e425493b884d0eaa1934c2084fd22f25f043b684ef112d61067868e533086225c4508d9d1b424cd4c2096f91f6a3dcc77a88929d6341e44494dedadee384c9f788951cb6203c3fe8815113248a4b3488a1260e59046f6889f289e213444b94a12a3e3ac26f6c84d1aae226aa50c3af1d1207e46ef5307912a11d44268d3f0c063f3c4498de92576497c8c4522982365d1c44b4ef580ae4942bd3d7a720bd4fbeb7b82bb27de224a7b0cf612dee59a44508221101e4114449950525ae2254ba388969ec3226408c82f31a8e5bdc7098e0d0c9a3d8435898050d4e5f5c77a4f619ec25bdcb3488a124525bdc7b09307112d48a644a960711253bd66de868ca60f59a44508221101e5d1c96b88929ec3226408c96f7102a1ff4407884d05760ac415c88951ec2225cba381532a3e4c1c44c81191b3a5bdc15d88951ec2203cba3815305e659a445082211c261ff43aa864d1b423bd4142974524ee48a4c2097f30622528418a8deca60f4c1c6b68eb12dee203cba38153113204641799669114236741108e130ffa1d543268da124ee48a4c2097f306ee4afa6f6c243229d48a63ea884d20be1aacaa797ef2451547e83786031e753bd6a4f88929ec359a44508221101e225c14582bb112a5d1c9c68892ae8f227c69f915e9a8f5bdc1108e0d11321d540f48d4705e60464b9c9747112d351e72d8d4711255d1eba397291135528e23a926b1f9d4d4644d882d1d3240f49a88e52ab7f396cadf4d4783d20a94b6653efacd24fbaaa9d6692aa5505e17288a505e6396c1d683a7075e505c86782bb24a2351c14a82652d0e08b44505501aa025e8a7e2cd75112d4da644f808926d158ae80a962aa0a70e1ca6f524b8c5e492a9efd2bb1e2156860908898a3bb422c9db566583d259929f4cc9f0f9632828cfcc0f2981350e45486cf1a853b3eb38942f2a7d3b0604893ceac3f58a4ad34f93ac4a550ca17d42f178d5ebeadc94c526f93e368178898ab9b22a41ee95cca8ff48f4619947f1f19561e0a59420ad234e9488a5541914e49447e457c7912a035cbe3550baa16550454c981ca4cb411414953d395a64f4c44d549b953258a2997cf4b0d4d4f4ea7993d3215e2bacad3579383d2229a80ed015105a4072777d6bb258a55a672992772ad148a691488a29ac72a2476555959d8e56546b152d3a46a37565448edcaa0f394409e94bc9b9f06a4037808b01a53e264508207255159ce44e889b15a642bcb3953418faa4d029f9c82b2cd24fca8b1c8a11072458ab92d2e925c6361cb92889e9c3f226493c93e69ce7229c3a38e731c3e5eec44f4e1f8e92226c70f8747115208747c491bf2c3a38941ec8dcf280a225a70fd28720fb225c3ea907c9ce739cc9438e1f113e541c44d4e738e8e22a4739889d07b6387c44f8f89237e37546e7821d112e50168cb889b202a13cca024e738e8e22a47c48e73237e4b4c9438e5708fe11ec44a83d923b20aecb0e821d01423bbc12f8d6106565e4a969ce1f113e226ca83c89709e617ccc1a4e1fa37e4b8c44c4e1b9c36387c34656bfad7e225a94acfbf26ed3e267c48747237e4a54a8388a125a622547c488a70e8e22a43c8878b237e226c41c9727265e1d1c96988950f221e2c44d9727114e46fca4d532fa22a3ecc44c811f29f254ec7818311265d4a5644f88a72f764a547d9532fa65e3dec9325507a5a62254453874711521e443c5821111365c9c78292b1112e229c8df87470f161e449698895113622a4108972709e6541cb9b8f891f665a4444c811f1e0652647bd9586a5a71d1c45492d323b2) (ReplayFast.packedGroup 6 0x53ba85fc3d505825b42858d63f2161352ea7990a727a5554657595511139364e5d98d929a5310dcab953a1ab564e827c9cdbf1b7a44326c9cd931f25463e45187d52e8a5daa7e3cfc7114d554656992ed2aa1546645383792a31511e45491b72d655606a0e9072acfb13cc41687d52cfa4c046d69394afd74ac4bf5572f95a62b728e5c6cb2d6553ae78790d09f872bac579889d2d0653bc85397b195a6569aaa8d3d3214e53ca9e5c8a117f64f2a846c8a705ca423294cc7bf1ca535ee45483d905ca465a8cec4f122fd5d6e45487472eb5549644e80672a4a353c8ce52c7ab4632bc75b56fd99b634fc66c55778c0a17fcabb4fa7a4ee1db269ccd391a6e225477b808b1f4d531e10e8296a7e71d1c9f994c6aa87408cb348822a16358948589542a827306ca0996fca7432bcc9e955cb87aa0f34459557b912a0aecabd5717a4225c5aa80cc7d1146540491e943918663204ae55181a156303c60b56c5ad8a22829e0cd3f2ec95f4ebe988a8ad3322941c391d4a62722941698ff2b06f4e4c56a9720a7f70f0ca9d4e5ba7fa5fa4712951aae335c6445154598be64f34a2c8e4ea0db41b44524f079e0e224c1e188a111360e8c80a9641114a0b941ec88991fe6087472d889727f63d2c3209837281e3fc444e810105fa15749c894a125765e5c989811b2d32227c72e93c11ca54fee78383c317f24fec8508bbf15324cac569978523ee2eac50388992c8222941c382e51512542cb9091fb24063e7456e981d195e4e641ec8ff311264c9c450862d2cd2226c1d1821d0cda3dbc6478e5b23024e844028813101a31f49638d7b023642bc8da82fd061e424ca12929915d239e4a508af32aa25a0c9cd95092b4e5894a628bb3178e56e46018c1d241a5ec47e18fb729d55ec68508bbf1756542c56e8ae915e642bcc0e95a7298a2ecc5e395b9112a285cbd891cb181e5bfc923921118725cba963c8a5070e0b9444b83c31142226c1df83a3202a227c9e092c7113e0e1c44b889b043a4e4478693351f6e2254b44860322be5684bc79441248646d480382b9274a1a9cac08d6ea58f22749639093112a0bf4b4495a12f2d3c1e54c932b2c8222941728899070e4e641ec8ff3043a4fec33690a117563dbc6478bbf1cb63c1c71294472cd218b44498a07264e463c6948d2f02aa352c0a88d4d113e2c5444d8ad32bd62274574882f215e5e148fa8d5b18723b4c9de92032a1259c465793c1112e2a249f893912a163c34afb933517663edc7a28bc7142e56e476e91fd246a4824b7f8c05183a30c4a298e7b242a42fc5df864b0c82303c8cf8e5f2872476ca4350bfa3024e843538805101a10d48af90bf1ca612bcb105447ac82511c4498897114a0b9444c83872732087445082a325523c1c72d96f5114a3c1c44c8e5b2ed239747bd88a51e0e38941728899070e4e641ec8ff3043a19b472d81f9274e3a2444d889d113e17cc8ac8d4b1a9a5d9c17f93a320f15d9e8da95a12bd65a243018f610ff2203440792df27825d9c8c05769aed234a46978d4d279d5bd69858d4922b25da2a23d641288e5bd444c88a104e62294783821d1cb635748398d492616224a6aece5b114209cc10e88a505ca5e5c17f9425020252846a4930b11255bd64508273043a500444954479142229478382e511320e1c9cc83d9043a396ca23827104de09ac78e88932eb20a8c8c196f51cb618bc3148d5d112d5bd644b976903f249447448101113e3ce4b7a93e1068e3d2c8108d5ca31f463c7db88951cb641cc3169669114a3c1c712838707b2087433682e5264652848da889b112e4e9c0a981011b0e4d54417889d113e3ce4b7a9391278217cc1a38f4b1ca63c347b8918122ea20346f393970a5a5cc28c7ce5b20e622947838e25043a19b41729323294246d444d8897274e054c6c39355105e227444f939127824212bb3c6411ca557ae44a82bb2bd545664528899070e0b94839925102025e5c17f8f389abb087445082a323063cb444c975920e6226c72e88a51e0e38941c383d905ca5da40fc93a724a23a2444e81011aba227c97a8f5122b25d9c8c7906f1bb242b43fa918920522252a23c21d2802224a6d0d30b112552869289768a78322941728387112e226c27685f32ffe169c6ff889d297a0f6cb5695a1253e44940fc92b105fa0c049e09090ab63361c8da53fbaa1e2262709d44105215906b208e1311460b6444c864d1cb65a1c33688a104220f0c44b93fb20be543cad8811b29420ef46d095b11132384c45194472d0e228410882d90786396c08d866d2c8219349fd905f29420ef4bf9837706ea5f5ca8787552392224c1518d2b1ef646f434690891d0a0ae41588f8926e2451407196949a575a1c4508d2b28013686a278da1219e383499a96f911260a5412a9080a19f5a1c450821111460f0cbfa9759112534ae12192d6ab63224c3268e1311460b64b20866d2d0e228444b889927f6417cad88d2b219e18a47bd889f0fc21f7c1e182111cb60a8cbb3918311363cb42b297470ff2217c8c794072b7e227497a9317086a1cd4bd957479a56396cba3889d24c65faaadfcd2b24c646e2867c7551cb646044079747113a498cbf555b191465a1c45083c304220b643aa864d1cb6368444980912eb246f4407974724be22726d0d2512e0d4feeb4388a10422590470988a305b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227485791eb24ae548c7df909730423b6457491f52fe247e448a8435177e30e46578fc9211a5e5c0fc81f7302660645d58bb328ee42847678bc72b72584460d920d248e514c73d92a71dd239cc93b983b2aa65e6ca939838a54f2efc8468bab114e47ac92b8a992a46425c7e4981317662f1c44e90af2fe2606485095b92c223efcc108ed915d247d48fc94771d9e303c60d920d248e30e4a298e7b03ee07e47448b1515a619c4bcb821d086a32bc7128893191e4a9c64783d905ca10d444e88390c764b5466d979b062231eca599672a54f22847d19839054650e41d190a51d8e285c64b921b254e224cba8838705ca4e64a048a8927363e6a953cc7b1902324c65490611f623b6cad18eb719464c34ba28896a5230c249d14f618faa0b949278f611e7e4d04bce9290a9674c349c88896a5ab0b9421b8435113a4b54ba28896a5ab20e46c396692bc2493c96a8f070606225c72794b328494b56a9792d5254e393aa91ca892a1552dea5b939aa3332284155820b06f207ec8cc93b328023cb476192f5208e191cc214f9b91423eac10583d9191e42845d58bfb177e281c449981d2b4e48d4b7f923b1f364be49208cdb2a460e8c5178a2d01ca35f27c2c6990d363e1292bc89324ae403c8785351995e229c66d8fad2b19495e4499097112a227492b808b112e17cc27987d526a2227431d8d60a6a35244450508f9ce64194b874d619c4a087415d8fb72efe534434852578116229c92b96231ac2423c45097f711495746ae89350ab23229c0a9817b0236068cac89540ac570e8c9f09182a20f1c5c8ba524599b6303c64792f9268e50e463d8c2d1f0e4912b79d17d2de639f2af4c89d0c0628bcaf484ab2e8160e666d88a11f4650e476394e51f0e60e2bf8cfbf30425fc2935cc9f194250dc98687cb24d559567ce8d932412483cb2a5305a6ca4c126bed7511af94a461a39424a54f4a8c72957f7912e13cc2f988a703d2403c936950f054a20e42ab90652fee0a9485257f7912a10d421b86031eb65104048928120125ce4bfb92a71c9e119c2c65557aaae4bd430185571dd249ec7c2847b25213d4e69e95d4a793281cc0e88932b4e4f229dfd3bf25d136f66df8dbd1ea5425e453900f212e441c21a90f11125441e84b91070c7620e4b1588a5112e17cc27996c1284254743a390372665425e883863b2c562294449889d0aae425c6e08dbd086a22547db97ad01164a8415d90eca12f22742ab9107107258ac45288970be613ccc1a8df527224b1a876d77f0d1d4b1e9439332ac133b54b3496412c12393a834d0691f624b1c76d4d29913a155cb008d28aab717cc3ea84f326455fee2f987d52ff5466680a94991b2a4b14bfe5107a20e2284108962b114a225c2f987d509e63e4cc1a83dd28424662883c89311420a8c108962b114a5c2444a8437086a225c44e86030aae4194883862f0c6a393c97a955aa20f3ba493b87d509e6441c41687470ed9441ea8d91072e3246fc8765199a03a228444b87d509e6463ca4c91990c5e46fca7e8dd8a20f227477485570c06441a732c5ef0bfe1694732562b914e0e1c172962b212e225c2f987d509e63e4cc1a94a7112e13cc2f998350faa3e4c453962b1aea425c31d883905ca0e1c449855707b20874b0e92372cd258249278ffd1e0e0c1c6ca93911c9e55a4961946ea94f22741ed8105294e0f6c3ea88a705ca0e1c95790712c8a42b48149776a94f529c10e961d2ca234ac85697772e8a5c8c9994d2bacd213cc3ea863b10725b0487c8ffd2d5e424c3a7924f1cd6523c93a50299ce64cca856c8a705ca0c1c18183bd29f25e5a961ce791e71521e31d8d9529a258e477d9486a55f0f6c41c82e5070e41c4b2292af1ce64b0a957c63b10723c8cb568f4b1cd64abc77d8e532d9f3c348ba5097ac56229c17288970be61f5427998352c3a5fbca54d7231e7d40b69c8902d1b2a1b9c842562b91425fbc45082112c56229ca4982e51126403cb0e94a91142229c172961d07b20844b159493112e37642f987d509e65d1482c8e73101a1d3c3a88f93306a36547298e4f0c6a395c6e890f9212e1f34aa08101281952a644e90f12952225c6ec85f3101a1d3c3a89397291e5b3a6ecc8970be61f542798f9322fe38746fe52efa8824bba946ce6b2519379e2338f710e124e527b8c4670d8a4572b04c8a108ce5784b045323a2fe38746fe56df9b4e36bcb6f5793af265b32810c8a72042423471285570aca53e4782889cac3f225c544937b2c3d4086453928121193576454884b29ad5d9eb6c88a6a9d7472ca754de99bd21632878d0f1112952165d98c31178e514cadc9484adeb22a43a396f4a2b31db431a862f1be26032bb4c6350ed95bd67aa976eb0170adcc054d57913a21346ab580b83e23e7a6e6c2a3257607c46e653d3abe24f4a883c8a32586441cc05901ca9133234452900527d65222aa2d545180545f644e885325553e4698b8f90a24f403c73c91269be737cc8be52a9a12a0e3435456a1915220bc2b286c31096515c7d088a3237e49fa9d0caeb2741447e5448edeab334a54a7693bd2b314efe9df911e9be337c49628e52aab711ec93d4f1d84da3c74aad96a0af635ec48579682af6356acbd8562195e6352aa43c64522e953beadc9610ad8b228436196c4b0335424b1f981917555ec65758af32f62) (ReplayFast.packedGroup 6 0x542c7df9393112622a44538387254e2eac8fd8bbf2142480c3ea8c39195e2a64279882d0aca3364b2d8c8f24ae2284151820727c25c2450b934f18f657a48df874f0ea2493c7d9948f1cae438c928930d020235fc89d94251ad639ac99390f91dbe18d45798e531cbe5a0cb8a91cd1dcd57a6454882d0aca556aaa7c8a51dd21d1c426975b2f5a5d0c8328e6f2bb649dc61c8caf2a9e217c4508bfb2dea191c84a86970fbe0a8c7d593e12e12303caf48a171dbe2bccb4191f9308654640f495112845610eac698431b4157d644b882d0aca556a773d4c52cf14d3e8f991b4a4af229c41685652bc218ec92797bd2e160b448da8303284a3fc473c8f4b1f724d0c72752a7a0ea5c747884d77914a5eb491288a6acb7596c4545293a49e4a4a77bd683298a59e28b1c89d212e22a444b88a709e617cc4498895011620b4807949111425d0cbf3863b0faa60d44528f93070e5f4c8b188a5070e225415d960f0ffe5ef41689399236a3ed47f983031dee07dc0fc8d772849458eba591bf249e458c7d9574d91521594ba697ca9aef3f346bb57d391425d0c45283870c7622a4bf384f30be620b42b2968524e65f4c8b1c1f703f2430472b84671c9a458c9ca81011c4650941819718aeb722a4426975aa12f425c953814f02a2495c4538e25086a10dc78088a5269e568408f889720121f542f984f32d7e4b1c4508ee72e6e40f49628dff24ee394c31a90f90eda1d1cafa534f9e02425c9539257086e10d40a788a711264d3c450982107560bc49589200b043403c84b9257254e10d421b89151e024d3c45088a5029e05444538e251126608444b85f309e61f54958947304223ecc81e9499258a3dec31a8e531eee3a1433d867525523d2ca2e8095227960869a788a1114e224c44b92b12ace0a8c10892e927c247ca9a7c8a51c4a225c963c8390be613cc6fa92c5258d3c0692b8435212e4a9c0a7815111ce229c712810505ca0e1c78095a1023e41cc44b85f309e64d3c73987d52d7e60844508ee72e6e4b1481e92771bfe1db431a8e529e034a9c84b814f02a25502c10c89709e620e46e28e251ddd4a9e45388931daa495c44e8603114e425c7128893086a10dc95388a51dd249dcc1081192b42047c9409585112e510424e84af291e13cc780928724f63e043268f852aae169497a8f0d0c6a1f549d787df0fc238bc74e5821a4ae4a9c452889d215e47aca918fbf212e3b6457491f52fe2245421b84351126608496792491a514b3e450821111260a8c712889d0c06229442995db090249ec8be96010c9e3ba493b8fd30c6a3a74c2186f72dee523c72792cf1e5a15ec2bf91511ee643e41d09763228560864528ee9086a49dc44e982123f2245461c8603195e229c712900f181e0874bfc88a51dd210d421b8e25112e4ccc6fa9286aff322845fd82a31f565fe466d935124ee229c7128f1103d249b46a68897201217cc27992e92e7246629a8d3512b1a583c1d2839d2556576c7e9864730866062b6cd6d925024bbc4504e2f9c5e1db28a1d7d72c856066a0083152182593495457f9914a0ebc4168747109a553cbf997f9062a58ac44b52a7913a42bc50391eb24ae548c7df909730423b6457491f52fe247e448a8437086a2efc3018caf114e389444992a7090260640bf81192b42047c94094f9162a225ca20849d095212c47808a2f142e447c5d5962f21424f1ca84967122863ba47c0908f3076527c4505143977e2eac5d98bc72a124284adc96111126225c27985f30faa442474294bd1c4a227430190fd145e2a2458a8481187242bc5748a072286227441c87d509e617cc240838705ca180c1ec94d12c724684a4387cd1c5a5094897979d04a62144bbf904ca28722845fd82a32ebe300c8a18d49183a5cf4569920d28a63b7473d92352dfe5e8ca1c92f919b60e8c427880f1c2e4544389931cb033495c44e92a70902245430188a7212e38947e498191dd23e04c1d5819977e42345d588a7140e47ac92b8a992a46425c7e4981317662f1c44e90af2fe2606485095b92c223efcc108ed915d247d48fc94771d9e52cc5fd8c03183a4834450973d1872514c73d88930546323c0fb81f91d122c545699797254e0b9421a8caf214a285c96a8d87086e10d444e86031c4a20b4793884f1cf24b7ca128303251a20349279701112d4b5666d8f8725f231eca1c93cb2f46502c98696ff1b562a248e354b3a12e389492b889d086a229c7e494b3254e42ac846863b191e47ac85795232fe23efcc108ed915d247d48fc981328ee5e5c6c3867105ca30e465783d925aa336cbcd902d062231ea816cbbf17562ecc5e390a12b7220e4712965517f2225c2f9902ca96720e4a59889ca54f22748578a0723d6495ca918fbf212e608476c8ae923ea5fc48fc8435177e30e43018caf114e38944498c0f254e05fcad09281162a225ca20849d095e12a42588f11145e285c88f8bab2c5e42849e39509176659c45e395b92c22306c906924728a639ec6ec8ee91ce634fc99998389bb32efc5e390a12b7258446078c1b241a491c61c94531cf6225c2f9821d05ca10dc21a86031c4a37645df8bc7214256e4b088c0f1836483492394531cf6225c3ea84f310723d84a4b96bb261a3fe49224dd9914260e415193e120f220b41d1924f2c5645449488dd8a54f0f6460788a705ca)) (q (ReplayFast.packedGroup 6 0x364aa17d1fd285e5842a0ac89507b20b4cadd8e9b067944feb6088a0a5172bac5df90a117563b648f691f71da6480c607972115ba56649de8af318463094b3c871d2515432644a806f05764322917cc8d181e300c9238c1728a65044a7292fb2872327c6508c2d1b7b1f141af93f0a8cf0aeca3356b98be6369c6d796b89f8f2a64c0e5063977e42848314d77977e58fc6bb4ec5843a0884b5955eb912a022caf5538585f64e12701c8a505ae380a879c21521e5578636595e0ac0701acb01569d8bde5a72a78d453282253c474351c5a38a3b12a78d38b29e1532e58094cb15fd4716a6491c4abd3224c84b88a90aca3f6caf48221114e0464ad0811b112e17ccbf38fc71b7a4e5c4058eaf11262284911c2472a093abe45082a327c24c2cbaa5505a0f20244aff4dbdabd2425c4548fc70d9e1b444498fdb114e225cbf388a105464f84ad085f31b7a13cc08c82210aca225404595392a0a07dc3ea9835297a442475797cb264a3a149c09223245e218489f9415094a184406a80c32b7a449c9408e052a0e46a47318e169f8f224c84b88a92bd23f6c45388972fce22841518c3923d63b64544950b1f7e47dc5fd95a10be636f4279811b162a0464110856519b2303c7d592252cae2efc44a8915272e2a644058caf303a1f5485091091f8e2eac76992031f3a481cb93965b290a3fecad088970be613cc3ea9109214252f408d8caf0aca4e5c4058bbf2fce22847d58bfb1512542c58a8221105a47ac44997ab07ca225c3ea85652b42046c2f9939710165f9c45082a327c213cc4718221105a180cafa90652dca4c2c16890891f9a0904a6f862f0f721db2bd5d2f518f645fcbde95990cf619d4bd55485a90a1594ad0811b112e17cc11097e711420a8cb2b8895272e200440584f3297a380408c860320ca4a047e697b70c9a4944ae8974520815746452884d2ba152165759295277a521297ac8a10546225c9f088e323e60b4488a9745207a37fcc1d5727912e1f542b295a1023617cc11097e711420a8cb2b8895272e202c40093e11b7a13cc416889d0c0657d494096e525be4c2c25797b7052a090c12091892e4e0d9497a8e790c6a3e9ca0755e99fb6425c4548893114e57a4bb7965b2cc95bde3ea88a526823cfc1a382d12d59596e45295a1112e17cc6de900f21e210dcbb45665a12e57a47ed88a7112e047c08c88a90aca224c44e884f2e961d3c3a88fcd112a3a8c04582bb29225994aff828f1cee228472b86712fca493a7e6c603291e4a02af4d0971fb630e445395a1112e17cc6de8a892a1613cc08d8b15023e046465788a9105a33648f58893201e303c7519225177e57a44499097114e3f6c08c811f1d46568444b85f31b7a13cc454882d0aca403c7e684372cb65da43a3974b0efe1e7cb7b980d22fe4c944508e572b01596e4499097114e3f6c08c811f1d46489480788a9105a568444b85f31b7a3f3454c8437177e303c61c8a0723d62a24a858fbf09e6046c58a8caf0aca336444e8ae928524e4c301965b277a4a04b72849d095212c4788924f145e285c5d58edf0faa42849e395092c5e59c45d98bc72b72584460d920d248e514c73d92f928723e8c8cf8f3f26825bfc16883472cde4d24a1255e9914a1d1cb2d974b113a2bac94a94ed21e24ef421b8a99303a1f54850980d2212480c4508bfb1f563e749038fc717565216a84972f2c4a2bcc60d8d4b29093f1e7e386832f795da61f2889709e617ccad0882d0aca5c6c8398e57249e556cba2903d0faa52f41688dff2d5a394c1a39768a693049c5554fcd912a022c15d94912a0657fc7e688a1216601ac06b9348aeb30be417b9758aedf22a43a3976e9fb7224c44b88a71fb635d4450820724493f6e4499097112e229c54484f30be6403c8b190f1115220b42b28bbf086a10dc7ed95e9114a45663a387d520b25d146e9927722b157a6bf388a127c20a8c11085f321e21594795934f2bd21d3c4058751291e49ba7edc89321e2229c54c981d09e622a4416856519b23f6c45488a70aca59f4c0693aa9fb73f6c3a3965b2e96212ca368c0f23d6542c94a8aeb0e8e224c45093e1040e3eac1518bfb187232bc76c8fbf23ee13cc41695192e5e4dd49a78f7317563f0c579826d0faa42848fd93c72a124e6c7ce9625240e306c6188ad32e8a514cad392771cf653943b694390c6a3e8ca0d97aea8db1f54b7b976b28da45fa7edc8a127c2081c15184f321e220b42b288a507ca3cac1c3934f03563f6c3ea95e9237e1d3c3a8924f2d5a4304a4790e31cd643e47bd93b3300e4532af4c82d0aca556ac06c74709e620b42b2968726664d04a36d46d0efa6032b3ec4f3105a159445283e50faa18ecb84972921f25abc8df874f249e523cb5690e31cd55c2645291b505a20c0cb56554f848e3dcabaad3e12eaa5ef2be5c8a90da25f2a8ead37523a935de8509624a2c7425c449889d22c622a42b28d77112e0e4445381f11aea3ecc450971d3015458e84b88a9112e229c8b18437086a281c8f58a892a163efc9c984f3113a180c76c8ae9215e47d42b28cd91126553c84b88a9112e229c8b18437086a17cc544889d0c0620b42b28893201e0e1c953970904425f9c45082a327c24d3cafa91bf0e9e202c3a8924f1f66523c6e9867122d659f4a22809727015c2650391eb1db22ba444e90af23ea) (ReplayFast.packedGroup 6 0x2ba445491fd07b2229c1728ad323e247d47698d7b202a3e542ab88970be6336c4498d752d7242dc9c78897114e35d45df8b15175622748578ae9115247f41ec82e515a647c48fa8ed32d7235ec80a85f30aae42dc80292031e1a0e1c66d8893181e3e1c5fc8f9d20ba180c61c95b3142e4fdc8f69393277a5424b128c1b241632bc5448ecb15ba58bc5d995c7248e300ca298c17293631f48cb83072e6e3c0488a91250ce204647a29614a9372ba4607920f282255246409439298230b4b7f93732ab248d49cd949b2b4d4e3e4518c7b2d8213cc3ea863b1e02323c81e938f2e3216ac8f591ed2cd632bc61c8e2101163582710ca171c4219c494f8dc515124c3476596729c4318ec3ea8f0d1b8e3c247298e6b1c421f1cb0a8e3f209559ae5df8bab23d647b49c993bd2a1218ec3ea889d215e2ba48f891f51da640149018c0f112a3edca918f6715ba10bc6578c392c5e4c34b3555b3914e35d478683d91f6e0aec04590992efe07dc6e393372b6210d483992812b6612cc997505d914e47f46bd88a907820b9482e8f87112e35d480a85f307b222742ab90b72d723c341c38893112a5b447db97372cae022c15d829d23b25dfcac18e9b03ee371c99b93351b0e56c472e8f7b023241cc89b970d00d61b949eb91a5203643bc1408f6d05063dacbc05737a32e1f5488a86711b8d47f644b88a91126229c8fe973711465cac1ee97f71142082c15581e91de65e4c84c82f124ce4af4a0282411e5a5ceabfbc8972e6e5b04452572bae565cdc45191fd114a225c2f988a91126229c44e85570c064194bfb88a104163b54788962303d2510404a809121324a0486d9009208a3f6c2918ddf21a61d2432690032aad5fde44b88a52e6e228c832972b0c06155c27991fd0be622a444988a710723c4410e92a103d2510404a809121324a0486d90092fee4114b9c852320d6434ab95c8a723fa22a444992a111295cde8fe88a711520b6493f5717912a45c450c8dd4a3fb229444b88a91126229c8fe971711465b0427987d51142082c77982a32a0a497c04a80910516402495e973729325cac7bd950722995c5e45491fd07ba2eac646889719b6224c58a88a7181e0b64b8b8ad311422fe48f88d75177e428461c821d2a3a5eacbcd8f1721320f0415d82b90562285c9fb91ed23ee3b4c9018caf25d20dd48cb82fd061e4e945448fed18fa327c76597f12cf22b74c088e972d7205840ad912927e154dea9b85c327e252228fecbab19b6224c58a8c0f113a2ba48578a891dae3b648fa8ed323fa22845fd8fab2cee32bca1891fd11423eac6078bfb162a2eac44e90af15d22a2476b8ed923ea3b4cb3b90a1177e480c7ce9207112622a4453820b195e0b64b8b956118725c9c50b8ecb2fe25424b128c1b1862514c73d9839302e571aa18cc392e4e563450b93bd1d963efc9c956779152229c76a8892a3fb2a24a858b15175622748578ae915123b5c76c91f51da6225c4538d7521422efc90191fd17f23e7444988a52cee22a4b6082d9043a32bc78b8c39279a336c6078fbf27264ef4a8496251836482ca1886710cda4ba484c837506ee411415d82b9254a285c7e68c7d241e48bcae38bb32c5e281c76f5431962a2a2476b8fbf27264ef48fe8bf9112e2294b3b88a7113a35d46578c39279a3ba45d590af15d23b648fa8ed319b650c4b178ad315b950c660790a1177e480c7ce8bab2a12589460d920b114a5b042f98bb32b8e2f1c9238c03296e514c60b8c7d1cf653943ea88390c7650e49998f09185a119cb6f8ff89f9b229c2ab860320ca3f347ed90d2a3fb224c44b88a51152229c44e8d752d820b6410e8caf18722c545d590af15d22a2476b8ed923ea3b4c8508bbf2406336c6078fab2e4e5c5cab08a171d965fc4a849671240e47f445488a7112e2294b60971707ae224c16c9727142e087478b8ae9286219c4974837506ee4a945698a071ba950c65d58897114e35d45df8a891dae22a444e90af114a5b0416c85572cee180cab088932e4e285c76597f12a125c5cb0792ab1fa632bc58a8ae91db247d476990a124064f3477485f32862436c54c962915a6569c55685290a564b9a8fed2352dfe56a4c0bcbb3302e604ca8296ef049e4982ad4cc0f2b8e491cad453338faa4a1c7849332a863510461c88a9114a5b0416c8bab191a336cab097b720f2604c9708bb3258e50c463e91fcacef224c44a96772e4e2282b3bcb15175622748578ae915123b5c76c91f51da628647658fbf27264ef49e388950aae3234452889719b622a444988a71aea5b047db8bbf21425424b388c39043a022c15d97c72efe2b4c56e962f176659dc63e8caf268d59de3ea8fa52fca4b1abe3c8950576022cac1889d193e3284ad793eb06ba0d7cbe385a92bd641bcb3b55f59766571abd5c8a925625472a42cf0d25cd5c9e04594909cc7403c79551a9953259bab68c2c72da1509e5699426ae2f22a41058faca3fb4284ae38c0f2ce247f49238c1b28a6482cb8b550784825172702d2632841449e45187d50a42148c9a955bd86f240d270fcf0d20bd4f0e10382bb070e04149e1806f1c3e4692a5bc8a5241e48bc85095b8ac43548c73a911f2c4154361f1950c9cd339a498b54c9a6f65324a5b5247981e491a8cbc31105ea465a923d247285e306ab08cc0f2416481c60d8fab17f2))) (q (q (ReplayFast.packedGroup 6 0x5ef2addc893112a47f49ff972717f22c5444e90af15d228649fb8ed923ea229cac48bab1da6225c6ba8bbf2142480c7ce808b0576560c6578c3910be2184be38c0f114631f47b78a891d963efc9c993bd2a12589460d920b241e42f466c95bb1b365a1c6fc8119023e3a8caff828f1cee540c72b806b0ce25c3472790ef01ae03742168aab1d9a3d74ad5962f1766571c9238c0328a6305ca089549190250e461690253066569484f8fe91cc937e644b88a71aea5f1c1c388a323fa4ffc7da867111262254ac4903526aa56c485e8c7d01160aec65797271872217c4309171143220bc2f9889d0aca2c546078d9b1bf208848db8e77085a1a2497386dd2c0937e644e884d19b22fe48578ae927ee3b648fa8bab1da62efc85092031f3a2a247658fbf27264ef4a8496251836482c907882f0be615948818df908ce5b7c7fc8c3128a65044aa48c81287230b460b8c032b8e2eccb178a071dbd37e63c89687113a213441785f30aca3c3c94e842d1bf24b9c8238f0d1bb64642addca1927ee3b2c7df889d215e2ba476c91f517563b4c4538d751d9a566a85ed7c7114e0b4444a889323fa022c15d95832b125c9c44b8d75105e0e1c44e856507b2087485e8f0723b242947db96752efe07dc0fc82a71d3641b46cd8d3f2b7650540e796ed024241cc72b96b92722393cbd49336addb35d478385f3070e40d4ad893e726aa5bb4b34882f1b32119c9dd506d854e22549cc8e0320da5c32b76ce4f253a10b4b7696a9202d4ffe44a88a71126562444b88a71aea2efc58a8a1927ee227454c8d631f7e4e4c9de8bab2a1245249e390a12ce2224c44a917123fa5f1c8578ae90aca303c04582bb2b064ffc9f997e7191e49cc6578a07223e58bc5d996112b8e491ca17937f112e4ffc3ea84f3112a0aec449808b23fa20bc2f9889d043a3edcbbf96932fca3e9479f8e11249e119c9ca537f99b25194b078c392e4e4dfc5fc94c11fca5bfc7f9923515124e6c8e653ff912a0aec449808b2b06225c4538d75177e2c5450c93f7113a2a646b18fbf27264ef45d5950922924f1c850967123fa44142f997c7215e15944518f6f2d26336461c972717f258946578a892c52566c4268d9b29d643448e58ec52116148c9ff842d1b6e1e243c8878f0ee6490cb4e90fd1eba1a9430286ad208e3d348c391770e3e579aacdcc7d181e323ca19959b2ab248a2b49d7c7114e0b4444a82bb1126022cac1889723fa20bc2f98387113a15941ec821d1f6e5dfcb4993992f92354c8378e5d21fa3a0cad896b9272242128f7caab155a47bc72f85290aa2412caee4d539ca2073c6a957c7913a47f42b28893114e229442697c70c063ba444b85f31b36593c788958903d2510404a80912dca457c9408df70a46218442f8fef114620b4bd69099208a5c448b192c127ea4efc70590d2ac9f224c45391fd113a2294be38897289a22841038fab181e2fec9128bbf1dd2159430193a9200a2c545d590af15d25c9c50b93f71db247d476992031f3a481cb278cd9187232bc92a93f715a647b292ad393277a5424b128c1b1862514c73d94e528724e2cae38bb32c5e358c5698adcac9f229c8fe889d114a5f1c44b944d11423eac5fd8bab195e17cc77485650c064ea4802884d191a42bc5748893162a303c69f915f21b6218442f87f9101a203c61c97272c9e4cac1518a17177e59048fa93f7253a3b4c23d92552406358c7e79141231215ec7ce8fbf15a6481c9c98add277a58bca848bb32b8e4e2c9238eb9287239ec7638c9724365c5c450820b07864dd49d993eb1ef6329c8308fb11db6568c75b8ca31926320463e87d520d15c5e45195b522fd41a6ada876ca89b366caf093cd28995f1e44988a7112a562444a88a511265f1c44b96c12e4e2282be3cbab113a42bc5748a1927ee3b648fa8893112a45c48fe88a5191a159458a8c392e4e32bcbe388a12ece2efc85090692f5a087463e8cd92e2d41a6452889d112622548fe97271142225c834974318fa3364bb390a1177e1594be38caf18722eac8578ae914324fdc76c91f522e2323458a9717940e548c7df911f2b8941a6449889523fa0aec84c8671011639dc44e88a5112e366cb938bf9162a42bc5748a1927ee3b648fa8bab1da62284bb390a1177e480c7ce85652f8e30e48b88c8d114e303c6b18fbf27264ef4a8496251836482c503911f2c5e2eccae3924728a639ec90a906929825bfc91a8ad32e2d41a6a1c8ec7192e329c8348ca31926320463e97e52c115a4e2b2884d105e550c3aa85f31a7e59a486b93ff2d263c3c23392e52b6e5b7c2c88dc70a5e16328fec89723fa58cc4508f87114613cc45388a9041635ec80a938f2c6a0f64449925f257634b645181051a5a5c6c6988e731b9558ce44b88a7271e22a48fe821d2c6a58ccc1c88a7115247f49c7821d2c6658d46bd810507b25eaca508d2d1a620c149b35839ad825c6ca50538f914e22a4449938f30724e3c44e91fd1152224c45386031e2251048105839a54222529c7c8a9043a2eac44e8557215e2ba445388a923fa225c2f98893162a303c6bd901515a647c48fa8ed3271e22845fd8fab1f0e228c63d84f31b2a4b148028c391daa5c9c5df8a1724064fdc7ce91ed240e4e4c90793bd2a12589460d8c3128a632bcc1c95c7176658bc6b18adca71f2c545d5889d215e) (ReplayFast.packedGroup 6 0x2284b478d632e6a5b048d88cd91a72560cad78caf220a42845d58bf921e2403c61c8bbf27ee323458a8c0f2d3e4ec4be38893112e22540378d3921e2403c0d4808b2186037445382bb20f222848fe91052d3e2184c199735114a5b048d88cd921422eac5fc8c39191a2c5460790af112a01bc69c808b0576560cad78caf14324fdc76c968f177e358c7df8e9715a62b729d8c8612b3260ce81298332b4a10bc35893b0ad3f229c44997c7112a01bc0d4808b21865cd4452968f112e0aec83c88a12d8246c466c8d392b0656bc65790a118722efc50c93f722e2323458a8a072d3e480c6b193ff14324fdc44997c7112a01bc0d4808b2186229c15d9079114222947629657140e358c7df8bf92d1e42845df969f24063e748fe8565112e17ccb4397352d8246c48e5929d21fa494c66c8d392b0656bc6579105187245c46468b15181e53acb4e8605085a19bc7ae909f223e504a9ffcaeb252a4ef4b3c8a992c41504e90390a3241e4ef490a9627282546c604582bb20f2228406c81a9214a08748ec97892a1a0a9c05692b103ee46c483992beaf8f224c45397c7070e4ffc45095bd27aa4f7c08c92a6ab7b56f466c889723fa4ffc45088932dca4f84279882d113a589445382a3040e595c7d58bfb2f8e0e1c60787d52426218442f9225279a3f3cb12889727fe22848fe889d0be6081c44988a72f8e0a8cb7293e1244a4f343ea84f3105a180c1c3856505a250749a791f30232048494091152a0a4aec884849d2bd219c48229381249e5d146ca8e171e1a18d470c86a69f9f3f3ca20849d20f2493c9a98eaf22223ee46cd82710486090473c91312e8a4fe27e7cb15113a42bc5748a1727ee3b648fa8bab1da62efc85092031f3a481c2f98c3918f6483c3ea84f3105a32bc3018f5f224e11ec6b18fcf1f7e4e4c9de9627183630c4a299411286e20b477487472b6a4442a1bcc8f25f650dc9f48ea124d5386670c876ca42713cc416915f2d121274741912723e640d2aded1fd0aca589444e8603114e5f1c44b93ff1142224c2f982a3040e5b949f095bd10064b7c406885f05ca13cc4169657070e4f343ea8eaf04da09c490988a72f8e0b948fe889727fe228444996e527c22274b1282070546180c2b2934f2fde0464940962b2a0a34fc9485213a4263874888862f25a24fe4729903d1cba169472880fd1e723e2c7e655bda2be5a2424e849f1d065b84927934f0c5e5ef2b72c8a727fe228444982a3040e595c50b93f7187232bc7d58bfb2f8e2c5460788a318fa0b445448ecb1f7e50a49c993bd24fe48945d59627278e306c7ce920b1862483ca2994112dca4ffc45091fd113a225c2f99625040e224c45395bd244a5f1c45182d10aca20341ec8f07270e5104a4790791cb2139ca37975f1e5251dca6e5387914647f49ff88a1113a225c2f99625040e224c45395bd244a3c1c1e1880f10065f1c168927f283a0a8c30183870aca3d7c940929d2d1a4304ad897c31cae11ec9c3914103f239348c18f7b05fe3c246ab8e02adcb3364aa48c8128724e2cae38bb32c5e2b4c56e547784824c2a6abc7991aad56f658a91fd113a225cb1288a727fe228444982a3040e595c50b93f72f8e228c5448ecb1f7e4e4c9de942918fa30e46578fab17f6303c8af968928821274741929d2e5e60fcade8f072c5e589c5d58cd928ee306c5d98f9d241630c4ae3920f29e1589e5d58bbf2142589ab12c89527fe228444982a3040e595a9ffc8970be6229cbe38387113a47f444993ff0c06589478892a702425b92b12d1fd113a4ffcaf08897114e20bcbe38565289a4f34b1284f32fce1f54927925726823cfcb858121068e0b44a128ff11cf23d2c9a19324ac4b58949ff8897114e35d49e691fd113a513493995e1105e5f1c2b2880d05ca59a498984f30faa495c9a08f3f02420d1c783928926494c4e8fe856527fe2274301927310064b7c44b85f3043a229cbe382e507b22034a268c8f1aea4f348508bab10be218461c8caf2bc22efc1c390af15d2224c58a8c0f114631f47b78f0727324c4c5448e4f264e3b5c273946f15323b645038e7909f253748fa95231e723f4c9f895b31e963b4c7df8347142e480c9c98edf277a58bca848ad323422eccb388dd50b56571c9039235248e483cb7f9453242a5304a089439192e49048ed8fe7220e397ab12ccd9114e47f444e93ff112e51346478d75175630e465797c7215e2ba44498b15114631f47b78a891dae3b648fa8ed32c4a5c9c50b8ecb1f7e59cab12cc39195e2c545fc90a1177e2eac44e90af15d22a2476b8ed923ea3b4c9018f9d181e542c7df9393277a5424b12943326e63f1cacd51078c66441a939d1fd113a225c9ff8c39195e57844538d75177e20bcbe390af15d215944498b1522be5a24b708a992882127c74186c9265647ac7889273278247d45d58c8f2a46428433692571f7e228c63e8f6f1e0e2a2466c94cd28ca6074ae2960f108656ac7f991eea7ff229c449889523fa4ffcac488972b762c5450c917110c2217c61c972717f2281c6b190bd19b22274ba18c0f113a42bc57493f71db247d45d58ed3114e35d45df90a124063e747df9393277a5424b128c1b241632bc5448edf2c5e2eccae392471806514c60b947f1cf64be4b7f9439185a4094c198fe7235142f68fe93ff2b7618ec44b880d217a)) (q (ReplayFast.packedGroup 6 0x34f4b9a8ad32e422b749de95092ce230e483c91b117f233645038ecd2c4e4f4c60d8bb32c22571c9078c032a025bfc54c91c6a0a70b441f281cf0686414a94ad1fd1126229c4529295112e3c4415281e9012a02446fb88a324222284a3e8207052e4114af488a30e8e5ef433e86771e2548464538893252a225c78888a5012a02446fb96c0a52b4a544509211040e47f44528747112e224c757826d2b1209cc74e8e612176285c9fb8ed904e24e6c7fd8caf17562c544538c0f1532358caeb91f71da65bc494a88a11f56303c5fd92c721422efc58a8bab2f8e224c85d8a1727ee3b6444b91fd2b122a646b195d723ee3b4c9018f9d240e484410388a50e8e3abc13682731d3a3984138939b195e229c61c942119b22b4c56e9721277a589c60d8c3128a639eca7294392716571c5d993d3140e39d2b78d6f1140e39d274ec6470d563a72908d2c7252a228465788a511262c544518c7d24225bf461c9727140e081c1518a1715a64dd454c88a11f56303c5fd90a1177e2eac8f891eb23da47dc76992031f3a481c9078c8d114a358c56e9721277a589c60d8c3128a65044a7292fb28724facad7938b1b5634d4ae38e752a4548468fe9589265631f445192c7214222947378bbf252a22847d58bfb195e2eac64697c711262c544538c0f040e0a8c85d9375142e4fdc6b195d723ee3b4c9018f9d240e484442f8c392842483c66c8ad315ba5c849de96271836566485786031d2e327c65095f927d61f04a51559998622bacacc945315e6327c65094e506ba1f0ca1c97df298e4e2a908d29511423eac6078bfb258e42845df8b151756225c8fe958926565f1c44990bb142e4fdc6b195d723ee3b4c9018f9d240e228c63e8caf191a2294453915f15d64ddc9de9627183630c49088c3928a6508466c95992b2a327c650943906ba1f0c9c597df2b8e509c5d95523a7a62ecaa63d4f32be9508645082a3040e0b641e194212fd6053ca6396ef24c2071c1209400a58f4a544508893114e48961039224a0a3414410394d50232373294ac897252a31f43ea84f323fa2294ac493cd2d0e17cc2b296c9ad965b249635295914e224c8fe97c7114a562444b8d7528e230e49e69687214251345758bbf2d8220bc65785f31756159458a8c0f252a12742ec96fd291e3c3c99e84e728de5e14a918ed32bae4ddc90193bd2a1259c4ad495a317f2589c60d920b241e5452ad4d5d726ee4ef45df90a117565e147699203114a5bf4a208c39191a56a4b3c8bf9193e328410382a30f861e043bb96e9291a60146fe5295914e224c8fe97c7114a562444b8d7518724284a268aeb177e5b046578bab191a2c546078a99252a2fe4bc28ed324063e74a658a171ac6575c9bb93bd2a12589c60d920b241e2b4c54496292aa22eccae3924728a6504464b921b140e48ecb7f93c91a7a4dec85395d525a5568ea4784e7093a51042f98207054641e4a4692e128b24b143739336a47732344528c0f298248eca1c8c8119264e7c8308fb11db6568c75b8ca3297e327c6508dbd247d406e72b91aba3563cb4a2c54cba9962a247bc54cba996229c44997c723fa56244528897289a35d480d8cd9252a2fe45df90a1162a2eacbc28ed324063e7461c8aeb2d8232bc60795d726ee4ef4a8496271836482c9079514a997229c44997c723fa56244528897289a35d480d8cd9162a4a545fc8c392d8232bcad48a891ef154565698add15e653cca8a94caaf0b4cac8fb8ad32f0956a69958bab2bae4ddc8fb93bd23f652da80dc2bb011601bc1ee821d2036476294aca891f56303c44b88a71aea42845df8b1523fa5624452944d11265c9c50b93f71532358ca76920317564a549de95092ce2481c61c8aeb195e58a4ad4889723fa1594ac48a991126229cbe388a51aea5c9c50b962918723eac60790a1177e2c54a2693f71ac653b49018bab252a4ef4a849671240e483c15182072d0e2bacb60882f195e3234b34978907865084bf58ad32aa2053c84c92e9293e2ecc95d82b905620ddc1ba95c724c2539c0e38fed248e0904a29823f28223cb402d80ab192e51649cd8a07145a486c93a906323b64faca608ca728723ac2ad4ccd92aa22efc5d59509114a5b046468bb32cf256a464f8ca12dfe0d741af87c50f86575472f8a072bdd51c6b4396c1105e17cc2b296891d8a5b8424e86cb28e2119c93a90d7097212d425697311bf63c34789852d0a4e19c48ad96a52132394c3239786ade3323463d8c3911423eac5fd8207244a2efc85092031f3a481c9079215175656ac85193bd2c4e306c61894532822325c65390611f623b6cad18eb71946324c64094392716571c5d98ad327a5406e80d92b12de1532e6078aff1602532ca9b569f9dae542c94a54b7977e2eac5d98bc72142480c7ce8c0f2c4e584460d94b6ab2f571cacb4d39a88260fa861c06f01ae00c404582bb01a5562644988a7112a56248fe88951126022c45382bb20f222845fc97c700de06a486180dd2e6a43c48078d391872225c50c93f71db25a3c5df9171114a2c546078bab21424414b608caf236233646b18fbf23ee3b4c9018f9d2d3e31f4bf397431c8a281c575929530664ef49039627183630c4a298e7b29ca50e46168c171806571c5d98a992c415a7e50c889323fa229444b88952f8e01bc0d4808b2186037445382bb20f2) (q (ReplayFast.packedGroup 6 0xe1c8969399264e3dbc63e8a89191e2c549458e571126414cbe388a72ee2225c6ba91fd105e4ac478391aaa51733649458a9921422efc58a8bab1dae3b6456991ed23ee3b4c9018c39195e5c9c7028a1719b23b2cb14972115ba4ef4b3c8d4b140e3b8a931d2e92dde0bf49458cd924c64242945ced717f2542c94553a7912e229c6ba88932f8e4a5482983e52d5a228cbb8927f187232bc0828387225a0d0496d8a891dae2c5481a8fb506ee0bfc17e950b274e3364945983317f14e9e10e93a6a5172b4c8f69721277a589c8508bbf17563b648fb8ed324063e744518f6f18fa323c607928b28665ae4a675833a962081c15190792cea0904934823f00b63d42b16c1ab2c594e6e44a81a92c31414e829889709e617cc8fe8747105a4a542b29835273647f444b90530faa13cc2f98747105a5f1c94a85651126229c1039833244a046409095052216371482292f52ab54896453889323fa5f1c94a9053112e60cc151820727c248946b885f309e660d43a3882d269e5ef48bf862f0efe1e0c3c287791f72393c6e997c32d02463a6e9d74b1ba641629cdc8a12d0e4d043c28fb92d96393ac19c4f30e8e20b4b6097e7268260cc9cd5225912e229c4498d75244a22826b8d053112e13cc8fe8747105a4a54be38893114e22540d4806f01160aec6b8973520f22284b6097e7268246c49cdc77f2e95414e94a97c711262c544538c0f114631f41689053187232bc93f8a8917563b5c9cd91fd22d24a5445388a310be218444b85f318fa0e1c2b2882f1aea5a1c86193cd1e5612742ec948f1e1e139ca3787990f42417c8fe91170aca20bc44b88a722d24a5445182d118fa218442f968721864f34795849d1e1e523ca37879f22061e843c284e70bb217cc1c38e1f2d8637146f894590c661aac36a9174a0bf3ed4ad886711b8a417c3558df0a73722845fd94211f56414485d8207054633645698bbf142e4dd48f690a11d964e6cc14972115ba480c9de8f9d2c4e481c60d920f1862514ca089549190250e49c595c717664f4c54c96289e573cac44b88a723fa45a494a88a305a249fc63e886110be5a1c86193cd105e17cc1c385651ef241bc9408f5f206a3ed4ad88521253a19c48db846724ea4d54b988dfb22ba394c2968e1a9ef347f48b48c3918fa303c7958bf9252a229c45182d124fe225c6ba90a1177e2c54430885f2d0e430ca268a891dae3de4a7692031f3a3efc9bb93bd2c4e306c905920f0be6445c66c8aeb279a20bcbe3810507ca0e1c449962d2ba6046408f8ea31c3e445484c82b11a6241cc72b806d1c9e49c427397ff02e205dcb4855d385a249fc5d58caf20a604141c390351f6a350433895d326aa56945698c3115ba514c579941129e655245d995969a6334c417f93669c3f229c0908119112e35d48fe9169252a228c63e886110be5a1c86193cd105e159433892511cae3c3c727945928de4cf423487990f42387a88bc8a723fa45a494a88a305a2225c63e886110be5a1c861944d0be60e1cbe385651a7e087488b906f25023d7c81a8fb5253a4e9c72b830f2ef6550288bd05305a204141f28387222e046408f95a325625b5c92855a3a22a568c69882ff24b9568e83992632dad445e7da92b1222d3cae45391fd22d24a5445182d124fe225c63e886110be5a1c861944d105e30e42f997c70aca224cc198cd91e5647f48b49295114e228ca0e8207112e31f4430885f2d0e430c9e6882f0aca224c08c812120e65bbca828e57208a3c3c7279459267a11a4c1d4f2bab623cac2ec96bb2b453caebe39295114e224c1c38fb50ce20b4493f95b11aea4f348fe882f0be61594795906f1ebe148494e91b708ce52ec93a8dfb0a5a5212795d0bb142e2a2454c96291f56303c168927f21422efc58a8ed71d9653b49018bab1f7e4ddc9de95092ce2481c90782a315d632bc829810507ca0e1c81a8f2b23a23ed46a0837703f2574c756803f15a6554482a901f17663aacae3924728a65044aa48c8128725304b7f92352b4e2ab49cd814100b6353cb069146b0675074151820705a25facbf7814f2d99430e94a88a705a249fc6ba90a1177e2a2476b8ed9175632bc61c97c720a6224c58a8c0f112a286487881a900de022c15d90c321763b2c80795eb1ae25cd45fc8fbf1a7a03748d891f7306633647698ad324065c8456e8f9d277a481cb13920f183630c4a2994112a923204a1c8c2d182e300cae38bb31d9a4f4a8b4c8a3114e45a41bc94711142225c2f9929505a20e1c8fe8565112607a48909689278a597444a5169975651c44508fab17f6225c2f988a72f8e4a54451905305a231f41c391fd0aca224c58a8c0f040e0a8c9ba939b22d24e5c6578e83151240d454c8ed71ef20ddc9958fbf278647dc50b8ed32c5256ac85193bd278e3e749038c39241e508466c915f1a72589c60d8c3128a650447438c8128724e2cae38bb315a64f4a8afcbab11423eac5fd8105162a303c8af8db1274235046c98bb3201a306cb588c312b8e53c28b4c2a3040e595c44a5471912e4a5445388a305a20e1c8fe889328e20de441785f30aca0a940f491212d124f148b488952dce4f02a38c897114e35d48508bbf162a2eac44991fd2f8e51c450c93f71db24a544518a891d963efc8fb8ed32406225403781a922e232bc8298c7d181e57ac04582bb1ae2) (ReplayFast.packedGroup 6 0x472ca45818d031e5f8c80d95ff24a20aec15c8f5b25c6285c95f80b11d9658a466c8a07145a2b747e191c5296d4beea4597e3031a063c6e794f725d24b8c7da8375191a0e2c7f695c32072542c9038add241e2bccb419627183630c4a29941125f6336410e92be9b9f07e49288ea320355386a708035015e373a69ecad323e23b5c8f691f7175647ec65788a117f23b2c56e8af32d0652dca628a071dba2a64aea96291a7a569abf1ce5923725064a5d51cba79a17ccb43882f0aca052c0a481472d66472ca23925128b24a7478784e728de4cf4b9c84690dba1b54811879b0efa3c346e291751be146b694a8daf1142229cbe391c91126553408d8895285643c48078035112e17ccb2b821b1d464d7c72c91b9235a506405894bb2fc64a6ab2bc2bb051e595c0fb80b121a936be45397c711464724449954d023606747c692950aca48cc83c90bb040e45bc44b9045057222549c685f3279a39bc33881f903ee4944970935f1cb203fc8dc9535291650640c6918b1e5a3aeca5dc82f2d0e52ec727518b9e32462c94b94e9222636bc6d696429d77081c75d930b1a820dfc748516f86ee0f24156916eabc35a0c8578fc2aa9b229cbe3954d2bc22fec45091c9181e224c45188a5283a081c9c681f92fde3364574889d215e524450b93f71db247d41c397c51756602c61c8fab195e2a247658ad31f7e2b74b908af323f65a0c8ff9432aa9b57844508fab17f622748578ae9252a1594be388a3239231f4453811b181e224c61c983f2a9a524483c820705462efc5d58895142e411415c82b126ea4e343018ee927ee19c40fb81f9195e4ea476c93b7307647d4bf98a8906ee0dd4a85972f1f7e2bcc9c9968323f64f1ca848f9d240e483ca448cd91d124dc4b5e57ef9d125fbaaf0c89d215e2ba4be388a3239231f44538c392bc2336444b8d75177e224c7888bab21423bdc94a8897114e5f1c45191c9113a224c78891050be657844178565023621346cd944d2d0e2254c1395b125c619c4b5c93911e1a371c97396f90e4e10b4b738e4f299a440c23394bb0f121dcc9c485351cd1609e44e88971126229cbe3929511464724788944d112a5c9c5fc8d7515d242bc50c93f71db247d45d58a891d963efcc1391fb18fa30e4af09171195e33645038edf15e65a0ca5b94c515a63b7277bc8a5191e0e1c7b793992c3232bc5448ed71db247d477b8ae9113a42bc76b8ed923ea229c6ba97c723923c448508bab177e30e4607972717f22b4cb5c91ed27e2542c9c98add23f62bcc901968328653bde50b8ecb1f7e4e4c8fd9203140e2b4cb5c8add2baa2bcc6ea8ef6a8673e74b139432ac33228c08d88a5070e472444a81a305765864ac18e032f920f4c1ef903525c60ddc1ba960324a1578645397c7252a20bc2b288a32392046c8e9821d1e0e225c4498f112cea578445397c71146472494a889711263c4410e9675105e159408d944d112a5594b2b8fb70ce207dc0fc96b927220a9c99b8e8921064d549b8818d2f6a4492af0c8a507b25f0cad896b92722371c78696f91f6e4b9c7ad8295112a3a140fb81f90572578474497dd28b20f04996818d257d5f161bc97c4a52b228cae688a911465f1c4538893043a4a544518893114e5f1c8e488a9043a59d478b811b29fe5f1c45388a3113a224c44b96b92aba225445491c91e2208742ab811b02a605549288f5b1e9e494c6bd88a51b2e2ba4be388a711462b4c44e88932aba285c5448ecb15ba2bcc85788a927ee5fc48e4815302aa49447ad82a7043a57fc15c8f1706ea4a94788975f17f23b548f891f5175647b49c991fb1872336c63e8caf296e53145038edc9b2f3ba4b268dc6a9ff53fca1683d707825af46cb92bea52b22849c681f703f25f32ae6d5cd2f8d5af697996bc9af722a4be18d7b1b8e40549c8555d914e5f1c8e488a9043a59d408d95652cae07dc0fc82a721065574744818d07ae4afa896cfd31e255f1e45388932f8e44b4450929520325c7483c82d1237e225c8fe820720a604141f283872eaa090489888a32e8a4fe2baac8a111460a8cbaa5019af8e224c89688a1217622541518207112e17cc45390532e3647f480c94b1114620b427990c10232048495d96892dd2218442f948d2cb651dcbff50c1912e47f489688a1112652c445193e118f65f1c8299019177e229c94a83e52d5a42ec50b93f71db2225465782a3040e3eac5fd8c8f070e2c5460790c120ea3ecc6c38bab0ce242849098c3915a65d148f691f71da6480c7ce9207241e358cb9093bd2c4e306c618945328224fe44068cd91b624beaa3bd02b252d36c6650930d0eb23c229fcc8a309e620b445082071d5e45fc13893f8a963414cbe388a7252a0f94b5694b1112644b445082a3040e5c6cbb88db120e6015ca3b82949b6322841518207236a0bfc17e940104820a52909d6891d06228c279882d114217cc08283e50aca484c893849d1b623d4413895252ffd44b644b97c7114e414c94a83e523fa20bc89691bf05a2228c27996f6a25b47f444b912d09e6414cbe388a7252a0f9441785f3306a5c8cb7b512da0a65f1c94a8105114e0e1c1f2912d2d5a2a2444b8d752e36224c58a88a3195e49fc61c93a70232047c93188a72f8e414cb8d93a720e6228c449811f02323a8c44b929507ca5ab4bb8939b1aea49fc61c8caf020a))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc92896eeb01f229cbe3889322de4f6416e82db2392225c7ed8565114a046c44e884d301e5bbcb939079040e0a8c338836324a2225482282b920b6015c301944d2bb63dcc3559279048a49dc840900f02fa3c6a93bcf5b2dd249dac07d80f30153f6e45293d92f8e229c45482f305b20bc47ed889d1126402c44b925f227d3f6e45397c702364f6445488a505b2228c7ed82f105e646fc44b91d3043a513c44996c111424e3492f972720f219c444a90451dd2452a93bc6711e25452e45188a51e26416c8a5927702aa20e4baf88a0a297228c4528f0d24ee452c80e960f1c0149de4519277233a3c329ecd3d92396225c27985f327e61f54c1a94a9112e4f648e588a711265f1cba2889d0aca17cc279882d207a591c08283e5033a025c9f9811b1e6a41e48228d2d25c6398c33881f9252e4d7c35586b129d152a6a5488a0ae8b472c44b85f309e660d43ea93d927e65d148e588970be613ccc1a97c71126025c3ea93d9105a15949f982a327c245b42ed8dc522124e0477093231ba2493a8b6d1cb2bd24f64449889727c20a8c2f984f3306a5f1c04b87d5105a4fccb939079112a411430190e121b211ec8939353249e45b46d1967f2e9e5252ba2c8a12e463cfab23d7c71126025c8e588970faa4f64416856509e617cc9f988a7114a57a43a394992d825d3c7a3862f1142081c79a8eaf306a591c44e819d20f25d1482c903d2ab641141228243286a3974970978d1e3a17742908f37283d591e6cd8e4f2e4e41e444a9045291e180cb2353d9914e5f1c44980971e225f1c45393d92f764b8a9ecc89717565f1c44988a9043a4f6444e90af15d2336c9f988a7181e2294b6088a117f63eac79a8ad323e247d45448ed723da4e4c8fd950b15ba2bccb418c39195e5632c16c1f73059474ec0791d2a32f3b2c5038edea7e7472c45397c702364fcc452919707ca5c228cbc89d232e155c9f988a522c6228444997c72392472c453811b0c765a142ee85cb1e2246d497188971bea361c181867109e65f9c7849425306a58e473c924f25464c92b42c8a72f8e458c4509197239618ec2ab88390236225c2f984f32fce1f54b4291cb22c6465c45095e90faa13cc2f988a72f8e5e5431d855727e6229444991c902360f64be18f11043a3c24ba296b929a242148da900706065852b42d68503d219c478498352fa5465e45397c723964fcc45288a907b20e1cbdd821d232e5aaa9f9d1cb22c6228441c97c727e617742eb85cb2aba57343a3889709e61f54777555daf8e4fcc2ee91cb22c6228444991c9114e2274ac2955d1e22225ca269743112a58247db866f2fc9557644e916311425f1c9f985d70b96472c41c88a7216e224c2ee9585239218ec788955d112e22546fa93329ddf371477753f3a7e6472c8b188a1107257342b287472a86225c2f984f3268260d43be8fb929754fcebe388a72396458c450889d27e6155c41c8893239218ec788955d112e22548328df527224cce9e6908b2665458e8e588a72f8e046c8b1958711521594416980923965f1c45391632b0e22a441685651f1a224c8e4886110be172c83c82070546411444b948d09e657a4a3b903cb0136024b8491cb2f8e229c8b1958711521d1c416856511264724a2f90f320f25dd49818897279a19c42f984f325c245628b1c89d11265c9c44a88a72f8e0a8c1039163114a46bc8e5811b112e4f849e6934f2fce495a8b1c89d0aae224cbe391c92396229c08d91632ac221346d7972720f2081c44a90452606180c33893a9225936be44997c7239260faab0c8a72f8e224c8e488a92ac2054c0aa975eaa9b0dd41bf9124a397229cbe391cb114a55340fc92e2aa9b229cbe388a32a9a36bc44991cb114a0f941c3962d020a4b6cb5683412f6e22848e495312e36225c2ef819d252a4d7ca4592f105625e3c110821f043a3a8c1259465202646e42cb9578af6f472408d923320f245bcbdb92510562051cb5e51cb914e5f1c45191c91126553408d819d1b5e225c2e485db0bbe4a542b28d3f2eea127424f8f0f23964a5445197c7114e55347c691c91b5e177c44997751cde127c08d819d0b921594919907922de5edc9289045057219c40a380ff237254d4bf1905b291650640c6918b1e5a3aea8e5c8a1105e5a1c8e58ec52d66408cbf1944728b2373c80d948b2cea57fc273946f267a11a436e86d52e7206340c782b91b8a37c4745877d2d9d5dd645397c702362254a1590f12e4e00d44508ec52cad36be45397c71b5e2294bba81f925c55dd645397c7114655346d788a52e36224c44b83e52d5a0d0408292db070e58b4a98819d252a47249af948b25e20ac4b3a9079043e3a8c12588a1202646e4bba95789b5f229cbe38c39114655347c68bbf033a4a548e48c7d0236303c4498f1117562b4c85091f11b5e22845fc882f2d0e46b444b85f3279a51346578aeb15123b5c8f691f72d3e47ec9018f9d25f6224caa688a72f8e228c8e48f111f1a4a546d788a1235a225c544944d02365a7cbc285dd15d65a1c61c8c7d029605240a38cd924a23d6ca7b92e92e724b8c7da82a706ea40c41c58fed1a7a285c15d982d29c24d7abc2c8a72f8e228c8e4954d11263e3478892951b5e22845fc91ad112e2a24a268aeb195e4f342f99687105e046c0ce8ad3175630e463e8ec5153259d4bc2969f23f6) (ReplayFast.packedGroup 6 0x3ba439c82072bd237aca20849f291a606cb7a55859142515c84b9803912a37ac924948e9f8b0a8c108949f052e510473f56d9adb23f14b18889d0aae5f1cb6c945701164764be396312db222742ab9457212e600c924863b0c9e214c338958522fa4b64be895ed1e261a9439b87330fbe38cc71a910c9c672274348868f1c6610acba08f9108fe3c82ac2c89d2f8e49242e685d12b0a57ec83e8e4eb0075f1c2ab92a128ad5b66b9388a0afa32274429917d2fa13e7e44e885322fa4b64c1d5631913a2294b188f9f112a5b1c4508d75112d5b1e30181f1070e155cbe396c70c06155c17296d930055b1e454884f105a5d2c9408fb32e3a46fc9ee9102ae9722a4a20849d093e4f74ba54f9f83e2022c15e8f9f114235d444b5631914a22742ab97c72c62225424086032d8e2274b1888952f8e412433790d30ce20a8ca20849d293e3e1ca4650d3abd237aa824d631113a225430197c709021ce42ab95e91bd617642e3849f2092213cb8a924b25be434c79784eb208652f2824d6312f8e225439c88a511520b941089048ad8f228441c95712d8e51042ec85c7093e57a4b2a82a503d25f1c44a95711072510424f8291252607a4bc85293a52622a2b2ad655109e493cbce94d72e1e0b9427588972d5e4d041a39424acab228431d97c7112a1ce444e848121be55c441c8603114a0e1c2ab88a905ca5954338866d1276422cbe196c325d25e44b9284eb2d7e5dfc1488dc31b5a36547048d811b223bec729864522ea3d0c73587c71c7238ac3f392210aa6362409381412b965032b2ac8a91142225441c889d2f8e1ce42ab8d952ca95b1ebe395e91bd53e1e10a88a9109e5d2e927974aac6322941c3889d0aae5f1c04596311f0e22a4427882d2d8e535c8df87512c0e5f1c338908b2d863ecc98d95fb112e047c08c85c709e64f3c6e28de6ac0f1d443a797c7105a581c44e56c7ae4e2282b03c63b112e17cc27987d51e1260d472797271bcd3e1e04588a51f0e4114b0386712f225dfab03d6311f0e4114b0388a10c7620e444b85f309e660d43ea88a505ca022c44e97c71e12379c6d696c7101e20349258f3f26825c3ca37929d068e50d473c9339281a0ea473b56c7913a225c2f984f31f0e4114b0388a1107258c43ea863b1e1236b4be395e90e6e24dcb638efb266e394c7868e3522ea3fdc43287c710d248b4bbe4f8781163e1cb9393cb0ce247629e5d7c72c624f2cb2288970faa18ecaf48f092d8e3cba7c3d7271141595631d8839112e1f5427985f31e1236b4c0d4d959b2a2272824c89d0c06225c27985f30aae5f1cc0a981b20924b7ac0dc8970faa13cc2f997c7212e180c7978dc525661764c0d53cbaf8e227444b87d52bd220e42f984f3306a022c77885211b8a36b4b638f2f0ce24762b63c897107222742f985571b2936b66d696c6ac63022c7885815913a60549b24f91913a155c7c85049a0924b127c9c6b11f261a9a715ce2b2ef94bae44b842f25d544362ab88970faa13cc2f98f09085e18bc88697990a9a3fa423f9630a567225c21792b2af9f5f3c96f93651e5d36a66d4889c9c83227457490af1c8150be8508bbf2a1259c464788a31ede31f466d8bb32b8e50bc9e590ab2caa3e1c5fc53fb915208449fd57c7914e5f1c9ec980f1f06225c449809705a2228c27985f305ca22a42b2882d05ce0ba48df97bd0faa18ec31788a127c241e415182071d5e411415d96ef048a4f349288f7d1cae48cc0bd929d26a64c9444e955b2ffe4e048dd859520865fea7c1c8a727b2603c17288a905a2228c8df8895112e224cb938f832f79603e452980f11423f6cb6088969fb73f6c9ec88a71126603c45097c72f12025c4178565114a46fc08d890505b60b7493c9687112e17cc864944d113a4d7c95b96b30bbe176ca4791011d8a5d9494193ed28de139c99e904508d21b5436e877d0f3652f47868f4322ea36fc6f856b3af8e229c449947b24f2046c7ed88a5301e228444b90c9289a227456993cd23d647b45758097105e4f6416d82dd2d0e4d7ca7b8f5b054e3ed41bf838b1fda356cbc48cd9187215948df96b304423b14b8185dd29c2285c6fd84671c9e51bc273933d0efa4d0463e8a891a7937ee453889327b20b6c16e8fdb114a603c45088972f8e51ec864944d113a025c41792792d0e046c9af8f5b15d63ed41bf838b2d66538450b8ad323d647b4a7b82a71fda356c2f9978919b230e42b28dfb20ae31f45448d3ca9c33a8c47f821f29c15ace04b88a1105e51ec16d82dd114a5a1c9af8f5b054e494c48292b715a64f348f591ed2f12336461c8565237e59d484c82bb1fda285c6ad96b32fce1b2c8db8c7d253a4cf45448d3cad672b4c9e691eb23da356c15d8a17114a39bc45091050be65a1cbc48cd9105e15948df97032d6617742e9900108ce393ca3784e7267a1df49a08c7d151234f2800c83f057641149dd9001086a1ac497090d92f1a19ccb298ea0a6bf07e49af8dcea193229c9ec82dd05b65f1c44980970236225486488950576225c7ed93d9114e603c45097c72f1222948df971f21a2395433785df218e4a6c807967aa1932274864942b1d46595ab8fc82f1b365c7a93cd7c7114e046ca6a580f9fb6159445293d9237e5f1c44b980f114620b41038893271a4b5c33892e12ab5603e9ec97c7114e0b6c16e8893301e)) (q (ReplayFast.packedGroup 6 0x4d5e9ab9304a4974f1ca175835b06a229ab8ecf9d2411437e44a848121bd57d65d595f4b06b5f1cc1a971d24960b6416888a9114a1594a2b524bb06a5c7492597c711521594a2b91bf2db25bdc44b524bb06a0b94452971d2d82225ab8ed7c72e3a492c0f8976f306a0bc417988a104223734925576faede088471d524bae3a228415198352f8e492c95082d905b60b74bb792bb04420a42950d24b112e5c74c1a92a12f8e57a444a93cd0faa13cc32791bf1bfe5bd445082f105e6084490056f591525bd47a387772db9492e450983503f2492c86382132eb1492eb8e983525425b64be395e9112e1f5444a873909e619c42f991bf1e26492c45082f325625d82925c8a92ede5ef492586d130015c7645082a3306a46fc95088952f8e22941c382e505d20b44b8e9493115220b4bbc917f03e24f3c149811f208a5144a8888971d0a609427997bd221257a431794b5253945febe392a1112a1ce4c1a88a505ca22a48df88a1292620b4bbc885f10c25c7416882e905ce5b640828387112e17cc27997bd0faa4f348bf862f0c6a3f5444b87d509e617cc41692511cae5e648939325085e37c27ead201279e085408f8fd51c863e8442095e91e9619d488494b52f313d2e7a5862f112e1f5427985f30d6219f4815867b0b1a5e647ba8463260152d62ec85cd29693d2e44a87392df63fdc7a587031c5244c486f8ea12a6537fe39c8f42b06b4a8444a96d92f8e225c2f984f3306a37fc41c95711aea1ce475792870c9e4d04b87946f2bd21ddc7a14eafaf8e55c444b85f309e660d475788a5070e5f1cab88839112e17cc27998352eee3ff4183834706064d0492794732a753ff645283871e463d2cbe388971aea1ce431d9571107217cc27998350faa3ff492795e91e865f64a7c9791211a41c2becc8a52fb23ef47824eaf9152493cb7b4dff912e17cc27998350faa4a8444a96d92f8e22841518dff1d5e4fec416874727c2367cb6c94211d5d367eb7a976f1b3e368c2908f2504425e64af491f325d219c40f896eb0eee1e5c3b6867b2df551cea7c91b49f7b4ac47de4eaf9bfe228444b85f309e660d4be38eaf1bfe228444b85f309e660d43ea92a1112a5b64be39473212e5264317863529fa40f4962963d0ce207c439c905b1eee3c4ab1ed63d1f7a4c6c1c6930a9d5f22a4b7a976f0e8e396411092231d5d4c2eb7587390c9e24ec350563da97a3714b1e4dffadb237fc45093fb040e5f1c450889727c22294151930b269e04649114dff914222941c382a3112e17cc279983525421f5444a96d91bfe22a49f0968d112a22846ff88a5292619c40f8820711525f1c92588950e7222941c388971cce4a7423e849d2bd243842e685cf2425399ebe388950e7220b444b84f30be657a4733847721be378c6f44e67912e17cc3ea84f322123714be38739105a3cbc733867b252d5a36b468fb31b8a5da26ffc8a529260e1c44b87d509e617cca39903d258a37fc45283871e463d2ca39889709e617cca4992c5207a1f54be3867103e21ce47c993e52bd23ddcb7d4dffad1a52f46e28dff2ffa4f927bbcf2f0cf63dda9f2c8a5070e13cca39909327ca5c62b7dc7390d4d4a8695096fb1152225c27985f3306a5b64be3856528ae5c8cb7bc8a52f8e1b0c27988391c865bdab7dc8970faa4a8431d84f310725bec8df82d91ff95bee95097c72df64924b6456fbadf6225c27985f3306a4a84b6c97c7114a41c494f97912fb15b2644b84f30be660d4a7e87d52d915f6644b87d50be613cc6e288a5070e3c8c7a588392eee18ecbe397d9258a5aec76490dd1cd65b3a838c839114a0e1cbbb83db020a1f5431d8671256207e40fb8f0920e249941088eff2c8a56fc7359385238149962798839114a0f6c78297232ded5bee95088972df6543cb6056fb914a5bec04592a1112e35d415281e924ca1f5427985f32db222941c3929f1e464424af48f4b0cfe19e435350dd9b8a4b14b5d8e52a54342ec45056319e26444c3545759aeb2431ab6cd6d92c6235d444b5631af8e2274b1896d92a26155c950889521ba425cb009802a1bb2294be3889d2c625b64a8992a1112a1ce430184811072155c44b85f309e657a486e87d5256636b487e889d1072155c6ca50fd9e5e19c4be1929f023643f2a89c8a9109e60c2950c08b254219c48ec52a1913a5b6495097c72bd258c444b8e6d0faa18ec27985f31072155c7848dad2a26371c7978f0d1df6394c39389370e6e3fdc8ba8e29262e4682a89c89d2db25ae444b56d9ac622274be388a12db207c4a8988950c063f1444e88a12db2544cb6388949f8b2294af48fc52eb5544e1519512adb322841519631113a155cbe396d910a65d6c84b8211202237acb9388a09bd722546f58ee926ca5104bc5949eadb358c444e97c72db22254ba696d9114a6054450574dae9a10dc24f8deab02b0b94be388950e7222743018481070e58c42ab88970be613cc9e2867103f207dc3ea9815093a57a486e92b3208e4a7487e8e892f9d6056be395e91bd5411e10888950e72227430185570c961a9c82398151d864e7478653c58be6155cb4693c5293d5b66b9388a0ac6322742ab97c72c625b6444a96012b0a2274b6c88950c065f1cb1888530546606c0f895e91f8a5dbcba582211cfe0a5ac0dc2a32f8e2274b1888530aae5b6444a93652c02) (q (ReplayFast.packedGroup 6 0x5ae46a09360a8e760d445195912eda4e5c45388a505a25f1c08f811928e660d445188a7114a5644bb6939705a2424c44b8e830232047cbe388a1105e1b0cab585651aea1ce42f9867103ee4aeca988ea304a65aec6d48f0d27063bf2a39d5311d46094c84c519b9df6394c4999174a127229c452838705a2424c45488a7114a0b440fb81f9233651cc7815093a12644529cbd7c7113a12042ab88a71146229444b88a10e720e1c168927f272e40d47da867126aa4c14361882f2e2a213cab5931ea60b229c45188a5112e35d49cb83871f6a5eec98253979146229c45282d124fe22743018557112e35d42f997c702363a0c98293971dca2184bf4576d914e60d445188a5070e0b44bb691faaf232efc8509202a33722941c382d111524ac48cd5093914e22941c382d11152424cbc882fd2a755db69cc976ca3f760d445188a5114e0b448fd9619162947eeac88bf9114e60d445188a5112e22846ba8bbf15123b5c50c8ecb1f7e4e4c8fb82d124fe2eac8fd90a124063e7444a91712f8e42ac7b78387191e32bc61c8c7d277a589c904920f242a281ca96962f1766571c601961b28a6545c65390611f623b6c8f390a5053a42faac8d83511462294453959105a24cc445381f126c634bcb455591914e60d445197c72b225efcb0788a7114a524c15198351146225c2f9838705a25f1c44e95130786543c10893b520225e743018481278a4d949e692df0ce207dc0fc97ef112e14847418ef1206a4d5498f57efafde4e5abced65911295efec1a88a3114e5f1cbdf9591914a0b44a98977104a641e2bdfc8a5114e524cbe3889d2f7e1204ac8884f0c065e748c492df306a228c72d97150e72583c15188970be60b449e68fd328c60a8cc1a88a3112e229c1c382d10786084478393c503ee07e48b5811b239245bcbee92d71d1246d4aa683d5079a5af46c18f73229e015c1898fdd2ebd518ea319689113a180cbe39715109e3f4c240979d25be1ce444b85f3114e0e1c1688fe102364b8c0d195b10ce24d5c88993e725d63cba7f0c5f31fc245ac258864b0cda5beab44d6890236472497195b12a9a19c49ab8d430e7210d495990de9a873cbc889817d034a45bc08d88a505a2081ca12967506825af2b44c8a7114a5f1c2408739109e225cb44916b0a423a0c32586cf0cda350c7078eb3236a1c1487a933f0a0a487471b8e270dbe1cb2a31c4e70afa518a8b5c5f31fc21274b7057bfacb22252ac8c89d2c1e2efc45388a529260a8cc1a88a3112e17cc544838705a232bc61c97c71152546c1e1950f042242845d595910c064f140fb81f92f7e45ac8a492032bed583e45388a5306a228cbe3960f10c2217ca488dc92f8e60d445188a705a249fcbf4972711295246c1a88a3114e5f1c6e497c729223c8c69a8e5d306a228c45388a505a249fcb0794931512225c1c38caf18fa2274b8a8603109e12047ef92df2f3a394c5748ed7113a42bc76c8481109e2fec8508bab177e2294a4982a31ede323c61c8ad323da4e4c8fd92031f3a5c9c50b8ecb15ba390457996272412483c90a94c5040e1ce445282d11e0e1fe440783d9263a465413982531ee60a5479694412fda5162a62d1e51db6479c8308ca72a2e514cb0d8c032b8e2ecca6295a7153258a28c2cf731e5a5162a48d72711293c8ec1a88a3114e2294168927f2c1e217c43097c71e4652446e497e8ad77225cb5d891323093b1e7639216a823504490b515ba82232628facc1d1865482e60d920a9db33b648fa532ba65647d28fbced923ed479666c91e4a3d333648f451e799b2479a6bbccdb23c93b0666d91e69b535be414a557f91aa55faa5dd4bb11355166a2c889a9c8f391c6d45051a0a2229a911c8f924455a86b5097c6afd70b64bf54d2f9a5e3b02b16c3e32c5954360d5950c9ee33dc44505791af22229a8e1cedf23855ae6b5c889aa16342c46bb4edfaa163b7a6e4c8a505a25dc4a98825320f15fa6ab887390d86159444b85f3113a5c54427860309023f4cbf492df231216ac98f8435085e37248ad8ea10fa24b9c6f7908aa92322540459490a3ab3b5c56991ec9e4760d445188a7114a0e1c791810523a93c8ebe3983511463c8cb248565114e22941c3889d109e180c240979d23ab0a8c10391d4ac93225404594909e4760d445188a7114a0b4479197bb25c53c8ebe388a9306a228c45388a505a20e1c9828f2311525eacbb89648a60b2c54be388a3114e2294168927f15123b5c657950b177e42845d58ed9113a42bc57491f51da6480c7df8bab27264ef4982560f91522294453983511465f1c15182111f5a559ca49951b2022583cac88e5b21b6046caa050db913a564430197c726ca228c4528a891dae3b648578ae923ea22a445382d124fe42845d58bbf112e17cc6578c39162a3b4c90195f72502436cbe1852126ae3acc71c9227246221a43f588651c925df2aa0c15502a65502afbc8a91dae229470981f903ee542cbf895f7285d564645488a3114e2294168927f17562a2476b8caf18725f1c44a8a192a7256447659813162a50a4bf8924aaf8b0b441c397c4a8c73d54a314e9ba7224cdaaf5c21d04ae0a52747c89501ae00c4747576d912a01bcbb695eaa17f225445290bf05a6022c15d90a52b0647641ec82a71d3641b2b79c89d10a65bca982c8a5187250bcb178ad315b9) (ReplayFast.packedGroup 6 0x193caa5983511463c3477e8dc7266a10bc9aa8f7b2976506429b8d8d224a22540d4808b20e657f4034900f26b650fa892d54d2fae4494abf86a4a9774a5c33888a723622254045900703d25f1cb3188a90d8620bc2b295911096535c85d956b1b8e3bf478685f30eae46fc32794bb2a965f1c8d887332cc622a4ac8884b252e60c442f8737114e07a433888950116401c361882f03ee41142b294d7217655ac6e387d1204e3bf478681a928d253245fc8a1927ee2a247658fbf23ee17ccc1a88a31d1e56bc85590a117562efc8b88caf187231f408d95a12bfa2c54a5e900f1da63fa454c919715a646847fb92030b5658a48518a070f123e7457595f12bc24f4c8e394a520c632348ef962717664814602923d2e5a4824b0d8c81241e514c8ad939f297e48549a554bbafae1a9421994baaafb0464751502bad76148ca5d5297912a42ec45051b1af8e5644b3188a910961594aa588952362535cc1886c3105e46fc430885f112e17cc85d956b0ce243c48079297205655f478651b1912a42ec4505663843a60d445188a7112a022caa59663057646c4b095365886a37faaa5c89d0aae229cc1a88a32a96180c9b2976703e25354450811f02324a04a2093cea6cb225cac897c7113a214c2ab954b26ca58042408ee9306a228c99595392ae2513439c88a705b2543c974908b26aa4f34778544da89a22a2a9cd32b2f8e552c39c9591113a3ba4429855726ca58042408603114e60d445188a10546081c14b93031c2654e4048809525023a348638ddf086e590c8458fad1eaa553e8a0954e9f5b095c7d6532baf8e552c39c9591113a42bc574932b1dd2214c2ab9365200a4ff4b0084810c0632bc4538c39306a19c4c1d8c8d279a590c82d87872bb63f7c7d491eb1de33bc498f51eb8ce21ce4327848111462284151820723d63d54a7d921f04e6523c9cb8e4ea3d72fec45091eb03d22eac0fc81f7177e31f445188a92a365f3458a8ed31512480ca858f9d2fe2604cb138bb32412571c97e5397a2823dca97ed20f18064854b0d8d779aee514c97e8edaaa972274be388950116552c9cb951323b2225c4538671306a228caa5889d2f8e4e5ca89950f2b225d9c32785570be639b4b93882f2806590469f95fb25723c3c94e85ff0c0a5ea4b5c90b71df63c3499b8e5312661c9ca6157278be6229cc1a88a32a962274be393972a260b64bb390ab112a022c2ab9591195e5c9c5fc8fb11f6e411476296b9265242dc8b3901501ba5e6c12e943ea5fb4bf47604fb7b06a229c65797c7272e42ac45197672e4e2fe47d8954b113a544ca878e6d0be619c4ac8864f05b2225442985571f6e5ae4c0290b725b2446441a86db0bfe18147a65727ae4e22529cbc8952e4e2282aa5c89501165644be3889d10a6155c45398351146552c327939722ae3ed484a83871be61b0c417886110be5c0c93f92e92e724aacb438897212617cc6cd96972e4e3d6cab58f710e563c3484593592d8937ce8ab88950116476445452ab912e17cc44e855709da4aac6f985cd2979455e44b88a70ce24e5cc1a88a32a96535444a808b2b225f1c44e88530aae17cc8ab8e3d105e218442f96871b36424c15d8da51b4e13b495596f31bce174480795749b4b07a4361882f2ad622742ab88532e06366cb4385f30ce23c346d287330df21c047b88e4f085a4b9c3e897d7262e391c7fb88b522ee10cc94c4da583d23c34338864f300a1aa44998fb72fae3c246ae96971ca61dbc8ba4e3da2ae17cc45381e90ce24e5cc1a954b112a5644be3889d10a6155c4548e3d0e663694c1a954b2f8e38f439b88a70be607a43389397112a022cac8889d10a6155c36386fb200e39f499490b725b21b6c41b883521dd369610e8fb70e025ae49948da50b5242dc96c916722ca57cc2e895771bba18b4727842d1eb94ca645381e911465354786904511520b64aa68671112a022c8089007054e371c99a93292fae3dec8928ff71b1655fe1c5900f2afd38f64539835114622a416c85f303d219c49cb95912f8e552ca6a864f112a227442985571f6e5ae4c0290b725b2446436d8837106a38f4877c5ff1e9b3d3499a58059b8e4cdcbeb9804a2af5c9c44a50938bb257ec94e5397912a5c9c450554b912a022c453811f0232552c453811b162a28649fb8a891d963efc9c993bd2852225c9cb8d752f22424c5fc8f9d2b225f1c32790ab2b42046408f889522e2022c44e855715d232bc61c983518fa228c33881e924a22eacb138e572412483c7d886c3105e366cb43956b1c9e465cb178bb32b8e300c8ab961b28a6504403582bb1d4643bc6d48aab140e418444b85f31a7e5ea4b5d96c4a0c3479476d91e720c2329c8ad8c81287648f4b338a992cdd455e44a8fa927d61ac4219805f01aa455c3535473a3ce3b6a7d8cc3918fa046c58a8a1927ee2a247658fbf27264ef4a1497911f3a07a4b139209241e2eac44a9171113a42bc5748ad315ba58bc5d995c71806586ca298fb1190250ec91e9667246a281c76e4fb198fa228c8ad939f20c23b0476d8fb1243250447b78c8ca1275c9c44a5397912a5c9c450576d9902456aac8d8351146229c45282d124fe5f1cac888a12eda4e5c849882f0d8655ac0828897070e51cc81a8fb52b6255341bb86712a625dc41f2962d284a094c126825b2cea0d046d492691b8e)))) (q (q (ReplayFast.packedGroup 6 0x157487a4d3b9a7634dc45280fd2d3143fe6078fab262943d645490f521fd440e1109102a1eb250c87a5733962e2a24b9955d9913a157442695d92751361e7fd88a2ac2343a4a29543da87a31eabd2d23d2f4943a67d5961aac5b0e2cb1657bb8ce24b8abafc671051d47de8f691f6a8cf081ca33543d9ede50f2a6bc8a9109e535a87bc8a9109e3d5487b514d9142016c138914cae27479c76d5583912a0aecac15345831a4d12a71c89f028e538a76ac897114e3b54b894d799af2514ab89d68f113e229c08d97132ebe5b0416c97bb21d206940cb96112c9a361c1bb821d257d5846b47889f114e046cbdd90e920de5c4cbaf96c105b2584444e942d0aba59a4ab7542dad1e227c453811b2f7643a40cb81a52e265d7cb6082d92a9a50b47f18d87812e0874b3a57bb914e5c4cbdd975f2d820b64b47889f023655348508d872c222ba444e90af1db22c5c5d58ed3177e480c6578f0b1c4a054c0aa981f15a647b49c993bd2a1259c478b884d076220bc9c892511f923d3c7da91231bbe32341c58a8906ee41dc49d8c392aca4e3484c8097142e2fe41588f5b25963b2cb1390390e56570cbed92092bea300cb0d94531cf64854aed842f086a1a1c350863b0c9e31f4607936cabb72274b3495db105e18cc7e58eeaabb72134aed866f105e59a444e884d123251ac73e94751ca64eec3198fca9e2f5a3c453889f02aa054cb89975f2d820b6408d92511f6a448c1c58f169f97119c7e5908b1c463f4283bd05b20ee590a78bc2d9113e046c04b821d25963c5c9d2575fad1e227c450820b271a2284338975f1f1e5c4c785968f113e229c08d90e920de584444e855d24fa065c0d2820b25ae025c97082b12346063cbee976a9f1f5c4c450820b2ebe5a3c44f88a71f1e228c7fd8f95191a31ec08d90e90346285cbdd90a11b0e5844574889d215e3b6458b8bab1da62efc9018bfb1f3a32bc61c92d7012e0a8c0fc8ad315124754765939315ba4ef4b17963f2bd609647be9478aed7228c3ea976aafbb229c16c92beaebf2284b4788a7113e054c0aa975eaf775a3c453947b113d41de83b889caebf025cbaf4d79ab3a586a9c4c5a927114e961ba93a5056235e26c3ca891dad5c4e45283d91e165a3c44f8097043a229c08d96752c220b9496597131f9222746c386712f7607e40fb855d2fba3a2480a8d8f23463ceca8f81a5275a4afcb34881111462284bde8f47288a0a8c96b8f7b2d4e3cb49d1914c9cfb227427e8e7d1c4a557ab08c89f0296359ab7dc4352df558feb1f8bb32c222f1c90795b9242a491c6bb4f0bad1e227c44a80890346229c785930902aa5982990c2c726415a3e44b968f2f8e559cab89591114e60d4451864f2a964a742b293cd1e1e5a1c6ae94f92ae54a76aa5821d115155ce9e682270452229c39c85f32ae255cc94e8e591dfe494495d8fb51e9e446c827554bab225f1c45395670c9e17ccb4795712a9660d44518d750aca212c361882f1cde608cb8193cd1e1e5a1c8828d5d2ae64a7472c84e7267a3c34a2c97ff1e5a4ac41518dd724465fac79996cca5634ac49748d87297a5a5c6e290dd1c0e5b1431991750f7e5f826bad5912f8e229cab38d750c9e17ccb4795712a9660d445188a905b2543ca9d8d691de65eac0a8909925d2094c6c3830d22c25174b669707257641cc3958dff201e3a1489e52b183ee4ac4b254f33838e08fa742ce851e664a748275567aace60d445190511141559e44b97c72d1e1ce4ac8864f114e552cc1a88a31142559c42582a32a9e1d543ab948f279a3d548a08e4eaa9f5f1cc1a88a72a965a3caa788a31142559c1518207271a4c0c36886cf2dc21fdc14b824723094c0e45082072f8e5644453954b306a228cab3884b0aca0a8cb478dd72606384c14b8091012a094c12390c724c23dcca0093cd24023cb4bfa8e592fd9450623e820722815fb6bf68e4eaa9f5f1cb4787392b22193c453954b306a228c450956710960a8c0fb93cd2a9e510414692bb1cb23d54b318f0f08fa4502b31c8a72a9660d445188a12ace5f1cb4793cd03ee553c95d8e591eaa03fc0fc8091218e41cc14695912cc619c439c905b0be639bc327884b0aca0a8cc158dd72a1a09cc135826f2e0a1c1423e8e4f243e5fd4729918309da3cb478c96fb255235bca9451418e0a45041398f72aa9f5f1cc1a88a3114e5644aa5968f2cc641e44505663a79a2284ab382a30512598c3aa87571e1e523c7aa847d2a9d598e14493cd1142559c123982b909622841518f731e5a015c9288e591eaa375ca0097f51c9e11f4c15568faa965a3cb3197c72b2222a442590bb252e5a8444a808b2afa4334361882f2cb255ac8d888a70aca535c44b85f3237e4ba46c387570eaa193caa590f1043e60b480797071e861be47b8929d21165aec6e3557daf8e09248d85659acb222528d8d297112a022c15d828ea1772284b2c8894a52f225c2f9954b112a5644be396631152212c94b86c30aca535c3ab882f217655ac8d8957d09da40aaabec8950352193c45381e903f219c4786957d2af63c348df864f2fe65f5c3b793552336371aabdc6a5201e55ea8d8c5f32b22598c45497c70aca212c94b94d70eae46c4276902aa363229c8d897c720220a9c44a808b200e07a4b3188a9252e1b0c417867103ee41142b295911096535c85d956b237e) (ReplayFast.packedGroup 6 0x520c9be91e1943253cc76592eca7e3308c61293f123c209e49a692f2a9073b54454855d1eb2228441788a702365a3c42786c30e72120498f85a7269a520a91ed23d28214796b1391e49eb3229c08d968f0546025c7ac88a727ee07a4a334f59913a359ca71814924a23d6a9fbc09705463d6aa33cbab2d1e2c5ca338a1727ee2a247658f591da63efcbe288970faa42bc76a88a9105a025c453811b249a0a8c61c96c1114a0e1c6478ad32e424ef49e3983f15a63b5445497c5105a5a3c04b88a70236493415196c1114a0e1ca33889527ba213c240873920f23d6cbbc968f162e519c50b93f715123b2c7df9721277a2eac9ee8bbf2a12428476a88a91eb23b4c9e397c5112e1f5427990af105a025c453811b249a0a8c61c96c1191e229483c82071eb60ac415c825704a652340fb81f92f422ba49768a9929e64df4a77903518f6481c8df880b275a41bc79e8e99031e063477090330dce44ba903d68f162e519c50b93f715123b2c7ac8ed31f7e5c849de93c727ba2efc85788a70546025c7ad81f703f25e8457492ed29e64df4a8494ef240e30e408d96c12f8a41e412b8253206a31ec9078207112e3b54454924d191e5ca4a6b8f7b17f64534b088a071dda34dc6b1577984ae094c33881f703f25de487a97a1237e1bf4be59195086e39e4b2f86a6b07f303cc1f8fab1eb62efc850867103ee07e4a8496712f422ba497694f326fa53bc8f490ff17f6514c31d93911cf65a6c7848a0728764c3460b95172b7231ecb7f916f05a2553491a93991db944be5fd9610a06b229c452838705a240d4181912eaf8b228c8178bbf114e5b0445297c517565a3c58b9467142e4fdc5448ecb1f7e046c1c38fb503ee07e4bd09837277a542444e90af1eb247e457490a10ce2225c81a8f6f18fa3b544548097249a30e4647889515a64bb4a79937d29de481cb08920f17f6545c417939126aa514c87f884f09021ce4361931f26764d34a244e99912e025c08d924d1e7a51d481f934d1d323d029ccd399114a4c9ca9581cf20cd4bce9798f3c9ac7285c6b192ed29e631ec45188951512587c91a8ed121d2514cb4d95172f4a4de4a0595d523ad587e50b8a892c52587cad3552b914a4c9ca9592a4ad83229c08d968f2d820a8c04b8d6729c605249288f5aad833b5445496c11d4a025c453983f177e51ec5d5968f162e519c50b93f715a647b49c993bd2a12428444e90af15d23b544548d6325da53cc9be94ef21fe303c7d58ed91da6480cb388c3928a639ec97f92e1105e20b43fb8bfb18fa567a970d2ff114e025ca3d9467112a0a8c7ad867120f24b8444e8ed5115257642ae904517f61b6474d8896ad83228c416904517f65b0444b559fab3e5722822cea5012e229cc1f8bbf28f62eacb478b1728ce285c9fb889505463d6c83c8ad323da4e4c9de9509214222748578ae91daa22a4aec884d208a358c97694f326fa53bc87f8c0f1f563b6476992032ce230e4a298e7b0aba046cace91e9182e3234a1d983b28e616a423a8c7d2076520ea418f3ca5ff229c8b78ea5012e60fc5df947b17565a3c58b9467142e4fdc44a82a31eb619c483c8ad323da4e4c9de9509214222748578ae91daa22a4aec884d208a358c97694f326fa53bc87f8c0f1f563b6476992032ce230e4a298e7b0572081cb3a855d02364bfc5fd882f234e5c0c63e93ad20de3cf444b818d272240e4c1d92d6a5ff3eac60788a9113a21342ae95d9114e56748f48c17191a50ecc1d947325fe31f43c89748a5af3234a8b4ea5812e229c1038ea50546229c04b889d28ce225424093dd0e72193c10382910ce24b5c5df968f162e285caeb9393277a4fdc6b1942918723b54454884d0aba42bcaec8ae902362eac9e390a12a12416c88c8bfb15a6589c97694f326fa3fec44e8ed511525764426864f0e720a8c2408207052219c482d82472232229c0fc81f70aba431c7b980571e5a393441488250ff61fdc72c90f72a7a10dc3f08f2f1e2659b496c4f2d8e72416c76a88a90aba3cb402b8e4d1cb23d5421b8f2f2712225a863c7390546193c10382910ce2416c45381f903ee3b54454855d2d1e091c7b98f2d00ae431c72693ad20de1804305951f1e7a357ca3a96310d561ab4357907a9ff7228c63d882d1ff65844646983b1f3e16a4837903b1e7941ee83d90b4a7bb025c76a93dd205e4b2445191bf29a5569e50b88952b4e3d4c6ea54678546519a7a0c8970faa3d0421793aeab935724bb68c8d1ede3b1aa69c8a9109e5d228f2d6d52417483c90ad31524295846903920f2b3a5844a8b5411a87651caa8bd5172822482a8f4cfab181e53bc87f94531cf656748f45215a42a4792a39d76d28e547968f2945329a63b6a8f4cc1728765a6a763cec72417482c8f49712a8e75a6ca398c8d1ede361aae4d5c9243247948f38f64a8e73b1ca39569bab9248648f28edb23cf479c905969b287a4dbaa69d4d323cd51ce8f2920b28e5534ea8b920aa87b50f463e55d79ac6575a88cc6c322324c7aaa2cad323ed3b467689544a4134824a69953ea40f3eac9045321835e0f7c990569b99525a6a8f4cca723d1482e653969aa3cb32bc8f2553faa7e482a7cecf9d241559c6b389206a41354fc9044edf9dbe428aadcd5b91809585eb0b8894aa9b553445351f9a3f25e42ba4c8a90aba5d2287ac8a9109e)) (q (ReplayFast.packedGroup 5 0x395c9d6924f20de10b479e934d26015d0e4529743112d42be453838717563dbc5698ed5115215748578f59114220bc5fc811b2d1e2c5c168902f236a3ed45df830306ee225c54481f703f24d54850974309e65f9c76b97a123da47dc57493932a164bb49de91f929e6589ca84937d2412567464788972722229c08d8fb503f2553461c8097115234ec70193f11d46586c9d6945320de39ecb4d8f3d1d3250ec81f934d2df24ab460b85930b224c7c6074f6f914e3dbc04b8f109edf225c453809711463b544548f6f0aba3d64450882f05a222944269703044259d436591bf205e535c6078c8d05ba2414b47811b268a30e48508bbf175631f45698bf9162e4e44aec8d671f5e58b40a48a89031e4d3492895ff1dae40e47ad8fb5256e3aa48ee91ed23ee02c41bf8a171b6a2a647698a07145a570c765949d2c52470c9018edf2e665b54bd890b124155766544968f114e046c04b9345114640bc63e95d90ce25234baf8fb5256e0a9c15c837f2b8640e498a4f6f912e3dbc64688a5114e046c451954d2d1e025c9a28c39205e42845df8bab18fa2b4c76a88a90aba3d64450882f17f22c5c9c897390ce259347ad94f71f6a377c1bb838b1512570c81c8ed723da47dc7699203262a3ebc05896172a164d94b908c0f277a4792b9cca891872025c4538ed5115215747ac88a1105e046cb4795d91ace3ebca718149269a49447ad973924a6371a98acbbf21422eacb478b171dae47dc769920323da323445290af1eb22fe476a8ae927264ef4b13971d241e545ca29961b262a5674607937d23c24d96327936529055766451902f177e42845d5968f162e3b5c8fb8ed3240647b464688a5012e31f48578f5917f2228476a8ae927264ef4b1395092bb22864ac18ecb27d64bb4a79937d24125674907951728a6586c8c091f4abb332344528f5917f2228476a88a92bb23c347ce864f2df6520a7cecc0f1f3a483c7d4842f20b64b9c39d87350fa21f6c9b58e4b204a3a5490a4fa9991a22947d48ff924293dbe453811b1146553461c902f21422efc04b8bab18fa2b4c76a88a90aba42bc7ac88a1105e2fe4b478b171ede46d497197bb112e2a241bb935503ee07e49c88ed72f4247b48fb8ae927264ef48fc962725e63d645fc968f162e2b4c76b91ed114e4b8c0fb81f92f424e4c9de962723ee47e45748ed511425eec8508bbf012e2eac857811b22e222a4426882f0aba4e44aec8f0d1d3660ec87296f92dd21e248815171912a28648b8936926423b2c0c695c325da5c74a798a07241e4df476e959d246a586c91c945324794bce6478d3b27e25c74907951728a64c54b0d8c0f2b3a) (q (ReplayFast.packedGroup 3 0x228c7da8387191a0dfc1c58c7d177e2a2476b9545162e2eac76990a124062b4c0ce8f3d268a2bac5fc8c3921422eac5df8ed723da063ca7b95c320723fb46ad950b277a4bb4b1394f32e3a4df46bc920ea05f225c76a88a91eb2228481792c9114646fc798520fa41e545aa3dc8a728f63dbc76a8f5911425d0c7ac88a11ede18ec04b88a71daa22a408d8387234e19c47da92cd2a2246fca978f5b0cde422c92991b708ce55528d3cf5911423dbc76a88a9234e5f9c44b51a7912e229c76a88a90aba3d644508f6f234e42bc31d8097105e046cb4784f327223cc4b8c87d5237e3c249718e6b03f2509408092511d46) (ReplayFast.packedGroup 2 0x113622644498f112d1e227a788c899114e025c78888a728f62274b47811b012e538c6b3814924a2067479e9475112e3b54454924d1eb22284417902f2fce3af47ad87d50c765b2c92990b31ece10bc216924f2682388c6fe502f9daa40bc7ac88a728f62274b47811b012e538c6b3814924a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000000040001000000004000000088000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000000040001000000004000000088000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000000040001000000004000000088000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 91, 122, 156, 174, 205, 207, 218, 234] 0x4000400a000000040001000000004000000088000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
