import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x120890)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x114e2226a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10a60d418)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd85a9248)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12363f272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf15db256)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15e6b5568)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11b62f26e)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3344e88d)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x146685286)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13c848)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1656c3298)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcd593242)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14785e)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xdbdb035e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x126e46274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf55e3258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x161ebc296)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x132834)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f637270)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15aeae292)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c4e89b)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x111e1c436)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe0dba372)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14968b514)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13683c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14f69728c)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1338b6)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12581a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1428d4)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x125643274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12c8a8)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc1882f)) (.fork (leaf 0x13225c4a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd2d9e33a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1388c0)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149862)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3544e895)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdfdb836e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x148689288)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfb5ef25c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14d8ea)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1035ff260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13783e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x153ea028e)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e440879)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10e615266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdcdb2362)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144e82286)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x128e4a276)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf75e725a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14c868)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x10216d) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12163b272)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12b826)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14be9028a)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12f8ae)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec578ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11562326a)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe45c1380)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd95ab248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13f6774ec)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a8c4)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xf25dd256)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15eeb656a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde1ac1782b)) (.fork (leaf 0x10d197) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x105603262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd1d9c336)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x140850)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11c63126e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f88f)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdf5b736c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144858)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f23c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12be50278)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe260)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xce595242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11862926c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d82a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1626bd296)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x108e0a264)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb6565234)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139842)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xee5d53a8)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec4f89b)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1358ba)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c516)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12fe5827a)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14e86c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2744a815) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1308b0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x116e2626c)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0xe65c5250)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15069928c)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xdb5af24a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x125e44274)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x106e06262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x123896)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e635270)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c4f897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe05b9370)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16228448889) (leaf 0x168eca29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x103e00260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x134838)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129e4c276)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf85e925a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x109e0c416)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x124898)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de74282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12263d272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf05d9256)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc578a7)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11462126a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe35bf37c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc8589310)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xff5f73ec)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc9d8c240)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc568ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114e22442)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe45c124e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10ae0e264)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd8daa248)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13f677282)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a844)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf1ddc256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15eeb6294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xda1ac1682b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1318b2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1386694d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11be3026e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3345688d)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685508)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1656c3584)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcdd94242)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x117e2826c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xde1ac33863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13b846)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf5de4258)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc576)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1328b4)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd55a3246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5d64234)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15b6af292)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec4e89b)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f65727a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x130830)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xe5dc4250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14fe9828c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10c611266)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12589a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14167b284)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x125643484)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf3de0258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x160eba296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123816)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11de34270)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1498e2)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2dc4f897)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe05b924c)) (leaf 0x16a2cc49833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x148e8a288)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12d653278)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 73, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1035ff3fc)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023f44087d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10e615428)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b324a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x145683286)) (leaf 0x1f63cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x12964b276)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf7de825a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x124818)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1418d2)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x121e3c272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12b8a6)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15deb4294)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3945a8a5)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe35bf24e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x102175) (leaf 0x14c69128a)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc7d8830e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133e604be)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x115623444)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x128820)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1468dc)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x133836)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd9dac248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142854)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0xbbd702de)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14b866)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b41882d)) (.fork (leaf 0x110197) (leaf 0x153876))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x138840)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x157ea8290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d44e895)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c651278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x165ec4586)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x102dfe3fa)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xced96242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe7dc8250)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10de14426)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdcdb224a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1438d6)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128649276)) (leaf 0x3bc3f8700df1b43586705e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1626bd578)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd5da4346)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14a8e4)) (leaf 0x2023fc7d8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d4568a5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11361f26a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1458da)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13065927a)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12f82e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14e8ec)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x101dfc260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da394668c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11762726c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x150e9a28c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0xda1ac32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdbdb024a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x126645274)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf4de2258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1616bb574)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x154878))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x107607262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd45a1246)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11ee36270)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c5b897)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x111e1c268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14968b288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x168eca592)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152874))) (.fork (.fork (leaf 0xb615429843) (leaf 0x103e003fe)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ae2e26e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1348b8)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x145e84506)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10a60d264)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd7da8248)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122e3e272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xf0dda256)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15e6b5294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x114621440)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe3dc024e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x120810)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14f86e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x121424382428417074410542958f9e13942f2428f867e0992140c69b0fa509f63a38266841b1f3430784190ae608320bcc1790f9d09e618787e484cf099c3ec427788c611b422b42678636213c18f42298fb20cfc1144153868e054a132c31b0fb103a660480e91815098e415817884c318fc388425f96ca09dc5b3425d97b22f6c39787310199096e066862f0d3509663b5888b0ee1095e1438841050509565a18b5281b72e7406d8b9e849730ac1254253845a0a0a128c5a30f99093615f8362841f083c61a424b841e30ca10ec21d0fa5092615a87d083cf138c26081e684871e5c3c887e684831c5c3eb4233846611ea11fc0c1018619a211ec7c70a2e147428442398be6110422b42358142029c334423390ca11f20e0c1c10fa908a615c831a844f1f1c284806b0a0d08963eb8713113a1c5a106c20d0f99088e21e83f8843b09444198252842b2f641838bda8427307c1bb8c20841f30bc0768c30841b1e7426285988413177c44585e4840f11d44388476840b2114142405780ae01bc06642038a5e220c298420188aa21c422941ff8da20a1a0f6c5fb0f9507a63e38507110614120b2ca5d02ca297a0bdc17b0f9d07560ea87d282ef05dc3e741e583ca077c06341e781a6159c250849c83bb09d413880ca8227044c3e441db8dda1bbc06441d985760db20e9c6b703a5075e11b8239018d075605f869703a71aec06641cd8f9214dc43f8532838b0e241b041c38cf219f406441bf858a1f5205fc7d30d2602fc34b41b986920c920dacc4f18bd047608e8ac08367047455f41b1823a2af20d7c11d157506b608e8ab881ff03fc4e941ab81fe27420d4c0ff139d069e07f89cc834b03fc4e540bb817627120d1c0bb1385068605d89c0833b02ec4df4199817626f205ec0bd134d064e05e89a4832302f44d1418d817a26820c5c0bd133d06260058996830304dc4a2416f826e250a0b6c1371281058e09b893e82c300e4491411f823e244a0afc11f12210486090890482730484481410591ea04e408288e682bb04e4471415983c60c920abc68505520a0a0aac22f018d054e3e4833f06921f5c0a8c4bb0a69053e29d84a70a1505365698ad50267074c3e8411d956a000455b411b935212bc4d5410f821e1f22085c91b123a040e20687ca80db108403687cc817b266c069899c817726e44dd80b98172131c26487cd017a1f5a05cc7c9017202ec3e684cb0fad04064d48819135503c64ea89d701c7038c07887c709d21f2207fc9c701b2272204cc989130e204c4af403b813225ca005c00b130625cc07e800b023204dc4c1803b126a25144ab800b026e00e44c1803b130a25ac4b6895f12a6250c0a6893281fb2524408894a807725cc49588031259002e0a7803b026e251c08c8939026624a408f8919020203fc081810b023603f40058c5d18b622a2005c00b116d03f607e88c48237046c467410b82162372081c10311d903fe07f88fc82030474485403b826e046401c811f0242256c4ae894b128a24d449b892d124a244c4828151020a040447288e711c2235401d88d282a323d423688f0829f04dc08c803912de25c44af814b12ae251449b814d9246246c3ff891c8297257c4a4880b129504e609c88d1019e234a09cc10111a904de49d80d51279046601c8133124d00e609b81390232041408088f711f223c447288e711c2235401c88d2827304844834137823e2452099c133024204744844133823e245a090c8ff0006240208fc90d01a2243a08ec0ff023223ea07fc10301fe23aa081c10b0206236a085c11b0216233208dc11b023a316c62c88a6823b002c45a411b81fa230a08cc0ff020a23a207fc10301fe2362081c10b0206232a085c10b0232316462b88a48233002c459410b81fa2302082c0ff0202235a07fc10301fe2322081c103020a315c62a88a2820b002c458410381fa22fa080c0ff118e04040818c5318a2227a081c00b1159040607e88ba81ff03fc0808c5518a62282080c00b115d03fe45e80fd8f8622e2005c7bf11550026004885d001503ee004885b001503b60048859001503a600488570015036e004884b0015001e00488310015001600287f7000d036600287f5000d035600287f3000d000e00287f1000d000600087ef0005034e00087ed0005034600087eb0005033e00087e9000503363e287c10fc5032e3e187bf0fc103263e087c50fbd031e3df87c30fb9031632b80068187195400340c18ca2001a05fc64f000d02ce3258006815f192400340a78c8e001a050c645000d027e30f8002813b1864001409b8c2e000a048c6130005022626f800680ef1374003407389b6001a038c4d9000d01be26b800680d71354003406389a2001a030c4cf000d017e266800680bb125c001405b8876001a02cc439000d015e21b800680ab10cc0034053885e001a028c42b000d013e2148006809b0fb4003404b87d2001a01fc3e7000d00f61f0800680770efc0014039877a000a01bc00707720012018c007076e0012017c007076a0012016c00707660012014c00707620012013c0a10001009604f800080470184000402180be000200fc05d000900760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6c20d7cb8d035d036e5c580db060a2e5a06dc0db17450c6e58981f7829a2bfa0d3cad1034d068656781a0833b2b340ce41ad959206320a6c007035a07dc563814d15ad07de18d8ae4835b07dc579411d952e04720b1ca9502c5057e549815e83132a3c0ae4007874a06b40038a8d03122a72003c00715550e9653b83a394c20e86525839f946a0cc65128319941e06964fd819981ce279a0c5c98d0215039e10980e7034a06644d6898b0315039e07389d8842725d40dac94d12c101b6470806c82df237c03640fb836a05bc07d8c4482df05bc62641b5836a084c07d8c42842705bc62540e981d2301c1098bfc81d303a460841b3836630141098bfa836703a460741b183620c145cd41b181b62e9a0d7c1af060a2e620d7c0db174906a60d48305172906a606d8ba0834f069c0d4814d15bd06a618d8aec834f07dc57d41a18342069c0a68adc834f0c6c57541a183ee2be20cec19d0342053456d41a186362ba20cec1f715ed06360c6819d029a2b620cec31b15cd06360fb8af4823b04740c68189154906360038ab282c706cc0b181891545058e0038ab082bf06c40af81891541057e0038aae82bb06bc0ae8189153d05760038aac827304e40d480791362068209cc0e713b9042e08581a7033a06344d7410b81ce276a036c16300da042c0af813902ba0cc2162c2c50fa90a6e5ff8119180102c614d82008147034c07580b1014500060008318861f034421e830e80cb034403480648577111415d439d81a2088a0a7c14f0f8d0e6e4c48489130d079e37781e6841308243e743998a6e1f221b4c3690fb50d861b087da86d70dac3ed42f785ee1f5a1cbc5a10f990e562ce87cc8727163c3e543918b1a1f2a1c1c59f0f990e062cd87cc86ff14d43e4437d8a1a1f1a1bdc71b0fad0de638a87d681db03b43d343758e221f5a1b8c7190fad0dbe2f087ce86cf17743e743658d321f4a1b1c6950fa506de00081b686bf1a5c3e9435d81a6028a127c24f0fa50d6e067802a822b04543e442f985f21f5a17fc2ff0fad0bee17d87d6822304443e4410d821a1f1a083c1070f8d042608487c6863b0c743ec432186421f6218fc31f0fb10c9619287d886b3141c3e343578ed61f6a1aac58b0f950d4e3b887da86731db43ed41918ed21f6a0bfc3630fb505f60be87ce82db05fc3e741218bca1f3a07ec5db0f9d002600483a480f3064403c8991130e12244c44079867205b44b980fd02da25cc19c8079024225944a6816300da042c0af81390662057446f87f911c103f64af896301fa048203cc94900f2252a1a8c7cf0bba22142f041f183e207e4063434f810a0204063434d8bde102c22c42a185420a1a087c7c901d602c4087423987a608e21a4ca0b0a8628321a2c2c3018d05463e4853b02a101863e481cd00c214fc066432386461f62198c33111e505b60b6897a83030604612433d8302308a19cc16d12f9042e085891e80db01b4497433781ba03940aa43338a621f22108cb2504222c9a17eca5d0b5e297a139cb650d7a2d9a137c549026a03340cdc0050195062654d80f1153105865358a6d14ba297c528882f1491052e2cc87cc826f0a0c404828a82330d243e84117822e1f22080c289106e0a0a07fc34701ae0c9a078c60d0f9e066c30887cc817b05240a380c681770d2c17e403b8f9a12f42d4859c807309cc13787e48017040419980ff0176047c4db80bd02c203c40058039023204dc4cb8987133225240a5803b12962624228891c8077248c49b803b12962624230892c80772514499894312b225ac01d897e81e303c44a981890132259a0b0c189013205844b5898100162662199c0e713c104064fa89f30666278c08089e48667047c4d981a30356064e07389de823f064c199816d1302047c0b0896c866726540b6897b12e6264c4c48815130d05b608f896912ce052c090c105129d047e08280f112a904160b68333066e047c090833102090cde0858920866701b449843318fa20cc447883dd11dd0cc63e488f1009223ba003caa7000e2aa218dcae1000a2b8a0fbc7d115de07dc5784305972209245c942138faa2fd41698bf683031f540c08c21060a307a0c0c2130fb503ee61f80fb188105be6238009189105860788959030201b408c893481e305bc078810b02c103c6036893281cf275407389d501e21f3c27789d681cf1f1c4eb80e70fb1056e0ad87cc80db24ac036892c863307240f881b6862f1b1c36187e6862b16443e5430d97b20c345ed430f8d0610041fc430b887a10fc06440638f961e042c6405f8f96018c02f858c86131a443e943078b121f2a030c7c905a201842994155845605520acc7d9067e0562182c3750fa90c0e1b387da85fb074417b42f58a121f1a071c0e309de1f3a028c47900a20bce24180cc85e3021c14342ed8faa0cbc16082ec85df0c0c18280ca85d70b5c16a80c685cf19d433b80cc80a311e4028847485bb1a4c3e942db86e60afc1b642d98d7e1b0406642d386621f62168c52f0f910b3e3ec8323107a0c720dfc1bf063905ae52e816b14bd0aee2008454856f1f5c3e6820d098a1e740ed8710856b309c1c88c2885571f3c2f982aa8427307c61082130f061f4a105c33f04150abe2f985dc85571f3c27284410c120822153c81b02290a7e393872b0fcd0a6e20382570fa50a665088a268487) (ReplayFast.packedGroup 6 0x32a179c48105e509363ed83730499012602487d087571b1436787e686c71f4c235836285371104090416f82de10b20d4c4850789062614d84850351036e24280da8237046c1d5406d83820622003c11b038201b40038b1a833b07040ce41e5823601b40f28a7e834307040d043b783820eda09cc11b0271047e08d811e805701b408d802a80f3046c03c43a180da046c0e083a08633046c0368318836b046c03681b4829b01b408d81c1029a2cf20c6c06d02360632109c11b00da084a25ac06d0236079453c4199823601b40cc40e7823601b40734181823601b40c04099823601b404c41a5823601b40d28a52875b002c1d643a782de0e9a074c16f01d10ea60b783a8836705bc0d9430582de0c121e4c29b07910f1e14d83c6835f12140d741b1890a2e0c0d844b385362eba258c29b176102d605a835c895b038c3e380e10fb112ae3e980c9093a18a416e44a981ee03e406344a582c228c451d4051805e0f6402844a38b6a16cc066449f854a0a0a1afc363111a0d7a24ec6810d06032210ec7d3042e077410e449b8fb20d1c079826489132624244898689332524221894a892f17ec1ac449180da046c073829903320d244fc448d863a214c18f448b84222c6423ecafd16090e065968b2f04222bf41cf414b8702221c0a542058aba1f2a0d5c205050d002e08d81ab091627dc21c847d0015122e09c800a8873048c4f1429b8fb22ea41628baa82371f544d489ab0536046c3e5429b81521f1a0b7c29b0fb101b603683d702dd070621c81c10fa512165c386d1170911f608f807886cb0d943e9447981c20c9e19f832688ef0d244f240bb81761f5a059c0b306e111d614b828c88e7010c019c03306b511c624183d1084611be433845688db121424387e688d721a414044198206102c10e439d88320e72234c5fb07a60802169c2d30fa9072e0de81ca88cb037c3e3406f86aa01bc1c944278f9617ec21341cb839606da103c41f040d080e10187c888c71f2429d84bb066502ce059837488c31f640708451865e0c72226c1f3026f0a9409b43fb8f9a1e741fd437d883e16920a7c7c70a76129c0a7886306f910ce3e7819508650e4629d80cc86ff2f845f18215178e2f32097ca0b025e2832085c34913f20572082c7cb072221dc1c94099820a026408541239416048c506427f96ca09fc5b340778f9212ec1b8807706fd112e5dd8bcc8893282c2a48a0c887b28cc51d42d996ca0b645b3405b80a6013c1af405580b601541af41f583ea07bc063443b827604f406341c1958607045624439958618dc56244378b4e10da1fdc7cd0b520fea18ac071062910de2d687e6886b2d745b7443381de05da218c33f064910be5e88be0885b0e9c182820f067a064c12580fa885716ac06640bd83ea07bc05e4289851220ec142442994762942213c4a706a905f63e78177104205f21cbc7cd097216a41cb442588fe21b423c425b8fa607540e9840904b5108e1e8848308b50d960e980cd0c5e0d92210c7d901c210763ec832f059d106e19780fe881f103c3ec44118d920f4c20585fb08a9103e077834704c910363e684c5083e1e8c0a543f98be60fe21bbc78f06ee1f4a0a1c36107121f3203dc07b00fa031a04fc1450286027a1fdc4bd072d0fe627285e6821b046418f41078f8e041c40b810c87ef03dc07c815487eb13d407080fc87e713cc27880c887df0fbc3e483f189ea0c72157c7d308120e4c02d835e825703bc06b87c70bda038c0904125824a04ac0ee40a38276028a153c0ef01ae1f1c07182ae82271f24153811287df0c744128324868b0b041a243ed828a050c06343eb837a06da1f4c37306d90dde1bb87d4837f06fc19687d4813f07ec0fe80c6813b027c04e837487cf2dbc5b8825f16b62d1c5a64159865a1f6415c815885ef1f5c1c680b505ed0f965dc8bca83532eb45c481a887c72da45bc43a596962d621d1cb2916790e860038b14873f2c0458a41ad96022c6a0c4c18903590cc65318a788637298c53f4319834a2932137ca371499088e51b8a5283330664513402b8056280a0fbc9e91405063601589fc82bb27a44fe414d829a0c6c595414d800e07dc58b4007829a05740c68007159505360a68b0282bb084c0ae83a51521084e0f283a314f507960da83a114c906d60d2839f149d06960d28331147106960cc83191451066607381a51425039e015819913fd00ae0c080e713d50036007800d019e010c0f2802a8347151c098826e83171a241ff80d10ad2106c1114105820a068a085c10512ee042c109898e830304140c581b512f103a60748180875303a41d443a7874e0ea21f0cbd517cd0f7e5eb8be487ab2f545f243c997662f121e3cbb317850f165c081b087872d845ba43c196c62dca1dfcb6116e50ef65a18b5487772c8459a43b996462cda1dbc1a716190476542811c876b2a1c08e43b394b629ba1d8ca5914dd0ebe52d8a70875b28bc521400b8016287a0d5c00b1439068e4bb818a820b068c0828950834725344b240fb986e03ea0c9cc37187901e603c8a06827301e4502400b80f2002c504411f827227b203cc3ad032606ac0d18079023e26d21d6c13913e10eae09c89ee81f730ec07d420f985a083a0c0cc1d03010ea660d8180867b305c19e40e997e603a21d3cbf101d106ce5f781b2860b2fb40d941b1971e))) (q (q (ReplayFast.packedGroup 6 0x662073c49901cd026624c809885330c0c14c41a5860612640d243ad86060eb2005c303001628bc522420f824e083a125c127049511962188b3e885b0c0c516442b860628aa1e6c43116810f1e36483d708a90e4e3ed836b105a05fa1c7c455089e0a0a1b4c44105e6117a1b1c285101e0a2a1b0c2ad010e0a0a01ac5a90855003601a800c863700d4042800c856b110c043836e815702ac1ae42b1869e0a0a0a6c30308621264588814c82c30c6c0af400985620022093c161024e1f5c61387a51851058615a87cc824f309c1c78c28824b295c0b04057880a015c1984039824a049c01c433188b2218422e431581120c520b4c5af02d21f3202bc35500ae0e4a14ec7d30c5e0a72181ca2101da288a171c7cd14922954252424d8fb60dcc110817e83af0b141f840af8fb608b41c480a0814f1f6c110824c81431f6c0eb83608003028400080af053a1f2a000c21700021f64171828303e61f42000c0a7014200043ed85630f95029e05380a10f9e0234045833105c61f443ec81f3078a0c0c3ea84d104d10cc625887d0862f12145e8430385a619a41e987c7065e1f5217cc33100d909ae05c80b284d30d14254831c818709a4402826a814f029c061837882cf29740b38a5e82fb05a45188a5f1476125a062c7cf032e021c0be40af815e03141bc42e3854a1f42140c6d10515060624c89730912039a0a0c4990301030651e8a5109b5028605080c106f1000600087d881db050417c87ce80031f2c076800105020de4062829d8fa61b24205830885031f5410d82bf02860b6c0a087ce83d30dcc15f824d105a0daa0dcca750ba629ca076c7cb015e00043ec80ed0eca158c3e7814103721f52076c7d901da0afc3ea41d790a20c0a0dcc2db06c503b607687cf045a050a076c22d085900063eb87cd098a02cc3a187450fa21f640008379015e18ec05081d70fb61f2c44380ed03720afc3ea41b98aba1f6c1b487d50fb215543e785570ab2032427c83730fa606e42be86c9061106e63e383cd050215ec0f482d303e606e2140c7d3078e0c242fb831683af1f342ad87ca830312240c040018fae1f3426280b30fa211943ec80c50182030c3ea81f3000215bc3e7826701f20a94140832d064a0d140458257050e0a0c14e81d685030a943ec856f0f9e07cc13380e10f8e03dc07c8281054a07cc12b856f0f9e022c15742818fa60a040458345064a0f4c36482d30cd10a063e9828705061b2c0ebc231050100063ec81f30fb60afc1928265000215543e540018f9e03e407b81d709ee0b8c00082a508e60a0a27cc7d9057e108227bc14102fd03b63eb872b06f202bc07644ef81c213b619a831e84830904449837089d7039406e81d6881b1f34307840c86a31f3c2b18350876b057c5338a7c85bb1f4c20582dc82bf0f240af406d879201b20b1c3c902c50e861e483b4823b0f2408e432187920e820a6c3c902990b763e9878105b9056e3ec82b9065e0c82010c0210046056a180c0b7060113a636483d308a9138e3ed87810cf60d5a270c1f309bf0d1c133443d94d6058417e843c858b0b143ec44dd9416154450644db94d228c413744938fb2139424983ea880f183c26285a4815302a43e541d583aa1f4a1f8c3f1059d075620381d489b30c341aa44d78fb20cd407082ce89270cd43e342e7964a0b9c593448f891e124c12e43c995160c345444079879201e426a8a0080f301e450c44d5941628344fc882913ed10c659d823116710fc625683f10f9d0b26164843080eb039403a42f98aca1f2a05dc7d701760d2c0e8884d05f112c610b82a505950ece4f281f70f8e285450b812313ee05721d7c7cf00fe0614131c7cf04c605ea165c1e105260a2a096c2cb059a11ca093c127025a07720e0c3b3075e297452f8a55149220bc52341b18456127a0cec1b10381057e0af819c827304e450c43c980f2286a0e0c4b10791069e2588bc0834306840e081a7161d134e0d08b0a8987068458444738116130a232c1190fb10c362ff87ca855f07c40638345061901de03b87d6843f0abc3e541cb83de087c0e5429b8f9e182414d4051805a014203ac07508e50fbe2f787cf0bfe17ec232817a87d70fbc3ec41438ac61f6c2b285550285073e15e81cf07d513461608219037a00021afc35f0fa5019609e808b045e01920acc1590fb107de08d81f6899f03c40cb814b82961f32266c1970f990d4e3cd835289971f1c1e981e905a61f541a282ce89930b2c16680c6898f0cb418e41af96fa06ba022c04506b5130e04680c6898302cc0664399809a00f41cc43c78f9613041aa41a983520f1a1eec0e703320a6409189f6809301241ee87c889672dac06dc4b316f6036a1c8c53f07210f8e10a825d0fad06261f1818886d31f6c0bf884706d10e561c1887d07290dde1bb87ca8983221c18344b78f9a291c17e849794a2299a0b5c7c707a6125a0b2c16b02ca1f920b0ca6d02c2291c52844af8f961e04204830685b7086c1c482da861b072410c83ea84f32f645ed830d04f1128e52e84a314bd02a605484af0f8d12162588bbe880f101c06643798fae0dec43f837888eb17bc205845488d7000c13d80ca840b1e041aa41098f8e0424054c0a90fa9050610281410f9910b63ed813f03890f1636486d10fa6085c1454135842e01fc15284748263282c5068131026a) (ReplayFast.packedGroup 6 0xcb419242698fb20cb413441918fb61f6419c81910fae0b1414744598732033217fc4590a050bee3eb82ff103a0bea2a3c2bf0835151606b87c689431f1c250816a8a530ae40f98528822f07cc1b0411388e20332056c113022e0104056451b8fb61e7428d45118fb608b4288454385a60c7229fc0e109ea1f3a281c9f70f921f1c4f183490a0514f605e840281b72db406d4205840a1f2a289c0d500d90fd606b83f50f91043e3e686070295011e3e48347008e043a0c2c30d030a115221eca3b05c6295c21e426d88860a0a0d2c38d04d902f60a0811b1402141c51e81a5017a1f2a1b4c7c709ca053a029c6030411013e027805306bd0ca61b487d4863f0ca418f43698f8e1f243ec80d704321f42017c02f07a20da2232c1b50a250dee5248464867b0cf45ec42bb858a0afc1ab41318d920aea097c74f0e9a0dea094ca0b141a04c43e383490f9204bc09444138f3a104c2d24479866a11e2294c32f08f10fe6227807f04110e2e36483d308a507be30483f8833f1b441b14137845607ba009c01100260b5c29440ad815a032a087c19f021d03ce09b87d5043203cc0758154826f04dc22084110f9504de0f9813684b71e0412d40098716002229dc7db0ac61e0419c4301871a074418045398a620bd2094c129019514de07881950a6b17cc22082088a67038c133453185a60c92063c0f3018d14be21c85068a5b2fa418244ed81ae13b207fc33501fd042e0fb8507021610aa295c0e304c914a61a3849b018e09920f2c1e517b10ac615682b0818f03ac063428d854a0a32293c2bf06491496118813689ef28c451d84f70f950ce619c889d0321148e533816288af0f44241845689df111c27741098282042208cc1190fb1148659883bc86330c6426cc2f905fa1f2a084c1f70a0d041e083810909b1147e15f841c83df07bc0db42618fae13cc1f981db04c1014602880cc8a3715bc1ab45198fb6156c271451783f60b0418e42dd8d920b7228ac1eb09250fc61f883470fa112e625c87ca87e31f1c3ea83f10f9e13e43e843f1845a1f1c3ea82bf065e1f2c2f787c902861f4441e83f109f20a6a1c9c3770f020e4a128c7cd0c0a1554128451382c2144c0af450d805a0142168c7c90c120b421d7c7cf01c20eba284c4d3163912e620585ef00dd09463e684b90b520942021c04306b513de11180bc8327131405940fb832603ea248c7cf0aaa1814090408381061242128c25110de0e5a25bc4b7080513be36483cb08e913862f7829a89b702640ae44cd966210b224cc22105270a4c1b143cd95fa091a1cfcb5f16dd091e0d6824716220e7a041ca490f9a143404184da83ab00c401481d48743282c24c8a0c84a70a9412941a18742068208ec11d03410ede1d083b6841f04741db4193841e064a1dec3cd077913061e68b50885b0f345a74139827210b203cc0790859058e54181628857285c2154427817e109a134c2690fb1041608287d2892f0b1416743b38a121f3a164c56309990af627787d884830b243ec421989c21f62033c275071a085c152806703a209b20c1c1830f9d073e12087d683970af40e540df8432073a006c0df001901b61d9806c867b0cf45ed4465892e01b21d1c3a317b107963948bda8183299c0b040bd817a0302028c02f00a1057e0f2815e824f0f5409342998532088a1d9ca31092d0b2e11082ca85a30f6c16843718f9a1e8c20f860f098a052a199c3b30855091e597846483071104303850882fb08b426040bd8a26299a044c7cb017e060c03784f681070a64002817d02610036041800c80e31e043ed4063848e030a02fc7cb0f02017c1b880710112018a050c2a5017a094a01dc86b007501363ed822d014100f6026803d0665144e17e8a488a231f6c09f80a08a1b292453384db0a1a128a287c1a717a114362248298807f00fc22a450b9502058a284c5550bde0dba283ca150855141659684648a07057414c43a387462f6a080c2a9069e0402280c299147913ee14c826e89830aa4043810088ff2c1c58c442f965a11945a643818702119202dc48100b611fa06aca0b141a04c406a8498880729f40af431992be25cc2448318836f07240db4213842601b203bc0770981049e217812687470c4418980ca8643100c05f414d864205341d1840984222bf2082c7cb0812015408241e98fb608840f4416994ba05a452f44cd8f9e03b42ad84cd02ed109e3e585fb084e13de10f80cc894b102c3c080be893f1294422849e896b065c043817680c305443e480cd07b201820e2c22d038911ae3e3853f079e0bd222cc9f708d61f2201fc03f08b11296368828488d70634235449f8da20a1a13dcb6504f62d9a235c29908ee0c0a1c0cb110fa22c1c58c838088032d945b3827f08d60b621cec401073912662a3854901990146179805107b221b423f449194ba299a218c2f308b10c1e0aa828280e701cc18343dd8462127a0c7c6c90955060e2b38569095505b63e78183031e05b219ec7290e5a1f9a025c04b0665092e19e824a879308b42264303860612641ee416f860612642484127824e05ba1d1c4310745001e18184990792001a0f2c499060607921dec43107790956218825480571264015432189320c0c190431989320c0c18c41b589320c0c0da418d89320632109c4990606084a24bc499060612d20ccc4990606)) (q (ReplayFast.packedGroup 6 0xb4c19587c700c20234047807f0116027408284d1042e0abc254843b0f96153423484710206101400487c70bf60f4c13e84cb0152129c1ae80b5019a02e411f8235044900263e48347032a028c004803905ca0ba4127410580c20cbc3e387d30a9a1f2a030c32f0f8e213c15281f3050e0a0c0d8825707ee1f4c03083030866098c02287cb012a149a030c1f3054a095c3e9828307ee08c414386d1065e1f1c09b80bb0f9209f40bc80ed0f961e04293810500c2102c3e94061817e018404b826282f30a940f982570fa605e420587ca80c31f2430484e500c105e615281f305060fdc19787c703da0f4c12b87d304620a1c36881370402025c3e581790f0200b42b18426826f1f6c1c4851081771f5c0e8833f05720bdc17d80bb03e60a94192822905c20fdc09b8473050502ee0f987d7071a02ec3ed82b903a20bec1b582df048102ee3e784410fae0cfc15c81f308ee1f5c1c680bb0f921f3c304833f03e6056c10485ed0f9511de19c87c6885704fc16d428f85720cfc0f1828e8807140423b817484eb102c1eb820082830504283842b09aa0572138ca310f960ed420182fd149213ea01cc0390f91071e4b98489031900661528019038e030a01cc27504e200e20fbc4fb087207da17dc7d7067e0bea261c5f30529130613782e2817702ec3eb418f831e1f4a04cc0990a0e10ac26a84da88af0e3c500842b08ca279426d41098f8e278c1a48108875b0eb422b411d844609bc0e082e3023900ae1c7802a885b2ccc21644a3966613021decb3307790ee626983b88943134c58f449389860ee20b1ca6902c5100e5348402823f047c51f445b823e2902005c11f001501e603c8a3e84df01e4520422380f2002a0b7c16f044507de0b7826e82eb05bc51e4141828207da08dc1410235026604c81f6817b02f40ba440988121f620ccc0bd03310c8e19187d8826b07cc09a431f863e1f62193c51f0fb1086e22d87d883bf0c9c3ec41b783be06da085c21b021506ee0dd87d8873b1a0c1ce44578382115a08ec50b0239115e22b811c85e307ac178438f8132046a05dc0b7017505a63e68a4705fa0e3a0afc169002a13740af4407883e1e8c203448780f2002c52081c086f703cc2a242058f96102c10241b5836a0dea20ec7810a35106e27284f5083a1f1a181c41b06050dee26c837a88f71f3c1f984e086130c24368828a88df01dc227820886470cbc06b832285030f6c30484248297052c3e64239850208e21b5c7db045a0daa235c7cf088217bc1b3439d8ae60e7222dc0d709bd10261a2841c81bf07ec06f43bb88de116a07ec44f02c203f219dcb110fa20ee41dd840909850c7e19d831e85530aa4115828288cb1f244fb834907fd115e21e850a85ff0bfc137404b87b2012a1dcc3b916222c720aec14102b9020e041840287ff280428343fd8462045a0dec0a903790af608c82bc82b7139427a815b0f8d0eae3e78609052902b60f180ac8297183c20f814a871f295453540c3842e030a096c12d05a10d661ac87d886fb097c3e9410f85e6043a1b6c1f301390d661a381e309d90c9e0f182bc85eb0eac22b41c5838a1f6a087c5ef021d0b463ec833f03e6099213bc0cd006a105c2d242278c0e0df20ecc4870da611ea0cdc6090a1905d6518819882c301dc3ea415f82ce066c251407780ee1f6416082c308e501de03b87d103e61f62087c4050661042e1b981d8815b0cb41934039807202b2059c37304360e241b6409d854a0f1203bc4650fa605cc23087c7049a01dc3e8840f0f9207bc2b187ca80ef1f443e585d708c201fc3e385f302ea150c20787c908d608a40b9846504ce04643e9824d07a6089c1ac80a90b9a1f6422784a102161d543ad810f06ba02e4168809d016601dc06482f307fa0cc2087c08b011a0aba085c5d702ea150c230807f0f8e17cc1e982f5081e1f242a0822902e611941338119011a1f4c126888b06b2042c2e687a901161f6415787d701520f4c2f9824d06ba02e41688203054a0f141c7823904ee0ffc2c38243021e076c16d83568217085c3e9400582de28c41378141021613dc3e5816102be05a425180050251119603f84610f8e11943e540ab898e1f62052c0a501550e1608c833881ff078c24987c9068e03fc29587c6834728345058a5d14be05a42da81a28327064c3eb41bb83c6137a065c169019506de0dd81b683b30e140ec43e98fb203bc10c422184420fa22a6c07f011e104229ec08702ad149e20885fb081621c41c542ed8fb20cb429340cb85fa128c3e6800302ce032a129c1f304a506f63ea81bd05d914d616284210fa9126e302829483f31f640fc849a88cb1104208445f8fb213b4181c0f30f8d0b363ec82cd04c90bde3eb81d105ed0bfe0a082fe82df05bc18187c682030554080434b87a617cc22f4139861a17bc0bc411f8272282c03c811f13ca278c4138a0c815b02b43e4419988ca1f2a0afc15f017b066405e402f833214f2016c02d005d0c061a583008027004c3ec41ef888207ba28bc5350f9d138627087ce89db13b43ec40ff83c603fa16ec2dd0fa50e5628b87d883ab00dc0ea4333872a1f3212cc2590fb501d60fc80748217042c199435386a61f6a24cc1eb0931005600c80150251152600e801b025110ce3e7843b0865140e19783228187077406143398fb209944118324851f) (ReplayFast.packedGroup 6 0x4a613d8128856306a40d7831707c20a641148bd917b603ec189873103d2100415840c7818e040217dcb4d05c1069e5f081a685df120419841a783f62f7417740e9969a2c145db8b57059e00e412f8b5b035206bc2598bb70faa2eec0d3837f060a07a407480fa85c3097c170406f823601ba17bc7db0f3e138a17ac45b05c50bbe0d982e983d203ea172cb05059e00e414c416182c20ed204cc09902810b861e0839f0531026621c83fe8057026421c802a80f71f5403d82750fa101ee3e887d500f61f4a074c0e905bf0f841478215178d0ac6259830517760dfa125cbbb04950aa621a8299835206bc1ea831704522f8407d830503d10a561f28bde834f069c5e9428f890a0f7a125c48517a509065ae83c284732d745b8422384460ec20e0c223038108a660983a683f7304c1d441e99826092a03dc07b0fb101164308044823f047c3e7405380a61f3a071c49b0f9d007607187d88033007400c41ab896a1f3a049c6d1012502b615c80ac82eb12343ec416f851e1f620b0c15f02dd0436051810c81bb03743e8415f828205d209bc5ef0abe0a6a015c02b0a0d049e12a83c080a717a4029411f8f56182c1b7411d831611ea010c7d50fa200843ec80ef043103d60b0827081bf1e0425c40c783f60aa2016c16104a5008e2f7802c80431f4401187d300421f6410b844c80f7134410b821901d601ea011c0230fb203cc3e8402d88161b24016400b80160704518811e813f00d420940238fb21f1c06b87d504321f42010c0210fa6149c01187c705321f52010c7d5018e027c01187d90042027c3ec85630c0e09043e840218f9a0e3405b811d01ea037c29b802104e21f4208ec2190fa1031e3e3802305321f52011c023018e1f4c25887d0818f008c0f687d0811f046c5008295031a06ac11440238faa07a452487cd15fa027c5bb895f023629cc5ab82df0556122429389f90fa62d24500825f052a130408e850b092609541df808f0f561ea401182df0a4e1f4c15887d0804725cc0c681ab14a2057c02a8b5d16de06bc0ce87d10a4e1f4c10b8be9021e2f1c3eb87d903e60a9410c827109a208e40638137176e008c24282db1826049a047c09f0ac61f6404782190fa10b7e3ec87c701ae08643e841e983d21f52158c2170fb20d1c0f984d1056203ac13341e9813e1f642b1860704821f4204fc2df0f9a1f543ec87db057e02bc0f4809f0fa60c0c3e842df8faa110430385550fb204ac10c87d0821f1104018810e80732d5c01c42d385de0c0201cc3e700722d72167cb5707860efc5ae825f168e015201cc03909450a9e11682310a750a663ec834105720c8a14ac52f028106b657e83cd035a128a0f6c7d903c607b2149c05508690a363ed879b09c509d63ec837b043106c60f581b084e30a9412dc1f304ad01ee14b807b03e60a32127c29904e1043e01b810e848311040958218847f158c3ed41ab82ea10e42804123871e130411a81230f8e278c0ba81aa83db07b43ec42358a020652117c1f30a8d08a6528815e81c707cc071421f8a0a128a082c7d30cf604120f7c1f30605067e220819e832b2924528819502c5037628480dc82bf0ed40af827080ab2c1402a419f833e11520f6c34708bd01de136828300ee0d9a02ac4a100a907965ec8bdb03ca0f8c39682f4839b1f6c24e853a81bf037c06341b1842e0a4a0d5ca4914a21f34291816302be065651884fa82f31f6415f845082a329d40b08a7280b702fc02d80cc80c327dc3e48061031a100a04bc9f70f9225cc4af8489031a025a09bc48f07c6125419e40dd899a122c21640118fb2004400780dd0811041612d87d281c71f641a3833880271f640f98012819f01dc227829481731f1c2f68368816b1f3c2b184e081630be40af806c8147038c07a87c70a7e1f2204ec4c30f9d025e4b9839b0805025601c83bc811f110415387c90c1207bc1fa87c680df050423289e480c327dc22b4055885a00e65888b18801300240f98039054a058412b40098f9607cc01c8161054a0a0c00487c701c204dc01c81610fa607cc1ee849f0bde102c3c0822f0812033c0168088807304dc00487c701c207cc1d7803904c60c343e58055007207cc152825680ab1f4c1ee849f08160804022c7cb0fa6102c3c083d10796022201cc0090f8e0384046808b081100260048045059e00e402a87d30a9a1f2a02ac3f7054a07cc141404581760b04161847303e60184032834500721f4c254808f008a1f2402a827d026e0f7415f87cb0fa61e0429d85d90f92182427281510da21f4c20580bf05e60d2a02ac2c100c2019425481f3017600e43e982c308e60d1404780450f9209f4368813707ba0a94131806f01e2025402a84a50f95025604b830d0fa6118c024835b07ae080420587ca80ab098c04b830d01761f4c02a82630126102c3e54055819a02c41eb835b00921f2c3c08055095e13fc27e81cc80df00e43e987cb081604dc16082c308e6018403284a902ee03b401c87d303e60f743e58781011e1b44131830d043e02fc03780cd01270c3404b83cf0401011636881f3008a03cc13187cb061a025413a408f85820b0c23981f3035501860f982c1058611cc0d580930da2040c0f683d3040100e626882a503e600e4161847304ad00e62688009054a07cc18e80f708e6095a004c13703e602ec196832f109e)))) (q (q (ReplayFast.packedGroup 6 0x46c3e68a4705fa156c17b82230fa62d2410780c5003a1f6c3e6855b0072027c3ea87cf0fb214a420687d6818b1f1c4f18109069209bc0b4850b092609543ec8be907d2026c4fb897306321224206802f0fae2f2402a838100db085417d40398faa1f3c01c80090fb100e601c87c70faa1f3c00e87db00da03143ec83e9067a0b0c04840c580721f1c29387d2814f1f1c29387d280db1f543e7806d0fb207cc19e833f059901b601c87c70a4e1f4a01cc7d50f9e00e43ec8011067901965ab83bf15fa2c142508bc70fae12245db8b7712be015421a829905622f645ed8b5b06261cc43978b4d00ca03541e685fb021500e600e87d5013e03240828a7515fa257c08d80a700de09bc0e0820f018a025c092850b092627dc0e3897316ee2d1c12a8121149229440418be9007101a63e780e103e61f4c364840b07ba098c09c8333008a061201ccafd160a128416787d30a4e27945a38bc70fae12245db895f00da00e45ec8bdb00d20f32090c7db0fae1f3c2ad879d016504163e785290fb1040e1ee820080db2bf41678b0509420b9414c83cd09122d5c57e895f0fa62d1c293805513ca10d4094806c81931f543e7801d0fb61f342ad80c90faa0c6c3ec40c98fae1e74059c7d9002210840f9833d05821f4c239878107ba0aea053c7d507d21f3a001cb770fa60bbc17083e30006120c23883310da2040c10e409f8f921f543e783e90fa101961778b5716ee019412f821704fe000c1e8848308e2077422e86d10831022657e8b05094212244af840b0d92149c21189e504ba06d41a040658fa62d1c20586c908460b62027c1cb08e6085c15281d103ea0194144404d84aa0b5c154402d806e156c04f401d8faa00b43e5804f0bde013400e80b90112029c12887d901661d44445875d01920e1c25c82210fa503263eb84bb0fa207cc1c28315039d02ce3e5804d009e00b43ea801d0112029c0e28250814f00841168143014e1d443ec824505b612e43e940a7849a029c3e940898faa0afc3ec401d8faa00b43e587c9011200743e840af88220ca200ec7d9043200740f9834701461f1c29884a702d5029e11d817e81131f5415f87d880bb15542d484bd044d00b63e8804f009a02243e587d90faa00b42f7805d08820b6c057405d8fb207cc044804f0f961f5415f85ef0f9a017405387c90836181423782a504ad01763ec87d5057e013c3e9805d03de1f22057c7d3020a102c364803e814f08bc19587c681131f5405787d90faa029c044805d0fa1022602787d50fb2029c3e982bf0f9207bc3e8405d8f9a013c30287cb0fb21f543e98555057e17bc20d805d0822048427c87c680bb1104027402d857e17bc010822d02861f2401687510ebe091405987d305ba011420586c909de0814098862908a6115404483f30192172c02e402d80421f2405787cd0c0a1f4401087c9057e08b40a185ef0882106c0168120848b1f242f787cd0c0a1f4415f8441083600b410441a589f2106c2484057805200dc02b4051821e18240284113821e044a085c9e500d901a6188872f0a25013e3e5804f0fb21f5403487d50f9e10ac3ea87cf01c20afc14e40698f8e0b6c29387d280cb019403482450349013e3e5804f0f8e149c3e987d905f21f3c08587d0809f1f643ea87cf01c20c9c3e840358f9a033401a804f07050cce3e986c90816110c4388139008a114a177c40505dd0be63ec87d505f21f2c3e380a70a4e1f4a17cc7cf0faa13e43e8424f85f2068c0364161849e0d240d189e502c10c0e2b187cd0c0a0fea14ec7d90fa6149c3ea83f10a0509de3e684170b560cca082c7d30d920412100c045040100ee3e6855b0f3a00ec1fd423b86ee12e20c1c7a3098a181413b40fd8fa6074c364840b06ca033411d8393053901363e887cb030603f418187cb009a1f542b185ef0fb213e419380a308820d9a07ec5270f8d017602e8398809b1f5407e838900990c0e3e5835b03060c0c3e3435b8f9e13e43ea43038822110c12987d881fb1f543e681830f961f6415f81f306b6155418187c90836181407e825286b71f543e587cf06b6110c129435b882213e43e3409f898a183c04f42d594a2020a0c1c7d30fb2060c16d87d483071f343e5835b0fb21f4c0c1810b854a07cc16a840f06d21f1c3ea810b01210da621087d486b71f643e980a70fa90b5e12f83c085ab0b5416b847306590d4e4af8973038e07da16cc2d906970efc13f4345858202aa13fcbb70faa0f8c173827e83eb072c15281f508e6095a1a0c24705c90cf6268847304e10cb60f9825686571f6410c83e901461f3c3038516856f07d41528257011a0aba12dc21b03e61f62106c2ad04b5034e33d8352813707cc19240918f921f5c0f98271011602343e6860f041a0f4c26284d109620a941e282af0952034c13e820307b60adc064809b0122150c3354325810e0ab412b4233882a08ca151c2ad069e095a143c2a3050d02b615c80ad01ee07cc15283f7050606dc2394323822e06ae1fb81aa86370ae419f81f306710c3618d81008603257c180429385260a620e3c95f038d09fe26682a8825309fc09443058a420254108847c85632edc3ea8bc7035e0c5c0ce83e1045203ec0f4830506fe2eec3eb82b106fa12ca01ccbc70fae2d5c5db80390fa90c064b9848905fd00e601c8b4d16b60ac2166c0f70599) (q (ReplayFast.packedGroup 6 0xbc3028059065e019c18d80110fae1e7403287d30f02102c277804308de0a0c0ab833705760c72033c7d5003a1f6c00187cb00160054156802f00b207cc2b185ef00ce13bc030807706360a9c3eb40678f96000c00e800b002a00bc3ed82ad0ac618142f782b503e6095c3e94065855a095c151846f09ea0e52030c4f100ba07343eb405d867e056a02cc60503e6158c2f787c701720f4c27280cf04ae0a0c0ff87d304621e0420584ef01e604c41af80bf0716063c02c84bf08b100be3e48015000600bc3e987d5041a0864040808501d60aba023c53308d50056005801d0fb6000c3e585630faa00643e480150f0213bc1ce85270f8e0c6c3eb879d03b60964059868108f5005657e895f0236007400187d50f96002c00c806f04de07044b9848900c204941db87db0f922fa44fb84410bde158c08781f3176e2ddc3e98b4900ca0cbc18d80110fae2f1c3ce84c5008e1eac3d4805d16ae0a9419e836d04be29cc24880e308e2142c08681d713ca0f8c249837504aa04cc1df80150525019622085ef0ac61f1c07a80e280bb1f5c262879d0c0e11042b1841f0a1a101c02e81d90306169c21b863d053e1d0c11240478882181c07a83b2803311043ed85630c0e04ac10c400b80061f2c3ea801d0fb61f340058019005e00d400880090082011a00cc00b0faa1f4c00c820d0022020404282ae8087004436485d509e213d41e384ab072a03441a780430811011e277840b0f021b242b1844109c20d342788467061e12aa020c1f309a20a8a01ac5ef005e13bc20587db0f021f1c1e984110262110c106818f03ce02ea017c7c901e60ca200cc00b03e60ab43e9802f00321f1c00e82ab0fb500663e6800b008e1f4c0f987d509a20a8a005ca490f9a07cc00e87db00061f2c2b18bb70faa2ddc57e895f023625cc2448441021e002c364841109de11c43e389e507c605040c0815f04de130452881c1076e00640368be9092609d404d87d7178e029c0048a7301062c14250830505ca00d41e64019888202ba005c003088212244b98a490f9a07cc00e87cb0faa2bf44af87d3169201045f48067043627dc03780970016063417a8a5100da0edc2498255013600643ea81f300061f2c00e87db008211042f785630c12019c04d87d7065e062c3cd806501ea1f4a032c4e1023e0dbc23d841b021a075c13087a90d0e18fc25d851d05760de402884250eee029200cc00904be0064539808300c9029e3ed818b03b60a32052c72708d9026e19f82b90671019e00187cb0bde00743ed8563008218243e987d50f8e033c13840418faa1f2412d8041178e1f5c5a48afd13f2002c4b9895f09121f2401582f5076e1f2c0c68123092609541a380030fa6043c2208a490f9a07cc00e87db0ac617bc5db87d516ee1f1c4f18be907d229cc08f808f160a0154299805303ca0b845a683cd016228c41a940418f96000c3e984410f9a00743ed85630faa007e3e480b705720d1c0f982a500ce0b4c020820b003e045408880f1025500be0438256802b057c25b8015005d01b65248a510a46068c0ca4005800a112405e400380061f2a034c33f03e604b4166803c809f0ae4210403d854a0c1a01cc95f018900d64fb848912e6257c1278a310601000e3e887cf0fb200f419187cf0faa0fa44fb8a7515fa257c08d80c30192042413781c1041e1f643e3834913c600f4034850b092600d45db85fb17d200e4162801d0fb625cc244804f0316149c01787d7178e076c3e98b49160a10fc273825500aa0bbc0a78b1105ce2c6419e850501ee02945a68002807b1f4453a8afd12be046c06180c9021209bc0e0820f02d2142c249801d0fb61f342ad80350f3e09dc5db87c706920f4c2fd89e30f9e1f645f48039058a2ddc3ea83e913ee057428084b7160a128404a806d01360ff408b87d305ba102c3c0862f06be0e4401e87d7098a1f3c04383f70d46029a036cafd160a291c3e6834906320dc42938381035a1f5c5e487d3169201b2053c4cf02ed00f63ec81f305a20cfc2568538806b1f4453a8afd12be046c06180c9021209bc0e0820f0f9e1f643e3834913c600d4034850b09262d5c2fd8be900720b145bb87d5003a1f6c1f4836d01760c8c05382a513ee1bb43778973065a097c19e830b0912149c017808d011603dc177847116922c1426582d104aa12842538bc7069500d63e88a7515fa257c08d80c30192042413781c1041e05a42858493003a1f6c3e6855b148e1f1c1a485fb13c61f3c3ec8be900720b145bb87d507d207cc1b689f702ba140425b8b050942025407480870136045c3e9823107ee102c3c0838b032202fc168826502ee1d4c3eb811901e20e5c01a84c5007903a657e8b05094229d418c8527079a1f4c5a480e881931f3c01c82c50faa10843e840c589120582061c7d10f921f541f487ce815329244af814112e606040af82d4813f057c528403980721f42034c95f023609bc518843c802b00542a480c28073027c03487cf0faa1f640628039003a1f6c02787d70f361f5c3e385270fa607cc2fd82a5042e0db4138833d04da11c4046808b01ee0b0c17784cb04fa02a4253835d04d60332027c7c70f9e149c3ec87d303e60cfc166804e80d303143ea87cf003a1f6c3ec801108420b04239827100d1031601c809f176e2ddc3ea8a750f9e00743ed8afd12be) (ReplayFast.packedGroup 6 0xc3e880050962149c3e9400592be046c4b98489003e09bc518843d090e292421489f7038e00bc0b181a106761f245bb87cb00061f441088b1101062d5c3ec800f0f8e279400284b10fa62d1c06e804f00ce093c23f842f16b608e402681af033a004c3ea8bb7015a092c5e382df00ae112c03280fb03d201845ee8bd917b61cbc188873101aa032c200806c8027000c3ec87d103c6020c3ed87cf0bde158c0098bc700a5019e3e587d30816020c3ed878100061f643e881e314ea054403384410bde0f7424f806e80c71f64001801100c6000c3ec81eb011e0c32048c1ab022d023e3ec83450005022618b844b034d02163e987c70a4e1f2a02ec7d90f96020c3ed87d30f02102c00181e306c2021c1fb849f0592109a005c00b0005016602c805d05d1015e1f0805680c7039419b8101058206da029c50f07c2014c07d81e900c62edc225404d946201343e5405780ae019407d81e900c22edc14a404d896604a402640838fb2020c15f87d481071f2c3e880850f9e00843e4822d0105021600187d904a607ac116808b011a0bac3ea81b704d1020e2f787d90006050c28a829a810317bc11680030fb211040a185150c12179a03bc481046501365ab84b301b62d945b3827b074a1afc065804c80df02fc218406d831201341d240698236007c13782e31492039c04f82350346148a003c199036a2c1c003402d805200b2033c7cb0ac6037a032cbe303f5018e5f1852c80c32f8c0d9405d97c207ea02ccbe10a59015e5de8bcc80ab2c1c250405397d208a2028c5210481013e12a8240809b05343e8404789e60182009c0130f9d01162aa818280870d4c180404181a61f6a01cc2cd0fb100be0fb82fe805728c44af89e5028228ec3e380390f95004e3ec84410006182404e829b09ea004c3e3402783c20a44143402583aa0e8200ac4c90029007e015806e803308ac21d401583c611e2009c33502e9003e3e887d70faa05bc001400b83621f62001c7d1001e1f2c00185270f8d000e00a80030fb21f5419380e50f96004c27c801d0f9a0fb415f800b001e17bc20580ed09d611041c9801906aa0dcc0de401d81ae1f2405185ef0882124200cc7cb08161b242f7803f000603b41638237072612e402b80fc802b003c00587cb002613bc00180ed0faa1f640f9809b014e1f5a005c0130f96000c07680210f9200543ec800b0faa0c9c05184e08017004c2208013002a1f643ed801d0faa004400f81f301362edc5e380bb001e2ddc3e585ef0d9211d400580410089002e4af811b0f960084037826f03822bf4539820f13ee000c07685ef09de1f243ed80250fb20cbc3c086050f3a124400580190575009617a850b09260d443d4841113ca102c1e386c9069a1f64197878117d225cc244810f0c120a6c054800b01462c1415d8107094202541218a310112152c506401f8f9600843e4800f000603b4341868108f500763e587db0fb2005400980210f92009c3ea401989e2127200ac00f0f96004c001817301421f6c3c087d50fb21084004804f03e60b143e687d707ba146a009c0150f9e1f640708003002604fc00787cb01da1f541978529092e0a343eb401580061f3c009813b027a1f640f880e1027e1f6c41587cb001e102c36480150faa0cbc1ca840908e60fbc081401580061f3c009813b027a1f640f8800f054a0cb410b84730516072403140138f9e004c27c87d480271f2c00180ed00261f5c3e787cd0fb61e7405987d480271f3c3ec85290fa9003e3ec80190f8e1f2c00a87cf0bde000c07684410756003c3e987d5057e000c3e481f9002600740a282ae803b1f2c3e480150f9e000c07684410faa086409586070f9900663e580150f9e17bc00787d30006110400c87d5057e0c9c0d280e50f9a13441f6401983e61f2410d87d4802b003c001814702921f4c15b87d4801f006400a87db003a1f4c0f987d5001e005400c87cf08820cbc04d801100821f6c3eb879b0f9e1f2c2f783510f521eac00180ed09c2047430481d7021a1a1c31f825906ea04bc3bb84bb0a3a01440528424803b0aac3e340198f921f543e980030432009402087d30fb61f5400a87cf005e010c3e387cb088217bc0f987c9068e14cc00f8bc70fae2fa400180ed008e1eac4fc895f13c605745398afd0236026413781c1041e2ddc5db8b4912e61224087801900a6048c52481e50926023c12a8b0500aa0b845a68247016228c400e401f800611043e580ed003d010e3ea87c903e6086a017c0150f921f3c3ea87cb00321f3200ac00f0faa1f4c001802f002a04ec19e401583e60c943ed87cb00061f341b8879f0c1e1f5c0a5833f0a520ae43e383d30bf614c411e820704920054196402f8f920fa43ea400f80061f4c0f982a5078a003c3e7844117d229cc57e895f02361f2c010806f04de070410789f70f921f54268825f16ae2ddc5db87db169203b408782ab09c211c41f187c713ca0174008815d178e0a8c4b98097024a28c42858039005d009e3e787cb054a1f3402c832f0bde07cc22083c5013612443eb81d7021a0c0c3ce81930225003e3e987d50fb6000c19e800f004e009409d806907d2108404887c6805f124c02a804c803b27e43e4848906a500563ec81710259000e3ec80030fa1002e23083eb0411000e00e87db00061f2c2b185ef0faa07cc0058015055a))) (q (q (ReplayFast.packedGroup 5 0x3400587c9002a00b43e887d9026a1f4c3c081f30a4a1e742ad860f054a131403f83570faa005c3e887d903e601fc07c80f70079005e13e820305420f641ed80cd0642076a00ac7d10fb207cc3eb833f007201fc3ea826701f200f2009c7d903d602aa006c7d90fa21f3400487d480171f541f487d080031f4400084b1000500063e5800100161f4c3ec800303d6021c00680f901ee031a006c7db000a1f640078003037e0b24146400b800605f4000c0010fa21f6400180ef03761f52003c7d300160012000c7d30f96149c3ea80030fa21f640ac8bc716ee00143e9800d0fb619ec3e58781001e1e6c5db81e3042227dc0e387c906e2257c2448973003e09cc5a3811b146201e43e389e501c2004421081df0a6a0c7c047847305760d0c020851904b2009c13180ed000206e4524806902da061c1d6802b00860ee413c8165049e015426681270352004c0d7839f085e127c0128006801b1f643ea82bf00061f443e587d309ae149c3e3400b83a60d7a002c00d00160012006c017001a00843e5400d8f9e003400c87ca801b1f3400d87cd000a1f3c3ec87d10006003400a401b80361f1a00bc7d3000a000c3ec87d103c6020c3ed800f0f921f5400b879d006a15bc302802f0096001403187d080971f1c2f980cf013a055c223844503b61f2c3c08258806b005c3e780190f9500be00b87cb0033020c3ed87d3001e1e743c0855b000a000c3ec87d103c6020c3ed811707ee14f40df8356802f1f2c3e887cd0faa1f6400c801b01061f4c00280170069006e3e987d1000a0acc00187d903c6020c3ed87cf002a065c17880870a7a03e40bd805d0f96102c04940198f8e1f5400bc00500c61f4200ac11700320242009c317051e0162002c7cb0fa2001401087cf0fb20d1c3e880030962077c04240058f96000c3e887c9000a004c25880170f92183c00784c50f96020c3ed802d0ab61e743e882a500061f640f184b1057a14d43e9878108160d5c11883dd051609b4046808b0da200540c9805f05e6033402583ba802f1f4c29387c6800b1f2c00187d1000a279425885270fa50016588895f12e6122400f8a31149210a408d826f087a27dc0e3802f02c61f340028167018214242a4801b002e036424381a106761f245bb87cb00061f4410880830fb62d5c109847f043e01443ea8bb7074606a40278b77091225cc00187d104222c440418b570fb2257c25880ad0fa62d1c0338bc7085e0f545ad8239009a06bc044404f8f9e02d422085ef096213c427987d3093a1e0420586c900dd004e00187d90fa2078c04187db001e1f3c05a84b109ea13c427987d3037e127420e40058f96) (ReplayFast.packedGroup 4 0x1f2a003c00900f61f3a002c7cb00071f4400180010f9d000e00280130fb21f5415f80810f92000c0f684b10fa5001600280010f9d00162208005002e004c00a800306b21f2400c87d30d7600040148037001e00c402287cd0fb2078c2f784050faa0afc006841b0726001c156819f0cca0c22003c405026e1f4c0148031000a120400382810385006600287d90006110424c82cb049201da00bc0170fa6102c00a801300061f640f183590f9200043e785ef0faa007400c800d0882006a00ec017002a000c009835900021f3c3ec81e30faa05e400e87cd0f920afc20d82ed0bde1f4c205800d0726007c25c85c502a601ac039401f802e0054001801300021f3c3ec81e30faa05e400e87cd057e03f4002401b86c61b4401f4019800a11040cd40178962000a00ac0150fa600043e784410f8e102c2fd84e8802b12c40014013800612c400780050fb61e6c3ec80030fa619ec3c080130bde158c12c82c503da03fc3e480010535004e00087ce801b1f6415f84eb0025002e00487cf00f61f2427285ed07f20a12004c7d90fa200241e487da80131f6400487d1026a1f4c00a81f3001a156c3ce85350a4a1e041e4835680131f443ec800b00120f243ed400b8f8e1f443ec800b07921f6a004c0150faa1f443ec80090075002e3e887d90792)) (q (ReplayFast.packedGroup 3 0x1f4a000c0010fb2000c00280190f91000e006801b002e1f1c00287c90c1207cc27884f3003a175400a800f002211340aa86c900ea004c024800b0972102c02d4001800600043e940038f96003414b80050f9218243ec81f3042e000a002c0070f950006002800080070014001401d800a011a00cc005003100560028014803700140384017847e00163ec800507921f42000c7d901e61f2430487d901e61f242728001002d002e00480230f9d000e001800b0fb5004e0fe80128033002405a87da8013002400140178a2e1f6a00ac49d0fb5004e072807d006500063e580090001001e0038002801f085c226400d8006) (ReplayFast.packedGroup 0 0x1f443ea80010f9e00243e540018f9600343ec8001001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400600000000000a000000004000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400600000000000a000000004000000088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400600000000000a000000004000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 122, 157, 159, 205, 206, 218, 228, 234] 0x4100400600000000000a000000004000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
