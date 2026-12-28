import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12d8aa)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12964b276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2744a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10e615266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdd5b324a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x141e7c4f6)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1035ff260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x122814)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13766727e)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3cc738e3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1378be)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2102202402803004)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12f82e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc7d8830e)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13165b27a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3545a895)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x113e2043e)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1448d8)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14227c1081f)) (.fork (leaf 0x15e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10960b414)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x124818)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be704de)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb7d68236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x121e3c272)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x156ea6290)) (leaf 0x2023e47b8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5a034)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfadee25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d653278)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023e440879)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x110e1a432)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe05b924c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144e82502)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xee15c1b817)) (.fork (leaf 0x19a2744680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x123816)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x139e6c280)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11a804)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11de34270)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xeb5cf252)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1478de)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14620c11803)) (.fork (leaf 0x19226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1005f93f0)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcbd9031e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13466127c)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da394668c5)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1368bc)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1288a0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x149e8c516)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1338b6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12589a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13f677282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x125643484)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x12c828)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15b6af292)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf8dea25a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc2d7e23c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13c8c8)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xea1cc32863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10fe18268)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdf5b724c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x131832)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd1d9c244)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13866927e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb1d5c2b6)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11be3026e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14fe9828c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xff5f725e)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc9d8c240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13365f27c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3945a8a5)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x114e22442)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x148e8a512)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14224446889) (leaf 0x154878))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd8daa248)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13de74282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb9d6c236)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf0dda256)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1498e2)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 22 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x6704e)) (.fork (leaf 0x1021fc3783f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfbdf03de)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc658523e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f65727a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3344e88d)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12781e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x145e84506)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x11718d) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10760740c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd55a3246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xb5d64234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11fe38270)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xed5d3254)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1546a128e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15222414809)) (.fork (leaf 0x15623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xcdd94242)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13f8ce)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b235c6a8d3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x117e2826c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14c691520)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xda19426845)) (.fork (leaf 0x1a625449883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdc5b124a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x140e7a284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13b846)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf4de2258)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x15deb4294)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14b866))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11e80c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12a64d276)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b23542c855)) (.fork (leaf 0x16a2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x134838)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x12681c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14267d4f8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x150870))) (.fork (.fork (leaf 0xde14427847) (leaf 0x103e00260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd0d9a244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11ae2e26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1468dc)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2402803004003004)) (.fork (leaf 0x18624c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfedf625e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e8cc)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14227c4e89b)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x114621440)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf37c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148689510)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15a29416825)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xd7da8248)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1418d2)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb8d6a236)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122e3e272)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x157ea8290)) (leaf 0x2023e46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5d03a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfb5ef3dc)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13d84a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc4087f)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe0dba24c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x145683504)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1246)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13a66d4d8)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xb4d62234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11ee36270)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12a8a4)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15369f28e)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12222408809)) (.fork (leaf 0x11e23445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x121892)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134e6227c)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c6b8c7)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11762726c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe65c5250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14be9028a)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x20230440841)) (.fork (leaf 0x340580a012223846010) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdbdb024a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x142854)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x126645274)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xf3de0258)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14a8e4)) (leaf 0x1f63cc7587b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x4f01e)) (.fork (leaf 0xf61ac2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12e82c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12c651278)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2744a815) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x110619430)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdfdb824c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x144681286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x105603262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd259d338)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x140850)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb2d5e2ba)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x138840)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x150e9a28c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11620c05803)) (.fork (leaf 0x19224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xffdf825e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc568ab)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x115623444)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe45c1380)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14968b514)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd9dac248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13e675282)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbbd702de)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x124e42274)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15a6ad292)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x72064)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfcdf225c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc758723e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13065927a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2d44e895)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11361f26a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe25bd24e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x146685508)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a264)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb6d66234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1398c2)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee5d5254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1488e0)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xced96242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x118e2a26c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x14ce92522)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2644a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdcdb224a)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14167b4f4)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbfd782ee)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x128649276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5294)) (leaf 0x1f63ac5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023f460881)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf75e725a)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc157b2f4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x129e4c276)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10e615428)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdd5b3364)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14267d284)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344580d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1035ff3fc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x122894)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1376674cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f63cc758e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a62d26e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14685c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x610a212422843084)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc8589310)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13e84c)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c4f897)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11462126a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148689288)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xda19416825)) (.fork (leaf 0x12223c46889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x124898)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x141852)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb8569236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12263d272)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12b826)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1576a7290)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x5b036)) (.fork (leaf 0x1021f43a85d) (leaf 0x14c868))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfb5ef25c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12de54278)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x145683286)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x123896)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb4561234)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e635270)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12a824)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x18620c21803)) (.fork (leaf 0x1922a444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x130830)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x121812)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1346614c0)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3946a8c5)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x116e2626c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe5dc4250)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14585a)) (leaf 0x2023c4778b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a22c448889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13f6774ec)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x125e44274)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x12c8a8)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14a864)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x87)) (.fork (leaf 0x1f61ec3983b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf95eb25a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xc357f23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee1cc33863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b5))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110619268)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdf5b736c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1318b2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1386694d0)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb255d2b8)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe9dcc252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15069928c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xff5f73ec)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f4bc)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de39c578a7)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11562326a)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14968b288)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10ae0e264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd95ab248)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13de744e6)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba56d236)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xf15db256)) (leaf 0x1822f45a83d)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x159eac292)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 22 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 30] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfc5f13e0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc6d8623e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12fe5827a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2bc4f88f)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x12789e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x146685286)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2444788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x132834)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x139842)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeddd4254)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x148860)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xce595242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13666527e)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ba36c6a8d3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11862926c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14ce9228a)) (leaf 0x1f63dc798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14167b284)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbf57723a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13b8c6)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf55e3258)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x15deb4566)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x85)) (.fork (leaf 0xf61cc2d83b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf85e925a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11e88c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13c848)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x20238440861)) (.fork (leaf 0x1aa2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1348b8)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdedb624c)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x103e003fe)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd159b244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xb155b2b4)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b62f26e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x640a813024043084)) (.fork (leaf 0x18628c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfedf63ea)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x120890)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x132e5e27c)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d4568a5)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x114e2226a)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc024e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x148e8a288)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd85a9248)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13d673282)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb956b236)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12363f272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf05d9256)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x149862)) (leaf 0x1fa3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6604c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfbdf025c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13d8ca)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422644b889) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xe0dba372)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x145e84286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10f18d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13ae6e280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xb5563234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11f637270)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xecdd2254)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x153ea028e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1322240c809)) (.fork (leaf 0x13623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcd593242)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134e624c2)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63ac6d8cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11762744c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe65c5388)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x14c69128a)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xba15426845)) (.fork (leaf 0x16625449883) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1428d4)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126e46274)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf45e1258)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x15d6b3294)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 44 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5602c)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12e8ac)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12ce52278)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023c440871)) (.fork (leaf 0x13e2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x144e82286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd2d9e33a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1408d0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb355f2bc)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1388c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xeadce252)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12620c09803)) (.fork (leaf 0x15226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xffdf83ee)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619431843) (leaf 0x133e604be)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba354668c5)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13683c)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x128820)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x149e8c288)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12581a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13ee76282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x125643274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x15aeae292)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x79072)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfcdf23e2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc758730c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x130e5a27a)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3544e895)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x113e2026a)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe2dbe24e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x144858)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1422741081d)) (.fork (leaf 0x15e27c4788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b264)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13be70280)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12163b272)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee5d53a8)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1566a5290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xcf597242)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x136e664ca)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c728e3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13783e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2744a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10de14426)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdcdb2362)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x141e7c284)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xc05792f0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x128e4a276)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d82a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x15e6b5568)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36726c2c81b0d22361434a4e4984f609e46ce4e4784b609846d04e45990e325a6f8cdf115cd390e6f88ae49c8337c45714e3f9be22b8271ecdf115bd37166e289fc9c7737144fd4e399b8a27e271bcdc513ed38d66e289f49b87370c4f74e339b8627b2718cdc313d538be6e189e89c5b370c4f34dc19b822742715cdc1139d38a66e089cc9c4f37044e54e259b822722711cde5138138866e7896a9c3f373c4b44e1d9b9e259a70dcdcf12c938666ed89489bab375449c4e179baa24da6ebcdd71255372e6eb89289bbf246c6ef8dcb121938566ef89089c27201c3144e11900e1152707c8050225383640480909c17081c313881c9c131f1424585cc9c0f20340468e0586220372701c2811b39380629a85929bff084c1274dfd8b3214a42bb4dfb8a12142c4154df9903a18743b1874299cb33946ce4df781c220326facaf915f637ce10a88189be32b6c6d58adc9bdf274c29889d49987203406e8cc301c537b603c80769bd71cc43998d9e9bd3203c2bb88970ae9379e4a089431a6712344084dc7811e204a6e0c9c51b52271a6e1c9e30a7227926e8c9d310ca27526e6c9ff1402372609e8553101d37164f88db113e5374e25d80b31029378e4d889af10be2612698c99901a2266a6f2cde5135626644cd8dd91bca37746e789ab1a62256c4b5897d1bca373c6ed89ab1a6226b44c88993130a25e44b48de312b137664b7885b12e134c64cd899912a2213c4a94de59bca34c46e7896d1bba257c6ec894f1baa24fc6e98dc51b9237346e88dc31b82325464988ce9b83370446e4dc39b8623aa6e8cdd111e937366e689029b9337244894dc59b8a248a6e9cdd3126134c66e78ddd1bb637546eb8981130625bc4b8896b12b625744a88953129624e44958d311b96371c485890d120e23ec69988f89a63246c48a891701a634c26f2cdcf1bba376c4ca8997130a37844be896b12ba378e4a489411092250a6f0c98512de215c4b84ddf9bbe23dc6d288f89bbf371c47d4d3189da20326e7c9611b5e258a6eecddb1bb225326edcddb1bba373c6e58dc7123a247c48b890b121a241c47d8d3111f137766eb892c9bb7375449d4dd99bb2375c6e9892e9bb3375449e4dd7924a36b44934dd59266369c49a4dd39b8a373c4904dc59b9237144884dc99b9a37244804dcd9ba237344794dd19ba2374c6498c911199374e6e088da9ba3370c4744dcf9b8a372c4874dc59b92371447f4dc99b9a37244784dcd9b9a373c6488c8f1195373e6e088d89b9b370c4734dcb9b8a371c47e4dc59b9237144774dc99b92372c6478c8d1191372e6e088d69b93370c4724dc79b8a23b46e38dc9191632244624dc99b82234a6e3cdc311c137166e28dc7191a322c4634dc79b8223526e2c8e31b87202446f4dc1900a23426dfc009112a002a6dec0091126002a6ddc0091122002a6dcc009111e002a6dbc009110e002a6dac00910ea002a6d9c0051076001a6d8c0051072001a6d7c005106e001a6d6c005106a001a6d5c0011066000a6d4c0011062000a6d3c001105e000a6d2c001105a000a6d1c80b100e209a6d0c809100a20926cfc8071016208a6cec805101220826cdc00b100600226ccc7e50015365e3f1800a9b2b1f840054d938f6a002a6c8c7b30015363e389800a9b1b1c440054d8b8c82001a6c4c63f000d361e31e80069b0b18ec0034d838c72001a6c0c637000d35fe31a80069afb18340014d7b8c16000a6bcc609000535de30380029aeb15240034d738a8e001a6b8c545000d35be2a180069adb15040034d6b8a7e001a6b4c53d000d359e29d80069acb14840014d638a3e000a6b0c51d0005357e25380069abb12940034d5b8946001a6acc4a1000d355e24f80069aab12740034d538936001a6a8c499000d353e24b80069a9b12540034d4b88f2000a6a4c4770005351e23980069a8b11c40034d4388de001a6a0c46d000d34fe23580069a7b11a40034d3b88ce001a69cc465000d34de23180069a6b10e40014d33886e000a698c435000534be0038433000934b60038431000934ae003842f000934a6003842d0009349e003842b0009349600384290009348e00184270001348600184250001347e00184230001347600184210001346e001841f00013466001841d0001345e20c80089a2b105c0044d1388260022688c3fb0011343e1fc80089a1b0fdc0044d0b87660022684c3b10011341e1d780089a0b0c740044d0386360022680c21b000933fe10c800499fb085c0024cfb83ee000267cc1f5000133de0f9800899eb07c40044cf383de0022678c1ed001133be096800499db04ac0024ceb82520012674c1270009339e082800099cb040c0004ce382020002670c0ff0001337e07e800099bb03ec0004cdb81f2000266cc09b0009335e04c800499ab025c0024cd3812a0012668c0750001333e0398000999b01c40004ccb80da0012664c06b0009331e0348004998b019c0024cc380ca0012660c035000132fe0198000997b00c40004cbb805e000265cc02d000132de0158000996b00a40004cb3804e0002658c025000132be0028023000d32b60028021000d32ae002801f000d32a6002801d000d329e002801b000d32960028019000d328e00080170005328600080150005327e00080130005327600080110005326e000800f00053266000800d0005) (q (ReplayFast.packedGroup 6 0x30ca7a1c80f18620e4c6194f4198623a1c6194ea39d46316c77f8c589d4720747518c5b1e163162751cea3103d386663b8dbd18f13cfe63f8dbf1901388670f897f1c423cdc6ee895a9c3f387c79f8de71c313cfe79b89589b9b27fc6e688150ace280279ec1a110253cee40887c31e7314bc2e14f3792a2371c4a94f35935e26c428b85111b453cce6d78da09e63083c11781f89e5f32cc05c4f2d8a6a1642795c7970f153ca6340848108f53c9e29c8dc703413c964068d4f1e4712ac2568d9e9cdf39bc6cf4f2190221f142e24f1f903a1d0c45987449e3b20346a98d5d09e13c6e347881a9e3317044084f17830220a278ac58b1ad2163a789c813034e06840428da1035e06b44144f11810a3682787cb9f17423604366881a9c0709f47014f0d8352204a785c3db1dfe2072784c3c9103d3c1e40684c51e0b17ec2774f03856233f415b4f018e421c8c6cf4d6d8ae6203a6e4cdc90aae20526b3cd671ada163277fc7d11021353e40684f31a9e3bf627e8da29df70dfc1c388289df30bcc37684dc9def048c0d04ef586c20d8c6d04ef3814602946ce4ef186760ce46ce4eef8cd619b46d14eed90361a5445986969a9f20342798d4f09dd3bae72382389dd31a4440d4ee787b20ca41e74ee58e7e2072771c79b0f2e1e7c40e8203046d3b86289851510553b7e3b287610ebe1d8c6d1850d0a1e20aa76ecc130ece305276dc6c90d9e368a743c38f0f3a205a709c817103636143488e0b1c253abe1dd83b71cf93ace1388eb29d2f018c40c4ce999d23682662c7fb19893b663228d9e9d9731841f98c629d6b14dc6cf4ea398b2316c75187c7103532c62c9889b0b21331601d880f007a205c01c8cc5007e36b46588cb31b4a3ad47658ed90f363a5c7578e87102135e6396872b1b3d352632386649d07094c40c4d4b9472293a76bc4ff0a023ab276cc0e510193b2e75a803b007a00e4662803f196232cc6d28813102e203c3cd8e971d0a1bc440c8ecb1d763abc18384b11db23b5c3248d9f1a961b8a765c817101a3b2c07381eb062e0c3440a854d09723a0c2ee8d491ac235e46cf4ed99af2205a76bc525102135ee34c881a9af335e432286e29af3205c6bc8d7b0cc93b560dd88149da7139427684d89da3139427684de9d9f31146dc8c469d9b21bc0dd4ecb901a07640734ec7902a075c7394d81973e0b1c5d04eb9982630543b887731b453a3e073880c9d6b00ec407803d102e1e6c75a803b101e00f401f8dad1b4a3a5c74388109bd7368c30d86989d230c8c40e4cb584e20f22743c8170de212147434eb5996600e401e88171d6a1bc401d880f198a00fc65a8cb11d2237ac74788129afb15443c54ec396e22e1a747c8151096066c4068e8f03753b265ed8db717b93a2e6328e8a9bd700e401f803d102e00ec741880e9d3f0ccc1e14e9b91020f2a75acebb1d6a1fd474d881e9b7736ec6374e8b9b7631b26bfc7610ebe20aa75dc31310313ad601d880f007a205c3cd8eb4999312c43714ead8fb21f544154eb59d6a3ab406d8dc70076203c01e8817007e32d46598da51992154475d8d7f103e3a2c4088e850ae611fc2928e9f1bd63b246cf4ebb8076203c66485511d5a371c06d8eb51d7600f440b803f1b4a3b0c40c8e850ae63a7c18384b10c921b8c3c58d4b1af93b26323878a996f19243324cc99d6a3ab401d803d199200fc65a8cb7196232cc6d68ec9103e35fc01f803b00723ab46e380db1d6a3b0c6d28dad007a3aec75c8d550962136275cce87102135fe2fd86031ce6204a6b1c3d9079935f66be8d629d93203c7648dc701b63aec40c8d7f055a095475c83a50962360475e8ec71b4635547624ec99d1620442948e849d8b3b1427a4d81901e36042bf85871d1615ca6c0ce9d1d863602763c8171b0e362c3314d81901e16042c485729d0f11fc7434d7f9b8e3aec6bf8da3090a20426bfc8171afe36043314ebb899e134c75d8ec5913613da75fc2091d7d3b0e26684d109e93b0675e87510eda1f644154ebf8c4a207275ec75311821d5a75dc4cf09a613d274dc40b1d353ae640c839d04a93ade255847a9d6b3ab401d880f007a00e401f88170de23a5c7464eb387b20f1a758c52b1b453abe3788e971d193ab6426880c9d5716d42914ea98b36164a753c59b0b3e20aa752cc1306ca3052751cc5907ba316a750c6bf105536ee6348dbb18d53a7674e880c9d3f20342c285831d3b13bc45284f09d371ff440a4e99896a135a739c815031639f2748c6f11d2217947394e978bda204274acd5b1ade368a749c58b115a1632748c815037a37dc747c5f51d1b135c45284d49d1717b44084e899aba368a743c80f102e3a1429285291b3e368c32286110cc93a164078571115a15ba6b1cd631b3d3a0e2f28e729d0318843e0873e9cff06f440a4e5f9cbe206a73ec1b9102939ee12b88189cf3070c40a4e77878e207a73ac6150cc939ce37884b909ad39c6112821f1b39396e1168e5a9cdf14dc2c54e6d838621cc0de4e6b858a0b046d04e698bce17bc4154e67903e22f43df4e65902a10140c981490371398e1f483c29cbb1ad472e4e6185120a2c6ce4e5f9b0a1a5472ec6b91b45396e1148d9c9cb31654455858e9caf03ac0768da09cab204c1f5808b0341394e3e987c5079539461f583c29c9f187c3b187409c9b0f0c725c2850506) (ReplayFast.packedGroup 6 0x385e5e58e169d932f247648f4117a93b267648be0a0932e34823cb79208b2d9c821cb511ec32cec6facf45164d389e57b8e269c5f2bd47174e3195e638c27a3caef1c713d1671e8f451e8e2bb46fa8afc9e8f3d1c5854f459e8a2c626f8cabd1be1390e55d8e429c832ae47204db5956a38fa71ed0411c7a36d45598f61158536d66da8ad0a0832a7481fca89207b29cc81dca5d2073293481bca371c4b288c716cdcd142138d64da8f369b9b3d0c6e68e351c5a275c4d98e249b9b37345014f43933a38664b989869c37241c70d4f3f920a386a722ce451e7e386463e4f3f9e7e3212722ce451e86386463d4f439e7e320a767cecf18863d0c61c4ecf9d9e31327a4cf4918823d0c61b4f499d9e312a70ace15187e3d0c61a4e159d9e31226e5cdcb1e822f626e5cec917c9385e70b8f4117ad385e7648be29bcf379c7a08bd29bcf3b245ef4e279c4e379c6fa8b049bcf3d1c5894e279e8a2c82717ce2f1c4e37d45814e279e8e2c42717cf45163d38c67188e2f1bea2c02717cf47161d38c67a28b1c9c7338e47188df515fd38c67a38b0c9c733d1458d4df19be238e47b08aca9c7336d456c4e439c8638e47b08ac89c7336d456b4e419c8238e47b08ac69c7336d456a4e3f9c7e38e47b08ac49c7336d45694e379c6e38e471489db1c6138de6e68a069e6f3cdc71b8e2f1c4e276279bcdcd1409386e70d8f371bce385c6e58e151e9140d62998810a0671c9c29385bb1f99393640f83e71c9940c640f83eb1c993d765cf8ba11e1e3d72817c8150276388a796c5991e593cc66d58f30a05b36a4193810d020d3ca66d384ab1e513ace759881e9dbf369c04580769dc31d7c3b08ee11dbd40ae6d581fd064a07e2814cda90282048408350279b4e3ada6fecdfd101d409640f82871ca1408e4d88503135d408615d884d0569407e26c889f09bd407640885cb1142172280dc4891b5e175c36584a8a033207c1e68873078d405e1e5881ea02b0f0c40f5013879a207a808c5c71021403e2bc880ea01b0a7c40d500b9b56183a6dccdb90f6d40263a0881ca00f36cc32150059b7a1052801cdaf0951400634b881a9fff1a4c40d4e0d9b8e38327fecdab03f13fee34a881a9ff336b423a4ff79b6e1c527fac669102d3fce1a2881c9fe336a40834fef8542206a7f6cdb7063d3fae6d8854a9fd3369c03b4fe7846e205a7f2cda5006d3f8e11a88169fc336cc10e4fdf869220727eec34710393f6e1a5881c9fb336e41da4fd782ba203a7eac157101d3f4e6d6806e9fa305644074fcf82b6203a7e6cda90a453f2e0d188129f9306944094fc7834e204a7e2c25110313f0e11f88169f8308f440b4fbf8472205a7dec74310393eee3a2881c9f7315d44074fb78ade203a7dac577101d3ece2b8880e9f631d1c40e4faf8cca205a7d6c25910313eae12788189f531efc40f4fa78b8620427d2c73d10393e8e06f880c9f4303744064f9f878a207a7cec1bf10293e6e0e088149cdb39b440a4f9989ea20327cbcda708f53e5627c880c9f2713bc4064f9189ee20327c7c4f3101936fe6df841a9bb3203c2a8879b0ae93d3640e87a11dfe3b927b9c051009e205c229880e9c5338a47b989b91bc626bc4d889bb0a0620344cd899f13123d344b78dd312e137564b784c712e13dce7b98dd5133626646ec8dd513323dcc7c78f4d131625cc70d8f371bce385c6e58f491c2a241442089069bb326144c48dd91e993e3e4b780a112e13e360ec81c49f1705544074f89845e08cc6ce4f87815e02ac6ce4f858bc6122c26d4f839466168451a4e819d0220727c0c32d1b393dfe6df840108353df6071880c9ef716647004f799cb23c542ce8da29eef1b0c365882a9e933d2448c4dd59baa268a751cea318bd3dd67518c5c9ee737544d24de79bce251279bcf3712a93dc6409808d03ca3cf27b7c667102d3db61d3839910513dae61d87b118793da65a68263169d3d9e5cf86bb17413d962d7817f1b463d8e6d98da09ec32b046ef8abe9ebf2a545388a789ebb1b144154f5b8476205a7acc6ed0dd2205c11182369eaf205c11f883f04753d5635b86b31055398e731881e9ea7207410183d906893d461d1813306f53d3e2aa85591b3d377e2ff881503ba204a711c81503923b52698c815039206ec6f0c195032636726e7c4611bbb095440c4ddb903a0ca41c183449bcb369421d4e1f8ac615746cf4e219022172c45485c69b83339c67d8d9c9b8719ec33b8d9e9b8b0b0c15f88289ba32d341358b4e9e973d2c6e88dc51b8638ac4f08dc11c42387c6f28ddb1bba373c4e089af138625bc6f08d3112e226c426489429a6325244ae8d3112e225bc4d889af12a2254c06784e3101934c64b5895912d225fc4c88d31134d387e70f89791c46378c4c64e219c46378c7108991135237944e14dd19b9a282a7a5ca1f143a3d2c5068dd1141d3d2e71589dd1c6638ec6ebcdcd141138ae7158dd71baa26a47a58e211325375e4df8dd5134626644cd89bd136221844d74dd59e96263c4c68de11e9b38744ba4f4b9c3a387c4bd4e1d9c3a3d2c7a68dd51bae3d246ef4f4d9bce251a7a5cf3712ad3d267a4880d122e118448a4f49922a3a5c48b4db5959a36d45674f47960e36cc5844f45962a194c58b4f41979e3aec5e84f439e863d0440e8c330f4630c27a1c8171e863d0440e8c310f4a))) (q (ReplayFast.packedGroup 6 0x18647724e299c3638a488b8a211bde459c7a551179bae3d2a6f7d12b14193cfe5f3872f17d1386e4e98e1b13a6275479f8def10213cfe088880e9c37207481a89d4a21b443470d844f1e7d4436407910d1c36114479f510d902e3cfc0298e1aa22b445440d910d222e205a8b4cbc522822f0a8b3ce3720a5446e40a809f03be446a8b2c13b22c70e741bd50b98986117c85c51619f06283a6c5c1391b15331602a8cc51fc9457e317900aa2bb017c40c515b85de0b9a8acc213060e0aea8abc4bf0986367a6ecc80f0b3a15446ec4d8b80823f92858c81d102e368c858861d1b163fd28aac4fd0892438c8a9c89d09b1454627f85011055453e40d8e0b229b122c774514b913e35ea8a4c5ed089a3a328a3c7a3228d3a1640787a10a5e3a128a3ce8710393b4e27f85e909bd360e7b78d831f5d43b627284ed21da3b4a6b7cfa71ade40428a2c2111ff9450e3ca8816a283450437f82fb102d450637e881a9a8301147f24d459a8a350426a513f9ad6163289ec5070a0a20aa89dc1df101944e65b690fb970a2e5c87d513784ca3682884c81503ae442289ac5991b4544ce606907d21ea44c660e8c1f1d4a30146044f3796fe378e5c98ba69c6738cc6f18f36a21f07248878810a25f2d5c896cb2d168138262f68e08a25728cc0ba8a34a2532e7c1698ba0a24f011c860512588ba441a891cbf9181143f687e8fb8a24338ec7224d57946616bc51a4ea39d46115a76dcb9f1db62e826a6cd531a9a3fea6afcd5f1aae3fea6accd7b1ab23ba288fc1cd0392203c3cd8dfca23b061c0c48d9ca23720540e481311cfd446651985a71469445e5748ebf15d544565748e0b15d5444e54285d5150d44464618fa8a1f741bc84a9071177641cc70b90faa21f14bc4074d3b972e2eaa6a3cd471a761652886cae9218a2baa885c81503be44260a28e7ca20f1de43ba858ea20b076473951038a4e367a880cfb31a7e3ed287fc7910f3220aa6eccdd921fb229c6b650fba0ee2fbc87a90f997fa43de6058c1ca1eb412c7a08dbb209a38ec7458e44a1e7076440650f194c629e2877c81708923dbc8668d4521db227426e50eb88fe3e5a874cee51ae23ec2873c8151cfa21a47ce50e59f5e35047fa4deb9036397c72e84891bd5438e22484fd09b9438640e87950e2e432286fc80d09f612447cc50dd903618843e78ee8a1b70e541bd50d98df2113486a50d789fa3a5286ac48b0bda135a869c5510aca388c40750d1901a02c40ec8fa09dff1f4c77f881aa19f206c2449090a19b35146a084d8a19713ec24284daa193207485390b0a18f40541f58812a18b382c102881a9f6f1b9c37a8d7e9a8720747dd90a71a7a350c7db50c3902e0e240268fe69f973f2c4338fc8a183203c7ea88631fad42fe2208de4a17b04dc6ce50bb9b8e02347c950b9888a379285bcfbf10f23f0285ac81b09061f3c848c81b0c424242859c48709f6136a858c81d1f623eec30e90af8a5a368a6c3cfbb1b0e3b92856c6e50dde35fa855c71b0e3a367a854c6172015429e3b187651b453c364098fc710a23c327c0c32b1f0142960fd8ffc99bb337c66e9014a147207c1f590150322063c6ce50a1902e011484d509f823e3fc284ec337066a367284dc81704060e347f34eff9dfe0f7440e50998e4a1c9c6cf5097a12e1bb417d881aa12f1bcc40b4e0b9c16188c40b509597562eb46c0909397262dd45bf509190361ba4774508f8cd6098c40b4e15982e3852846cbf7180d379e5f58bc71bcd422e5d18bb4a1132dec5ca508796f62e3a81ccb5316d13d167a28b3ca0772ca459e4f4796522d0a6dacdb51e8d41065458a9e9c7f2a2c5524e3d94be29d271cca5f14f538967128a4e9b9b3734515503f942628aa7b0cdcd144941165098a24a093411c8248ba4a08f410c8238b90a087410c8228b7ca08737d48218b6a9beb37d47b08b549beb3d146fa8b3e9e8b3d1481f8e391c7a2bc27a2cf45165540fe81f8e3f20822ada81fd03d207e2a8281ed037207a2a3281bd037207629da81bd0372072298281bce25206e2942712ce2d1c4a28ea716cdcd1c5a289a6f6cda7193e39246f64dcd9c6a373450a5085993632646d2805d1ce200da841cebb0e1942066d380a300f2062403b4f658b4e05dc7b24eab8ab61c746d485370a4e3aaa75bc68908fe369c2de84931d6d41fe30284589d4720043874e198632024a7a1c3ad030938761fa807e9c6738cc70e4f379c66267c79b8f43136d38d67198e351c322682767cecf1d45413e767904ea097412c827507d9822308a83dcc0f184541e66088c20a0ef303c610507597e2300a839cbf1180141c65df8dcaa0df2e745d8506d97362ec2835cb9d175d41a65cd8baea0cf2dc45c4506596e62e1a831cb4916bd41865a58b5ea0bf2d2c5b0505d9c4e2cd26f8caab1be1416e5568df0a0b32a0454b505795062a6282aca5714d538ae52c8a6c9e973d2c5234e299e96291270ec99f1c6938ce7198e1d12ed38ce4b9898a9c8b31c47224e3b98e231d2829d053145d375e8298a2c9e97414c7a58a309c6f38dc50b5053a0a6375c71d8e331c5238ac4ef50539c6e286a828ce37143139166398e449b77319c6dd4ea398ae3a8a827cc551d453dd66298f74a09b31447ba4ecf985e3b3a825cc2d1d9d3d266158f489e8330a47a44e15984e38526e5cbcd1b95) (q (ReplayFast.packedGroup 6 0x49860298816a4bf205476a88591f35415e82b8a7114f949762028ef12029496e90f83d92031496640e87c31dc9355626c8d5509ad38c60c59178a0eb20344cc8dd51c6541c683890749b97372c83a50739b9641ca720ce411c61375e6eb8a40a4af414c52150759d7e41d292acebf17fd494e7648ba31771389e71791151c4e2cda928ce2f166546be7178b309d933b248d7524f977a385a916c0b5245949366c0881b1db616b42d48f5ca497374c259880ca493374c263880ca48f17cc40852299a4e48a2907cd21241d460e8c1881ca133426440e52338df248ca912cd21244942e62a790b8a21f07240e6910f1f69353e6938d4ea48b07240e6910f1f65434e2af90d2a18f16dc40f85b9218d358e394881f0e2e1cbc6b1881c9c9f393c40e4ded993237b28d2c64d2349451619a9144a38b0da48e251f3a3e620528c9d1931035362e0528d8aa487062405a82811dbd42de85b88169e17481c78587b91e114906699880500f940fe828903ea47f09bc15e4f7d901a02047be523d83b23f2291dcd7f1dc217a426d52398ca2193c6cf4d838f36360a91bc6210f2a3eba684cd09105148d60e58828a467122c31087cf0d353cee408848b0bda3cea918cbbb1c2d3c563d78f14a45348a440e522f80be3f92916c0b71b3948ae226844f1fcd48a6853852d20113f362938fcca34b117c8d2522788be469c85f84431fcd469e22f91a6a44b34743388633241d488e40f84071e114446888881ea443377c873521f865e0cc46ce51ffa3fe207290ec30d05cd3c966cf8ddf03b2075c22f8e1f1e2a3c9290dc0a9015a36726f3d07120e548369068de7105148667168e251a9644ac5104e8f901a3df44228e8ea42f2e9c90ad1af176e3b227e5cfcb1025484e26d889709b944d62ce9134a42326c44d780ef230e20326f3cb4d1bce2d3a907cf010c32402a906cb4f169a099c40c4de784d22062845d08b1bcd482e33e827110353b663258ed8a413207c7cf8883202d481e20587ff10293bfe77f8810a40b12f44b88e33133626648c3809f130a38d2901c80d03b23df2900c135027236728ffc52f0f2e3b928feca79151d45ee407844d22f547ee7a090f99d7e43e28fccc1d1e8145368a6881aa3ef1a0c3438d9ea28b09e40fd821f2289351e40e87c323053dbe7b78d831a8e368a8fac27107d63b9a8f9cf9b10aa39f28f8d0a70eb13b16762880ca3db17b48f651ef9b3a3bcc7f251ed8de2113426c4ef790260fc477b51eb815247828f4ca85233a2a1a8f3c80f03923f528f2c8171eb621dc7df4eeb902e0e0c77551e382f205f44145035a06a14c440751e181123fa28e2c3671b421dc48e251df85ea20a28eecbbb1816385c8edcebf17f940861099020a3b3023470551d7890e368a7d0cfa110a63e8a705c2b710f60ad2862d0c51c16205a674cfcf198e33a28eace471031474e08f8f3ca3a31d6c4558754a39f023415b51cd901e0e248e351cb8d9e429c8e4cdad059a36828e3c04d1f153bae40b82231dd547166d68da2a38718cc80551c1874620628dfc645215140d60889035103946ee8dd8cc31e0636826c4cff521ca36246d151bd831a204a8ddc80d01d6020c7be51b986fa436a8dbc81f031639428adc26d014e0c1c8ad51b5946628d40bb817f1b4146ce188808d05613bf627d8efca2733e2c6768fd49e7f203c29787971f6543d625984daa26736c46d1514b9036452c7ff4f6b8fee20528bed17d1ed644ca8bec81d1ed6303483e917d21e945a67b591691e7e2d745b78b57227143ee7b591691e7e43ea8d8cf6b21e941c68b490709bcf3cfc8b48de69c2b3dac70a4ec9a2d23b22828ce1b20a136d688a8db49c6344547184e2fa22a38ba82ed11520b9375e70d8dd69c6f386c71b4dcda21a386c6e650539c36414a821d10d222a386c8218b8e9e8b443470d91151e8940de70d910d206d411e88691151c36411a6fad10d1c3644546fa8b689ec3443470d8f60a07b443470d903d153d389670d910d1c4938b670d910d1c5938d670d910d1c6938ce70d910d1c65415671490549c5738a4715504b9ed6412a767cf6b1d9d413e7b5904e9e933dac7a44f419ed63d0283acf3f20e941ce79f90729c2f45a470b4dcba2d22f046e551af9e7e2fb275fcf3f17dd382e7058ebf103546b60918ff0998f3e2c6638fcea35705040a18d9ca35320547cd885d1cf1469e25685631bc9464640d8d9f2322185477451a5895a158c85f51a38292052c6ce51718b6e205440981d722e221747cd51a19ebe296c531519f8f1a1e4c4154d4f901a34a422e8d4ea33b17642ea8da2a3373aec383881904260ac28ccc80d06223df46fb808900ba36728cbd1751fda20a28cac80f039204ec7c551939ffe22bc7fd51918cfe1a046cf4cffa31a33fc6d0514d8dd645328c7c817008642da8c6c2c9059e20a28c5c227045636728c4c815026a388a8c3c9b10a0626ba8c2c81b16ee360479b51838e32429c7dd5099a132445c6cf5181902a05148bfc1d71f3545f676e8c1ca2f717b47d95179902a076404f8f9ca2ef443470d8e2d1f06352a8bac25d04be20a28b9c04d071a057a8b8c5b7102606340eb8e78a2df2ce440c8b5b16ba45b67b48b4122d72c8c5964d9396ae2d647b48b23207536466c88d930eb13d2e2048411103e1fcc40a51679d763eaa88bc81d0f82) (ReplayFast.packedGroup 6 0x33446ce5319a6324bd2944d2891d96419283ececb20f9375698c8dd524313b2694493191baa3b226f8d2891d9637c275fd28920ee41ec6098c1518161dbc3b58bfd10563afc70b8bbb17562e5c5c18b6f16b62d145988e2f1c862ac42f58aaea2fb3b2c8be5169a5123b2c8b45177a63237548bb50fb9d9643ea8d8cecb236140e69449038a0cf4a248334ec3a5123b0a6e6cdd51b99414e9448dd52632414c8214f459baa4c647a250379baa4c6481b5047a5124c646ea9053208d3d866ea8f60a07b375498c903c9c4b375498c8e249c5b37547164e339baa38ca6a5d3191a95415698c90549c534c647148a5714d936ee7658dba9d173b2c7455345a5122db29a1d31914a94d0698c8a52a67f4a245b7533d8df2114426b50118df24372710ce212021404e40f901310e23e7a99dc5351aea4b4299cc5350eca4b4299bc04521094a968a08fe6a03b04347f85011a022407477f92a4a66b1bac6c24d71822e3fc26b5c5351ad61d5c6b88f189ad735ac6ba8756a667205c17990c29beb4c649448dd5167237d28e3c795102e451c3cb91c7101d38fe71f8e40a663203c026932ca65f21f47f1532d901e04341c68f8a9e873d0c0c1532b821a3e2a677cd0119de3682994c30f1b7d4c9e2258da2a64b04640848ff0a647205c1c68fe29d973b2c4094e2ba63229547154f5f94fe3d7a990c4db1132137a98fc1b310253a5669e8e94a13f043484f531d903619bc3758ffaa637206c30d92e8a63329248de8a4aa34329c453e91a0a62f207c1ec82771f3d4c5640f827f26270fac96e508f969a423c5a753119b6a2cba96ec81f25ba4052983c393260d4c3e025826123c94c368ed8c0aa617207c1949309903e0fac7595307871a4c126bec79b1af94c1640e87631f61376e40e82031bb542f609f90bca60741046da4eeb902e36840248eeaa603113c029880ea103022c1399080a5ff20540ec921b21cd4bf66ce8ef31c963b7a97dc22322ea20a41ca8faca5f3421c84552f78572214415d52f59baa3e0c40791b524224862979ca8503622a1a8fec1b314b62a1c53191fca5e320540ec80b121cd4bbe0ec813b0392027c20281c4a017367c8fb900aa5db37544068999230e38b271ace351bab25bc4b88dd51ba62032940ca6514f24ab28ded1bd2502205265ac3eb1969496e1f5827124b54a660469298a5d746bc5a252e990361be42458f1aa5cf17f441552e58c8e19346cf52e39b3a4b8604582b0a5bf20743ca8fb0a5bb222478452db90363c6c45d8ffe9c6b38d47199187133542e632590b8a5b348b418392bca5af22dc3c552d58f5e1c5c3c552d3a48e176c92f5029a13a40a2968c757116a1d62967c4dd09b6484c02992471f15499e1759266a2670b343649132a367084c1f891b2a093023482452cd9c822a3c551527999c63cf2824c2b110fe0aca8c2d185242944563759114a21b04347f9511589161a6a70dc12320593b268298ec91c3644548869049177139068298e409be3414c82b8a7f1be22a4c82e8aa720c6390c76191af20d22d146f38b5b20ee2dbc93c91b09b6b414c6da52cba0a6390a82dd05320b53c368298df09e8b414c7a24df5a0a637d2743c81b0f8a3ba277bcef7030e204a899d1331b41451e8a38e87102d46768ce8f0c9f033e041c1837aa0fb301492a8c0b22fa41f45fc91b117ea4b2676e8c1ca58f20540eb8e7ca4ff0f4c1eb927ea58b011c0bf91e6a00b0f5c80252b1902a101495852c39c9639da960c80d011a480a667c2750cfa206a666cccd199e3cf295fc12506bd33466668cd10561335615d8cd505614af6176826d05cd4aee45e86e2a1f3207c3e286731f5141965968b472572417c5b79065170641a45cb8de7175641dc91890f923614ae65a3916ea56f3d9c5c552b5a33a2042959c5350b46164a958c8152302215488452af946616cc51a52ad9522296c71e52ab8ea222fc3a952a78e0e4a9a954cc1918363b745fa908ca38b304c60a8773238944de5a68b4f1ba244da953d1571b3e192c37152a5a06a3fca951d24724bd40d681a8810a543425c37490c2a3af475c40d529fa26a14bc6f44ceb902607647e48ceb1e794a769238ddf1f35475e8eb8e5ea4d7206c35a926aa537429c318875aa533076479e5297902a051c7634ddd90323eb44228ddca52b16ec2de8d9e9ddf2d347778b4ea52720641d480611f553dbe7998f6ea3bf0bf48ef50f3a1e6439a743ce87072620743cb880ea4cb499444b90b2a523023418482b0a51f207c90488111dfe0f648a6528d8a1a144c75c50539562491c5575257a4ae414c9458a28a0a7414c520528b946628d44368a20a5132d945b182750cfa206a8e2cc13238a3052943c8110f863e9a942c81d0a5e18847d2cfa5117e3b92941c7651036429c2438e5ea013207480488b11f754a062dc8810a4ff05cc0b78828a4fb378490f8ff0a4f728f47c19276a4f32e0c60e8b9718162eac91891daa4ef283c81f880f147a28fc8958a21208939fe40a80a703923b3640a8ecd1cfd49d640d86ed1ff544168828814a4e70e0486d5271974e2ea47b38b8b210d3a8635e8ea0a4df1ebc89a85510b2d498640785990a563ed274bc4611d2e2032659ccb31b3942fe6f290bf24c149b613a8679103549ae30f914aa4d3357426a526785e220a2932c48709f61372931cc191e91)))) (q (q (ReplayFast.packedGroup 6 0x3c542c88ddf1ae6431c7cd5117901a445c40e87c10916452c40b871f06d60dcc678861f22be4cd494a82ed244d33c64069117103a1f04245914b102e16f42dd91bd06d60dcc1ba83711dfa4a9492385bf1f36377c678877b213133c64068efd08be489c8d38f9522820bb421e8d4d1b45445e2de848b103a1f0438f836b06e61dfc88b9357230616fc77e92a49e4b377c4068d9f1e4a117c678534fa66620442dd85bd2471460e40e8d271a5614b48c15357903a187c9825043a4d6475a75ed3330b6e2042863d2471e31445e40e871f0efe445c70f4dbd8b4e16bc6d15333a37a0dbc1b893331dfe4822952d2a52642205a999d3330cfa36f41b8836f266619f486388109b7b36f440a5333a666122c4084d4f9dfa353c22e8cf191463e52999c81f266609fc6dec36f06e246dc409514b8df2207438b87950c42438c77290c90b7e432a756ca85151d4cce40f8e95103a0dbc1b8881526661be43108ee904ee431c4085333902a0dcc99988110dd60dcc1b5924b0bc6205c1b7837109ae4c047f382d5218d3a563f88e949da3359c78c913f9ae644fa952d01f26024c8495284da9da717c48c8c5e91055357e6c28d5f1b45463624587c50f76463437c91911a121394794518d8faa122c40b8fe7231a014c6cf8ed31e523b4487685ed0dee3f3c2d88eaca31b3f9c24587c5102e3f0c7238053048a3b4c15982d3231a3fec8a58dbd0dee35dc30c882b19e23af297ad2f5056206747f84d09a42613742288f8a9df3014c77c4d159b5214dc68a922ca4e7205c939839f1c8634227a1c815038e074c7cd4e958ff2205440f8e950316204a8e0d1c126a13a5640f8e950cfa3d0c82186490df21fe41b7837506e2204c408848b26ae410c3fc8815240a414492b93431c56207c74a867d1e8619243f687e90f121be492586e306e2204c408848b06ea0dcc1b7934f1c5e29c45d98c4f15360dac40c8b391ea249cc1cf8a21145249ec9a08a6920ae46847868aa72596389c99592470bda497c7cd8a0f101a26640e9918726921c0c5c59209050609c49478a5b1dfe0f545ba91931b0a4374906882905964d445fa9063173e3b0c8348de71d7e02f49aa8ef29d7f4b2c59c8c05130a455426e8dd523d219849408e3d16462a8c82091af1d7e39046da8b45165a40ec7a3916f20722d5c99f9087268a2e0c8458b7f172e2e4c5d58ba7246248548ed92a8a6570dcc1b7836b06e220647a8839f06ea49cc74a867d1e86410c32487890df2492c37187f9102620442458ebb1c5e207c40a9209050609c41f58eff07aa464c6c286a326564d44406925f10b202340e3882901ea0b2c9a98fa2a6af388c76a8ec7220a491c40684b10f121b8c990920904e24d4477f8d84a6ab04348ca52a998164aa29a9c24d05654cae925932109c2072405e8ef3089a4caa9a8c4e71dfa13a478a534f873a2062797cb9f05962e8269ccd3909a945ce3b5876f10553a563fc8e9510254d2e25b844109ad3a5640a836f06e246da821c7f9102a207c821818b1025410e1b89315102534563a88df31ff9453630c914c9a1b1dc46d14fe5902e01147f282471eb54d1e6c08b749e871fe440a8f43268e207a954cbfb255244c47a4904f209a36ec7459120a68f062c4094cf18ed63f7a861c0c121853d0e40b881f0ff220541b7836b06e60dd41b88f431c46439c76a8d1719e2204492381cb09164d1c68686eb1a06014c746880d220a204a954cc0518124aa27a1d24b1e861fe440a836f06d60dd41b886eb1a2a410c0e38f9b03a6204a68ac81f1a2e34548f98f9b25ba405c40892470cfa3bfc1ec848b09b6135c7108d851d2a3e9a821d043021a205c40f836f06d60dcc1b8920907a20f549a58f5b008a40c440950438dd6492c40b87f9102a0dbc1b5837306e23434821924703960724408848b09ae4c04681504386e20dac1b78d0d20861bac9258817103e1fe41b9837524be3e6c90488111dfe0f641ea848b22e6342c0b0934b1eb63d5c0258045259e3cbc409534da09a3a2a9a5ce4310314d2645b9348a087205c40f836f06d60dcc1b882e105ae3e7c7e183d107aa390c40c4f43a37a1fe440a837506e23d0c0e38f9b03a6204a7a1cf43021a46f440b881f06de0dac1b9837124120f448218f5b008a40c44094d09a4ce3f0a9a3c81521ce3b5468b8cf102a2072c9a38d039fce3d6c6818d08a6931bac3379064a68f38bc4094f43903e0dc48de836b0ff22044245881706e60dd43758f430dd6207c1b891bd06de48241ea836b1a1a1fe4408848b102e20541b9924b268e491c0e381c909ae4c047ad8e4310314d1e92586eb103e0dc48de836f24120f641b58d0d0ff2204490c848b102e0dcc1ba925f1f364d1c40f8371237a0dbc90483d506d6343440b837306ea4ccc16b8fc31fce014c86a8fcf19e6390c40c5347a2e6342c679816120863d6c7ab804b008a4b3c79788129e87388c76a92471e8646f41ba83711daa439c678881f06de48241ea836b1a1a205c72188189e873d6c0298e8d101a44144094f2f901a492c81290311b0a327c7f881171dfa3cbc2d38f43017545ce8b98fcf02be113c86a5043903e0dc48de836f24120f5472188189a1b207c1e8834d1a1a405a721c39f22e938be40f83d107c2405a70bc3d107aa20a290cceff0f9e3fca832c4b11d971c1c37152f59ffa) (q (ReplayFast.packedGroup 6 0x352c5328a789f53083c1585227902e012c1308f5a9a27023467552fb81ea20a27e0cfc1102d3ff61078ffca09b0b5c7f34fc19f86210c7e050f7a0ee476c87b91b0a68f2e045c99271268e2e9a8c0c6210f2a4602890d1211039427e0c7909ea2431f3c870508580864212999c27f05e6029c1734fa1811a3e82861c7cd0f9620aa8e0c81d0c421e543e78ee49a233d146fa90391c433da459151818a5a1d2274ad03b20713e9e30a91c29ae7187c3a44f3990221f3c79c531f950a4c7c543527ba4f60dc41ba87f11026207c92592d2a4f71fc493d4fb5a532204a915c447254b13f480f5261901e15443cb92609ef33dec6d1845d1ef1394613f8e50a01f203c2cc8529201d3cfe3108f1aa4f749ec4078f3f0bda204279fd27b101e204c3fc881f102a062c1b8836f204a154479f881d0dd60dac1b983751022122c98483eb1ca61dec7fd8d851ada37f46d18d5d09c24a9491580cb01823b326b6c80f0b3a111c6b64f3f86e20dbc409881f0ff220540c590250dd649ec407836b06e61e5c2a8881109161f3c2f6852f1e7e3c648808fb5245635cc6af828d0532404a93dc7f106de0dc4409927b0cfa46dc7d3527b86e20dd440f927b10264b4c40c8e95103a0dd41b8836f06e60dac38b8f5110221f3c245881324f6207c8c086eb0f5e1fe440a8ecd220a39cc8db9247039220346ef827121964a946c284fd1dfa429c768852d09ce3c7c3be86e2a5a712e42589105101949ee1b78371102649ec33e91b71f4d49ee40c927b1026492c40f86eb1d2a20741b7836b06e60dd41b8839f25a61fe440a818b10b2027c92f8f43248e072c408848b0f9e4a9471084d71ab634f48708d1123813e9e3fc8814a5a71fe48de8e95103a0dd41b8836f06e60dac1cf927b1026492c40f86eb102a497c7a192d325de21640e5881109161f3c95284d71a7a34448e092331aba43828e0c81700a6340a688c813103e0f8480b8d11011a3f2286bca2121ad49ee409924b103e46043758e95103a0dbc1b5837306ea0dc440683eb24f61c5c3fc8815236e062c13890171dfe1e1c37187890fd21fb43bd870326ae47044088fa7091640442f48817218635fc96790351e3d49ee1b88375102646f43fc8f43153646044069349103e0dbc1f5901504e22dd480b907520a2495c9a18e2b1716461c4cc8a712496313c3758bb31d2a2fcc40e836b06e6206459c8f5122c60e7c5108c0514523b7493d934114d2468482b905b154e4b2c713881114b6122c8088eed102e2c948618f69235e26148318b451ec23b0c5ad9333267e4a045c18aa3172e3904837912f1bce4d1483b8b7f212a2e4c91891db181630748278dbb22423a2c8268f49183230245fc9215174e2ea45cf9129222e421c15282a305960b448da903925f640ec6898db51fce40f498090d5141d4d3e69e84daa3031fc440f827f230144be59c8819102e2c947b4912ea30346041b78371102612e48db8814a303460440c52738dd6135a8c0c81306ea0dc41b7837306d63a5440e9181103e1fe440887cf0916205473f910503163b344068f43248e072c95284fb09fa438493983e104fe405286bcf61266533c672e84871dd940462459010a303460440680b1102a1fcc678827f103d46068c08cf105aa0dac86b926d269e3a5440e87c104fe1e241b9924b0f0e489c3bd87e70fd61fcc38f8fa910223cec7c580b7014e0b641b7837506e21ebc9ab88131f4e09b413e8e03248e17a488e8da91f363d0c6ef8e81073a2062740ce81206a3f3c68588191a2e377c6d487db07e63fc429c819d022e162c8c685929d0320747408f1f2132205c7f3874b1afe3ca4029858b0dee43b28c0ce95103a4d3c67890d71f1602dc3e0871f06de0dac1b9837506e2204c3f9877b04fa4d5c88e8fa7248e46027c5c7f31029435e678827f103d3e9e40887cf0916492c7108fa721ae40d42978f8b254933c66789335101a02c43f98814a66b0dbc99a80b710264cac88e8f3110314cae74a8cf1103a1c7c40887cf26561dec9ab532b90321ebc1b9836f24964d3c678932b266a02c475f8e95103a1c7c66a8d151ade3bf440880a722be0dd41b88f21248e3e6c3e7836b1e2a122c75b8f249e2b3c541f58e6699ab3a549a78cf1265635bc77e924b10224cd4053915f06ea0dc479092471f361f6c1f988191e2b02dc05a80b1014e33c4408848b269e3a541b7836b06e60dd479883071b3a3c541228da91bbe492c40e82b119aa4bd46e3903502123ca47ca8e9708be39ec84c8e4722853c5640e871f24963c5481a914b1df13c5692586eb05ae34247e14f21903a1c7c40887cf0916492c1b58373254a3bf43bd93569adf207440887cf09160dd41b887af0a6a460c2968d6f0efe3c842f18f151ae6226c2c94ebf873a2062995c3a310313be67e18f5b1df2205a99accf10fe62052678ccf110260dbc1b891b69e4b1ebc38b9339101a3bf495292471f363c9491c9224a04f124c33a9026a2bf207438b87cf09160dac1b985e30ef64a949ab8efc99e31fe440a4f8b817e3e2a8a5c7951d01431e8948da1222f2e7c1668ba0a667352c8b08dd49b272ce440c8b2f1682364a75ed0df1b453e2e05e8f8aa3932e7c5d0912923923b6a9a7d34f1d7a205405880a72666492c4088e95222e3a5440e87c10ef6460a88bc679222d3c56408852d0a6a) (ReplayFast.packedGroup 6 0x3c4640f8817102a3c4420392b92666206295ccb251536283c71b92572686296c533880f10263c4440f88150316101c978907524ee4d048d08aa7259646bc98a881d1dba2fcc4cc880d1c56415c786905d189e29c46028811171630944c291871baa4a0471e8aa31c822cb495c8b47267e417c83393469e23207c409881503160fac40b880f1e224de402681c9240e4b74142828324024cb29bcc80f1e222ecc9bc881f102620540c58a9b07d629c45928a0f1c6e495c9a18a5b14ce20443d78c25130a122c3758e3524ee4d048d08aa7259646bc90388b725ba09c4142828322be48045fa92a3103e20540c583eb25ba09c45ba8e3524ee4d045318a79101e205c1c68b25141e38dc92b8e2b2686299c82b8a9b1e1a41746028b8b10322ce48d88f69168a304c60a906316b60da43b887731d864cfc8e48f35170641a45cb9234a2f301147ad4f1197664de45928a0f1c6e495c715934314b6299c82b8a9b1e1a417440f8813102a062c5388c051022203c3d78c25103a2fcc38b8edd25ae451c78881c9240e45e483a9277268246845318aa714f24b2c8d791b09e2320749bc87af0e2e4b5c8a38edd17e62ecc5928a0f1c6e495c715934314b6299c82b8a9b1e1a417440f8813102a062c5388c051022203c61289851c6a49dc9a091a114c62a9c53c92cb235e481c8d8c81f07d6313c40b8b8b10322ce47b48b4520c62d6c99f906721f64d148978e4115462a3c5428a8722264dcc0d891c920d2379c83b91b1183a302c8ed923117562e5c5c18b7504e232d414c829722963f0402582491e214de65928a0f1c6e495c715934314b6299c82b8a9b1e1a417440f8813102a062c1f58c4f14e230144088b8b101e30942b2937904fe101c73f92dd25e2261440e8bf3101a266483a8edd230e49dc6ea9341250238f48d08aa915464b2c72091af165a4ae45a3933f20be419c9a35379901e159440f8813102a062c54d83eb14e22c9440b8a0f1c6e495c9a18a5b14ce481c3bc878326d64d048d08a63154e29e496591af26f24b741418dd3009a07249964dd3903e204c40a818b240e15943bc878314e2296c9b5934114c629e45928a9b141e38dc92b934314ce468455392cb235e4de43f688b71022309440f88150316122c37592a3130a0fac96e827116ea0a0c4078817071a2ecc5928a0f1c6e495c715934314ce415c54d8f0d20ba2e2c40c8b391ed22d148318b5b1d864cfc5c18b9720de48d48c3880d24be441497f92471ba604341988d8d24323fea9a3c817103244bc1109345170a2e5c837909520e641dc8d88c1d1816476c92793471d2a36d48208a85150e444c9b981b123923f045d382ed21254cb6996936ca46b207c40a818b07d64b741388b7514c62a6c6278a0f101e48d46ea8a85150e444c94081b123922a8c5d58e41246244bc83ecdcb20fa4d1479b9214a6f322dc40f920717662c945078e3724ae38ac9a18a5b14ce415c54d8f0d20ba204c40a818b189e30144088b8b101e309440e8bf30f9e3b749ab937923e6388c9b29205208a355c5518e41165a4ae45a3933f20be419c87d912f2689355e5388a8f255a355c8f453799dba2ecc5928a0f1c6e495c715934314ce415c54d8f0d20ba207c40988150316313c6028c25130a122c37592a321da2a8c7208b2d25722d1c99f905f20ce43ec8979344a1db29c4507880f151e4ab48898f351ba94a8e4cd8999254643b29bbcdb520824dd65428a8723d206cc0d88f62a6e72a1454381b30362391a9b8d25518154cce183822126654dbe0e381c49d47487c98b5039a46240e2841cd6f20814c660c58cb4a2bf1c5c8af92d6a46b2c945078e3724ae38ac9a18a6720ae2a6c786905d1672205c40c8f6920c63d7c55392cb235e2d145ad933f20ce313c40f8815101e375471c8a8f154639048979345170a2e5c83790952462372c83e9215268e3a546da90411c7a29bc1f5818b25ba09c4142828316ea48045bf8f4317262e9c5cf8ba12252445c79782d1236a40dc510936507560e6c91a8f9aa6bb2614507935d1a9636cc98c4e95964a205c40c8b391ed23a526abcd571a9534d63b491509b1b205c40786e309ae136c6c68d3500a634f48418ea31c2143b625890ed0dc54d3e9a784d69a070114681536d902a3bcc711536ba4ee38d490290d313094da65a09352a6cf09b46e282baa6cb059c5104e7983aa39e29b1caa7259544ce1699132a6c344e4723535f947a4d028a5d14b1fcd4d764c28a0f101e352c6ea91191e694b8e09a8e1a9c07380c971535ba392485a9accf6514694b8614292e0a6a72d5c9a252a9809a479a77cc1e51c0d452e1218fe2a3c347848b44dfb9bf6429a8a1ca8f23c14bd68228d4a9ccf334c66c8e0a9fcb205c1128fe49f5f3dcc0268fae9e4b2dfc5c94f15973e2e8486382d10596478a8f0cb41154639045964f71823e3dc27c3cf8723c13c866a58a64a2bf1cec39b8ee89adf352c71e4d159cd63c42745cb9f174244a48995039a0fa40e49a392149eeb3dd47454cd5965e2d02899c6cf226539be70f8e6e9a172d5c9a28b7e9a0f341c6858fce9d7f2d341328b4e9e63203427d8d4d1f294cae31092dea66b11742c650ed89d6136a794c819041a096c73d5099946628d48da8daf1b7946365a091689e230aec15b820d1e213a065518e409f1736847238fe09e77))) (q (q (ReplayFast.packedGroup 6 0x419c9038a7125022a8c720912f268a2e145cb906f212a48c46e5911304e20a141418b7524023d0c3f88c4f202e49c45f98e1b071a38bc1ea8d02a2271fc48db5271a25e4d145bf8b93212a48c48ed927122fa2a14543911317f206c49ad4d039c9639c46814d17a06a3eea7c5c2ff10514cde05693369e97478c6d05271a25e4d145bf9095172648c48ed917d17f248545d392712252445c74a91b521053c463fc8f10a60b3bfc1ec8ee8a54748d440e4f11901e3c449519305102a10444098f4b0fe2207a7a5c8150392029c76685650c9248d440e818b0fe24c52982c7f926094bee07992fa9eef20743ca8f76a60b3c4495187af260a1fc440f8f4b2072207440a8f8b0316204a7c5d31510254c163f8880f0aca4a8c40a8f11260a2034058881f080e44144094f7789161be440e86210f9e48cc7d8875f1dc24c8426e85e908923ddc89052899b6244da982c4b110221be48aa88150fe23d2c36c881f04fe204c1f5818b25724bc440e9121260a48cc9b5cd531d894a5e8a893209b2f3b4477e52a38ff23c445d98c05141e38dc92b934314b6299c5c58e2b101e1ebc612881515361fc43f487ed103e313c903881307d6062c95188110fe2207c90388151026062c40785651e221fa43f687790f06365c0eb91f307d64a5c924848b1f36491c99086e909ae112498292dd04e240445fa8b7505064cf45078e3724ae38ac9a18a5b14ce415c54d8f0d26d64d045318f5f154e4b2c7138c4f176630145c58c2502d2058c0b2932d101a370486585031c72206475c8a711e7a4ab404282ab054e2a8c5cf8e4124a24a24591838d0cc23f44947810f067e391c7e98f8aa54740e440e8bf525ba09c4142828316ea48047a192a3039238c471191f3014a4db440690751bbe345c0eb921f2662043493e92771c5e405c5918d070a72065c59c934107aa385c2c9858b150a298c9068f2f08ba37c46098f3306824b12951c815103e062c40783eb0f5e40e440e92dd050a0a0c9008f4304e22dd45fa8c4f153619243748bb3180a283c71b92572686296c53388111c5630944c2848b1c6a49dc9a08a6325463b1c0eb924920fa3e6c371880d248e072c38191552642135c8658819167213fc75c83ab0736430496b872f1c5e394c9478829241a36143308f2f23d243ea951ca5b1022261471a92772682298c40f83eb102a062c81c881d25ba0a14407828324021924374848b2546283c510904526ba38e471b92571c564d0c533905715363c347af8aa72596389c1388b7517ea313c5d98c05184a2ce48f08b39130a38d493b934114c6283c510904526ba38e471b92571c564d0c53390571e1a3d7c55392cb1c4e122c40f83eb2072207496e827116ea2fd462786490dd2309425886e30e0645bc96b872f1ca64a3c6c28a7121da4d4455184dd1c8219649288b4f168a418c7618f44a3c3203492f910525fe491c92483312642135c729928f0892198432c8d8523262c8c5a791e91aba46bc8318a8f1d722d1476191e09df33be440650fb964637c2860c78f218145be245878f22de4d448a887cb1b0945be245932109ba17a4860c65f10561f2c774507d902a062c97f811f26594c1640e91211aba48ca6cbca0f1c6e495c715934314b6299c82b8a9b1e1a205440f818b26d64d045318f5f154e4b2c713880f0aca3d0c1f58c4f0c921ba45d98c0510222e2c6128a211b2e07247188e2323e6203483a80a52492028c68b90450dc62ce4381930525ba487c13882831c9638bc80b8b752662043493e83d51646341c0cb8829241a46bc5388a851e5e418c5a28a79151e3b0c5ad8aa320d24cfc7208b83165a2e5c83e53059672283c71b92571c564d0c53390571e1a3d7c55392cb1c4e159432486e917662e2c612881d17e618843e78edd260a43047d88d7f0b5628d46a58e3914e2355c71e8aa31c8249445a2905f22de4cfc83390fb268a364c6da9041150a174c5434d97903e20445c58d971022122c374881f07d620540c592dd04e243745fa8b750506296c9b5934114c6203c2b286492546288450789851c6a41149ae8e391c6e495c715934314ce415c54d8f0d1ebe2a9c9658e27189e2ecc6028c25167229c49568aa31c8249445a2905f1d863d14406925f220a4bfc923924906624c8426b928f1ca61124330865923262c8c5a78d5d165a3ae48c64d9789160fac40e86210f9e40449198fb104e222146cb8ee10ebe20648ec8e0b101a371c2588ec523224c8283ecb4117562d5c918907c9e8b288450789851c6a41149ae8e3d167220643748bb3180a203c258918722aa3d145428a8723d217640d98db3211e3ae48da9169207a4c445a04f45a2de4cfc59c8819144230148208db5165e364c7a293451ba23ccc87d51918e06464281cc7950e2e4b5a7a2cc05141e203c5a08b5722d24d146098c15170a1dc41b38b9721323d12841d0831b693cce6098c151d720da41b38f329e8b3d1483790951bce40e291ac79525a943064078faf218246c43e7881ca36343047eb90351dc9457e40a91f31cda02946f0532d815202b490d810d24f94de640e83bf076e44347254fa19f42203287ad24721e93c463f88f10a68f39046ab8aa29b832614507880f101a26648c38dd4a13f04bc84f50afa15e3c7a788c7f91e21428e40f827f262a428c0c88dc0a573207c0c5840725b9) (ReplayFast.packedGroup 6 0x36f451a50298326327c814505ba0b6389a786cf0d1c4d4176786905c9b7736ec71d533fa67e419a7f2d33f17094d0e99f8b829baf375c9a15257a4ae4d0a965caa925954d0651f9340a6f30fcc409514ba2962072715c09f1c554b6611092d8a5fb447497e4ea39d46207a87cd0f9103d497692e881ea5a74924969530fa61e205a977c18b25dd32d665a881e9c6338c440a52299a5648a2907cd1d241d45c68de91709b6b491c0e7509f8662427a842c09d21094046808881a9c1f40d47074cef99b233ba99bc139266d345e70d8d1723594c5698a8db499f3487c67c4fed8d763fb2715c1c91c554ace2fb92b29f1f11747c75173a2e630526fbc05701e237da708cee11fee35fa793d2d10eb61f7c793503da07a36d283fc76b182934f679e8cd31f8d48fe3fc923e9c7f2a3c71f528194e24a02803ce5d214e401c6d14e139b6239726a7c80d1a52353a6b0c6e91b531c1c7e64cf987b239248095299a43e3e7a826c2e52099446e25a84b71b3d3fce1ec9208a007124480150338a6e40ca8a5c81f07b2404c8a58ff29eef1ae48004d4b9a9638e2951c81503b2062c873531594b640f28a5c10d1c9148fe3f8923ea1f34a5487c523fa47e452c4079315103e09fc40a84070e5e46dc409514ba47e3c4440787af22954c5640a93152546204a98ac81f102a4c549788812a62b203440f840709621fb43f4881303164c547bb8810a547207c2038649014e062c98a90d325454bc640a840725e1409e38391571f99452e408881f0dd24d244069207102a122c8a5881d10260fac0c581d925ba439c1388285249602b490f918b1f9948fe3f88811103e205c40a923f204e4ccc40c5027902e203c91f804d102a207c78887af204e203404f914b103a0e3440981d92236206291fc81f102a203c813880d247e101c40992f183164bc291fc80d103e2054788880f0f5e1bac40983eb0316076491f86330e56193c94c85390ea21ab49038cf90dc548fe40f88151026062c1f587af1e2220348a5881d0dd6122c407923f103e062c1f58271240e4b7291fd23f050636a440a880f05060a14900818b07d6205c40e838d0dd6122c68c84b51ac24bfc92f8331021a491c72992cf09ae384c69e805320fe38426d4cda905060a149008817103a0e349bc80ad1fca20626d4d2ff1b520cc48c59114a47f207c0c583eb2296207490392dc99f34924873518b9ca61a8c98e507fa0fe18aa6b0c283050a480440b881d071a4de40568fe51031445691c8d9f096e1b8a8a5c6eb0f9e1c5c40983eb03164a6429c92d12296445430c873525ae387c25a8f231f9b22dc3714f238d5a1aac9555027903e2054788880f269209fc203881307d64ae48db818b25e23c2440e8f1110260fac9a4840704fe122c3e790271e460c1c40c4f238f5e3c4438b9339101e3c8c38b8f112692205c14b829d24863f341768da91ac2462c72782e71dfa12c4383922d1d8a33e46e3923e9f9b3f3469092249e4749ac77e87071e4635948a5931c9e473c8c6908ff09e473c8c76286a9092649d496a527789263b128a5c6a50d4e4aaa7e6c8171e224d24176880f1e464b54249881904423f0438382631d8a1fb43f48efd1dc21ad4803c6310c3e401a813c7af1e221c5c99c87cf2692122c40b880f204e3f3437682ed24ea410c7f886a90d461a9435384fd25563b1429b8f229f9b122c8138fcd1a4648927e6c7171c3e3f3496a5225a47248927e6c5371f994b5670f8f231b3e117c91c92d5217e451c8a588189fe3348c91c92249bc7378c9274fcf9f9e20f47e8534596b24d12999c40726653c463fc8f109c5748047c65331901e072409a9330a227343c414511b9c0e091c1258f5a9e233c443f8881ea0eb41d471a911b130947f69008e1b26d936ce6a58db323fa46d2816c9b101e226ba788cf11102640b440a881303163c441ae835307ce204440791131c5607649038e5321ce1fc40568e4d026a3fc2715d113102a204c0c58f1106b60d741a8835307ce2a6c52d8811101e1fc49038e53236e09c4142828324023d0c7f8936d10320ea41cc83a7144238aa816c27f06a6205420387f1236d3fc67f8902d206a20743ca86210e2e3b92715ca0f1c6e495c715934314ce415c786907524ee4d045318f5f154e4b2c7138b75101a1fc43748649240e405c7298c4f13322ecc5c5880f184a26146e0848b230e12c48088e392326361459c90e30dc620745fa91e91d7638bc1ea8e17151e483479782cb1546418c1598e411d8602149289069168a379c5ad933f17062e5c5d5923123b645f45fc9215174e2e4c5bf93451b262d5c6da8b4120822cb481b8b23236a45d47f05113902a204c0c58f1106ba0f9c94c8819102a204c0c591130506203c14292011e2244bc903936d1c360d4c1f388111ca6207438b91ad206a393c5f991f320ea283c9b2904504e22dd440b8b25153638dc92b934314b6299c93b934114c63d7c55392cb235e38ac82b8f0d20ba2ecc5c58c251ed2418476187f1189e2ce45a28b5b267e2e0c5cb906f1bce29c453c934724e1444e903881510263c441a987f1236d44be5928a9b141e38dc92b934314b6299c83a92772682298c7af8aa7259646bc71590571e1a417440b8bb3102a204c0c58f1106a60f9c4088b8b101e30944c28dc125da206459c83a71ed22d148318b5b267e)) (q (ReplayFast.packedGroup 6 0x1d9c1a64de58ca237927b2ca3514662a14543931f0bb23d929c0c8170712088c9874fef903601ec7f74f3d9e7a204a9bfd3031b5b4c7c6d6537d8d8e368a9bdd21f1b3a392c7fec1fd1ff93a7e1f38e9ea40b04fc1168d409a0f43642f6848b114a341a87ec80f089a3a126d6d1e9102636b49798da0a3ff207438b91fe9cb311742ce8e58a4fb076c1cf927ca64f203c99390fc9c831dcc7204f378316204a7d3c72b1f4d35e67a78d7925ad424e1ff9060a43315443d792d69b1b062c40950fd901e154489a90fc9f4307647d0501d832640726e9d1f723853dfe18a8f7e9cff0e5c1d088289ba3207429787971b0d37c640f83d9064637c2887c797221d4c463d78f7aa5eb20549008e22a42b48546c08ba6a5ab207c96a8f08a15315447a250a3a51a45ca701c3f11c054b9e26f93211bab4c0440b4f9788fa123c7cb50d79c6a435a8bbd1771baa203a959c54d1ef64acc9735275a4ea43147f352a7901a12c43838ec49dcf3dac7735281a48e178c76a4dd79bae28cc92b8e37141e28344358a34a6b74d6c4074ddd9bba206268dcd1b102938967129280a5874b0c40f51818f9e4602691cd23254d44be194872f0f5e35f2807d00f101d470e38d91c2a1bb04ec86e52bf87524afa7a8c2231ea13dde7bb881aa06f40dc40f4e3b9a5a38ea7d3c6711f4d3a6e40f8e9b202940ae10f902aa053326c8145367902a062c7a14f8b9f164d9a672cca9194a46d2655ccaf195646d2875c68b21d5444e27f91129a13136c9238d08a1a343441188818a48739ac97b50d1a1a2205c1108818a1a343443fc881524860b8c16f82e50ca61fc437086d3103e46dc1f5818b1e164ae46728ecd248e207491a90d3225e204465ed0cb21c1339667d8cc119c943463fc881524860b6c17182df05ca203404690d1197a1fc440f91b7220a33ec67252438ff2328464f8c9905c6205488e92430fe240c2921c72f24861fc46f98da71942326417186532146207436e90a91c3e48d2921c815248634cc6508c99223a022c16d82e305be1fc440f90a307d6207436e8f0b057a488c14a9090a4f3207438c87c32191339e6739278a50f204429792950bda4a1a85dce972175435e86b92f4a3a7204c0eb91d29cf7206473d88471f593ac63cb8eb0a54f203c7a7879b254d45a6862900ca53734b469487af253546464068efd1b4612447c84f05901a117c2608f04a54f14948bd4d1b83b2447473e51e5871247927f7c2c51fdd38763cb8795101e013440b51eb80f247aa954c80f07124aa26dacdb51c3a0742675c8151bc2486c8854fa3901a0c447d151ab9b3a46ac02f816aa05708448154cfd903e09fc95c51cf9946327472583eb05614a4640680b1061209fc40981d92522473c0468cc319fa33ac6d04d198276158440a52f59442203c5068f8325e93e7e90387f11f3d3d1638b8f44a01f17b48074d1d9a3a346468d92a6a387185c8e14e158de24552846d08d1c294a069408e809d072ea490a4ddd9bba3a0c02b805d1b42082c6ce4e89a69e3a227a5c2d11e953dae2028f6aa21b443440e4df19be2207a7e2c87d1f8932de40b8621102e1e5465b5355901e0e149aa518da48e072426b50dd8aca3d163d792d6a1db205477990e7032a39b2917cd9d1ce246ac9174e6d902a0724736516f89161bac26d51e190361bac337931d0d3e3f326d4c4b11b514cae995881ca50338d48288a2926be4a029aec44d0f4215ea87dc6c7105540f6538903ca2e745cc6094fcf9f9e203a709ce13200142d640d867b216946d68da8f83101d430672391e4a0fb2054916911d258d4b161c49164a41f4b949078d9ea50b4a1440e4df187d239da683c6f9089a135293ec30b07ca3dfa8ced19d1e314d6e8808eb09e7b022c79e5271903a1e5c38b92709a073b0c8345271903a14ac3b28f1e9c8b1c6c72252858f9e4a129a3c61923fd3ce62458f389d6320748538fbb26ae3ac2942c81d0f424a1295fc3f104264afa733ce671b4141be0d69174a03f10fc80f4dfb8ebe1d846fd506187c64ca279ec81307d2049479e4f5187123d42961c3eb258541fe83f8c12a6cb0c1c173512f889213f426c50419c6a4102974c8b925d13f865ad933ea08340fc9af52a9a552203a6c9c815032a02a48734d7ba26e36bc7775179902e08948bc536990322ce47b49368a24f0fac72583cea0273bfc3e290129e2b203c8638f15224d473e13f91ce9b1337cc35282baa39f0c248e74d599ab236246bd4d4f9a4e353a7a5c2cd1e95493e5d3924ea227177c26d51bfa4a22d12944d2891ddd42ae85591bf1b3d3dde2438f76a39f0fac8e74ee58a4e3b927b8c81307d6063c7b84d059a0a444a8bed1391b41391630c91c29b7736ec7224e418a6a1d4a970c3eb25c13ab640693390e0e4b446a790df214d355e6ab8eac9e5f168c2d2882a9b830d641a99014a5ab222c7cf4ff1844248726b2ce33208948965ad9342a06f09fc81b4d219cc2398a7f4c0871fd144563e79042a2ff2054098917ea06f0f9c80a4f4b85a60b2c7a54db3964636ca680cd01041a0aca75fc2711b8a0ada847ca21141e203c9a98db3211e3afc81b506797322eaa956ca3302f628d26d9cf47268a2ce481d5037a13240dc9814d5794e2204c6ab8db3255938ee6958d2523ad4d669ac8a329cdb48047364e2798261d9c60a4dbd9466) (ReplayFast.packedGroup 6 0x405268cce3d1ade48449ac53c99dfe4f227bfc3ef1efd37266e48d19101d331e4078385198d408e406899920464a2a777ceef102e3da440c5137a26e20629f2ccf7267d490671a93b9141d412610983f1062241229dbca21276d36d69a18cf796722d02703c80d00ba381a85fc651217d38fe71f912c99af335c67b8db524814f8e6d19135088e351428b8ff8a7c3491c2f08ed4a7bf377c2fd8e7c9ceb205c76c8e751b3d4f761f5827f056d33f640f83eb19f933160a58cc4a57712c437892baa0cb1bc48324f6b83163daa945cf2122c240fa9a0c40506520dea686c81904ba0c0c7d653b583164ed26edd0350a5e20741ec8ddaa70b203c3d093849bab11446ea4e418ea639046864e359c6a4d7c9a0928b20894f6e52d8e8114e235ba795d2dd202a20743978f2aa7b33bfc3e18f08a7af4de41f4875aa39b0f841f291749ae7368c8538d72a4874d7c6f78e3299530c1c654820d248533b66b78def1c794aa69548ced23994f56699918ca0bf4c2c8d050fd8bda43f29e0c315278138160308e049feb18843748ff49fbb3f6c43c8fdc9c6738cc9af9341251635929dbd38914524d049dc8a0f1ac94ba6974881aa083203c5068f8320814ba631087cf25d2404282ad055276d3c3671c930b20ae46847864dcda71237329a1cb5d26853f965ae8fe4a67f2d7499f5251a4a2417a9e9d251168d46be8d7905ea7a346bc5a352cb95224b2a740ca911d01375e6eb8a689c53375c7145257a4ae299a985d25714d138e692b8e28a2ef45dc71c4e3da2ee38f281fd17714c938d671a903ea0a338d48284e339c6640fa69ccd2b1a714e9e9d38d9ea23b480488e4fe999323fa2980c22326014dee738937a9e733ce44084f3f9e7e206a7b5cf6b26154f3e3fc88149f2f12fc7cb53ada75a205273ace75102d3ff610f8ffc9eff078c7bf501d866240727d0cfa1101935266a488169a47377c6e380d91f2939de73b881ea00b0bdc8024fa78c8e3e9a68fcd1f1a4539163388e44a78f349c9e34f758a9a44d49c751c38c8a1a0c8e14d39a26a14a42bd53b7a0ae4eda9ddc1c927753c369b18f0ca76f4edc78651bb862246ea9c4ce3320a14abe98f8ce5255e4e2283ac7f91536417483a8e2920ae296c53350758ff641d2953cdc70a064a9a852c26f214932ee65d8d9c9a6f34dc69c50bd870a42f41bd4f63a42240b47b18f349f9f04347e74ef9901a018477c51bb9026203404681d91a2646ea846d08d1ee94f3639787291ca147d633c90249b7f0fb46df4d9b9b3635fa79fc7cf1e7d45f640781ff071245f27d9cf73009a3eca9e1d3c3103d49e640e87c30e3249e46d188b1245135562268d549ed73dac8fa526da1d23562905d20b24da207a81dd249097239f2911c81f04fe488a9a2d345167240ea9e5c1e71c993e468a98d371f2148be6ce8045245d4e6e380939a9b731d7c6dc53c98f864b5283ad2571bae38dc8288a2120ea28327c3c223028a4c0264fcca1193e3e1a93bd2771019447688e8e1b1b39454e8a984dca78f34bc95a53c5973e1b145d04fe9a23a3fa26f4c80f0f2e37a29e1c3332729388659c881920be418c71091aea77b206c9de927aa78307a46df53bf81da015c0744dff90320c1c6ff5237a46e205a9ded0c51dd14eee09d8ecca77328847c193aea76f46849b14d498f2a185c6a453b58fe2207a73bcf09111a39da8f5c1d526dd3e5e3458f96a1af435c71e4c9d87d63272726c3ab20c1334e409808519a63f2264ec2711a2932e640f8ca3066e32e2651cca3193a207c19a8e4c99733aec6ce8cbf997e32e2805c633201540160e583fd072240126f0c2711b3a37848f5505fa0be2ce45a24d8d8ff236327d4cd9d1c963ea28e7c311011a083c8e750459c6a41129d9c81b1b8640429d8c81d0c3a1d8c7d84d579aae3a026c6cd8d10294ebe514935e9f633ec440e4d139a26204a754c5f91d514eb60c5917e9aa335446ad8ec4a757074c0ed8828a7531cbc38c91b69f4b3e9440e4d83902e11346c151638446458a7f1c38b1fc54e9e316861320153eae53e8a9299a3206410983e719a23eaa70ec7951c394e963438e1e99b3206c8a7927a99a7334c66c82b69f570cdc84e8cfb197332e47d553a3946628d42d585b110554e8629a87ab0b4a165a97bc303057e4bda921c26d24854e7e375848b09c1333e40f903727320f9c40d90150dd6333c7e6539d9c8e373a6fdc81307d63ed26cdcd9b0a0a37ea987d30f1a294e6e3738fcc9d3f3a7c40f5399903e0f9c74d4f8f901a429c6fd8f8ea72f207c8db88831d354cbe40e8717214e368c30e92dea14b083c8524e519ca2207a70ece1d228e4cbc40b539180b205c40b55293903208449495385a70a203a997d32f27214e5640f83e91d353486690881e9ba7367c76c8dd2a007121c801539387ca0eac6df5391a28e38747f34fbd8f521e3496b4fb19f6222a47de538f8a5e15ea9c6c81d09f613f48a887c921c14e2e3d79338a4df14d49374cfb99f632fc6ce5389a5e63d8c8f44e758df239d28bdc7a10a5e45ea7f9cff3103d458e1c19162a137205c17c804d21353d6e1ec82711eb54c061c183a306f53d6e1f583cea2833f0c8a088171eb64c047ab84d8a70f0e0c93d837aa70b11347d9500389f61ae480152cfa59e342440b5383888248da6b8c10b1ae13d4e1ec8f530406))))) (q (q (q (ReplayFast.packedGroup 6 0x3af61e983e11ced4dbe9d5936f105145568aa8ebca7eb0f4c9fa4d49a49612bc88451f1901e3d3c8bd50fda1fa203a9f7c81d0e2e43849f791f0a70b205c407844d0bda4e146a48f4e9d3311fc74c4e8d9b461214746517ba2f6203a944d09d27294da64c2935326d24a2498a5215a1124852652cd8120cd4fe66c0906aa4db34ec927926c9fcb3f949fc8b7510362e2c7f28db519494b9640b86f90e421c8c6cf92e527054d0e4069187133226145318def268549b6839926c9d3b205490d9104a81f48347f24d359dfa1db469a4e8183fa0cac9c34d359a6a3bf2929c3051d7d414e409812503ae0fa469e4d418262088402f80b71a81411e823905316ea360492950f79682301459c881917ea207487b8ca91bef304c60a935306d237da7c3c4051f0d38ce7198a63130a29e49668e81278e503a7c3c3291f0d381e0568e069b43495c71c4fc3902e0e0c111820104b63f0a6fbc7731af53df67be8df71b4145ae2488ec4a3f3203402b80f11f453df640680ef1ef94cd62d793349fe302c47f85161944226144078a0f208a45826fac985101a26646fa5289936226bc9088511251139be74b8e6e9c033b6c9e28e0099532fd440e881b16ea45b45bf906d1726379c82b923119524c3490b907b173e2e84894904b0d9e47e46dd5417a252505a9f2cfe127ca3da48b54cf199e2368a936cc0524d9346633786eb26923f344069249254545866b791611a31488691290f6a32320346d191910922492c9108e9ca82f445c8da502da05a40f268cc9851a3235ba6fad1871be9346688c8e3d1a3234b479a541597f64d7aa09cefd24ed504676e91daa81f3cd471e540d89f64c82751c0b5016e3a8a920d0512481502e6eb91a0a5634ac43f8881e9b7f0c2c2018dbea81320540c392c6a3f71fc440f4d3186720cec6988814a563481c3fc88152562203c0e493ad102544c69868c252261498e98692629a633bcc69852b1916e481c3fc88151026075c0c591f3028e0fac958814323f6392c3f887af1e5532966528e8b21ed35ce29787971ae542a63cb90a8a6530eac99454078aa248d2a02d1772599500e1fe83d71e114ca60f093289ac319bc6b04dcd9d3e37347a0cc251e8141be0d7906ea80330747a4529987b24a627cfc3d9065e3e7a9ffc685241637c2931cbf9183a30249318dcda09e3732936d30d1dba49b28fdc8150282064c8f950959dfe4c727f2d1bf165a3f945a08de726a641dc84a91faa4db41dc8984ca997ea32a28fcd34d238a47e26e6d34d1b7537be7198def1b9932a65fc8ca8a1ef41a469d8de721ed44c68258c1d226236ea8fdd04b246247ec6dd51319e824d328fdd1fb269932a65fa881d195244c47a0934d1b763b3c83cd07b23b63a946024ec997f232a2823d04717523b22929cba724a5495692a9078a6bf495460651dba3b641e2654d1db1819415e5cc8baca0db2e5c8365059972e2eb2714ce2920b138e671c90569a7338a482b504b989e412a827cc4f209d4d36627934ca11f423c40c51699e3e45a2805d00b1b3d3dd62f08f7499bb337440f50bf896e42fa697cd2f1a7140a68148810a727079c9c9501984e240629aec5ed26b943ae25a90ea995f32bc6544cd78186335a7f4c0a91fd1458e1909162a6874d0c4065023a0462032662c23319894f061f793c09fbb3f7440e5177a07e45da7cbc5bd1f2d429610f90a4a03b04d480e516da2da206281fce35207d37366e6935ea16307ec70e50e9a1d242c2946cec320d536ce1c68db2a2d345a47dd510da21a2072851d0a30a1e4a32902c05b24093dfe1d08f7ea10728348414f01902e207485a881b0c421f3c37487951e023b9493650af903a1f3c9ab90a7215d3816702880ca49b482c808506fa0de391a84acb8b212933de84b8fcc9deb3bd495f52bd860e088495e5095a12a33dc5cb4fe5971641b48348b971b022dd46da4cf799ee3f929e2cf0f278a49329fec9b10a2e26ba926cf2f24994fee04282c51c153f4e7238fd31b4144de84f8e4aa78f2a1c9e38a84995b32bc6569136a7f334946938eeea7ef34b46978eee994b329465391369feb3fd440b52f990362ddc6c092f8a64744f493b51679b8e39ae1388e6b1c1543de9188c4f21ed36e63d3878d1b713f1640c8ebb1f8a459a84dc817009a0be4101909b10fa4c8a9fac3e1079d4fce397871f1d3540a62ea85291e31337666e9028a10735948414d4b9a964f6a9a2d34516fd490e5149242a7e3349c69590c899a729c46694eb1903a1c5c75853efa6f24f629f6d3d91f754b2e79092caa7d74d4c7f251699f623bfc8b452cb94e229e494592caa2db46fc8b652afa59a4abc9ed4db5965a36d2669cf2119a54fa67908d4a9b6b4f4c6da4e3f9ade38fa945ca5b1add4e16407852f27093b9640e87cf0cf6370c7808ee4a6bb14bc9ae510d8662443272dce5b06f5403640d820307b2403293ccd271a5634bc93c5375a05a4dd28f2d1e5102d3d8651093b71ec24a2a9a1d3b7204728844cc8985230e3d848114ff184ee0bb47f8528da51a3ae428a9172a2db48948b6934299a729e49ed4dd9889637626d9c20304814da69b48db29fa705c402c8fd2a0330f7c1e99018a7a32cb49e8530186524c02759c2b311060ae2773c27106523b9c75952919026062c406929103b20c246694f47965e3d1a9f3c67d0cf2) (q (ReplayFast.packedGroup 6 0x205490388171022207440992a3015a02a47789397103647d48084ff5902e20547fa86491e020e14194880d09621bc409d920710223fcc904881b1dfe122c4098cfd236e409414182850dc633646c28819217a3e2484f810d0f124d446844ff5902e20744088ff525d2203438384b11c2a3c0440a92071d3e09c440983eb27523c2c40e880d27164384692889b21bd3a7e1998e9f273249327fac81d1022205c40684b11c2a1bc440a8f010276481c3bd87890f0e1e143c087e90fda3fd41388e9f1b06204c75e91b707d60db4785940321c2121427d90cb259e454c92385e9206a37547cd8fbb22723f540ed8d7f103236dc38191e322ce3b126c1c81d240e204440b85ed1b0635549ae8d6927dd360e40b844d0bda360c746534ba3f23a2a7b2d3031eca4c52780c8111e024d2c40d88170de2203c2f6844d1d324e1440e88b7240e44bc7f94f01a40e3c04409929d07b232d294ed29d1e6a204c3f687e9116e205c3788815240e204440e87950e2e43749d892d321de34b492f924727161ebc6d1848526423b8496885391bf534b679a8d2d102e20748e188b70de220346d486871c3e48d294ecf3510263c0440b8d2d0de220549038811272a0cdc19a872f06464bfc40e880d0f2a36a425887071c2a482c9e490dd27624fc4870929d22a93cd64098f011a5a22dc40b86f117662ce440c8c25102a481c4088cb507d64e5c77f83d907ae0f4c397881d17e6296c3ca8f3515362c8c4c290511e02204c9038cb514b6368482e9257102e0f6440e8795102a4e5c39782711b020fac5c58d2d116e1bc45d98b39103220448249237101a26649a18b77230e12c470a8f5f26c646bc7619177196a0f6477f917f248e32f28bbd3b1215247a45079177259a2cb46da8b41211e461279acc051dba43749d893f125a63cd487790e123d24f940ec91cf011a339c97f53e5902212149038f4315362c8c4c290511b42417492b8815102e20344cc9343219645247af9247141e4d8c7cd9177235e4bac0ed92cd27c9428e60990a3067a0cfc9674cb7996e20528c2cd3b24622fcc8348de7103a46145fc935f28224b246e652378426205c40e87950de248dc310829708823b9481082bb101a3aec6644f019a5a1fb43f488b7184a2054903881110363c047fa881325ca3d844098d2d1022206c45b8f01240e0c8c64d8f211a31326e9729207102234b445b8f011026205c378881b064647d424583e91ca636148a78e63103220541098ca3050a44749008c9b25a63a7486c86e3101a3c4475d8cbf25024f7c8b78efd09ce1ebc7684f619ec24d2468c880d254607646c980ad243e462a7b0cc0515362c8c4c2905124824c2c71c905d1442204440d848b16ea205c3788bb3103220549038b8b07d64b7433e8283050a480496990d90dc6283c8228f61102e206c40890d9141e481c1f592dd050a2054141920109162a6c8c390e320464a8c27590f524bd408e5c58b23130a4144920930b1c7241745108bf516ea206c59c8819102e26648118f5f26c646bc9758ec31fca389451a8ce5195644649e28f3324413d86406899b03b2023497f925f1ec20cc49238f5f251e394c8b7934f26c6186c7fd8d5d23f246bc6de8e8b1d86334c87b518b9036122c1f5918aa5cb204c6968ff5102222dc780881b1766309440a9207102e44ac098909f1d8e4b4c86c8a5b141e4b9440a813103ae206419183a9024a0fa49c88d3d1de94b9660292e52692203497f80ad065e40c2972cb7515362c8c4c290511b42417492b8e3523424d8c8d78ec314c6481c7f283eb1a964b74976828325fd3fd640888b710361fb43f488170de21e5491b8ff5202242d422086db25ca4eca696c8171a5a203c4089207195243f440e93170c9244ba654cd2d10224d2c40d4d2d9a5a207440a8cfd102543de5ba8b391646205c5968db521ed3f965c58bf5103a2ce440c8b23102e2cb47f28ca9168237da696c815102633f440992f11332203440888170dba40443ca86f10dc21b7c87787ed0fd21b646968717167220646128a9b240e2c8c4c29051276248cc8f48b77258e2884920902321523d14a058a0f0aba29c4786936314f246bc9668ec3165a36d45a093f924da4e2ca099190a4db2e2c6578d81213249b49b48f24a58f1c5c3ca93b125e2203436e901104ee205486e87ed0fd21b843789207258e45fc16b9247219643848538da311523c2c3e48fb122d24de469984d7252e19646dc8d691b2148ce38b848b0f9e4cac91991210d8648ea910cd7b244150166a58f831eca283ca024d2da40e34b440e8323206d34b637086d91022205440c8d2d240e09dc96a83d307ae0c1c109903719460f9c19b922d21ce377c40990d103a64d94174828f1eda0af485d8dfea3231e546e985631e8934b640b86dd202134966928d2d232149b65f9926d10394d2e40785ed102e11343788e9909164d2c68f4cb7a436077c8734f01902e1bc440e881b1e02110465b4de3971636046f153e5a7ca503a78dd24b09623be273ac13b070a49ec9a04d1f9a3e205a861d0c31ff5347e4078d1f089a1e6c73a4f2189160f9c9cc918a9ec326149208f611e4248464d889af242214449ac53b38c421f3c37c848b27663c6c2938d8f24761d228c0c76523013b663788f9709f63b648a985270cae195492c538394f2355a94ed29d2195) (ReplayFast.packedGroup 6 0x394c8128ccf050a39c48a78ebb24023eb47888f431a1a385a8d9ca0f130a20540c587f11946203c8d982852402206c780881922b2482c40e87cf0dd6453c78882131f9a3f148cd92ed13323a5c8088b250e2e3b745f98bb307d2461c2458b7514b650141ab8cb9220e46b494087791e624d3c857540597162ce47808f69130a414471a930b1c722a6c592905d20c646849b192eb244a3b0c6f38815133250148968d0b1726416491891db209636ec9a6906d1d92485c7418b9f2252445c84382a7236a3a5481e8a21024a075c95f939119dd33b667e90a91039466e06a910499df33bc0d551b39e021fc4407881922b220540c58a0f236637041f4901506ae22dc54d898520a238d49859187133240fc9b18e3920b63884976881d229a206c3e787171dba2fcc59c8bb31ed2328c5c587af16ea296c908916d1d86379c8cd867b1c3e48d4592912d220e342c22e845f1726370c82c852714e248c47278ced23b647a4981904b1d2a36ec84392daa33746cc40d86eb04260fa440a818b09163c046c286e31d76466c7e292e119a2371c74b9201235a50247ca92811b2d4b6e9a68e831d9241b2883c81d1f7a3d145f987ed0fd2206c3758a0f101e122c54d881514b6484488381d722fe491c8b790b3269e454496d861f0e72467296dc81b25b648a49be510797162dd44c290511c6a4c2c71c905d230e40fc9b191af1b6a3b0c6f3881b144229c46768f651e8e4d145c990592462476c8258dbb269a41b476492171eba4f142fc9106a2b3205484982130316328c1f4827f206e488c1109159060e0cdc6878e03245a04e49b28f431f5a499a656ccad27ee4dfa6a8c811090a354478c5093874e424a69ed30314b64dd26f7ce2d1bde334c3fc8a9aa127076c8494fad90320e6412f8faca35b377c2fd90e69a4320542038813031608841f490e7016a02dc84e8d211cc6048c09a9325235a0b5469e91a91c8e054c0a88fbea2071c2c4155275880e0b8405b80b5213a405294fc80f0f2e154494f522b8bda48aa98aca2126293e5e6858f97194a49d27a4cc191e913e5e6c0928ca4eb379c93a5131a0ee44c2775cd031dd549d683b9274a2874bac9128d3b20e641dc8258dbb269a41b4986924f17261fe46858a9b22853bae6f392251dd5435e9e992251a7648c46e58cd51a162e4c90b937120f6412c86b8dba9fd34f449f58b392259435e9a68edd20d93bae83b8d3b24eb412c7afd2311b764c34713d06d269950465c9905724624c34a08904b1b764d34713906c9b7f0e9c0ed8dbea4874edc9c492429e83307c7a04f49983e3d22827cc1d209d3b3e60e8ecea0db30747a053d3965e4f4a825cc2520953f867f0906ca67f4cfc8364ec39d8641b2834cfe120d141ae99f906aa07f40fc7af5353a6a62e02688cd111031345668a88129efb3df44065193a32649d2944d289103d34c64468d3099f333e440f5299a532207a7e1cfc31dd539e673c8814a58b101496250f3897243ca7f8c4071fe13a8e42e8ea2a807500c40f4ced99da435a971c18725c5406680c881ea1d716f48754ca199423fa295dc29b24f5443640e820307b20e3488693371c9139e60e38e789bcb10f422d8de499e333c440d52c586664b128a6c81b0f9e19dc8a6521194b626145078e3514c6203c9088810a79f32ac7b15261901e204440d87cf0a5e49846af8f18a6ef17b43758d6c9ff3144c7fc4f17901e206c3cb87cf1ad94ab65198a35255a3c5a9c7c5ed271d35b640d848b1bfa35b472f522f8b9e3822a04c815240250249175163a346458a7ffc8151a8241f288ed337223943fe87f8dfca4eb49d47ff50a1a14244729fec43f21a937be6f79240a58b088c9625205815a4812816cb3922d94e3e2ce8447271d3a662f6844d0de23a62a02c9851c6a298c4cc92ed280945864cd91611442283c4078985205a4ff47b24e079c0e2032697c44d0bda1e6c2a88d2e9e033c049bb881303164f3a9bbd3770fe6207a9bbcf01102a4ddc0c58812a6ef1fc440f502d941e266c4c28a2122c240b49bb5165870a0c848b24d4b9716360469d5375930a20344cc91871c794be65c592f8a7830e7c9e04e3394e226145078e3514c629e4409880f259a355c7198e2d1a524dd2939c48b24e540b64cd880d19ca40b2908c98524213c0678087f1103d4846a0292111a954e0e53889851c6a2664976903f27053b6681f8a78a06715748194d158622344c68a52799c2a20743e190c924f23b6495d52798e061c2470a92790de220743e193b121923bf4a068f9722a617a42f884411afe40248818fb0a1e7205492584b121e544ee258913b20753c063fc8f00a207185c88150c390363d548614f018fe23c02a06c4852819439687290e89e03481c780917b06523fcc780917b0652205c40990bd101e204440a9207103643649698149029640c28bdc811102e1bc485e880f0bda204c7808815240e20748bd87a10a5e372496990d923da355440d9207272e0fac138872f1e16350a85ed2071e0242f41948ff31022481c40a8f010276204c9698817217a1924378877b21de1e043c28ff5254602b4978832924be072c923881b23ea1b8c75d918b02764b4c40d916f09164cf486c832923ea0e14378808d07d640c49478e531c3604346b8861b19b23fec7e893c11e9635747598da31be635aa85ecf011fea))) (q (ReplayFast.packedGroup 6 0x4bc45d98a710dd63c0499b8f6913362dd477690111f9a2c9435192eb1716473c7d4922524023dc477b8ec314b6497c8b08c051c66491c86b934f2696136a6e5ca9b130a283c71a90511e1a417c9b18e211a063c047b48b39164a4bac9128d3b101e203440f881325e22ecc9188dcb102a07646c98a71133638cc8968d0b1726485c92a904b1b764d348368ec926e250545f98c0521164474843821f2526458474a51c5a38a389a7a0c81d17ea41e29a3d347103933c667887f1103d34f65388a0f153634f2678ccf1102541e67649079209636ec9a6906d1e823a94602912299e3481c2588cf11036488c9a491b3102a4f3440d8cf124464d2440a92f11e3e1fc467e4f2d9e5a226c7bd4f1fa456207493887170f9e1e5c2978dd11d623c7c77e849124ca400c80d875f1d8a1bdc37d85d1220533c62589223101e46cc935c81b0cde1fc49a4881503164bc4375870724d633f440e526b90361c5c3e7938b24d633c469f8efd09263e42898c81d17e63b748984d3f90364d243d7848b102a3bf472f84db22a611746a79247087a34fc6ef91ad22fe3e6c05a8565240216446d58eb4a44746cc60288150316461c5ba881b153626148288f0117160fac91185510bda341c5929025141a41049858e3920ba45bc91190252366205425893cca2df2ecc25886eb215245bc9159265103a2fd428084ff1d724ff496e920b1f9a1c242758819167226647b4903f20c64d8c97592251d86379c83b904b1b764d34836930d246234ec78790ff1db54ff640d872927f94f360c593cd04fe0fac40d86eb2152207495c93fd8cf2206c3e285ed0aa21ebc245921327fa3a1c6c2850109fe3bf429485351bfa1e643c88ed71d821d646bb8d75252a3822812d2230bda15441f5881503161ebc40d848b0962409425892230bda154440a818b0f5e206c9e692730ada4b5a812c6eb0fd245bc939856b0ada4b5c39787291ca640946c28ffb1f9a3c6477e8d990e1213a427393a122a1488e1f588150316206c2458f01101e12c43f892230dd6453496e838d24160a0c1428fcd2402416c951932d25fe13ac66d92cea0b7203c258922310361bac40a818b0fe20fac8a692dd24162ce47e687030e123aec142828324023c0440c8f69176626148288a0f1c6a4c2c71c8b8b236630148c38b7515362664976903f26c6416c7108eeb141e26148288e352616461c4cc903f1c722a6c9b1905b101e488c40d86eb102a062c3f883eb229a4b749058e2116723c0440c8f6917662e2c8d98c0509162dd476e87cf2022361459292eb244a29c49c18ec3225a342c5c990592462372c83b904b1b764d348369371242e3a0c88b90871b5a3a549818a5b1c793bae5fa8eeb1dd245fc84f9137248e39c4908804522ba45bc859916d1e52140c75c8ec31bce41dc8258dbb269a41b498692311a7644a47458ca71fa53ba6507898520a238d49859187133240fc71c8a9b26c6416c40d86eb25ba482c7108b391f9a1c0c384880f176630142458b7514423ba43e68e530f96428c9d18e2514b645b481e8ec319aa379c7af4ee9944226148288e352616461c4cc903f1c724d8c82d881b0dd6388459c8fcd0e061c245d98c050f5e122c7808d851dd23fec8ee8b250fd219848a9935109d2139c69a8efd0f0644fc6b385351fd636543ac51dd930a414471a930b230e266481f936316ea206c97592251d86379c8ee8d2b21963b6c2f885e922e644ca7afcd0b20ee2e4c82590591ebd47768288e35261640fc9b192eb244a3ae46de90771c4a412c8968dbb1a164d345c9906d20b24772775cf01071a206c3758b8b09162dd469384fd1c2a4d3c9678b250be217a408792eb22e64724775514d9032206c91186eb101e12c41f5881503163c048a6831103b202346c99337239e3ea49008f9b248e45bc2758fcd19ce4f9a8a6d223103a453440d8bf31e0220647b48bb30fe226148288a0f1c6a4c2c71c8b8b236630148c387af16ea2a6c4cc92ed207e4d8c82d92270cf6387c81c8b25235e48446da8ec31bce50446858b392259489e507898520a238d49859187133240fc71c8a9b26c6416c976881d1dba2fcc5d98b7520222c9459c8e2125d648947618de720ee412c6dd934d20da4c3491890591726342c908912ca447203c25887f107d646cc40a818b1036122c780827f279a4bc467e9223103a3bfc40c8221060e1bac36e9011229e36147fd9227096220540c587af09fa11749a79153248e375469f8ed505ae20540c593cd1e0241347e0914707160e4486e8f431f36076c6918d0527b9489e91384fb1a9a1b647625133930a414471a930b230e266481f8e3926c6416c8d78d031bce41dc8258dbb269a41b498692311a76489459c92eaa44f20743d78da3215e429c29a91470eae489c8998d889b2b36547974ed59daa159481b51b3896246ca748c7cf1d22394a81bc815235a439c0eb858ea367206c8d99349102a40dc3f88ceca06f206c8d9848b101e1fc440d934925e20fa440a818b0f5e4f34651903719fa488c19b881d1dfe48b48d68d4f0cde1bac935931d23ae4a0c35386a50a6a1d728d9c4b107d220540c5881b09161fc48d985ed24561bac854916f24ca20741918e53204a333c6c284e909ce49bc6d151b3902a062c3f88ca307d2206c780880f1032084c84986eb23660c8c96e92e3202e) (q (ReplayFast.packedGroup 6 0x204c7d191fb27fe4bc43d7881d1b7e469432490651a4240e26dfc81d1dba2fcc7d1880f102647ec9ff92f126922ddc5d98f01102a206499b87f11ed244d45108985141e411454d90512482417c9b18f0d14e22c948d787fb1b7e301459c92eb244a3e5c8968d5714b643c26dfc81503b2062c6c99288a7ff1fc440a881323f644d49ff8dbf1f461ebc40e88b72706470c81c93a520c94ffe1ec818b0ff632d26f8c18b1e0237c49ff914525c609ec6d48e71212e42829c1d1350fe21fec7d1880f230e2a6c5079383130a4144920905f26c636fc9a48b77164a36d440e8edd17e62ecc7869251133228845388d81251a296c6f393751eca3d1c9a28ca52462476c8258dbb269a41b47648e95242936fe3f88815102633f440a8fa323f6101c89a827709621c1c8b588130316207438b8dbf1c2a1e5487093b1279249d26dfca9b130a4144920905f26c6203c8c38a0f27062c949e88f011f4620647b48813102a47ec0c584b10e0e45ac89a82ed04421fc46df8b39225a4fac40e8717271630145f986dd0da6101c786925113321ebc5108a711b0232d48358a5b211244d41e9881307d63c0440a880f200a062c14d923f1f82098412e825f04c6096c9d5900720c23c4c27e8f910a721abc35892aaa1134dd45bb8f65268a3a54652908920e6493a93ad38b1b4534862ae91f69b7f3c041108815080e09dc17690051026062c3d78dbf1a420fa493a8dc11cc64b540e982e7069e0d541e9917506024eac6e7838b1fb23efc0c0814d1da93e8e7d18d63102a44d478087f1198620627d1c7f1103d330e4068813031637ec1f58271011a07644078311239e3454025805719863e8c054921b199648046718cdb1d3606d47eb4d639ac61fc440f4ce78fe2207a6b1c7fb10260fac89a8271102a062c40c880f0fe246dc6b181d9011a339c97f4d639536261482892411e1a417c9b1880f1442283c8228a71226a09c440987f114b643c46ab9251102a062c1f592dd17e6207465a8eff1ac63c0440c8f690962461c6c08b8b13324dd47b293d320d2388454d898520a24904786905f26c6203c5108a0f208a29c489a827110261fc452d90f11aae494478088191ed22e2c6c08999230e4dd47b293d320d220540c583eb25ba2fcc40e8cb51dfe358c25890d1257a02dc05a91b50de2385487087e90fda1b6427d8485281a3b1426e85e91aa6196c3308e1125bd46d6138881307d64fec65791b51e020bb47b48a0f101e29c45928f4727d6352c8398fa91bc6342c9a98b771bea0a6c9b98fc09c432ecc6f38e210de2385487087e90fda13ec24284dd0cb6198496f923b0e064dac7fb4e21976644d413888151026062c1f592dd103a3b745f98f011ed236045c58b251e8e4fac6a5923123b6412c6dd934d20da3b2490b8b931d2a4d4a8b5c80d09f645aa88dcf472689445640d881d24e244527fec32f05063ff2678c81d0f9e3ac299fc81d0e2e42ba791cf231a314c4e40f93b526254ade83592b7267d493e92791309ca334ec91891309f53062c2038cfd1f52394280fc7170e5233f440e5287903e1f142f6881d24e237449a38efd250e12b480f5287903e122c9434d119716485c7418b9f1742445c84386c91b5a34427d4d131213a301289ad1fb240e47ec40a91350316204a89ad1351f52206c33786eb23f6204c678872f0e5a1cac88d918b1f9933c6678880d102a204c0ec913517663ea440d866f1c421fa485486eb23f63d9c2a88f830f5e122c5ba8a9b1e02261496b879b0f2220647b490d5141a41047fd8e2d1c4242a489a881b1f52204c8fd86eb0cde2074678880d102a492c05480ad1f9a487c8c54e2d9c5a26c44d7851b0a32430c3828fcd0996403c7b183eb1a254de640d848b26f21a84729931c9c5b2fd459c90511e1a418c592905f26c64bac912928d1bce20645388813133620347168cd3225a342c83392311e82485c8448e95011a381498a50d58dd643cc2b690d4a26b38847d491fb10361bac33791351ff642a440e881519fa204a89ac81519e2203405891fb2546204a7fdc81b0f8a17b42a8848b1ff6361471d8d6d226a1e643c887eb0f7a3d546a2881b09161f146c28ffb1cbe49a49174d45888e34dc6a28ff89f533ea43f8881e9f53481c7d452698bda14a42b492691b453ea66788e21101a20543f890a9103a206c409818b03b20fac96e82851f52394c90f8e0710313ea6678880d1c422054854881d0fe2204c0c581d907d602347e492dd050a482c6fd881b0dd617b42458ffb1b0a40a440c83111c0e3ea4670903b1d12484a710c80f1e02388440e8815103633c440687f1103e2064375933726f64a3c903881b0cde207c2458815259e439c6c9924b0162487c7e692090d464252967c1d910254dee0c9819526f54a3e3f8928f240e207a947c7f1103e204c1f58cf1101a20540c58d13103202340ec8b8b0622203c7808e21103a0e3440d86eb09162dd487992dd25fe482c09a8ce7021a296c92f928f259e491c8c691f9269e198479990c71b953b4e3af8ed2a5ff473c97f4e218fe2207c90387f1103e203c678880d102a204c0ec8d9303163c0440c933710360c441f5808d1c4219bc8fa8ce71f513886678880d102602343f8881f07d620641888a9b130a283c71a90511e1a417c9b1881b0916203c40a818b21e6388459c81d91b26) (ReplayFast.packedGroup 6 0x344295dc18b101e04ec20283eb20260dec8fa83cf25764ef26ebcdd71a71490e9218dd69a8f14bc3cb8551271e351a895d12b10214f6e375866f1f994fa69f493daa0b334ec82c8b9f174244a45c986cf26b238fc68552a5887a4a92889c81d0e2e1fbc40d848b0bc63e149a790cb22263bb428090af0d6e467a69bcd271a6e4f8a946cbf3251a394272fc7171cbd384e7098f7c9cbf206c3e793391cbd44ae3fc912a9cfb20540ca80a91cf9381e0ec8e06a0d32fcc6c08b8b20d2379c9f58d4b195d487e8ed8ec9243d44ae8fd9207225646a44099407103a44d43f88cc2a80f1924a0351a9a352205440991fb1f46075c89a880f0fe2407c84f87fb102a4a8c6c980ad19f1407e3fd912b203e47ec40991a9101e4bc440a818b21e646328d4d1fb240e44ac89a86f1203e20344098fa323523a6468391491a6638546d491fb0d063d3c8f683d90fe220540c58cb4a3db12c48f6881d271a40e270ac7f123f63c0417682771c2a403440e91c323e146a63f88815102647ec0c591350ff646a41ec8cb4a353203489584b11f4647ec4078813226a1fc43fd93ad248e20540c58cbd1dfe32d270ac815026212c470a818b0de2075c78082ed04ee101c8d48ec7248e3a8ca06881d197a1c5c3ca90a711523ec48b4866127a9391e4098e47023641bc7e3512b8ff6205440991fb031644d43f8912b07b232d2726d07724623932895d12b21522072657d231195d48ae9158cf0a257205440991fb031644d489587f110260f6465a512ba256266c4068f01102a44d47d1901f23f620644078813275a075c0c590e70fe2414c59c881d1dba2fcc54d898520a2283c71a8f0d164a417c9b191af14b63da43d78e331e4544ae7808815226a3e8c80f91fb1032203c40993ad03ae062c87387f120a6301454d898520a2283c71a905f26c62c9459c92eb103a3b745f98f0d235e29c452d90f11ed21c1c8958ff11b26035c68c912d259a4bcc98f9373272e37ec7b88cfb02ca3772895d01f0e0e3c0440a91351f4647ec40c880f10264eb40eb818b21ce1fc48298c05153626148288a0f1c6a417c9b18b2516724bac40e8edd17e63c348d7912b1ed24bb4669912d1a32088416e93929a334fac5d98d1916ee3e5a9c9c813272620540989367200a062c1f58cb507a645d473d82af041e474c7ff50539026062c0eb83a907d204948299145272a333419b928919f646ac022816d029e4302661d1fb102a062c1ec8cb4a7db20749eb93ec9ca3379c728501fa03e1fc440f501fa03e3e8c4099135102a062c13883eb198617b440c8f1b1df21fc43fd8f0b25ba32f29c6c7ad0f4e1fa49c64cc390260fac89a8271102a062c80f8fa303ae3c0440781310fe21fec78592dd1f3643cc9238cbd1986206265ec6f11c2a32f280fd01f0fe2207a80fc813203e44d440a818b04e20fac3f887fb25ba42a440e501fa03e1fc440f501f9f4620647808f69203e2ecc54d898520a2283c71a905f26c62054407912b164a44d477c9187266e26646f7907124623fa46a55071953626148288a0f1c6a3c34592905f26c646bc78088191ed22e2c89a8d811f46203c89588151df2461c99b89991bde4f44834901f17661fc4838827110260fac407818b21261fec96e50939e02204c1f582710316075c6578c05075204948a2909304263cf497b87fb196a337493f91aaa66f2054802881307d609c40c58131239e3dc499b8d1523b2486c97f8d9d0096098415f82c31cf20ffc650882905260a447f14ef99026203477c91cf1ee2486a657c81d17e63b748ed8e4da61a487e825906d269a4a463fd8dbaa03f407c3f8881ea03f44d413688151026407c8688f0105da2a6c4c29051141e38d47868b2520be4d8c8d78fa3101e04c48958d811716075c0c583eb080e4bc476393672522266405b80b505ba461c6f7921f27a220745f993d910323da47268caf20d24c3c69e8f4727d6352c83987f11e024014203818b05da2c9465a8fa907a6378c8ba93451f820a6c5bb530f9e024bcc9b98dad261e3f0486293069f3f09e47cf4fa39f4615443d78813226a20543f887fb116e207c0c5827107d63caa90fc18b243e3d6a68ac813031609c41f58d14a6131cbc394881f03164c227d1c7af102644d440a8f01101e3e8c8fd818b27fe20340ec92f1279e1fc43fd90f32546364c0569289231a080c1c6921f22954f3e409881527fe20340ec8fa323f6062c40787af226a3c049e78203071a1fc43fd92a31b2602b490f9289229546363f687e90ff61bc43d788151e02207438b91c320721e542b1855d0aca387c8fb925f08fe4e6c8c6923b0cc23ec28a5d14b0e2e3c041c6881503b2364c90f8cf9203a04347a953cf9536261482892411e1a417c9b18b25235e203c4098fa323f64ffc406881503b2266c78091350316283c3d7881d17e63b7438b87f10ff64a8c6c980ad25124e2c9e788191ed22ce479153cf94422614822924114e2355c66993cf1db13c8e60292eb10264bc45d98815031644b49f58f971bf62ddc29c8f22a7ff20544098fa323f6062c40791351e0220643f893ff03b24bc499b8dbf1be2192483287fb2416364c94c4df1901e3c046df838d102a3e8c40c93ff266e204c8fd92f103b21fc40c587af226a37c43fd8d93253233e490f910d203a043438b8f538a723d4c9684dbf901e)))) (q (q (ReplayFast.packedGroup 6 0x3902776d02910364f6c382866f2736122c3e787171dda397c8f086b70d424d3c76991d09cbf1ebc40d848b1cbe40a275bc811101a3adc8889029103619bc375881122563adc0a28f01080a2064980881d0f9e38ec40684b1269248ac4078d4110254446895881907463c0411190291036207c33987c50fb60514245934922221fcc394840d102646f48b8877b0f0e44246a49247016e02d47c0881d250e4d5c8c18e45101e43e41c492a525cd35068958405031635240a28f012602206c8148f511a820ce419d907d0dd6444a973c81b20523bf49734eb79d6e2074406926ba052206c40993490fe233f2973d2e724d53ade40d8811101a3adc6b9880e9d6f3c048958819081e1ebc406881120521c5c3bd87871d6e207c962933920853ade38b8f012256088c3d7838910361f3c8148eb72306459499c4eb7a052206c72287cf09163adc33990331b3e469c6ea843d24d739748c9504390361f3c81488130dd619bc258904324d613f47c25029a052339a740d12b1d023c02814d12b1e0240a43fc88151e723e1c40c4f399e721fe440a818b10253ce679c93a920521fe440a81df225605142028e7d221602b4778925f04e23c044098f7107d602347bf93f5224e3f2c1eb8cf51cb60dfc9298efaa7532074408912b20521fe440a84051e7209c440983eb27b24ea4406814522764ef429785ed0f2e32f48ff8dd11f7643143b28efd10324f2c9fd8e472196351a723cf012256088c40981d7272e500c1b68e472281396e138912b20521fe440a8145080a3c044098f7107d602347bf93f51cb639fc1cb92529e734ef4408881d0a5e17b489590290ff220540a2840510361bac2458f390f9e46f478c913b24264d3c6ad8eb0a77b4ef41f58812a40b44ac19d8339102a1014780920519d54ef681487f9102a4ef48958f011f0e20629ded12b1e024ef41118818a77b2074408912b20521fe440a84051026062c9de827127b2203c9d681cb248e075c0a292d31e0220647a893291df24fec65e8e47270247940228ef11caa022c08d8e6aa77b44ac78093bd044620629ded12b102240a43fc8815080a203c40993ad248e0514969881b09161bac9a7881d0f9e062c78083890e2e4ef419c833b196e2034859877b215d4ef640d837b23ea4ef2814d20720514aee2a887af1ba23de2814d0291e0244ac40c82232576204c1f5881103164ad440e83291dce206c3758e5323ea453c9c3814b02921fc481850298ff2205295ac813031615441f588110bda44ac3cb87170a5e4e3c95a88110aa21e5c9c788130bda122c3e78d73101a02340ec8fc92052490295ac81b04e23dac9ec8d871f76429c2428f19256a432c046923ca19720442428f190ba2203425890cb1aa21c247db4d738f9e1bac2a88797271e1c5c3d785ed1e5a12c48598d729d3b0ce419d83791d394906408852f0e2e17b424587cf1e3217646b952bba40e1fe4780912b1032088c95d881b1026203c1c48815200a490440a813b26ce062c1f5831125fe4f04046833b21b63afa920c80d25762ddc5c5881b1b0226149208a21141e4114407881114b629c48788a9b1aae414492b91a126c641549288d03102620540c5827122563dac40e93a91dba2fcc7808819258a301409d8f69230e4bc45d98de720ee405419d92ff13324dd47b293d3244a352c918930d211a413c6dd934d2802306489192171726342c59c8cd4a02b203c7808819225620549628c052576206c4098f6b103a3b745f98b77171636044c292411442283c822881114b629c48788a9b1aae414492b91a126c641549288d0325e22ecc6f39077230e09c49d4813b25a64d9c802818b04463da41f58389202a436c1bd902d073e352c6e2923123b24c344cc93751eca3b3a846cbb3103a3b745f9881325a6206c7808f691b022ddc5c58ecf967233546858b93242e448c60c94011d9e36ec84692f91d2a1e5493c52f1a25620547b5881d02764b4c9b38f01200a062c111827107d60e24978927d060e4af417680b5016e3bc492e90db27ea40cc6e28f8b1d7e45d48cb8df31b8e140c8758ec50da21b5c8a98dd51f7e469485552bb8ff2206440886eb10260fac407881503164aec138867d267e4aec1388b7504fe2ecc33e8285130a49045108a0f208a203c4088a5b14e243c454d8d5720a2495c8d0936320aa49447808819225620549628c051026101409d818b04463da424586eb07122e2c40e8bf31dba1f3c8488d85229e4ef4592837b27a236d419d83c11de23f8497f91791bce20344cc937504b64dcc83b918721324c0c59c911b20b22e4c918904724c54cfe89584051e02088c1948e751ca6453a95dc80f1022204c40a818b103244ac2028f0107121bac245822325760cec97f880d065204ec969933f130a49045108a0f208a203c4088a5b14e243c454d8d5720a2495c8d0936320aa494440988150316206489584051e020e24375848b04464aec19d92ff13324dd440691871eca4f4c7b483eb02760ce41948b3919aa4fac95b881d1dba2fcc9628c0526ce491c9408f9b245a076c5d98de720ee505c80287f11e120f4c14d829719654cfe9a790b30ef64cfa659c29922ea382c120808b1965505e5d991871dba30147808f6914e2288452d8811171626145ba8d0b1726415c918930d0fe2413c6dd934d280230648919217282e) (q (ReplayFast.packedGroup 6 0x4f7c6cd8f98a64f42e48fb90269ef33de49938ddf027647ca7bac81f03161e841f5908126324e5c138925d1e9a0de40528659248a3b326c3cdc31ab1432640f818b0f4214bc9cb93191ed61cbc19c833b1dfe43246c38ef3089616747ba87a10a5e40bc7428fb91b924f82711d2b1240e388c88c93c71b62204c8fd8bf5103a2c8c5d98a211c56481c7118813102e207495887f90f021fc43c4881f223e4ed498982850506468c76691f31de6377c29a93110b26203c2d383851f9d38ae3fc87f1103e062c1f592dd04e20a141418b751c5634bc40b4e2b901e283c0e4920126da38ac8fe8e3723e60cc44cc8c05275e495c0ed8b39241235948d08a7125960f5478a8d2aa40f481c3f8881e9c4747ec711866f1026205c374881d1af247ec711866f1026205c374881d0c921fe43f8879b1d96207c8978dd9102e3e6c8fd8e230cde1ba468e8d61097e3e9a6ecc80d2546376440e881f0316205c374866f1bd6207c0c58ff29bd737ac77f92089af3203c0e486490ff21fc47658ecd027204d440f8e4b26253e9e3cd8fa70f5e35e27cdd1fb1c4619bc40988170dd2207432487f90fe21dec88d8ecb103e4ed49dd83291bb237ac77f92089c47388c3f8881f1026062c40e87fb07d64b741388b7505060a1490587f915361fb43f48b8b102e47ec3748bf516462ecc958881916723e6c40c87f1103e204c0c5881d0ff60fac96e82830ff2205c324912f1f6a47ec40987f1103e062c40e87fb07d64b749058271102e19248978e531df93ed64068d1b1c0e3ed467090309f37203c50781c924024bd4715936d1c6e3e6c971924913320cc480e810d1ae2495c6028fcd276e48240cb819d1af6472475d8a5b234241545388a8520c6340c9b190f12286379c9758c1320fe34041a08eef1b5e33a2711c40f1026205c8fd86e9103a4ac440c87f90c921fc43c4877b22364c4c40f93b524160a144418283065239948d18e5323e635646ef90c51c463bf440b4e23901e07241c28e2326da492480e810d1ae24d547e68539033a331c7ef8f731d7634047b74efd8dd2122c258844d0bda361477e4e65901a381c04f81d91c62473c732919901864bf2695cd2b1a4e3ae4958911925d628847148a9b20ba46bc79d92cd225a36d495b8de720ee412c6dd934d20da4c349189067251632b26c6d3491019495e52d92569ddf2dd45078e371716207c591881714423bbc9128d3b24623d0490b8b931a1644b49668d8d21e248249d78eff146628d46de931b0b561b0487d4dd99bb2203a77ecefd273d47ee40d87fb0fe2204c40e881f07b24c62873c81f21ce4bd46f6827b033e4b72971d2e326d9446e3f88f6b103d32b66858cad2235346e406809f1c0e346a776d3b71442203c5068f831aca3cea765c09f24923b2c406512ba2563bb420291fa9ddb47ec8958eed1d6e3dac4094eed90263bb4895837925a6062c199872f1d6e20446f4912b1dda204c69487f91d3934a64098d291e023adc802912b1dda0ccc40e90290e5e4e2c3d7837925a6062c19d881904462034383916b214e368c9688631253614e429b93d70fb648e4814881d1dda1cbc895833325361f5c3ee880d0e0e0db419d83391e0220641118eb71022369c34392771de2140427f8045233e3ec49d890c51fce4b6467b5239a4724e9c6d28563234a117c85f8ef11c92479473b825f04ba0f4c9d58f27199a3c147394de99bd21fe474e4de99e0244ac4078ddb103a15446f48797271e1ebc3f49029101a1c1c8b5929f214e22d43ee87d727da3a9c9058277273534a68958eed06662074814872f27161ebc1bc92d30fd2062c19d83391a52353c776912b0ff23a726a7c80d1a9e1c1c77e8ddf0bf646b430085f924ee3b147cd922d248e37948148fb7219a3f3434e8e109bcb4b4479385370b0e18cc6f28d9ea53f40a48b590290e2e4a6c94f4eed9d6e204c0c587f1272d3ade8fd88131d6e3bb48958145080a204440d848b20523c040c5881926021bac885912b1e0210147a887f92409442e40787f90bda442c924866f269e4452776c81310223bb4935912b2052203c2f6855110363adc40c86eb0cde3c5c40e8329080a35b477f87c5091607640c59387031644ac194881b20522044202924923164f6a9c3d387029605249615387903640a49a492d3270e3aec9ed4d6d9022203c40d90290cde15442f6912b0ef635b2935c813102220648148eed101e17b42a8881b1d6e1bac058912b080a0c343378f17103a49ac3f483290f5e122c0ec818b270e052c0a48e6120264c746c28e3b1ada1adc35987910eee34dc72e92691e324acc99d8f9d1e023adc058912b0446487417890291022203c2f685511e2e2074186902b22c6327c0438cd7240534de40785ed091634dc9605387a2560ca4814881b1e02088c337938725a64314100934f1c26136a776ceb71032204477688191d6e20444099029103602c489584051e02088c186866f258a04ec375848b031649f49518f8d23d64a043f981cb09724d3c7c28e5f103a0ca473a8e2f237243148ba926726de4bec7f690009ddb204c814881b0cde3c0489592c502761bac11187af080a122c0ec818b25a64f6c776881d065239d47409379218a40047bb93050d3e4cb43fc92a2a65b44ac40e832902763c041c484050ff24cb490d8f9b0a72336c9238fdb269e) (ReplayFast.packedGroup 6 0x418c40793311f073bcc7a0506397ea2ecc5c58b751ed6206c40f8813031620741f591bb1672388c40c8f6915364ac49db93891e1a418c510924323424d8c8b68ec31bce4b74142920b1ffa122c3758a711f0644bc592912d1a162e4c98690571d2248c452d8d8520f2485c7419117210e36b474a91fd210544be40d8649225e34bc7298efca03b1544026838d2402043480e815f0a721ebc2d08cb0a377207c71191bb10313bb653888131442203c5068eed1aca4aba8ddc81307d6062c4068d13011a07646fd809f103a0c448dd8e8f1c0e395c1988ce119b634047578fdc9c0f203440983eb0316381c72591baa39f027c0ec91cf1cd934ee5d9906322da3b0c69d8e4c9e83207c0c583eb25ea0a1496e530d980a2fd440e8bb31726415c918930d1e8141ee05292f4a61b4c3490b907b173e2e84894904b0d9e47149484e4d9bce39327b5c81f1c4610147b5919506520ce419d881d1de64d1c17c881303164eec4078ddb06ee0de41b690d30f2e4f847d98fe7218a47fc77f9318a68f207c8ca833906763bcc194881d0e5e3dac2028e232562206c3e7881303164eec407852f1032088c2a887af06f20db49a3879723fe3b3473993e122024d6c7d990c51bbe12247ac8fe724c2031c905867b1dbe4bf48f78da51cdd3c0e7818e66a32b465440f84051026062c9cb51959036206440f8813232a10148db8283050a468c9a48d1aa6ef206c3379376a32b465440f8271080a46dc40951959c462064111881f080a206c8ca881f080a49c40a581491c9646dc4095195901e01341c4813b232a0dec81a881303160fac9048e5324f643141a1877b1f4949c6958855116ea206c71188191ed2088c5c58f6b164a41d440f840515362ecc51087af24e2388c40c82231ed6207c202838323724d041cf8813031638bc90491f307aa074c9d58e4323be0c0c7ab8fbf231e01248188d711f8633fc07b9196a4e320745f992710f2e1f3c29787171dba3e947dd8e4f218a1d843b3875f102629c40c58e6507d647cc6ef81d91cb24aec4cc8edb23d236bc9218fab26c646bc6818de716724bac9128d3b2462476c8fa8eed259a44b46858b93242e3b248278dbb269a3d248918c05073a084c3a7835f1d2604749ce51f59036122440f8405031647d4711804d07124eec95091932492357c3618fcd1e321c247344f6b903e10147b5880f02764ab419c833b1e6e4db2956ce23255a3dac40c92a9101e207c111881b200a04ec02682f9080a204c0c593671d3647346d992ef10394aa64078389009a465409d81c92552206c17c881f080a09c48f3832906720cec6988e0f1de64db48428c99198a04549dd83b9077a38647f78e0d1cd5479e111880f071204ec02691e7103e40140e482f9080a0dec86d90a520320e7c8af8cf322ea371441482410606465c07b8ccb22f93dae956881b1026388c7b5881d103e062c6ed8405272e0fac138908126321cbc19c833b24ba468c7a68ef327c219847424f6b9ed6207a842d0851bc14ab6956881d0c421f3c711911b255a4a1288dc80f009a0e248ca90350f2a3e92956c81f080a388c409818b10324ab440f84050652204c0c591f52562446c65587890f023cb41f58e531df94ab6407933102763ff49b64cab903e1014194818b101a027c882814b029240c28ddc80d013e46ec406525ba4b6207a672cce519564ab41818c9c9c47388c8e0881323021fe48e0880f240e204c3f887ed0fd2388c40b8dd725de470a6ebd2072382203c40987f90fe2420440f83eb04e249745918a9b256228840e48e3113324edc6eb905d248646849b191af14b64c641e983d703164b7471193d927e636045c58a0f1aca20343f687e9102e1e543248bb3246a4374869936723e6492405281db251248346028faf102e192491a85630aba2c8c5d986e92656370c7e6876116721c0c9d192eb27d2362a7d7cb77251a489459c92eaa30346043f8881f07d6205c40d86e9101e1e5432486211f5e1f3c3fc92070f0a4eec79f80a3014a439492e93551c95460640b881b0c421ba43e787950c9248d48c0855d0ac6361a8e1c1c9103e38c4406870703161e5432487af0e2e470c91a90dd1c3e157486991f31b4e1a1c24984bf014a377c8138ec51f264a2437285891b364b42977d2070fe24bba6c5d12d20d1497640f818b2776029492e52ef903e4bbc40687071032062c09d908107d609c49cb925d06720cec6d2823326da362c7558e971ba6124c7834f3f90361ba43e790cf091219e436a86db1e7e207c6a98d5d25de3b128c0c717230147068e08d2f102d470640c87f1103e205c3248e230f4214bc903881303161c5c8e088171c46204c38b90c92151470640d87cf0dd218848e08d59225e47d2864c7f1103e062c3f687e90ff2481c88d90c91bf2203474e9396a193207c0c585510f4214bc73290c907d6420498c939704e2497477f8f4d06720cec1bc83771d3a02948048ecd27be1d7c3b0910f248a44f47538f730cba196438191ef1fee3a5c78e4df98a5e1e84958911b240e1fc440f818b1bf21e042a887f91ef21c1c90387f1103e062c9e192b122361e042a887ed0fd21fe429790b90a6e4b44754875f0ec242b46bf8ea1227a3dd47fb50b989221c1c85c91c322ae4c9c6cf86e51b4e207c0c583eb26324e5c138925d1dfe0de474e80a52012))) (q (q (ReplayFast.packedGroup 5 0x388c7b58d8d2562204c92d881d210242a4407881924023da454d8a21103e473c4cc9243276e46849b18a0f1c6e3c346b28edd17e6062c13883eb280636045c58a7117664c648f98a5b07a6076c8788ce51aae35bc9288b39237e34ec8348b7719aa0a5c9818e0b03322a12651d081103e062c9448ca320f5496e3d79081103e0fac13882f924b64c24021881927f60894771822500860be40e4838d0272426c6d986491afa4d82771c80f1dc64862900c71705f2480485890dc9b1b207c40d8d8d1dda4d247b5930d254642a440752a395364ac4510881f239e26649db8d8d14e24a8c5078d651aae296c87852a39ed642a49864eed90262a6c958880d1336027c7769207254536366c6880f203a206c98687cf0aa21e5c9bb4d8d9036407440f81c91026481c7188d8ca03b4c347b5901d2152203a80ed01d17e62ecc5c58b7515364ac440f8f6b261a473c4cc9389276e3c34510924323424d8c9288b3922da3b0c6f38e2310323da43f687e9240e37ec409818b10361ebc76e871720724c347b587171dba40745f98bb317162dd454d92b1103e473c4cc9389276e3c34510924323424d8c9288b3922da3b0c6f38e2310323da496e9207009a07246fd881b0f9e204c0c585650ac615743bc90d323e6028c0528ddf1a16206c6e187170f5e1f3c31090b527e24cac86791b1241e4cbc3a693349a172c948968d0b1726415c9189131243e301490b8ca3213a2e7c5d0912926da345c99291caa0733d1481c8fbd164a46b48968d0b1726415c918921f242e4f148928e00a1db47cc09a90eca35b377c2fc91ad23e63d74051928d2402328c60252dd9ed642a4986501d9bf6204c71192b1240e40749988f829bf7207c9868f6b101a473c854880ea39f027c8e78818a61b206c9869349103e204c1f5930d103a062c406809f1bf6481c96e9105050a0aa41418ce119763e8280ec1c9103e0fac0c592dd1f060a14141901ca61b207440f8a711536388c9588a21261a3ff498691bb103a481c9054ffd901e283c99888191ffa3bcc8e78999276e35946ab8a5b21e13e0e40f83eb03164b741418f82a4174ac440f881307d6062c5388a9b1c464b749058f41039221545068eed14b638dc4cc93b91bf6344c88290f119c24b34725931f0086330489780cb23aa42da7a0c81f10260fac0c592dd05060a1454d92b11c6226647768f41203a3bca986d207261a072440780c9018a02fc711881f103a204c0c588191ffa418c4cc8dfb03b20234188910501d2338402e92fca61b481c98651cf90260fac0c581d9011a344c18891cf1f924efc1428f02a61b388c40f881d102620647fe8e311332) (ReplayFast.packedGroup 3 0x481c98c8f6b0fd242a4407925b1b1a204c3f691c3164a388c83a8a9b1442207c0e48e311332490c9db91a126c646bc40c8f69141e359445b933117e61c5c76e87af03162ecc2b285630aba434c3bc91f323ee028c92480a51d96377c9448c051f621a345bb8b3925d648947cb912d19a628d42be8eac9f6320343838fb120161d843af93231f1d3d167a28e1d03f643b497a81b71de6471c66f9396a5eb203402681c905f24bd403c8ded254e0332998d0a9101e4cc47cf53199b1a204c40f881d07b2481c98c4f9f903e062c9038f9f1de6439a92dcf6b1b1a204c711925b103a42a44079081240e328a840d207180a)) (q (ReplayFast.packedGroup 2 0x462499987f11f054cce8ad93330316204a999c81922b64c649998817103a192486880a721a640bc91a515b8fe2207a868c819101e4c6440990d11036456c9998817250a1fc467e515b8fe2207a868d0d122b54c663f887f92632496c40f88130316388c6c682f91ed642a440781c9240e38c440c8f452562) (ReplayFast.packedGroup 1 0x1022481c3fc912b1029481e90387f91029481e90387f922b64c640c58812a633204c98c80a721a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088008004000004080002000000000000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088008004000004080002000000000000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088008004000004080002000000000000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 157, 175, 182, 206, 219, 231, 235, 251] 0x800088008004000004080002000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
