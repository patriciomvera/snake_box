import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122814)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc0d7a2f2)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124818)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x123816)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdf5b724c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61cc3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd55a3246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1161ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc658523e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043c861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x10415f) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdc5b124a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe6dc6250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 15 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1de2c45788f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba24c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227448821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x121892)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5250)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd259d338)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xe45c1380)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2e45b837) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4346)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x10915f) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xdcdb224a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe75c7250)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122894)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc157b2f4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x124898)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be35c678c7)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x123896)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x121812)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xca58d240)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de3ac678cb)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe45c124e)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61cc3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x87)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb6565234)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10615f) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1111a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10a16f) (leaf 0xdc5b1360)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xce595242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x101177) (leaf 0xe6dc638a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x105147) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6604c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f891) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x85)) (.fork (leaf 0x1622bc4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba372)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1121ab) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5388)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb355f2bc)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19226444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdfdb836e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x128820)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc05792f0)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xdcdb2362)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622b44682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xe75c738c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c50e507f9a3e40bc690507d9826165c60a507b82fa288283cca250426085451085af0d7941de039806ca0eb22e445d9022a0e727ec49b4edf944e09e476f8280a0e3287c3078aaf0c1941be4b188f0a0db2e045c1904b8982288a822cc05205a301a823cc23184a415682a85b1145941565108119144a16cc5165051982629cc60a504d987e3104824c13f0296287c2ed8a20a0af30c481a8c32a0d32fc45f78a6d1789418e5ec80d917b541ae8358beb17b22f6c82e906b20c2414c5f5906317362eac5de906b20a6417c5f5906317da2f445e98bc517722ea48348b98a0bb2ebc5348bb0a0c72f6c5ec8b9114be2e4a835d06b20c6414c5d69061173e41745c7905916fe415c824904d20a2415482390451d663ac45875045a08a2c72823d0471655415682a8b34a0a341445a1504da09a2d4a824d04916c5415e82b8b70a0c7414c830905f20b2416c5e08bc3175e2ec45d58b9b173a2e445c98b8b16f22dac831904f20962d2c5a68b4716763e0459c506396b62d545ab80dd20c541ae829906120be2f545eb8bc520ce2ef45d58b9d20d32e245c08a5b1705419e5e28baf14c62ec2832d065166e40a459c5065a0962cea831c53d1439414e5d090331745418682f905d1719417e82f906120a6413c8258b5d16be2d5c5a58b4d168e2cec7bf8b38a0c3416c5b6505fa0b22dea82ed05d20b6415c5b7505da0b22df282dcb6520622d9a82ccb7320562dd282bd04920a62d82824d04d20922d42826d051209a2d02828d05520a22cca82ad05520ae3ac47578b0ca0af411458d5055a08e2ca2829d049209e2d3a824d04d20922cfa826d051209a2cc2828d05120a63abc7568b0aa0a7411458c5051a08e2c9a827d04920962cf2824d04d20922cba826d04d209e3ab47558b08a09f411458b504da08e2c92825d049165a412c8268ea91d4e2c12826d0451625412e8238b20a09341248258eab1d522c1a825d04516294126591904794322c7a822ca151621410e0048aad001541060048aab001540fe0048aa9001540f60048aa7001540ee0048aa1001540e60048a8b001540de0028a49000d40d60028a47000d40ce0028a45000d40c60028a43000d40be0008a41000540b60008a3f000540ae0008a3d000540a60008a3b0005409e50d8a171469409650c8a151465408e50b8a1b1461408650a8a19145d407e508800aa03b2834005501b9416002a80cc9e90015405e4f3800aa02b2794005501393c6002a808c97b0015403e4bc800aa01b25dc005500b92ea002a804c8990015401e44b800aa00b1e4c00350038f22001a800c78f000d3ffe3c680069ffb1e2c0034ffb8f12001a7fcc787000d3fde3c280069feb1e0c0034ff38f02001a7f8c75500053fbe3a980029fdb1d440014feb8e9e000a7f4c74b00153f9e3a4800a9fcb1d1c0054fe38e8a002a7f0c74300153f7e2e780069fbb17340034fdb8b96001a7ecc5c9000d3f5e2e380069fab17140034fd38b86001a7e8c5c1000d3f3e2df80069f9b16f40034fcb8b06000a7e4c58100053f1e2bf80029f8b15f40014fc38af6000a7e0c4eb000d3efe27480069f7b139c0034fbb89ca001a7dcc4e3000d3ede27080069f6b137c0034fb389ba001a7d8c4db000d3ebe26c80069f5b12b40014fab8956000a7d4c4a900053e9e25380029f4b12940014fa38942001a7d0c49f000d3e7e24e80069f3b126c0034f9b8932001a7ccc497000d3e5e24a80069f2b124c0034f938922001a7c8c48f000d3e3e23180029f1b11840014f8b88be000a7c4c45d00053e1e22d80029f0b11640014f8388ae000a7c0c45500053dfe22980029efb001c22880049ef7001c22780049ef3001c22680049eef001c22580049eeb001c22480049ee7001c22380049ee3000c22280009edf000c22180009edb000c22080009ed7000c21f80009ed3000c21e80009ecf000c21d80009ecb002421c800a9ec710d40044f61886600227afc42f00113d7621680089eb710ac0044f59881200227abc40700113d5620280089ea7100c0044f51880200227a7c3ff00113d361e180089e970f040044f49877e00227a3c3bd00113d161a380089e870d140044f418686002279fc34100113cf612880049e77093c0024f39849a001279bc24b00093cd612480049e67089c0004f31844a0002797c22300013cb611080009e5708740044f2984360022793c21900113c9609580049e4704a40024f21824e001278fc12500093c7609180049e3704840024f19823e001278bc11d00093c5608d80049e2704140004f1182060002787c10100013c3607f80009e1703f40004f0981f60002783c0f900013c1607b80009e0703d40004f018136001277fc09900093bf604b80049df702540024ef98126001277bc09100093bd604780049de702340024ef180d60002777c06900013bb603380009dd701940004ee980c60002773c06100013b9602f80009dc701740024ee180b6001276fc05900093b7602b80049db701540024ed980a6001276bc05100093b5601580009da700a40004ed1804e0002767c02500013b360028023000d3b2e0028021000d3b26002801f000d3b1e002801d000d3b16002801b000d3b0e0028019000d3b06000801700053afe000801500053af6000801300053aee000801100053ae6000800f00053ade000800d0005) (ReplayFast.packedGroup 6 0x2b8446b526f943a3ed47df8550a4db1fe4514526b8d1a288a7e7ca2124263f3c315526985660ac481252679992332c3708a22a13b2884909862b20aa3f3c84e5265932a2bcc4ce526383762892930c9cf115e265292fc8a71152408a92ec60b143d496e18d8a26a4b328847e68fd50c51495e4e08a22a4ab28742a9922d24a7157c813525181760cbc182524d944e0a0476f8a2b06ce0d7c79d924ca49f26b444f899ea49b3c84812524b8176107c18252499e6a4092923c38b072628da922c77d104d490e18d831d0a5549068749025006e035291fc1a102a2107c10681e2a47b1e643cf9022a477028c50e52398912013c5105237814e02ac810523586aa0d4c8105233871a0e5451b5231911e2872917ca290ffe2b84400522d943a154c7d8854ea457435413d522983ca07bc5448700a44f1fec514522587d20d241ef522391a228aa89fc827227e2072910c94b129e28ac11d8278a43f15c42b98a38a43b23ec47b88f511f2409c2b5856d1471486e71988fd1c6948664228849204d485e3228a38a42b0e8c51352138c4e2882908c213025e444a907c60102e229e40b5520d944a0f741e981b2a41733240e48ccaa41315dc2bc8a38a40f19543288a38a40b194c32c8a38a26f1fa489b5203939e28b2900c907120228e28ffc5ab2045460673a8e77230226cc51451fd8c5e2ac431651fb908220ec81351f994ea060a8fbc8ff120a28e28fac9cf1f6a209a8f9d155132947c645988b1204547be25d8a28a3db31ec64851eb8ac2158c8d551e9956615628f3c9cf0fc247963bd91e3904e2afc41051e181ce28728efc803145147764138ac11049476e5128733099a19e48b651d986da28da8ebc8eb15ca23ba8abcfc522ad475650e821301d1474e2d588e6a3a3398481e8e62a39f27d450951cd950607928e5ca1d041a03a289fcfb5227d4726105915aa38f38cc71a890b121a409a8c7c77d139e463a8e2c0e91439470e4409110a383287452e80e2a37f266456f899ea37b0c1454e8300a377176449e512fa25e135450e51b99b5a36fa8dbce03207638128d8ce81236146d650e821301c546ce3628a24a2f345e474551b1a2f23a228c5d18b145146be47b88f5147146b62e985ab224546ae4e589c5147146a6399872d0e7a456c51251a791da28b28d2c5551562155a8cfca250362467c511519d943e1c248ce51a3945a22bc8d0c9d10b4e239a8cfc6cb0d8946762f19198a33727d44e587311425466650f860b1faa18228bec9cf22f9465e4499195890a45a28b6d16d1449464e27784aea3231644813518fa2aa20728c6c6690b09462e16b8a9105b1450e7dd9142a31318dc317518794420ecc8865185927a2c0c49d51838c6e18ec51c51819cea0fc473b517f8f6a2ad43d9517d8efa20728bdc83d147145e6742903f1d0d45de2d788e6a2eb2a7c18451738e6645b28b8c7e320e945a68b48a1ca2df19f433d9022a2db27442d786baa2ab1f8c8aa516b93e6284a8b4c54f158615428b3cfc1204d459633c86772045458e3bb9022a2c327fc45789409f573eac811515f945a22bc847515d90fa20928adc1a503c545662ec8942a2af3f0c30451558fc2408a8a9c187144145467de8fd7204d453e811877911cd45362928ac30a45452e7df9026a293287c3048ad50c0d451e3bb87aaa28b0d8c5488364a2873ff48135141904a2bdc40f513fa00a409a89eccc90382332a87ad0f5145144ee5169107211d44e63f4867909f612ba89bc7e7204544d620f896522671094457893ea26340fc205512f8116135c512512d842607b2895c25904a64082894c079098628a2878c26521e1449e40e8ff71045449651289d30d75448e816866f0b161612890c66f223f26c44cb511d944a04540dd511b8c9619448795119944216ac3135117a05a162c2ef8584a22b1dec40e511383da2a140f35111904a2b9c411510f939e1f2440e510d83022882885c9b1136a0b4a884c99d15f22662883c8b5116e408a882c41b035a05440f151038f42258c3d551018576273c40e50ff90ea21fc51c50fd87ee277c51250f3905a43ca87dc31b060643e616082c3204143de51689c90eea241447450f5a1c21ffc879c831204d43c612e9020a1df01d434750ed8b5622dc2c250eb944218c4568862aa1d303b40779024a1cf1d8447c88d2a1cb1f1c3e59022a1c70cd44168826a1c328a43fd8ffd0ffd437e1f5868ea1bb436486dc2b9056a408286cc25f2115435e15f82bd2041435615382ad2049434e8158a1d00da01c48128ed91dc203a2868cea51d6941fe83f8d2aa19f41fc69450cda0fe349a865d07f1a49432683f8d22a0af415c61e50c7a0ae30ea862d0571871430e82b8c36a183415c61a5047a08e30ba85fd047185942f68238c2aa177411c61450b9a08e309a822d045182142de8228c0ea16b411460650b3a08a302a858d045181142be8358c00a15b414c5d550aba0a62ea2854d053174d429e8298ba4a14b417c5c45059a0b22de2851d05916ed416e82d8b6aa09f416c5b4506596b641948278b4ca14341945a4509f942e1d9284eca1b0b69426e50b859aa133286c24550979432091284aca1500f9424e11f8763145542464d884bf0d31423e51689cf211b1df4473508b86260c0a844c5a50c5d421e31a858f0c1d42162b385691471420e7889020a103)) (q (ReplayFast.packedGroup 6 0x28aa8d6c8b723594f863158a20a7bf1b0c51253dd8d7e28929edc69314454f663488a22a7af1a5c51153d58d8228929e9c6bd14494f4681c874ca79f18b451053cd8c5e28829e5c611143d4f261698a28a78f40bc3ab503da07a25f29e2c8d314554f0e4748a2ca78323c451653bf91d628b29ded03f13d54eee81b8794a773239c51653b791de28b29dad04108614ece81984eca763200451453af8ffa28a29d6d055143616da9d5d02f04514ea63ff8a28a74f40c4251503ba076226a9d2c35f14554e8e8168106a7430b44514539f85aa28a29cec2d714514e6e16d8a28a7330b645145397a06a17429cad02b00d94e4e13c8a26a72340a4016538f830628829c6c277144d4e2e1b38a2aa7130d74515538786c628aa9c2c36114554e0e1b28a2aa70305fc510537f82ea287a9bec16f143d4dee0b88a1ea6f305cc50f5377a05a16129bac1b514494dce0db8a24a6e340e410f536f837228929b6c281144d4dae13f8a26a6d309ec513536791aa28aa9b2c8d714554d8e3068a1ea6c3181c50f535f8c1e287a9aec609143d4d6e46c8a2aa6b341045075357a086284a9aac68f14454d4e4678a2aa6a3038450e534f8aaa28729a6d02b095d4d2e2ac8a1ca693153c50e53478aae287282ec551143941662a98a1ca5af410c21b509b943e28ac0888fcd1f86426a993c03d144d42d685a932717f241a45f78bf117f6159450e8bdb17be2f2496b8baf017a2ec2993d32720b22f6c5ec905d20b22f64993934725ae2f2c5d990a7257641b4851904f25a642845a28a4f168d41765e28bc920ba4b5a9a3cbaf014a2ec29a2c20d03dd4d0e6e991fb1ba94d0651184bf1362165c347533f82da287a887c243221e28b299ec0b9016a408299dc707097e14a299cc65721e54cde3be910ea66b288408a818b22a54cce63a863d18ed4cc61a69020a65f039450e5089944218d4844532d944243ac7e78639204d4cae421884714714b4e9698b58a0b341645f15181a30239ea994d1811cf14c9e82c8be4a0db41b45c252bba5762e52992c95b127d4c8e51380391dc609ea990c25f04c625b449b531f944612f498d531d8c52288298dca230d9a1a4a98cce5712ce396298bcd8f055e364298accc90da2332a989ca230d96163c34b5311944628e497786cf0d254c3e6e988331ba94c367f692269e6f289c13c8f3704f54c2e86d831706114c26324819f204e4c1e81b9024a60b341496e8d02a607335c66c8cc9199632f45438cb4a6031aec51252ff84fa289a97ec97314594bee5138281149a09f297cc23b05a54bde11d8a28a47348e42438a1ca5eb252c94d52f3817610740f752f1830a2882977c9ab134a28e2976ca2b136226d4514823b06bd4bae1838a9506014ba64b6923d126d4b9e417882b14714b96515823b07d20d7a971c30f06520c2a892ca2509a64492970c3b302660e2296fc5df0bca408a96ec211042a289439c8a1ca5b707d40f252d983ea0794832c1af035a4082857c32f06622874831c4d30a9d419e51085af2425414e1708833145141862f885f32045417e5158349071e0d7a835d02908c942ae2f685e9204542b65118697159a1a4a822ca23135e411e2c6868ea0af3c4c7989020a0a328942d386cb0d7d45ce8b98a24a5ab4b548289057208e42dc6109045215a42ac835905f20c2414c6008bef18062ebc833906317622fc428a8b82a0c72e245ce906317622ebc5f88bef17222e4c06b85311439418e5d58b9917522efc5e8906317cd42ae8558bb9215e41a45e650ada15e41a48568bd117d241ac6015051a09a312a96acc5f18ba4b546269051189d4b5685b8c1d217e431c82dd04d189142de85b905b20b22fa496a90ad17a5416e5ff905917c62f645ed8bfd17e229bc5f75059a5aa2f3c5e6906725af42a45da52d5a15242ac5dd50a9a1524b5496b905920b64b4c83252d7a0da2e1a96ad2bb172d4b4e9698a1d16aa121c5ab52d396aa48e45ab52d19a2240e468952cf9a9640dc6a652cd944e35641318d5aa5934b2450e8df9066a37ea964cdf9111e37ea965ca2725964b245158e4d12aa393a965ca1f1c9a0e9c72752c99c9a48547275181a30239dc92b8e74a303460451550a59d2a410474b52c79d3a410c74f50ada1562efc85692bb20c22e6a855d0ab258e41b485252c7a5762e62962cd3d0efe34fa961c86914514b060d98a24a57f288c4d792bd8b2a1a3a95dcb91225e2e4a95ccbef17e215d42b79026a56f36246cd8d9d1b1e36446c18a9b1af54ad6510817d1e2e0602959d02720664092958c9af0cca2672957c46f0c214ab62d2862ca53f40bc12d929ea5571f0451c52a98f561ed423d92a5204e1eec51c52a784660b4a952c7b925254a8e4f6894d12714a864ae894712794a7e1188228a53b288c2ca8a23135e1c5c34a529b927e2bac49c529989721a6294bc695144547be18e831323de14a294ace3306d638d2949c7bf204d4a46452928f929624f2946d25b24f94a2e51590031ff6234a944c4f108d61192943d055225e1ae40d95285943a4954941c4ef09e2408a940ca2112da4464940877924fd4a0691e87aaa4ff4464811527d8f361e84181527b944626c434852739fee3fcc939527994463f447e68690a4ef288c7d190271faa3f6c3485275944218ac7e78fa3204d49ce514926d15e62002938ca2b11aa) (q (ReplayFast.packedGroup 6 0x530638294bf8baa1c02a4dc3e9293552f650f937d14e24dfaa5dca2112e2419aa5cc1392041475e8eb8a2ca96f1eac3d78ff524e952d62f085dd204552ce7df8fc127a152c62f5896d126d52be9b48a8f26d552b625d855d0a5152ae2c99026a9534d947ff9222a94f164c9ec54a59142228c81154a38e0a52862f18700a93f131c36691b315a64f52a4ac8a1292951ee057947aa93b23e447d9026a3f328848fc910ca937495c4cb54998bc6252c4a1549784be02b4a3b54958eba4fda998c34b2661524e51689d1144951565148a27047a255c84f945512b1524611793aaa91f00bc0568131272152360879378a917289c0199480a91308cc9d554878462408408683510352521608b93a2a907062c0c79024a903289c11d83a1272551fe1a8947d87d20f7a97cca2924ae26bc5158a2921b60c4c97c547b841607d409781eea4af495c1f88a2aa5eb178c97a5479935a22944cb5477806205349c854758a064d32a39c26d04de4082a38c8ab115a408aa37c665144551b6455946b8eee4f1aa34ca2710d60c945145093a126289aa33c2af144d51966da8dc8a8c736d46e254619b26369aa2fcd6b1afd4b3e6b58d84a5a34b44967545d999e338aa01cccf19d1502e6518cb8a197328c65f50b1a1623242826d04d18d943266298c6ca18b4134633540998a6319a982d2c5260a3652962d2cd258a3602966d2cd281243148648d34a59b4b346b65409a812432ca058cfaa813501ca048ce4a80f5014a038cd0a80b4b4ca028cbaa5a74b4ca018ca4a5a742c49698c92a16342e48588c7ca173413485c8c68a0ef40ac75e90d720ed4136860904d18a9516e75c8eb720520124895802ca8b3222c19b5457a056029c03981a300d94ace15987bd0f860ac495953098c860674984518d8bce228c81685ab0b1a46328c9c7e3096640ac33884cf2325515644a876ca8a727842dd545194121d02a27ca070ed1513650386e4a897281c32e5449940e1672a23c33f067946061fe8246a14b0ff404052cb88520ce2854c42705d542de85b90a8a57742dc5ef92bb25962fda860d0b7218242945f051d1a3a24602a06d40d230150468e89410a88b5034a0854439c6238faa20ce2f1c7d50fe7188e3ca87b38bc71e543b9c2a388aa1cce151c4150de6f590a2a86b373c6f054339ba2377aa18cdcf1bbd50be6d68dc0a85b36bc6df542b9b16367aa14cd8d1b3d509e6c68da0a84b42cc6bb507f99de41faa11ccf120fd50866638cdaa83f331466d541d998e3372a0dcc99195d506664d8cb0a5ab4b546445417a5aa321a854cbdf218142de85b90a9176d42de5d98bcaa1a33a3c86850b59d1a434285fce8f1d25431e7468e92a82b5054638505ba82a31ba96ad41525aa31ca861d0c318ad5056a0a905b218e42fc85a90b7183d50568618c5aa827430c62c50d19d2243428bcce8322f146067399180a82339c48c053299cde4ca2a07ce6d2651474672591d0a81b39248e850a19c8e4282964ce452141413e721904ea14737dc851506d9bea41b28dbcdf3236e4b246fe51b7a36e381a982cd7d258b4b346b450b39a7642ca85dcd39217542f669b90bca59f34cc86252cda1924b349678d31258a3502967d2cf1a9d4b369668d5ca0ff340483f50cf99fe433a866ccfd21994b4667c90caa193502c86492d119ee4c1468352d1a5a23452a05cce128133334a03ccb7280b3284a01cc8f25a731e4858cc652173413462850c197ea4aea826d2cb209a430485c8c1717e642c2826d04d18854b2e5ee90a597662f1a853cb47214d4b1e5a290a6a1a3434496390a51d354b1e9638ea2a1a3434496590a51d314b2e9638ea0a3a3474472f92cb1ca947468e88e68a143428472e92cb1ca542868e88e66a09f413c72d92cb1ca1413e8e88e64a147428c9648e00a14746dc705506da0da4b246ff506da36e3822859d0b320da4b146a4506da59e355a859d2cd1ac942ee85d90b3258a351a859d2cf1aa942ee9668d62a17b42f485d92c51a8942ee9678d52a17b4b346b050c5a18a42f49628d42a17b4b3c6a850c5a59a357a83fd07f218a4c1468750c5a5a23472867d0cf218a4c1468650c5a5a2346a866d0cd218a4c1468550c5a5a23462865d0cb218a4c1468450c5a5a2345a861d0c3218a42d460d90bca187413462352bba576430c85d90b318314aee8268c44a14f429c95d906d2146413c85092d2a803166451153ff915a16343379376a5571b2436686cf0d964aa43b9902708f61ebc95292aaa49340bc51382811dbe492411453fd9db6289c0778ee101e609ec18e8528a5134b7c91e902309024a2290bc82f1056485c87953fb87ee491451653f9a05a051408b8106a7ef40bc3cb87790ead48c609e92daa55b288431a92aca5ef26bc51589b513624bdc1b353f5a7ea0cd491853f590960c1a9f9ca1f0c724aba9f8d02b013a022403652ed935e4bb290ed0292511487e47a88f7243e48728e7c87d1116222491d8308a087410c8e7516ba08645aa9f7d02b2325465e8cb8a1ca27340ac89c519ba086466a8cfc1a5233d44ce20f9132a7db251c4ad893ca10f421c50f5079841a41e29f5d2dd0e7d43b681690eca7d3149c55c852ca7cf079453d81e8a7cb288c34b8abb0d29410618c90410726104421853e3897a40cc36e884709d9455e8ab8a1ea38347048f05145a28a) (ReplayFast.packedGroup 6 0x2bc9b1830706065464ad895892b6a07d450f888b015e560c7da896314593ed6057820b03c63b540a18a23144e096c8108fb5136228a403992f89f6b02bc10581e3144e096c76a888b145a54a43be89cf220655c4aa5881d104e3e5c8978fb52a92409aac1ca2129ca25b451690892b0556d6ac480af26c65464183888b2b6a2884a72896d144228944e9957d2aee569aae3cfb31f7a4172ae2c635204d560ea94877d139e556c894c81d2a96209c7da90269e1f274cac0c4d3103956d6ad8958903ea287c0fd95b526c65604787896314593c3e51189b1145202bc183888b144a274cabe95191e1e26944d583032a96289c130825b0476442c894807326264084813814303c6084c50e958308f61f043d755c39c5a510ca9395c19c76389471455bf84c2096cac651978eb24f1aad8c0af26c65464183958927ce07a451094e52b6208348cb55bd85664e327d7cfb71f5e41728cbca2112da465aad8ca2112da222c5128a212b62274cabe95a6ab7731d40cc8c76ab734ccc6319408ab6f05e4a5e529d873a0fbc9da52bb94464f6456493daa0d3133498050b7a16e41a495d55b5815e28ac45295892b6a07ec0fa956b1446287c4d7894b253a3ee4a5493651fbe409ca9e94e5209228840f1820b2b0156d60579363145656249f38a2103ca17bca8c896d03d20c1c8cb820d2b0256ce4d78a22a32f28844458a1d090a52dc2649196ab6328847e78485143a083451289d32aed55ae0fa956b144556be6b78d82ab5b31d43278c76ab57163c848c71321215696499892d132d53ce63a819318ed56a650f9025290600d4a5e5581944a02bc9b19519060e222c181958913a655f4513826104b65604ad480af144a274cac09571111653cc516877d12c65694a9455a9944253944b695a7a96e552c23e9026ab4b3e5c3d55167aa764972a79ca23144a551ca799167145244bc50e9077042640840a181e2ab032894ac093e7144253944b69576aafb55f451255a3a1e6478c88887750992409aad0c4cf2045559683a9564ab3f28842d293b71fba4f32acecfdb26bd566e50f858f0c9e4d7aaccc8310992208aacbce1b1c514d8e18d8a26aadf55bc5105535aa6a4d8aacad0c7216955b651090670b5e55b2ac9cc750c9231daac8cc9f194d563e4c48987126d55de5108a250b464f7c7ed93cca433374c90c8dd49e1f25a48b5506f84d6099c8105589815e289c18d954d060e0c0c130825b14465634512958913a640c4ab889b124ae26bc5148a2b04764f249cd8ee900ee408478393851e7a40945168371115e41baac4ca2311160c6c0578a2513a655c4a7989b124ae26bc2698a291456287411d8333065656249e4939b07360e7477490211e0e3c3c9c28f592aee28da837c77d20dd56360d081a3204155deabb958b840e079aac4d2ed1362495c78393c91dd24082ac3c7af15c61ec2ac2c1f5025e079aac1ca1d08f6134c842905cab03288c3659568a2cf28942698889224e208c8b393d4aaff08cc810557d8996208c7e093d4aaf71df4abcc8271f6a2072abbc1f903e628daabac58726ed55ce4e984d3224a3f449ea557193362c0c4cc556f8b5e2594833956d9f2a4f32ab0c6c92ac1531651286cb298955ae2ca8a1eaad3288c0fd81f5252e163c50f55679fb24a5aab1d56314395596811858926ed558e1099350aac31b3c51c555f9b96376aaaec06f2729556e7bb8f731f2e49d2aacc32f1439555e69694cd1a5d555610995538292078aa47c04b291d554612193aaaa9f3e647c8905caa9b02bc18d830304c2096c832554b8ee2209c80087b4aa9341949f381f5143e288c0fd858f252e4d543659129144a4e548e481432041551eaa090f310455516106915aaa873d1c51b55419582132ca81553f862e0c0aa9ed35d1f364d7aa9dc947129a28e2a9cd2df127154de2689300aa6b2b2492e553392ca419aa98ce1d2a5f38ac71c552d89a62872a95d2df26b954a63be89630f69414e8299024aa4f51149649179281e431c8d890b4aa4b25ac9ab552383ea48428cfc1a5144a53e4560919eaa431b348135453a8a617daa8fc6cd276554761068a1caa3709ac1339064aa330c1c54b8302aa2f174c2eb9022aa2b329c65e5513aa1e2b8ca88c47d12da1ec2a87c47d12da1ebaa86c4b72699542e50e84d31046449c8a5934ea9e72894a7986cd27a954263b89026aa0f1b3426593d4aa0b40bc8115503a1e6409c3b88826aa0312cc9a654ff815e0c5c18354fda4463f649ad54fb83c629e40f454f9944a168c36593dea9ef3f7c7e993dea9eb4d2c55f9058a9e7289489393d50d96409aa78ca1d0aba13249a7519f834a467c51254ef87224b82a76c4cf269953ae1d48388a9d3157c8a854e7897e1c4c29254e58bb217bc96d8a1ea9c711e49f08f9f20b153860f9820303d1467e2d1919ea9bf28942d784d313b64c02a6eca1d0176084c99754db8e1252faa6cd0552771535e50e80bb041a4d4292bc9c324ae28a2a6acfa11f3a149a7dcd3551f724a5aa69c55d097214a2a68ca2b072e287c2ca895526c9527ea4f8a24a3df0c6c2ae91eea99f02a40569020a99b424c11e8a28a5274a4c36d86df29994a4e36b86df0dc21b6c9498a38a99b1f0481352fda5fa0ecc3d554cb92ba25144a054c98ebe4fdaa63ca27072e00ec9c954c58b4e4f7aa61c1a528f5)))) (q (q (ReplayFast.packedGroup 6 0x4a548ec5705999259e4665537d943e07d49be5703944e4bfc5469368ad7f5afc2cb8a1eae03027404f9020adb30dbc516902512165b62991cf3726464092b7fcde71c5641b4b7ed6931c395bee1d9907aa9b353649d1539d951a4e72b7cc4bb204d5bde289851120455bd651482392dd55bce897881ca80328aca009352ade321f440e56ef93a62682b76c4b50eba408aa66d4cd144d5bae514939b14b24e7a980c72926015b86b708a2aadd328b49e08ad1277d5b9e02191c0adcb1c1c25f8524adc719b44d889a0adc34f14565935aadbf19d44e889a0adbb19b4511522b944e095c91556db93624d52b6cd031204d5b5e5138a2b04764932b6ac77b278d5b4e8289026ada32884020820922a55b3e4d789a0ad9b28949b78a5d26e95b2e4b8908ea48b21f492256c9a26e2682b63d2dd27bd5b06b608a22ad8b273c51656c3913e273c4d056c18cda4afa779d0811de64d42b5fc111280228aab5ec41921b13eae7c78ff11f555aee4e7915513415ae66bd8d991ace517ab5bc31705765462b5ac50529d958c6b1881a714495ace4e88994ad6331d463b819d033e4092929c55d24a55abe4d7910b047628aab56ca2704760e3c9c956aba67e3c749be56a9943a416455e9346ad4f289c11a936cad4b121482c56a39e7a4092b50ca1f0b2a252c9ae54c18e5a5302b4fd2dd041a4d3ab4ec4f70a515a6e86d953ead333ca4793910ca59b40d48135437945226c484950c3a99a289aae1ca2923be4eba98cd3192b85429e8538c631442287c62794f3218631ac63f5527a632549aa06d319281958a6b149436a09f4c6482751b7ac5246daa09d0a728254b46aab92d0ac57429caab962b259a361285ed5572179501e853962b280e33a285dd55721755096aab9424a0b7429c82d5697a14e430a826d62b214e4132a0ad0a728294b1685395572c564b12a02d0a72c565012982d62b214e555c9828da6a18b58ac85390c4a87758ac853940719c542c6853962b216142e6853962b21714306853962b218142de853962b216d4b4e853962b25a632faa0dd41728355066a0b9418a88b4c64a2251d1a6324742a08d3192821428698c90a0a5934c6496452c7a58e50eaa1cd2c7287141b6b14906ca14758a46f690a2ad2b4b1c7085693a58e384ab48c4f909fa408ab47c4f909fa41d2b46c379242a4612b45c7072ce13b7699f8edd26f15a260a1814720415a1e0f58a6b03d95a1627885ed20d55a0e0a8815320415a063368665144a082cb1a8a6b03d559ce235846d143e0e44b39567fa6063274653567d928a252451c567b943a3ddc23c9254acf31b7c36d9026acef1b348565675945a409ca4e8773234d59ce09e933eace31cb42f58700acdf1f543eb9022acdb2744adac9ad2b6959ae9c08a7d22a559a66c792b31b2157ae43495eaaccf289c01894aeaccb12144b887aaacc710944fe93e6acc3096c1309020acbf19d44e98994acbb132c410565b826e4b6ab2cca2513a216bc9ef565793fa52c2b2aca29062e462ab29cbf10aca2fbab28cbaf09ee2ec2b27c41f21b1593644f949d26c9592ea3890230eba236ab24c1492c8f082c0f5564590623ec44115643943e11ac389935cac83083405081e8ac7f58ac85390b923da42c49998c62ac7b0aa41558a36ac7721f4431563988e611a4835563780760e840bb56358cca19b451281a7041607b29e9d3d315b64c02834c7290ce641a2b19d061126d58c63338a22ac5f109420e9264a5ab1c1451156278eba488ab16c88b10fa46f2a0bd0a7282e58b4630907d2c4e4b52b16d05b25a941f6a798c4ca58f383445e8e0ea14f304c8538c13182a4b1c83e8a22a58f044450f50a79456500460a5319a63228b2b15d62b214e11c4963562b943e289c963803f214d555eaab8a26ac5337c4ae68deeac4f430ca0a56258a0a13349a656238142084cac25603814204ecb015621a666313ab0fc1fb2ad64d52b0ec0af2a7d586e09d95f8ac3305240a58938a91b062ca4655238142548ab0bc9d1115e2682b0ad0232156584e284961188fe41aaaa4d549276d583e02388831439583618b830cac172874b04c5050a12408ab03d0011fea207aa99d533144154de5128a212ade16bca9b90aaaa4b27dca925605a04647c42d69116aa0f541c5125603809257e2b00c9fb114a2682affcffd1fe6209aafec96d0f5557ee50f902325be162ca9e55f9805e4e42afbcf951f3e41727c0cf811efe4d22afad34f1f264d22af9c9d32ae157c682584bf273157be55b8526abdb15842b18a38a12728a484995eb897e489a8efcab923bd57a651688af12c627443b993c120061ed2af3d04b097e462aaf2d0011ff64ebaaedd5db156e529aaf1ca1d204e11ec92a55e1944225b424290ab296d577e50e855d098e4d3aaeec4cd27dd529e51186cb294d576e51186cb0b264a5aaecc77d11e5575e90a8a2aa51728ac23d8481204e408c2c6928aabab1584387852ca01f28b44ad900f2781574e4b684850f55559681190ab0b3e5592ae8c71b0e26079c0978a1e9faf4d547eb93daab9f08bc51355cdab9a0c9451355cd90e628a2ae5c0332721572679e82e72049569e7d08f9d0a4555de50e84d322d155f67e8931caa933fe49dc4fb587c20f7aac1c213143956d644f8998ab13134c36355b18112515aaaec0852ab9554e1059552a6c7) (q (ReplayFast.packedGroup 6 0x289ac22c255303d610e4eb9356b083274433289af2c0160fe7eb9026b07b0e34a75583b944a274433294c52a424f7ac1cca212156484ac1bca21090a419a9ead2dd04164f52a50c9fd0e5213cca50583593fa4184394983389e61c02c18c7e1222960beae18823111646f28bdc83522f560b651685af12ca4ee2c07d80f20d560ae3b095c2b05343cc8138775104d60567b59814b04f269caf65825a47a5c2ac11cfbf0a45608618c8a36b03f0c4c185581dacde5d4a833ca210e66419ac0dc4bb0aba14aac0cca1d111255dac0bcf092f51605696f921cb02711ac29658119b2e4c5cb5c580f807e289ac06c1e514ca07aaa9cc94b2a7150764db93bca8435084a0e8cc91996330465a8a871965602e51589af244542ce3d28938a17b288c4d78fb89f6f149c7db8524ad2728745ec9651216d5dfebbf8a2aac5358a4b4950a3a1465a4aa1cd0a32871433686690bca0b7416c64152c7a82a3212b49d693258d555eb498e1ea17742ecaab90b31af1602685d8d74b00f42ec6b9506d9bd241b2bd4c0bf2f51601605e84f714395ed605e850f1439582e38d8a22a8db02f42868a1c9fd73faca36564b935a592ab7bd6f70162079c109960aaf433dd4bd0525fa4be5ed2a52c76f29495d4e7b79752b0073dac7b387a52e71430e7b888b9247a430c9e3564dac9a28aab45c4f32d15567eacf8a2ca33f58c48cf52f993624be2b5ac7c5096e5ad2bc8cf6f2f215df63e4977ca11b4234516516b92d645aac00c9cf14595236a468a1eaad707d40fd956b26bd59ee7ba967aafff07d40fd956b26b9576eaed8a22aae755cc51255d18e0e5742aa6ca852a9953962f594e4a9932284a6457fd871e0e8490a8a1f0bc64a6aa61c41d298553461c794d0a8eb19ac25b9474a8ef0994a3b50e7a1ce28aa83bceb720ed58167b89604ae0f11fcb8357fb8fba5ad2966c7bd24d21f0c96656d986e25b62b35d66b1441586e055961aabcb198c25884c5269941a68348a24a3bf3fec514900123be579294ec321253952bea578a26a92b1f3ca4a57f9ac62412437b81e2a13f533484f57f7a096285403d5095a0964252bfad4cd142e1d9a864d41321915fce96e8729222544e625a84d122715fc650e8087265d5fbe96e820d27a74f4c51257ed841a2892bf5c7a50f46408abf4c7c5117a51fc51689fb13625f9e4e7899eafcb222c444887d143a02ec18357e3af5e2892bf0c39d073628dabefc0bb11122872beec9b113355f6e7a48a36afb319b44cb57d781664e52beac0c106055f4e8f39022afa348d49d557cf8b164d52be6c7270cea536aadac7c9139e56d2be5c9cf14595f2651184bf257f1c4c95f57c79bce41b2890c8bb22415f162429212af8727f4b7157c1839e074418157bf944225947e757a1af4228aabdec7cb099e4442bddc1472f73012c9c857b7874a4ed2bdad023215616a4330979caf6722944d6899eaf634b741098a2112da42ac24194b6af5f1f244d897ad8cca57cabd5c7c913a6208abc0c7c92f015ea60609020af4f11c49c957a5865a105c18557a3815e0352bd0d49d0b264f12bcfca1f08d65a82bcec58d26ed5e6e512820b022e498abccc2ab26d95e5eb42846d27255a1623f9684af2b28b447c8775277d5e4eaa49026af233dac3e3877b2ea55e3eb1e936cabc32884af095d2af1b28b482a978b915e258c8475277a4ee4f3aaf0c7772bc15e2631c93ceaf0f26f49ac57858eea55bc8135783a5ba53eabc0d0752ef95dfe9c2938b2d7e48549ae577d93625bbe33296eeaef75814811547f869e0d44810547da8fa51fc1a79020ae6b288cb9a9354aef3288c38b85952e6a587ab9bd73714555dde197830caeeb02fc9ca5773a0464b74106820b144211fc8558fcf25095dc650e820d01760cbc99756059eda3da43309604aedf02cc05b9020a3c328749978a5323c15db6b149438aed7359c6b75769a17242c48f694f318c15d5ebab930f14515d9e4348a28aecb28749978a5523895d8e44e8963293146de6eb9695ad2a37948db520598ea481463b576198ea066c63b51b5943a01348da575f8a522abc29555c58c725712baec7290e014ce663a8c772b5a4ce2badc7f50fee488abaccfdd204d5d5e6e982e71ba95d565f88bef01e2594c50e51c7a38e28b2a52d4a50eb64f1aba9d25f0eba4f1aba8cd8f15363642ba7c7a320c15d3690d8e291c32386aba5c04d14415bee51081492df55d26289851123e15d1e2f888b3126d5d164348862ae871df4881537f943e4dfc5289378ae830c4c514573fa7aa2b3c9ee5257a4ae288aa80c66309a25402b9eca1d041a4cba846c96321195c7627d84b30cc65c72b9dc13702764082b9cc965215624dab9bc5951296488ab9acadb24d55cce1318a26ae633ce4812572f944a32cc98a972d997a334ab95c0bf28e55ca69ee8abd27bd54c6b499530abd726c4af55727abd628a2b92d0750f464f1a8b5c73b22d55c8e905913d146d4c4e511871326255c864af896b25cd5c7e3ec87dd20455c763ee84d126995c6e51589af2c995c660a98eb704ca5c5e0189236ae2b00c49c94f378192032c79b90e8a60733649818cb319795c4e51189b1097a49aab88c1eb14c2078ab87ca2d113e52749db51a5a34a2872b86c9cf249d48de810923727215c2e24185d72e1311ac83557078bae48728ecce331c6a) (ReplayFast.packedGroup 6 0x6514cb8888b104e1f845138a67143a030451580bf26620bbc11d838f270e5afc511866f30fe11fca8b813d31be2594b21992cb2e3648ccaa8ff51f5a28b43ba991d32da65bc1858313144d590e146936caa2f11fc50f9517243a247cb21585393166504c29596f8fca650405d8a1cb2db648c7fa99551f5a28b43ba991d328a65b43f282b7104e267c4458421237965b620f995521b2289ac8eca2d2e6664744b8908f1f8e408c8aa93c6b2d74ba491e861b0f6165a699e8a1ca45700e49154fadb28a3eb45165967847651fc7679392b2cb109420e899eb2c75bf471559618f2e1e7481159519ef63ddca4e890b14560e3cca8595fabd64e4ab8ac3232e296556caa8a22b2bb28ac47c935aa0bf28ac11d905ea9730504a5c4fad8eea3eb2b92d45d25a165563ed9923145a19c4caa987f0ede5c92cadca2b0476656aaf5c471007e287acaac9fb32a9645e0fb929cb2ab28b47b586710fb66514c918f7b1eee267ccaa8a270eea5ba4a4e890b14560d241c799172bd6656e1f4938ab2b300fc292595784764db2b85c4ff0f3a5c2acaaca2d2e722594bf58fc72a91654e51588f92dc13fd67fa90032dd165461f4823b06924e2ac8bca29097e645ac94c41f3251653e66481c5199558d6057812f03ea58d2ca6c1c7193a332c653972cb29758c456f84253293083405d94fab28f083409e81f50142106c0f759459fee4014b7456dd827a0834b18841f01765b740f1594386122a641835941945a1dd4b74900523c564fea4e8a2ab27b107cc59593ba906043c9bd59398286051c87c5937865e028c1825525910a5492c9ac32f01460c22c99c41d2c3964c64108af5103d64be811971f278d64b691e9586b2570b1418057418fca1f6c3e49741061164a605d9552b24f594450e8bd92ca642e2860d0c12ca32ebc5d89651017a2872c92cca9197a62a2c91cff31ffe5ba2c90c48511121edac8fd8071b0d647613489712e66120cac3591b862e028c1834fad9f5a3ea441059198cd219ac8115917945249b457893aea183430485b965317b564565168a250b5e2594aa4552d91160cbca969140b227134c4145911a1e6203c40a95f4b21f24fc576893caddb28a4ae196ed245d64364b2889d1279642e1858a6b06114dde2f89376b213469c57393b6a9bf289439994deabd7533411d95eab20f14ac294975f007e582c99f582186226082934cd8f24d23642c82d0cd19a6339ac81cd8f259a3642c80c3dd07ae0792c7fcf0d258163aec758994b1e721a4c7958fda59e6042c7dc5af11e563e691c82950f5557aeaf58a28b07f4c6cc1f58f7a1f20f34c7ac10d27493bf69e48efd273563ce25f8804b1e328a425f98eca19b505486652d1a82a4b42867d415219d508ea0a9422a0ff505483f52c5a82a4b12982d415260963be51689d1305963b651489b1244d63ae56e899eb1d3164c92958e7855e4db2c3ad875144d63969039360b1c70c8c51458e1915e258c4a058dfa6620e3c1c458dda7b64d542918f9322a13c5e78b8f1526f1510e43080c306054c667128a2d2aae38ac98c94431c36549c70c921b1c715f3e51184bf2f9d636e51382b7062649f2c6cc20b03c5635e05c8047272143f687e908cb1ab0f8c1f3985ab1a7220ca5b58d187ce4ed2c67c41b31656336a548fdf204d632e91c847f20f56326b18866d0cca554c51258c789a6222499b553193621f244cc542d9ade362495b94271b5650b46dd94311b965db46ed943d2f8e54c4a93511f8fa2447ac62ca1d009a558ac61ca010fb62652c60c4f3317f1c1c38058bd9ee23db45108485307162ee454979cab23335c98193152b215b1e0f391cd2d8d62e64d78a22a42b485445f88bd27495e26510847d2f1162deb3c8a22b16b276c2689858b16759245309552b16331d432b8c76b15f1dc441691dcb15b2884242872d1f9d62ae6c787c31b2162a666a8c9d28155d66a9e975926bd629e3ce98a589061eaac51c399144d628651693b915f64f0ac4fc47d0f861eb2c4ec7330b5e1b1ab6cce331c6a2434b6c589b935a5b0ac4cd3a52d7f5afc5115897944612dc3389354b12b5664a81589388fa18e49f056f9adf228a287fc6370c7643fac48d037204d623eae2859520e15306500866d29813c66512820d26e63c64960588da1e660a42659110b11728ac82f838f1e433c849c55889899e4d22b7cd6f921e9621eb059354a0cf11fc833582b945220b4c155885a93a1dd49e056df94025b7ac41cec11d7643e2bb2c0872ec962064d0987f8cde19c4811555baab6544aa8ed51d29f561f63329616b0f761c41b9893eb0f31f944ca5877a4ae0fa44ce5875a42a0e9c515894b143d606ec0d8aaf2959505667a960b19e54b1e963941530e631aaa0ad415190561ce63a8c7718c62a0463056d99c665b6471a587192c628b2c37ca23135e4d52c36ca230cda26c425f96bf0e0e4d52c35c41930d30adca9f5353a6a62bec91158678e66614ac32c2392711618e4528a2ab0c3289c1c7985f84624e4ab80d70120ed617628185072045616e0c8818d146d4d3625a934cb0b32074577881eb0af2174b998302b0ab222c444830130a702ec50e585192822b5c49b584f944e0c4c11d8edeaf9f288c4d887130cde5f3ac26cc4f2192287c63f8c8129e63184a04584b815e07d48e6d1cd03cd61269d49847863a))) (q (ReplayFast.packedGroup 6 0x1df4ae693c131e20db4465938aa74704349d1836920aa2a949db59bf93f666fabedca2703ca07dcb0594fb1e4e3d8c96d95451f6a2874cf68f431e9200fc9b695cd229958ae513983d075e58acbed56118176287451698c72406289c820987107020dfc1b9837b145a22bc4e78a23097e26c43e480bb143a60141be8fb52c22289c51689cf0f9202ec50e9805115e0dfc1be9871340259cc84698550efa552c99b95990f564f042a28fd32bc558464d089fb126267fcb08908d30aa1df493c954b266e56643d585452bc5631ec638a24ac2360f41d799e0ace702ec50e9193145a273cc0288af06f60dcc1bf838106fa61c4970983d075e2884cb997a9021a4e8c82a93b90ef661fcbcb9685304207c4b395973a05e4eacc3f90ab051265ccb084fb587e63ed2d00c66f017628748c9923caddf24ac49896eeb3ff07c410181eab3fb3e4c29159fb9206242451c59cb945a672c81159f9b34628b2c52c4fb2a0167963d88ab30f6967de516837f07020df4c38877d33ee2894cf28a1d2aaa2884c52985590fa6152cfbd1c9041a2884ccc8a1cb3eb07c410281eaabbb198caee57278eba5c9acf9c90b204d67c63de9026b3df08140f359ed944e608451b936d1e820c32820c1f72081562e0f8958ab3d71df4cf258a5945a62d44ed982d125662948f859e98d9a1b2cab087bb204d679e352869f2771679644499e389a6276cc2c504187ca4102a07d40f2361678651399df2fb760849b659df9e92677a7a1d39325fe3d0cbed5637897e289c7a58f4926da6564ae6960b2c6e4de40bb847129cd677ec108a371e820c2aceed821146e3d04182562b875e58f2bb4c3e107ca28dab28c37f06e61c1c25f99590cda26c44fe837b06fa5944ae681d303ee07c41828f611e82550c45296c51341594651394c70a4a4544af583132725480e3e48a230cda26c44fe998d24062682a16d98d28595aee4fe892d0be617c4b5d8a2ca85b5f2c4d04f51a6ea28b2a8bd5171ea250b298ccf51263165b6cb696512ed158fecb696512c7d549e7a89526a8c3545ca305415b2da5944a0a962aa80f5944cb69406a85f545ca1751b9aa2e46e2826d65120995016b28996d28094316b2890c4a8775944cb6943aa1635944cb690b0a173594485c50b7aca242da8f6d96d23d94b4ecb6965125a5506ecb6941aa82f65b4a0b8c99196145e67a89178a3633d448d859dbaa2e36a2cecd96d192d675ecb68c94b3ab545c6d559d3abd6181499f524f915e273c4cf924f24ae4e92ce8c9fd0cf619f491e9061128566d651399b526d965669b695cd144e531ccac92feac771e6cb1d59cf926a24c438059cd897e1c1ccd48f990a4966a65138707267666a49f451e9a3d24d3ace5d1f10b5a4ee2ce4d5a70f59671e44484810f55671685698989ff7569c87990271ff64ec2ce1ca2d13b62274ce0c77d278166fe1978300b37b3f5c87a59bb944612fc4df982b32e166e68709970b36f0c0c533830ab36b5734cac59b38902222497e5151a1c24542cd8c32f01760c02cd7ca2d0b4a3f7cc8459ad945a169447d9908af1f6084bc755218d965482cd5c03328b566a6af599a7ab9a4e4acd2c10d2745668e4ed982cb34300cc05c945ab1334f6c9f29257313163769ed983f0d3e20843f695a70f623e44c6e599f8066635acceca2d331e49ac7ec8fcd3211666eb5f9354b3332224ae9599782264e8accad33d0601544614987c32a2158ee4348a030a0258eacc9ca030a021c02cc8ca1d09e62224a7895e2b31f3f447ef91a6aa874e1caa18f55a74a3d549c354c7944e0c6ca635305ac164732962d96d2a2e5944962946121524c12cc6c8af1459662eac6947aa8035afc9e28afd28016626242922d296d661e510848512da4f82a01d403219965f650f803b32f9661633d88bb30f1660e4d797d8b3032a4c9c6597f944e409486a822b26d565f650f810d07424cfacbdc7290cbe528acbcd0d5295d65de91698d2b2eb289c1d0938ca1535d446bd4f51945a39f44ee8e7eaa2f368ca8b8da30f9a3692a8bca2905763692a0cd96d192e5062981ccc326054dd64fe88af1339526e1f4925729362c044cd5559a8da13ccaac91bcaacf3f7cab358538da2071c51251518d0e4cec2928f9922a165ae2f78135144165c69aa915127b565ce7c28f7f144e603c1d092fea9af0434a42596f94521f1443493a8b2db322cb188c8cacff289465a8cc12cfd3eb6057831b060565567b484833259648e516992332aa3eb4ca2996d20463f1c4b29548b2db28a43e395c2a463107c9185915b2aa28a4ca299230f92570acaaca27145a3fd4caa8fad0eea2594aa48fc7328a6454189996d0fca65bcca0882710426594445912f060a535c12a9972b2db65541898a2d1fea3eb47bd8f770eea5ba4a4e890b32da2594aa499711f8e6514c8a9631206e65acc298425323965ae515823b06264154c168a2d12ca65ac4cf82552f4a1f243f0990b2156222c194893f228261d4897984f26da4dd41f683ef2c7a080ca8b9262a6eb4e6c77e9389204a3c7c9ba8f5107f20ba485483fab2e748e4c965517837a06fc8125971945a65b44b295491f8e1dd47d699551fea6514513898f056e264c189996b104e0954445990ab23b4bac181951911165ccc8bf596d883e65b4c918ff51f5a28b43ba991d1ef63ddcb74949d1216) (q (ReplayFast.packedGroup 6 0xdcc1bf8a2d30e21574929853b0a721dcca6c87acb40b1a7c9db5a03926617b42f4966f1341626e3e4989aac4347b4b10996cace722349ab4fc791ea23ec3be91af25ce21dc81d985909964a92b1dc7c52c7567767bb8f7b23ad51e6aef95e2a8933dd47bc91d6b37f6014bcb8a2b06e60dfc1c0837d30e266fc05780bb28922884a3c99dd14455efe5118a210b261694bdf93cf25ba3f6c7e381eab3bb199451286710cde12fc50e8a2d135a2294b1889cf335a5e44c8a92532ee658acb0581eaaee74b7450e90232ee611fcb1b564d94563dd47bc85932c9951e63cf879930fe288a84dca2b0ec26572a24c0bb143a28b4bcb9449145551363ae8779278d51261d9944930e21df4bc899c7289951263cf8799289b61fc511509db35a67dec1596f8a4e71d7491359bf8cda288aabec3132a8562f67fc99e49f8f582c9354fa9943a3ea47e398bcac5758ac51358f79ef63de4929934b1566577aaa1ca1d305666b4b7c97dba4a659ec23c9637957e4d2aad2d7eb249f220443151d7945a52749e091d70ee6169c8134fa9943a2224510848526923ea4c6ed23d31b93c9e6648cd2af63494c294520393b64232820cf931f3e4f82bcbd7972082480cb1887c92ae2273c5165971a066409a901c9b1144565ce3e4997314595e5ebcb904124060df4a7d8a2332e25ec4901979707020df40f281f729f63c9c7b192dd2082493c27784f509e25694c38920306fa5e5ca7d92dd07020794b058a23136212fcc6497b11442121492c924f09de19bc91e84f12cde61fc27a8f271ec60dec1b9837f144e1ddccf29637021e058cbed55a5944e0e041be81e52c16288c4d884bf26aa5afc1bd837306fe56943f2966f06064114aa155a5ad7e41d44d8837b06e60dfc1be98712b4a63dc4cb8a21126212149098fc32afa408acb8ca1d041a5ebc51255438622550aabec7772c6d496692c957d24d558deae9975311164e1c7aa83051e8e6082927d7970702480c1be81e52c16288c4d884bf249e4d54b5f8fd706e60decce297b103ee53ec7938f6325b641041bf9871144e58dccac962b0ac2157c2ae997129b266fc3f287d10fae67b418190d91eaa5734939904533ed66fe1c0837d03ca288c4d881f729f63c9c7b192dd06fe61c4ad29571202663dc5109987090a17f49098fc30d422894cdf909d0b725134a2486e321360724a3c89fb33b967de91e99e4b37f22bc3b9899712626792c7bc37d2aa628b4d008a24a49f5ec4901979706fa288ca7d92dd0cde63243388665247a289410698dcaafb3f6cabe562ba7d257accd358dd94421214444922d2bc15ec6901979707020df40f28a23097e26c4b0594fb25ba4b6c820837b06e60dfc9708a2d0f926804512820d143a5ec4b5f816326aa49ac33798dd250628b44578a2106e60dfcc3891e7139e66bc879899f272611e449995cd21d63e6c8a658ddaf2e0e04901837d03ca582c51184bf13625ec4b5f926b26aa058ca7d904106f60dfc1b98a2d0f926804512820d143a22bc9708a2125b661c4cd38a2d139e66bcc8a9252b34f669c29457b1a4060df4bcb94fb20820e040f28a23136228b43e49a01144a083450e81f71e4e5ec41bd8373145a22bc511904112626374337962b1f56493ab15c93107020df41bd837f06e628b4901979703ca288c25f960b208219bc33897eb32b20a3418087e5249d5ec6bd884f12c56273cab857b1a4060df4bcb94fb2082288c4d88a2d0f926804512820d143a5ec44e79570ac5761fc1c0837d06f60dfc1b98a2d2f223d54b1557b187020df41bd837f06e628b445792e11442480cbcb81e5144612fc4d8960b29f64b7496d904130e2493c4e789fb1266567cc8a92530a526564ae6828d060963764e79264af2f1f24bcb558b8e321c3c51c5797945a288c4d890412f2e58c44e79570a9b3289c7eb995925663b249665797945a288c4d880bb143a4104c38979729b20434bd4902f2b1624c4c1e558ba082288c4d888af139e267ac1ec9cf0efa55c4ce3987ea9b35e5c4578a23136202ec50e904106f60dcc1c09871249e273c3be89312ae2671ca6c987eaf2f410451189b134022894bcb810d06fa0e0490199ff06fe0dec1b992e114420ebcc1e8a232082562ad00c66532e72744ab8579781762874bd4902f06fe0dec1b9837d25c228844579805139e464cab8899f30fe24c4bcb82f132e5562e45784bf136202ec50e837b06e60dfc1c09871249e273c498957129b261fcbcb968508ce289cae68313304243d4cd68f54a9b340bc3bd94d92f515bbe81797a8ac23590c18553a38b5a49e4941902324a61204b545041a406289c820837f298e4e8c5169611034a28944e88a23097e26c41e783dd2c6222bc1bd837307020df4c3898c70f925bbcbbe8a1d13f6562c181830121b25734c24888b1ec20cbcc7890e110626804832908f0efa40bc2d785ad31ba62d451095d12f62408a9d1ca2d2c22069405d98c71439490e01f9242afb74acc97f5611945a22bc901837b06e60dfc1c0837d30e258443f283cd056e5f6c51689cf079a620c06097a9274663dabedd4fb03ca3d8c7938a2303ee680451689cf079a63dc9d190f8ac230df49019611144612fc1c0837b06e60dfcbed87c906fa288c4d894fb145a22bc1bf8a25318e5bbcbbe8a1d337e67dad00ca2d139e289c01993931e86) (ReplayFast.packedGroup 6 0x49acc8a8a27204e40cc7de924d064658aa7fcd12f30b14cb68448a21204e11e4996509d8f92674450f837306fe0e041be9871331a0ecc51689cf0efa42349e08fd3318e288cbe1d959143a5f0c8ca595991125664cac58c7ac161c24c0698c7143965663be8889305211bc2af847b27d21eb43e192fab3374e2c9c39257333549664459a02a60b1dcc3de87acb04b3d9cc125511943e1764c79891f2a215ca63ba91e2a083287c2ec93a921ea20ac417846f31e614942978947129a15c48208a3925ba1cbcb88582f943e176451190870b1e245ccd7926ab247287c2ec8a2d144612fc4a58595113a5a84bcf907124d64d54c9197a708e25714513831b1f7a669a8cac0bb2aa93f1e36b8a38a63f287c31a858f27955976418965cb41b19ccd065617939228e2a53ca2d0b4a2434c84597394061c9c38051eb8e421cd4a9d5499913a52628b9c5952e695e5e05d9544b1e7287c31c846f24b9621e511925f20462884330858d310e4842d05ca2b137e1d84d0598f2adbb140427a95451439677656999dcac433184b108a20b3a31f24ce85479b3ba51e2ce8d9d12dba5e5c51589ad2be65e5c515917333a247acb6e9973294e28b4510837d0702551451189ad114a0dec1b9837f30e2585c4e898410b5e24c44f989ed2bb2487c98f960b0e1e6404c838fc6a63f28842d795d911ea288c25f931f2e6a67148ca88c90d921a6c973982ea32b28842d789db2f225764a9b949ca94f288c25f9797145645ccce891eb06fa5b74cb989ad114a0dec1b9837f30e255541099623145a0f74ae889d1320e4c7ca53852523ae4e8e7cc8528b2e726b445289fd13a626828f5c37d070245ccce896dd2f2e28ac4d688a506f60dcc50e91eb32e64e8c51184bf143a4734b0599c50d3a1aa43538999239222248ca8a20a747287451598711112287451184bf2bba26b44528a2d2c2e274449889f313da6774a2692ab27465ca2cb9c37d07025b741bd837306fe61c49709973144228b48d485af2c2e27445119549126612fcab6983b260a60fa8f5c9ad114a27f44e989a0adbb199451159d1af2e45cc51299d106fa0e04b6e91eb143a551451695b5145547ae8f599d106fa45cc1c08a25239a582cbcb8a2b2dba4d2c277928309e248f43bb981ca9d3680c8de98f0a3d71f24bcb9173144a6744b6e837d070247acbcb9173144a6744b6e837d0702473451184bf2c1628acc37837306f667141bf984b2c5653a451651eb943a551451695b5145553a651589ad114a53a43b0995d123a25244a291eb13415b765128a232f2e28acb6e866f0ce2287492c928309e248f43bb981ca4b367441be91732c6253ec96e8381144a473451198c914425b7450e86710cde12fcb05984b2f2e28ac4d688a506e60dfcc38962b0aba157c92c99d1144a5b7450e837306fe0df41c0984b22e64734b058a23097e58ac2af98c914425e5c51589ad114a61c43e48a2732b20a34d018525007e4e4c189909ca4b348f42429259204e1d847fc94b731a6222c8de830134061f9487059d18f9227f4bcb8a2b114a26b4ce8899f139e28b2ce8d79714562294ce8965109fa2b143e48feb26965362b28c9fd2f2e28ac4d6917306f60dcc1c0837d2ca2673416283dd2d7658ec9144feb8cf645bc7f5981cb39b0df41bf9173320e5944bcb8a2b135a0dcc3e4963b144e531cb5e8a23097e1c1cce699bcaca319b45115229944612fc383986f338a48a4b5f9650b3a361c43e49797145626b4452891f0f3267444fe942ca697288c25f9044a08f12fc4df9046a9b313f4a6c9690a94f61c45158a23097e529c516889d30aa276c3be8a2d33d6616450e99e72422582cce254a7945a227427e84f913b6480c3be85ad339648f4a6cd0e528d5480e9018a2cb20f57344348302a80317a42d498baa1cf21a429259a38efa668ad06c4d1269958868629620b40f43cc25d922eb40757344348304a8d71d74a3557bf9f7a409ac63d649145a67ac5125173a2e6631c5165173817628727fcc93512424d6c8018ff90f6166fec299024b18f631cbcb8a2b144626fccdf987122e65efc0d295b4a2e728844528a2522e62744c3385af098e680cab6970eaf7f5e5ccdf98c72f7e60140578a211456229451189bf097e0dcc1c09a072c161c3c38c9a0d0ec2426c87388f92802247c48e89450b1a289cce996852cde26848f591ab10de641ad06d797300a66fc51198c7144202bcbdf9a0d07020df405d9a072c1607ac96e848511124952d03ca2b114a288c4df84bf300a0dcc1bf962b24a6426c48e989aaf7f28845158a23137e12fc1c0837d30e21694b2685931fae248493d87072f7e3f6c55893ccb18f28b4c63987106fa0e041b9979714566014cdf88a5145a02ecd0394d92c16288c3878719294e0694ada8a2aa4874db497f9243144d529e51697c9144626fc25f964903d6289496e817913a2529ca4f937933ba475cb5f925328f211ec93d934b34126812a6cc37306fe28b405783b32f2e28ac4528a23137e12fccdf980530e23f5cb15855d24a6536484d8773123e6792d03c37306fe28b405783b32f2e28ac51189bf097e66fcc0298710e0e3f5cb15855d24a6681ca6c8773339e67929f7c4cf0f964fbad06ca2b113a26fc25f837306fe5a2c383891d2c56426c9295a0ba00a4d6ad04c89110f646bad03cfd70766))))) (q (q (q (ReplayFast.packedGroup 6 0xf94d385a73842607bad38c31f03fa4ed2a6bc12d29ad4cbe01d83a10636598414150e9a25e43a4997534da69a408aa62d49f298a409a93cca23136249e49db8fd91fbe49eaadbca1f025e072cadb5a6fad8e582c9ed5a6da5ba4f32a25d44b091969ae98a8cb4b4a3694496858bd945a1dccc5e93c0b4d33e0c49e5a67a53e5ea2a82d5052f5169962c98fd124d5691eb9d81e4a52733249498ccab07360e4d239280b37f332466581c5337d698e5e28c4f143e28745ec965332d9698651688f90ee64f02d2fc2892a4d687609698d2a95752ac938520b842e4d4289eca2704aa44f49059a57343959d67be8f771ef659d2d2ec59324e1690e65a8cd33152690cb825a5b86de4e2ad2cccc919965c140e381c5260d695e6648ccb038e071486a5a558f3668c2d29d5571c55426691c9098b4a3686ca2e5a4faf6a13ec27f98869fd719847f55a4da70e2a8c9c45a4ba8fe4a7ad24cd8f1b2262accf85a47a15669163bc9664b487564c8f658fd9ace63f45135a4188f65aa2d1fc9012bd968f692991a4ad7360fc9d1d3a30a495d46ced97512d7168ee05792dab17b400cc5e560384d6580ad1cd035204968de67590ceb46b289c01d93409dc73b8cb985a3398fe675ad13da27272568c649d8afd126d483e0ce920eb0c761d41d09863127d68be15396a6b45b5ea40f25a2b896e5892d14cd9733b5689e142938ca10b4214a4e5a25a81247b2b12c6632c49688e49e8ad912814e5e2d388fb0b261b2c9cb5a219bb65db4be3952eb43f47b46545a1db042549a98cd0a32d2a4c62be2c72d2f89686e8f6940ab1ef131cc7b5a19a09e4ca48d85461a8be640ca305a179ae2360ad0ac47924ff2884855927eb0731e64510923d0b5660e2d09cd9733b636dabc9d56d2f256846a4e91a6b41f26b44d059cf99ce4332d02d1ed195232f2d04d9cd2711549ea938a26af1f289c12a978ea4530bcc9c95527a6da29449b55793ab3e5e4aa97d43d2dfa54bca9356bb86a251fcb30999eb39b0dbc1b89024b127624c510503f947240fcc2d4feb8b5a5e72a3bc047013e51dab28d85d2046120483553778b1216849bb58d38352535abefca2d0b4e24349e158ef8b1e4f92c3ec9b130f94106018945ab1931c14511582f937a26e451c5889a04651d62679474b1bb287451098dd090a2224c445039915e27f44e796e29e933d847a4828d1e820edca2c9447077567b6a2f94609ebb3e449e74f479ffe3fcc8d34f558cc2198c81158999ee643cc26491c2a683289c18d9392aa231d8446d511f93f6447abecc9b12fb15b06b1895311445656618291bd3091674691e99c6b3671df491e99b2a57b288c4df92bcb0a73324c298ccaac875734b219a02a13b4274c0299d1143e0dec1b9837f06fa61c451197cf097e1c4c4d899592d1e27f428084fd09e6178cb6084f90cda59bc50e951126826264ccd99b72dc6641c1808f55274a3d1c7ae82cf20263d849d4923d33da20ac4e68943207254eabf6d6310cca5fb40f1595986fa4274c028a23145a65643e488af1362674450f871306f60dccc1789cf319241048ca582fb3a2287c51085d9213a60141be99590f9228b44578a2313621c4c25f837b06e60e04c3889cf305e63bc0f1963120813e7e7cf8522a0835f249a090411331656651688af33a2287cbe7909d06e60dfcc388a1d09de13c4941966f247a28b43bc93c7144e288c4d88713097e479c4e78889333a1fb4c4a846f08f645343db87ab055e4beaa16ca21143a12145618889285a13bcaf0542d899241727c3d055227563be51689cf144222bc96e820d144a63bca99956d311a1dec7c3881b22ca45b2a88ca2313621c4c4fe866d132e4d041e693a4a13b28b44578a231362674450f8713213a21a41b9837f2b9a4db455c837d30e2544451199d1143e1c4c1bf837330e250b451199d1143e1c4c84e837f06e65734bd3837d0bb24c7c51688af2b9a4db455c98710f92273ccac9941051a494cd0180af2c5550b651083b3145a22bc3e49958aa23287405d924b24a21f2444589cf0efa4f04cce913f2a221f0c5109529319224c4a165959945a273c8af877d32b23f4c9e05167943e460c8b3580d945a2744ce558c7841a02ec0f157bf88de648e2af93e8a32f1dbc8cb54a18cea5282be1d029251151e60629392a8935124a3c509db3a2287c84e87131445427684e96310f92674450f837b06e6288cbe4934113624e941e79571139e28b2820c3cf27494276ce88a1f213a1c4c511509da13a1f24ce88a1f06f60dcc1bf838106fa61c451184bf1362410451189b1097e1f24ce88a1f06e60dfc1be9871331a0ecc51689cf0efa6674be1504194421764516982f115e273c8209923059a0b249d297a72d7e4d0429793f324d66454bdf509d8f92674450f837306fe0e041be9871213a631c510980d144612fc4d88a2d305e22bc4e79041133e27ecb0e97df2f4e1492befc313144d6036ce88a1f318e28842ec87c907020df4c38960b0e1207ac0f2980d25ba287451688af139e650499697df29e162564449894b18f1f24ce88a1f06e60dfc1c0837d30e266341d998c7145a273c8af877d27823f4ccac8a1d232a27f4b718a22a13b1f24ce88a1f06f60dcc1bf838106fa61c484e8a210bb2288c25f8713136228b4c1788af139e4104c918a2b07d24e94b5f934127e6) (ReplayFast.packedGroup 6 0x57d4a4e99092782169c3ba9252aa8712fc512841d144e287c0979871145626fcaa1821303c657440d681af2e6a5984ccf90f90606641c18992271192670aaa1d543144953a6a9794e9097e28b451289db083a289c50f9ab1025e61c442a886115da62941d08f630426078cae89631035e5054b5d99ab2fd2679cce24f639ec62872c52ca1f145a2894c528869097e1074513812f30e228ac4df9791356e084cc4381e32ba240a4b1881ad035e14a429294152cc243e47cc9777062666ead5bca25143a67ac5164f63944a67ac516552f944a02ecaa1ca2d33d62872c7ecdb91b86371a921cdc31b956a0e10981e32ba258c40d681af2cc25aecccf99c521f24194975929f11161dfccf3d9e7103953a6bbe8a24a4032894cf58a2cb51f1abc35190ac9e9313ec27f9022b44f28949e993490b5a5b067c49022a82b21a451689db0efa423443e93c10f6a3f4cad3900321e6409c2658828a2cb0c5c86d9518b5636ac40578a2d115e273c5108a1f22ca505451688af0b5e480aa0aca2535220834a0a96c129f54596d588a27063602bc50f81f5145a22bc4e78a2130e228748b29415239a65acd1389fb1e925ccc12a9a8e9e933d241825a27944e4c84c319a34b5636ac4511594b89924ecad58ccdf189e5a5c963941933b22f14860984d33ae32b4a10907f1ace50945138a2d139e22bcd589a9f1cd6370c5108e25261e287cc388e4113626804a98899f32ca289465a967f2c6264544fd89f3329633ac6f18a1d34c6689c8679201324a4c5c12a980719ce50a48668d6f256e6754a17943129d2287c51689b13562680451289cf115e54c44cf994b143a19c4b189965097e28848559a83125e479c3f996d4a9d353a46b38bc521826134ceb9a63324a339c8668d6f144e61c45109a2704aa4c5c25f89b1145a22bc9878c4f143e3904c028c9d28160a4ca939243063a0e845159805143a359c5138bc52d3a14ac33f803f1996517496898fd33b636f46e595431bb60c4cbe394812a5d53a6a7d94e91ec6080cd5b8a2b1c320a4ca93831106320c4ca8b552fa14654bad58ca2d115e2884d5881a5144a16bc9015ab19446289c20e8a2d115e273c5108a1f30e226c425f9ab135466a4450e9a273282464c12a9aa524aa27b44f992013506590c20e84bf143e28b44e788af356261c45139aa3352228748c98a21344e6a9492a9a8313da65044f99201131e0954c029abb144e582cb4e831d0526549ad5ddabb144228b4a9b9871144228b445799ad017e60144e78a1f35466a4450e99412ee640bc8f3973b21e65a1c23c9ab4aee761c45108a2d115e66b406080bf300a273c50f8a2735466a4450e994124021074d589a27354a09548c984bf1362408cbb9847f2d0e58dc09b973b0e4a43e4d599909278255441e89287234a222c406984927dd6aee51583a10526490ab21d4fb29d24b74acf9ab714560e84b2193a92df211e48759ab98c8e485ad5bca1d232654dc3ae92832ee56ad696e9636b56723d48d792e710de48baa9bc5ab27fd6a0ec388a21145a273c4578a1d3282287ccb5892f21565b543bd91e70fda4ee441885a50c361864b1b980503ca582cd415255b0e2287cd519a91083a28b44e788af35622884d139aa5143a464c4d889a10cde4ba451398711442689c51689cf115e28748c98255328212fc50f996b21561dec8f393b91062169430d86192c6e60140f2960b29d23fb43f69a839ff66482a74ca2729d26a0c7a45637943a494cb1b9254b547107451688af139e28845129aa30b5e60b433280bb2a9253ec96e953730756ac64d889fb2efa268451286710cde6a44ad28a1c9f8f332466592671f8d545e6d89516aa5f38945168a2b1c2e486ca975aaf8e7659cabf4d51b035e06b487c90652fd25542d56c831276147b68f690caaa2f4764a8b5aab84aa4942c4ccf7931316aa610681a529f56a9e64e943ab54b289c12a82b7062661147a4cf492a4d6a8e50e8a21145a6a345115aa1856e61128b2ca21145a28948b285af0e6617b423f9212b53f27b44d4899ea63361fca985a91883a6a42a0ac8af32ca26c45115543944266b46d88a1d2ca62f6463099f72a86564c3998cb5282a4b146cb9318b53b11e482e5319b3b636dc6e694651bb6375cbe39318a40328b42b092530ac616949009908b44f287451688af139e6a3c3be8485111242343d685a50b563fd49299a26b53748f4d4755a590d213d4ad24f43ae663d0a8b2ca2d144a537cc169164b5331e6cd475a97aa424f72d4ad875074261ecd49c89d14556a460d29948b05b28b44ed877b116260b2d13c799247a4a0cc86c4cf23494eee3ba876127756a3e3be9998b01f16ac94153ef897e4fbcc078f71351d603e44e90ab301e6432d47da8f2f21603e2d5979cb21b42acc389283204611fcd47990d301e61d4d13877d338d6a3eb9997eb32156a3651289db09a61ccc2d793d2a6f74de4525937aa14f429cceb5a8bb09a675ad44cd9933b54d16b9d9344b2fb287c0fa813732f965ce2f59972b50f69ac6694f5b9eb63d5c51b5a859442318ca7992c4b5070c7418998f0b5030c4c1845a7f97b642dad3eca1f144e0e840fa9a3532fa5982d3dd253250614aab49d6932182588c5e2594da3da40dcca696b0b4f32fc40798beeb4ef3d84cef5a7594564e2c5389384b35702dccd55a71873e)) (q (ReplayFast.packedGroup 6 0x28e2d41cae32cb94ece25e84cb2765550e12a9776a08f288c3348707208d3d167a28a36a8d7229ca355a7383ea04bcd39555baab62882a74d0b72811697606d80d4b417366ccec5a699b86518aabec2b731fb0c4ccdb5a4785820b0cbd49a46a177289c12a9aa1062642ea827c9bf33ed591e0979646a0774a9481d53298cbe6302c55da29351262aca2f97052e4946c650e84850e666062a29ca2d13b61df4c505a959b9a376ad3bc9d92ce5634e1958a36a07715cc81d58a990622092ca6d86d2749690e65a8a2534866534c545a8f9ef23dccb7c5a0d89f26832968d73b222558064e99600a85f43e49755217a42e11e49f050bb851a549a8a8ca290d0645428bac86922e963dec7b8a1cae033af475f9700a9431c24a505377916619a49bb54a59ed63dbca5257199d763ae4b8c5423a84642ea83fd07f21755096a119424a17f41fca125179a2f242fa863d179218d6756cea942eac1f67546de59d9b3aa36ea82dd05b33b14b1e96399d8a19f33b486759d79902675acb3d967144d3fee7fd8a28b44f0284d13577fb4ea5dfab0ad7eb2c295596c3f9564aa6717cca9957ed8cda5fb2a26c8a1289951ae3e3946aadbb5ed4b6e58259ed26092aacc5012ab15c56b8a8a26b28f0694ca359d3874e674acaacf6732a9510e2129442a983142ca6058159ece6052bd0cf792f415d4e7b59752a1873dbc8615681ac625a02769d60b03fd699638c9a64b4571f4cd155a1d86a26872d38c40d34e13fae4518feaa8031984a0055dd89665772820c09f2081549639d9524b21364245164ed19da2222c769960f237961eec3a987aa12f1dfc84b59ab827666aad53daa725a154ce51084830e4e54cad26da4d1455646e15b991aa68b06949a256e7943a03bcb735a2783ea4d1291bc2b7062e5462cfdd9fb1c69586e02180f321014c0651284d326014df612093aaa487561ca94923911164d42cedd3bb333f0984ccf5811945a16b4901545d835206acb30550d89a25432adec0392b7944f6516990927822774943578f826204b4810543ba8764b4287ed37324c6415487e599f8262667ac1ec70b0e0646babc8c53b0e6214d4b15d2e7222169964389786b03b280c3cd8936a7770b0c9dd55958e4e4ade32f8700a2eb0c748ba9a02a77743e4a3f9a1cb3e367c49dd59a3b34628b2d58dab1145a40e451159b5b36a4bfad31ccd32805649615b9a80b50f6a1cc9259f58b56457aadbcdc31b8d4eee879949d2776409ac6eca21143a1cb4c6e57db943a3ddcbed50cd856e422aa03d40721994bce0d2820d25e561362d69124ac5f52749e05a2190ee47daa0cca250b5a19849ee552f9116642ad58ca1f356204bc516952f139e22bca0c81f534422894105962ea83328b4a9788af139e39ac6b38a27143e6ac40978cdf1c4a4c3c6279697258e6764a0c98711c822f14860984d33ae32b4a10907f284a56dc1058a23193a54c4bd789b1097e58c4b4086710cde32d4b3f9965133e6524a7d99f52c1607dc67589fb143a698cc0290cf324a502cc038ce7219a35bc95b8d8933aa509ca1795950742607451689cf115e288c4d8899f13e612fcd4f9a652c565ccc12a97913079607670c981d144e0e846f18d67076a0eb4bc7913d1eca51748ec92d1259e6044ced8dbd248560763be8889247a66743d5847b2b455656d5895b7041628b4a9788af139e287c51189b132ca54c4b1894fb300a652450e899f13f65ebc65a866f0ce23274c388a2b2b2a67443be923d303a4c62b17d84b2d0e58c4b175a21af5e288a921d43324866882d32ca23145a273c2ae855f243e5c3c9e0877534ca494aadbd52f144a5ebc511552f944e287cd58812f145a61c420e952f03ea530c057803b2a4668ec8898a25143a06b40d78a2325ba05e40bd95b713b6134cb3093d326fa28acb0d92370b5a61d444e90fb205e643c44096093456689aa97ca2d115e54bab4ec87d2a5167463be99d0a4530bf4914552f883a289c50f9ab1025e28b4c38952f04160694d4891c92d0e67d450e80bf01826014511960b03ee12fcb4e9a8f074251fcc6997a92cc243e494f962b1f6a1dfc2af9a77063a0c4c4d8999d21e96a3e51689cf30e2287cd58812f083a54bc10581a52d0e582c5118a2b137e12fc5169a912392601450e9a8f0efa6674513908d34c24f0492985290a5a0c7401f9a95143e04bc7c18fc50c3a17d4a2993acb52b6a544c791b130de231449e5a77944e549cd3b990aa3631e7c3cc8a23232661fc822923cb52b289cc388937352a5ccc9c955959ace337c6279697258e5064cec8bc521826134ceb8cad284241fca129a6319524c0c67590cf300e649467390cd1ade3624a1392b733aa50bca058a2d1456486c70b8de3143a594c5ec8a27143e6ac4a798e25261e61c472083b5075a095489e945d25a24b3cc0899db1b7a50cc921976d1bb650f4be396fd1c56273c71c92c923a245e4aca91b12652413c71b8e291c365a546eb98fd258a42341498c632a4e188418e957cb51f288c51689db2a026a3cb9a99092a924ee42c9858d118a1dec92990230a5a3e14d34569d897e6014513886905fa0bccb4e94ad229a157c01f939330ea0e84d058a2b24a65274d2e552f944628b451289db083a289c50f9ab1025e61c425f952f29d2550c1d09a8324022872c52ca1d09a628b44ed95df269e) (q (ReplayFast.packedGroup 6 0x288a769ced3214a0802dcbc9af13316e56832976f2aa942f6511866d1446165438290bcafa35f44810577380e65dcadc9c87d139e1df43ed9578a00316544d79364b2af289c1c799569fef3fdc80087acb72327ec4b1879b30a1575e4aa95d6b71f4fa42968527209657349e45a2598c2288450f8c4d266668928e9c8b312ca474adc6c837107e28e2db3c89d36cd6e2e389931eb71302bc91b5b8792e26482b53c66513a2442279acf352d4d6e169878db2b70728b44b898a0b7036a1cce75b7f90fa4772dbeca230e0a5b6adbdd6f323896de66ec9694a5ab412c96a9354ad9f19b4b67588b945608ecc45522b91024452b6dd6db1445452e9d1914ab36b4beccda4ec5944e0e5c7618ec5245541a682a9068a7ef48e43d5580b8b2a602a89bd107204644dc9fb5b5da04a3bee77d9b5cb6ef3c048125b7594560e44c7ad8f514556dce77e924cb6e326bc3ed96c2b69f288409983b3369d4f7682a93dcb6df3ee4ab39026b6db2bfc49c5b6bac1607d42925b69825e65ac5109b6792ca643adb2d02122564e7eb4497b8a73b28a49ce939eb6bb28a4780939d36b96c26a098a2118c631acd845591994e59fc6619590a5a307d49685b63a0aa16bc960517394461c4c8b95b61897e21a42945b5f90fa1e6c3be87aab6bb3c0477d939eb6b7222c44083069dd73bac7778300aca348f4b285b5984aa289ad43d0c1282631acd198ca925a66a1c5115b57862e4fbac62ca1d065e02ecc625573944a1ca4ab95a6ba80a69aaa1dccb5287567eecfd8e32b63322242648828a4172874044920aa6f74dec50f55bba04251ccc6b5ad591026b52b58cc7518ee5ac450f9333144256ecd8c56b38cea5acadaaca2706265ab2da9c9fb0fb64982da8c9cf318551beb1898d928de2892da7c18f008a47e2da6d7a92b1a6362da5c77d11121eaada4c3a1144d6d1e15b9878b68b274426386c6a7b3288c4d793d8b6870834ac694fab61b4bbcd865b37a9720e5c1c45b3b84d26ceab6fc9b12dbd4ade28592b6b67727f4d9d8a23366e22f43e497d8b66f6cdc1d98149144e0e3c20f8388b683195c9d354db8e5a536ad9fd5cd336d493e3e2924eb67b0a1c97d4f219e424e92acdd0872b364432d9ddb3706920ecc20c814907120e3c5135125a0aa4492d9cd1272a416c2e96e9b0ab32b43e4cca5b05822a6c12d9bdb370cda288ad9bca230e0a28ac25f92bca56f1ca495b597b8a1665ead9ad53d2321654e515876132a56ca6515894b113a6ca2d99d1b928616cc64e495ecb65f12d4baf5b2d863643e49f7550babea542ad95d4cf06056ca6515859111f649c2cf3c8a133cd6c9e4ed965cae5343ccb949026b64b1d74b9b5b2389a628929f2ca230b1e4d7c7ed93e49f33163c7cc5b21897e4af28c8ca2b293a4d9484d9190b63f58f4923936cb63b5d649b25499afd65262d76c9b135d948b682c922d210941769a38ac720b94dc69b88a36b0671c24c195b1b8292107c1c45b19832a4092d8bca2b362b252cd89c8a524455f7633697dcae1b1f24b865b11837a58f2d87c66d31356c369de8a38b1134394c445af3829a6bcad85d0550c4241ead84d5b9360f41f4d195b05832a59aabb1ca032ec56c0e26990f30eea276c4145b0188d64fa2d7fc32d06096bc61aa9af0b5fb58e48115afb899e2072bb1c79b2ec56be6a4e94d0a10b23d447b9084ae5b5cb4ce752e1872e4b82adcd0c9346656e4ceb5af78e52418ad7ad1072da95d9650e80ed2ec955d62d09574b32b0cbccca5af3828a4082d78d4cf21f56bbe82390e4a197327465390cb14456bb64cd8b01132d6bae50e80ed2fe16ba666990cea5331b3494c51a7a7822b4c8d35ae7b36e2872d72c6fd0dfe24dad71d5ed269d5b1e0fa9a3b015e58c4b635ae19322263449b5acd84de6b32d6fcd9b33a96b760fb93b4b5936b2450e58f7b00a63dad6dd725262a288aac2c0af2b095fe605d82132ff153deb0584bf26a9419e8338a20a2db28b4457916caadb06bc05994faa2db289451689d1144216bc8b696592ada3ecca7b59e98f7267a2d6cc31b336d48667b99218b5af06bc0d690652cc24eaac33d2dd30ce53ead6ac4d310455f6ebed9026ab2b17ac4fe96570e0e5a3caca58fda1b663f2cddc7270bd66b429abc87f13b21cd49ab50d18cca54c2a7bd3b72a9253dc8135179a2f24342a87ca212a1e11f4cdd5ad390462b8c4105ad18e0e664a97ed23925f96b3e8329a72b59b09b4d6256dfa20e5b7ad5ddabb14456b2e51287270cbe3d8ad64c88931496b1ea3b90fab58b4194d1d5ac38efa2224b325a6ba80669aca035ac19eea5f6a836cdd720d969ce0509a72b57f5ea48e45abd8e0614a2cbbca21143a1cb44419976a7df028cbbb5ab3827a612aa0ec9c928396ad681890f2aee706ac9f85abb897e1c1c7eb4f63944a168c3658f62ac8740ac91a52558c8e4c72d52d18d204546ce56091b2b55b12ecd565aa3944216bcab693cd2402409aa8bcbf124122fbacddcfa3279d3e6632f952127c9432e8659a86b56f11f43e19586b38b465c81359e78eba5b52a63ca2704be531abf4c65f2a421a6285ac5af2a91670651689cf3381431e86390b4b3bb28b4cee9674ad7716949e15415943a28b4cd6888132125f6ca78949c9e4f287444098a4b487690c7934f63a3662b04a7c572fae5e673a900c63f0c82) (ReplayFast.packedGroup 6 0x56e6adc9a8aa107289c189948a9dab0694cff4ec38832097cabe51f39ed63dc44e791f29d8f3b1c76196b09d933b3476496b0a8ab1764947500da01a5152d5ec56135793cc67988ed5210562864529982b4bf08bcd2f9490b3734e8ccdc4fcb871e3b7a79ad18320796e96dd28a28b1ff3c4cc7f5a3d94461654c3f871330dd57feaff9026ab03276cac05a25a06a4d0ab10d621344946464a591909eaf273c4135ba3b746289add9d53d36dd6eb64fe968aa30322bc51659f592da67d45165ab3883e6acaa39d47330d566ce99894eeb287494cdc756c19f8a5b0291dc88b111248ecca15865b39a61948125ba3b7462894cd98a21041666cc3f087e323026eb4dd98a1d0fb61f2457b87e51c82408c452825f14520c4cc858a2d33a2390484682a31ead414e6ea975720a53d5e82a96faa3036eb43f087c90fca1f6c57b87e3376666cc51091811c82097c51483132c9e642c7ab8a230cf641844fe8a29205a5ea4117888b017e03044528a1d1c82097c18989af0b1a1c1c4ce92352fa21dfcd1e8e41083e097c189839725c26c6c1d88f3526d968f650f9a3d2732132442091409eaf1f2451487db1c821f94b27902d2f5208bc05f80c13766229412f8af71eae24a44998fcb1f8a288cc5089af0efe488a7abc7c914521f6c72087e52c9e40b4bd4822f04be0c4cc85888b37462894cd98a2104161f8457b9bad143a6ecc7b49181114a288cc3f89af0b1a4ffc82a8f57034a26744f689f3123a24c449293651fa63d7c389870f156e287c9ec8397202e28b447a88e5255213248bd881ea553222c95496fb051e4db27afd3652952415412f8fb92eb26dbc1cb936d145a1f0c47299e5051e5bea7abca2327fe41542c689af14523904b27902d2f5208bc510820b0292097c20f831303d6582c8228fb9209657c49e48f571ebe68f41cb99ff14424e4c0ae92f107560ec4cf05223afa22672d1ec8a5143e252c80092bf2eb166cecd99bb3114a6eb450e87db1c82097c3e48a2906262bdc3f2964f3216030c4458a2d23a662144b28819335a68f2b95c7710f5a1ef49b659b38fc21f8c855918137666eb450e87db1c82097c3e48a290fca408ccd98377072e436450f909701865cac51159b3b766229457b98851c826eb450e9bb30fc21f8c855902314461f943ed87c91452097cb2780c30626642c445847f3366164cdd88467247a41aacd9ce410fca1f6c3e48a2904be0c4cc85888b2c9e030cdd98a23135e6eb450e87e10fc6408c23f9181114a66ccaf58467272653349118911335a6ec2cd9dbad143a1f843f190ab204639043f287db0f9228a4b2780c308fe48f483558859ef63ddc516896531096edeac681eab7632874929902709924d1ab95c8a51296165438992bf08d6184cae2855d097214b28c0c7e3230228843e487e50fb62bdcdd68a1d14523904b27972b1c82097c1898f6937623e14ddb572ba2aa40b4b95877f23a546063e487e50fb61f8cdd68a1d1c820e3c12f8a2923023da4814964f017e4cc4cd951818f926eb43ed87e522aa40b4720838f04be28a4189841f2c9e030405f990b02925cacc6f83b307623cd4cab5097883e587279acf351e82425ca2c918106756ecedd68a1d0fb6390412f87c914520c4c57b87e514560e3cb2780c1017e030cc85933111166eccdd79bb513da27cc4bf8931124a403c7209baf376a24c43f287db04be1f24514964f14566eb450e831315ee6ec48aa902d2e561dfc8e9500f94426c6c51683b32a526d2cc5e8f970f4e403c84699c109023f4c8aa90271f861324a78914122f63f047f09296a3a7474c5165bb1b7623902dd7c7e50fb6390412f87c91452593c0608a2b017e4cc4189838f375a28743f187e1144661fc33799b314426ebcddb59b39c826c6ccd98a2cb76f48f4b425bb58f9228a43ed8a2b1c821f94b27825f37660c4c06080bf266208ec1c78af730ee3bf4b6b5bb3915e28b2dd8d685375f57acb565bad8fb6390412f87c914520c4c3f2841f336d6eae33689af13396ea650f87092f4e4d72dd3d5eb26d16e8edd1877d14596e9611793c8abb7288c4d795daa6374c6c511501d943e1c4cb50572bae5602fc06097a926625222c13c41f304d487650e832f009a3bcac65d64f144d609e13499b09f7728a418b807327914c6e25c931ab73f0834ac681e2b7471f6c3e48a290fc62bdc3f287e11c8228b44578a270626097c20f964f321666dc061888b143a134cdd18935125260349e091a3338e3e24dcf5ba38f9228a43f287db1c82289c12f841f2c3a0c4cc85964f0186030405f99b7145a22bccfc8a2102921f8c57b87e1374628745168f6933a22874269888b1c82289c12f8a2d115e67e451083b32a5a637c5158fbb0b4e609c51685a720aa287426988df200a629492992dd31964d1ac13d3c11222249c4ad8961304e41541d98a2725ba6c2cc65828f243a41ac50f95eb3741609e9a792531ffa20e4c13935a9f7728742698a2d27724efcbca895b12c223ec929934f268e1c8c2398f7f293a45ec7dd852b203a14b2dd1d871301967464b199d0b7430e5cb815b9faa5a4d1c8029252b73b258c44e9850b72322bcdc85b6db6da24ea9c0ca7727016e6e4ed84cb30b16e6682a907aa14b252c50f803b144d6c26d849a8a9dc73bf4771939aa57f28ac2ca89af29514e669cc904b257e)))) (q (q (ReplayFast.packedGroup 6 0x6d4451658ab9b0668a4c558d90a063614c8185bff943a2224d7b5bfd82820994ae55031a62a5c145129031329e4092dfdca2b113a5cda875ca2108f218e48755bf98f925adc51456bb921a5aeaa6fd631034a537a9d9d52121e64ecc8135bf7a5ba084cab75973899620c441457498e0a5d24cb9539f815600c49cf5bf594424bc452b9152a457134c4ed922ab7e36fcc96f9bf10f4a6db2df9c8b10f462502df8d2df23e2643adf7c38f12ca46eadf6ca1d09a62204394850b269d6faead699712d615d7633a975cb7d341941ef5aff84aa6bfadf3c5e30bb24124c6c8a20b7cb0c1444599e2a34f469c5164f4592c648f449e4f4d9e9a3d129dac1f9276946ee1d098752376287a8d9ca250b521c9ca9091b2a61b04ecc255be1914a6f82a6cca2d12c66982a9aca1f0bb25714a9a5aefa68640c48295047944626c425f93daacbf287c51585951296610496f9b1cb7c74b7439381e6b6ff43cc3b887c536fd630e0d699a49f0f13f47c398c3144a6f8ca3686ff2cbe1f94b278a26acbf5a3cb2f58c3b7c63e1c51289d30df2144483a98c29f0f140451186ff0df26f8c27c947114566f7420f8a2112da51b47c3826f21053e1e51390d90572107c86c82b51f0d6f8e2798501143a3b0c5134f87827a56347c39bdea8e351c4df0c9af24456f76dee8a2cb1a701c40419394aefb097c7d65bddb7ba097c5135bddb7ba106cbbe84f3143a04f4b6e98d3205a6874b488a2b28d66f8451358d3b7ba106ca36977d09fa13e48f884f3143a04f4b6e98d314566f8c18195cd208e634c515813d37ba106cbbe84f3143a5b7427e9aef1d86289ad77daef1451411e8238ec3144d411e5118a29097e411c4df94d9261a5a42df1d0f9008e572c51358d3b7ba106ca36977d034a13cc50e813d2dba082c0f781f103ee0e441a4838907560ec4c6990f9008e572c51358d386023ed4c695be19d8628a2bbec4f3144a6f7450e85010dfe13f427c8a2323e2289c761977d145149961aa90f8b7bb22bcdee946d0df21bfc4e7926530f228a4b278a26b7bf408499899a4b7bb1be42888513220e6d42dedc18b021e05dadecd257078e2672debca03296161065158595129652a2de7c2b7145160664a5956ab79728844b29088ab675cec96d5777ad124722d49d87536da250c1c79a92aac728b44b199c0a11f6cec9708a1ea5871f6c43e879d09fe4b0c4fd8862a58727ec96154699d9259a2d91ca1d25ba082cd919348a58722bc27f8a270f3a4b0cbd5825f28d21df443e89cf0fb6258c4a198a3083e6e9c91c84830902423c5108a1d2ac602ecbbb57ab915e6f564b18936a5873d9ca348a270f3a1df443e89cf0fb640a47b58f890be66f4c45792c314566f5443e877d0be6289c7c49bd3258628aca3488af0f3a273c3ed841f02aa258c2f285ed0f561edc50f8a21055e4b841cb936926da5eac79795b3379660640ae81cd2f523c34de75bd5b7226384b9c8963143e61d451087ab0f6e65ac157936926da21a4514822f37aa58c48329260b7ab56ccdea841d3032288cbd4984136e22894b40820b022e0574de75bd5915e1f6cde48a22b033078cc6c9818a5873e24a348a270f3a4b0c49487ab0f6e0abccab886914514b0ea348a2731c2258cc3a87ab0f6e0abc9b6823b25856f4e12a9742b74f289c3d587b720d60abcdd35bd19ed63d9cb19c8af12c658cade7d2f1054a454aad9c213017617cca7d95b332c95eaeb1897aaa11f21f4457879d0fb611dcdc989cf12c6552cce0908f379b3f4c8135563943a02ec17b9563225e2072de5d6872c92606696e98191449602ec058a2ab793273cbf38add132962aed1498ab0f7a363aa5dd2dd042652eade3d0550b5e5beade2c4cb22f620a2d34d69534d23762de1d6312e216f06ac698b2b77f2874d8c84c91f7e4d1addec4d31f015eae1ed8994b507132c41889d30f926a0cbd55bbb914a4ac2ddcc9d3341d51ae3cc946ab41f1f244529a0eb6cf1764db35969943e52d49ae4eb99d763ae491c848532d2572acdcca290a0221a438384bf33724cea88cca21090a25c488c519b92de466a768d2391da21eaa7f0ca2704be613a8cdc8912335403e2969bb5abd6289add7ca2704ca522a9bdca1f021e062c9bd52a9acde5f62cb6d15524c158868609620ac7f58fccb68a1ea02f27745165849b09253349c953d994523dcc7bc90f30f924ebaaddca1d09ea22048d24fc19f825272cafca2704ae657ad43d60b0e0e079282dd05b18ea4b1cb4b8c4f189a29fc63b57918e0e288ad9adb35143d6c7e12b9b1e9fcb3f94bc85a5f84a6697a8a8c68922a16196c328a2ab4d769ac5115b2d84aa6cb2a4cca032931501e8589406ab4b1f14ad258358cea60d2b28d0612ca142c68589a86a73f3aec9cf5af3b5e656eadc0d0b137014f969f28a1eb5eb3dbcd7a5a47953e691ab00c7db2c016eb63369baca47721f491d59d19ece6742800d00114556e2edc58a1ea34346845165b69827a6da2d82db051441536e27994dab5ef6bdc50e52e184ae4b82a86c7cb2a196ab6d568a28b377197ccdd53298e524ca2d47cf7b351d618e1cb9862a0731f2481c4f5fb0e20ee2911c99d15ee265ab9fd73f14495dce15f9772a36728948d993dea0bb417450e548f84d6523ad3bc73734ed68363e59a0ca8eb1f2ca3a53f5ab9a4fd2829d0531ba5) (q (ReplayFast.packedGroup 6 0x53c4512949d380e4f0489e89c935c5659e5148a2704762a8ccb38ef11dce4f22953c0bf254e22f4a3680c1015e02ec998947f143a28b44fe92490fca1f8c3f087c920c228a4ab1929b23365eac3cf9485201661d4b99916f2ca240b451392232f520c4c11d901520366e94af6904b2f22669a924ca2d13fa51fc45e9bc914454c064b299aca90b48f4bd5581d92c660728a7c10f27115c163cd97aaa60f653c9839704a54f4a9c05d8a1ca0d326944e39570a92717ac4b28936a54f289c953973303ba076405f825f2cc228b44fe902d37a25eac45789630bd6178c5108a1f292666948349055229d65de510848532ed706eb99906106fe5eaa953d2a701762872892d875071e24fae08c7e329d94a9e95387990f3e704481690232326288ae08dc11145227f40579125254e1e7c3cc916f2ca222240e9946d03ba289ce0d8a21290a0c4c0608aeb0476436cbd494890efe6e9477e904b26025ff49b699a724921574a4692cd0bc61eb429c8700a60322ec83a915529d95946be58a23232641d2953d2a70cda288a953d46d382202bc8929c1b14424a9cb2889fd260228a44fe97cb144e08ec18997fd272657ac9b6984f0dce68e4c009b46b4732224514831327366e3c77e8f390abe157429c9a39259a54243d95301a602630451154858e0e288a980c1dd03b2178c8308a1f205e4c04bd457cba4ae0fa49115c1bb75a288a834d9a529ae524c8345651b82228a40608a27062622ec45c96512326288a953d1931445594651396512512287caf59480a8f3289c191803b29014496511912513fa704451481e103ba0754a36866d375a1c1c5109479144e08ec8c080af06264a9c2f194a1144a706ce088a29144e0c4c0ee81e11442460411d87070cda27f40ec81d520965f2ca6b94852d7e4d74dd495eb295e70645165c1ba01e669ce0d94aea54f70445148a27062602bc11d9bad14421c1c336912513fa07740ec946d143e0e84cd3904b26025f2a8c0c38f07660e22980d9a52926535c98057cb818228a486d97cb2f524604c3b92a6a8f361d4dd687070cda4494e088a2903ba0754a368a27047651e4cd3904b2e1e3c6c78a90d51e063b3c92b83e91ea13b3ee088a29144e08ec1899875375a28840ec939327423b3c0ad8f011dee287ca50979b24293c0e78d946d224a1c1cc3a9c111452289c11d970f28f2669c8259bad13fa07740ea81d337ea3c0cb62835b12962294a5e8ecf04e64f243f290d733055b1678d81dd375a0754dfa8f0328da44943839875382228a4513823b2e1e3c54a3c99a72096074c0f0866d03b25b1486a8a29253a08ecc3a866d13fa528451688af1e4a0d649c382e306264e829c3ca2521aa0aa41558a29139e4e1c15b8efb273a0f7c77f83f526e15b16a5e8ecf04e6485492b83e91ea1485651490db27914e1e514987906264f22792d2f732b6488a78acf1d1e2a6fd278ddc111452289c11d9875375a28840ee81d503a63c6ca468f2512964e1a78dca2730ea4bb4a3691250e0e7044514823b2e1e19b44fe81dd03a63c6c514823b30ea0fa4972921512964cfc9bc82731dc61f94b6289a09e37289cc3a92ed0cda3d42b87d36d2b9a5c3acd3d00f334d3c967928f1b37e93d46c008f50a8f3289c1919478ae1f289c97f95eb25f6149a892c9fd03ba07642af85610ac64494b878a1f0bc652843848947129a2894c41983329b61cc429a853b144228e451192ef34be4494b878a1f128e15842b185e313fa0764e088a2930ea620cc19873114464bbc4a68a3929b6288429d8535144e08eca508a250e12157c0ee96bf26aa4a5c80986e10db240649298313382e613c81b99972f36409477b88230fca57c2d2fd485144e27f4e089a5f0b1e705ad2fc9fd38224a5c36c9c16b10719b4511570f94466eb451097cb13fa70445148a2d115e19b4c3b912530ea07740ea8a2704765c3c189936d054e620ca488efd34be0a2cb38570fa8da07640ee855f0aba4494be5870713fa70445148a2d115e19b4c3b9bad1442289c11d97a930ea27f4cd294d731ea4154512970f121e5d72b38d4832219620ec419878a927535ca495125a24a59c44fe81e1145a22bca779bad144553be51094ef30e224fa980d055144a19d49805125ace207740ec85eb0dde17cc37b85f11442288c8c99023205e5ea4a6b9125334959c6b38866d144559c6e088a29144e08ec50f87090bc627f40f081dd03aa51b4b38919d2bd60c4cdaa97a738364daa8cec9fd143e1c24a3685e30e02528429d85352ce228845138a250abe70440ee81d9233a4d74b5f9485382d706e5169c19855a0a9c5148313047622bcdb6987b0f36273cc3b9b471dfa6114812828f2569705e514823b01820c4cbd490db2aa25f2c5169141115e47ecc3b939ab82b1f9415b91933827441cde457fb89665feaa03c38f213a0e22ca5c55d1062652aa01cf7b1eee3df44ed9728a19758fc64e940b218256e48658a232806501cc299705206e5ac2e08ca2d2072288ae07c8af2fcd542e2d3950ab32f042cccb5c0d87d24b9411d88fd06d1702e2f58a2125c2178c50f5c098f4a41aae03c77d13aa25bc9e05c03b2c221f43d54fcd9f9a700ae02cfd51fb61a62984cc7718ea332466598530dbe4c22d2dca2b07d26734d2d9145021e4092d2dca2b0472696ae01cfd1252d42d685a8a2cb803) (ReplayFast.packedGroup 6 0x1ccc8314f7f93fa3dfadf5d8b137d53dfe8309484a54f27f437b867d0cf65212c7dc96531f5577eaef9991a93a469a916d22d14393d96b778a2c9e1b04540c59bf4b5f312ccb2f50bd913e288c85e89af35f1639623798e4a14b4294c3a8f0d144d3b76511870713fa3b747b280af01762874cc892a7145628b444e81dd03aa51b44e796cf375a464c3f090611efe28ac516889d29b13dfe8139253097214b4444908d3762415491c8f7f20f64554e0d987b205a511ccd358b9929654f27b2cf650cda288a7b2c9fd254e28ac7b289fd145a4a9c51598b9130642ec5119991144e0c4c3f187e120c227f405d8a1d0abe3dcc05780bf254e28ac516889d28da1c1cb2f852708ce57ac8aa902d2f525984ae7939312c6618ac5cd8b92d853d96df08a22a17727f49538a2b145a664405d8f73143a2274ae690bb0fc61f844c18a230e0e597c7b28f73378e28b49538a2b113a66440f08f1729e2289405d89fd2176260c3f187e114461c1cb2f8a1d375a1f6cae689cf368e03040ee81d536b24b8cbd297b731aa6fd408b99a92f515ede3ed92a714561f8c3f09b592f4a66440f092e31ee6260c516889d0e0e597c05d8a1d375a0304de394f1144a3c5c0ee81d903aa074c1ef83f3144e5edcc2d9bf5022e66a4bd44f6591121df44b1847b22066d2c3d6923d0f8640b4a939447ab9e5ea285dc9cf254e28acb678a22b32302ec5148edd254e28ac5169991145228ac4d68a2914561f24c155991b3221bb4379989ab78f288405d8a1d375a288acc9c70933255d2e2d7974b378d3e5e7cb87b4a9e34a9c5158a2d113e274c4fe94f10be217cc8aa96cf144553c605d8a1d13fa4ca4511512789a6220489359938bc6664a7afc8812b013d2e813952109961b1ac5dd71d20c26b42a4cc96529315bbe2d38a2d11f622749df597f807665fa786d98136a16bee3ee9afa9dbb4a9c5158a2d11f622744b199c0ab131ca4ac4533f944619b494b59a9944e095418990db045e5244c2282872a4d4df6116937ca6034c0451658ffa472415431196fa9e2f3c5c5115059911254a2ba7da0d3395652e25d994aa1bf4184c0e5b51b0ea42949c9579b92be2514c875bd78f366f5a9b3ca1d0ac621e49a74f178cda3c5a9add35b159a4d9abfdc5950c256b2664e9a6a9deb17c47f5536fa5824dbc77a94829e2f3c5cd648707117a07740ea946d03a602bc05d82f305f6287444097fb145a5e6c51688bd1e2e6d4405f80c1246a437cc0e579bb6a26fb4db08a2514065a2cbcd86ef0be217cc2f1974f20c241649a7971f143e40bcb6a9239225e289cbd494cd266a63fc7849527078a66a2bcdc0bf018248d445e981ca1bf3c5c45e9b51140602ec50e97fb11020bec1799ac90e0e4a9c51581dd28da074c2f885f30bc65d3c83095a52e3e287c43194a5205e5b54514851b24a65ea4a668a27206a164c784952721be66a6771937e9e2f4a9c51580c1017e3c5c91a8a2d135e273c9ba4f1781762874d648707254e28ac0f081dd03b20754a3681d313fa5a2cdf08f1733525e6cc3a894b267e12cc76e8f0d2dde418276ec1e1254e28ac4fe9be103a607540ee9ac901762874b458f17335228a415b979b144e0c4c185987512964ca476e888b225e417491c98d1143e288445e98bb12c628b2c5dc9371f1662ec7a580bb03c20adc51383130616222c82e9239145a22f49538a2b03ba07547af902d29e25ea479790ba9ebf28b405d905d1f16408c3bd8ff1139e20727a5d07b22a63d847a5818d247a3d7c81683bb2f52511c79794591eca6782c0bd4d1144d53d6a7a8a1ca67f02bc0ee946d03a6403ccd3933f1e5e605a76eca29144e0c4c15b80af0e0e07740ec81d528da074c76e936d1dbe57c2bcdd2a7145627f4df081d328da07740f09ac901762874b458f17335228a415b8a2706260c2c445979b33be1bbc77d9060b3bf27f445e929a9df7133c9a74f53abd66e3abcdc1e1017622f40ee81d903aa51b40e9902f2f524a6c786cf0d1e1228a415b8a2706260c2c4458a21143a1bbc2f1934f20b2287c9bf912f09a648e40c6979b31fe289483d8f53078a0fd4bdb8efb33be520cc74c2352a4d66a605d8a1d254e28ac5169673015e6b2438388bd28da51d499d93e910e221bccd498e9235e1c7cc6094fd0eba4182c74ca2b137e51d4938935b0b1a1d74c4490611f0a24e2cd4d2a7145661d44a599a9143d3c5e5169673117a28ac2ae855f0ac2158c78b949d137e63a44a489452cfa4b9c4e493bd0db253649294f178ac6158438388bd145628b4b398f172cfa2724a8294d924a53c5e2af855d145628b4b458a211e2e157c2ae8a2b135e657278bd2530b265c6aa82ca2b136e164c36c9296ace7275439889612ce565765158a2d293a28a445e922332ba4d94c2082b7144e5334b5f8a1f06264dfca93818b07963b8ac74ca2b137e426cc749270a9fb28ac4df909b097e28749ad94fd235e58dc7c8949d0daa652ac5dd0551e1a62eca8255f1b34e57c479c904b27920f1496093731e2e6dda76eca29056e07740ec81d503a608bc11a97a91e123c34c7f8edd26f2498c1e28f2336b966a651380af03ba51b40e999a927d23cbcc0b99d2a9e35e748c69b98b5934a9c0ec81d528da02ec4fe8385117a28acb998a1d145a289c444896329961df4de98937344611ec37789493592))) (q (ReplayFast.packedGroup 6 0x7d409783a123c25ccc99151e1a3265f0cc389850b0db2884e0394db34fe504a991d323290261b40bb58158f3e6052c30ca1d17b2536c85b9b08a8f7097c20f866d29b62f6c85b95b928f63134ac6803b37c2618451557cdaf9a52845ed90b7282656e4e038c4d2986696c51157cdaf9a10745128cb5034a3304511947b19ae19b485b8ec717b668cca6d91e0af9b28745ec84f3216e504cadc9b09380e3134be68fd0a3c328846319a7323c231aa7e8d4c3144950be018814704c2635a7a6d0b728255b4633694daa5eb27f445292f4b02b1204c0a51e1989a5a5aa3dd4132b72701ca3d8c4caa1327f4382865f297e178cb4784f92a124ba2d2dca2519664c5485d530781da01dc06a4ec7b0a63b1cc589306b2f7280ccbd4f598d9a652ac92c23725f5653689785652b755ace4fe88af2d65406ebd78a28aea7197c4fe968ab847674491e896323e224dade8c77d1ead600e4579802a33b04b408b9152a23328842f38a210e5a4462a7bd4f703c96b6e51184bf2db55016a029adab84309a4c9b520b943a0cbc9054fb190623ec4d6954efa8da273c28084f909fa53bce10919d07b20f548aa877d220e4234ab18963247a3f4c894888b25d6289a8ced19d0dea273c27c84fd220e1bece1091551342495c81194ef0efa140456284f328da6f448ce86f509f213f437d9c2122aa408c280946d0832708c51482b72d7a289ade8c9630bd6178c91e9c1d1442287cde8975331c204d4c3a901b329a1054206900d1116649482a908cb24b1df486189a1247a6384c3a925731ea28a415b8a2b34ea288450e8a27324a0c4cb30939b27923bf47ac8f3d1dca696ca4191e100725b447a69974b29b1df486189a124ae48f4c709875274a5afcc7a8a29056e28844b18a1d329a289c189942f2792222c82591291fa24f5a806c77d0f6a552c8065c238efa626c5158a270bd6097c510814f2186501ae10c5f12339707e4458f56adc716acb6558d3b1a640928cec9cf09f213f48ce8a290f9227f488396e3144570763cc96d4b6ab1eb4cfecf9133f94676a36850109f213f420e896313fa441c15b98db126e5af45135559b39a558aa77c41d0dfa53bcaac8a292072288aa77d73304d227f4bd55bcbb79643caa1dc31b04be0c12dbdc5a522533e5c8945893944225c4c499089204d5b3e5158a27145208ec15b9b72b7a3258c4fe88af139e5d1cde891552d9e288ad2dda5b2ac54206840888b36f56b6ed6d943aaebb1074dc4567186120f5c1825c1784be43ea905ca1d009a482a80cd7e125f5404e7bc8f733119697e51483232d5e4f24a66823b2e6d4c964a39324b0671e64b2b594d92c64ee2defc37130e2469aa5cd4b937bd5d4eb1998e12ea6430cc3a994caf3b28acbce858d11c64d92c41cfb329395dd603880850572068cbba5371943a02841069764a73b1c449e85837b06e28829c3ca1d17b6652485b8c4d2b7147963e391e49e4b5334a635af59ee24554d7a529da64e00ec9ae5983a072288a7cbcf970f556e9683a911ea3eb222c8c7877d22aa47d2ba8d75134513b8682a8117240628927eacfd51fba49c276cced91dc24702954ca232f9e4aa2bb3c79b0fbe0adcbb38862af6b5ed428081e2a1173af475b90db211559b633287c92cd9517e2d79b82b51368a4d4490a928bd4fbe18d93eea2db28b44b2916cb1c7412c25b98e3374961b6c368a28ad8b57bc7c89346a12b3bf484a93c8a9c72874acf94e3204d485650e888120c53bde810803336c94a3e44e928eb227276cc8958c9943e5afcc6493ca9e0327ecc3e52f184be10641c452fd9442454c97e92f09ea3095c0a49180a30f01348c3590db21a2872b72c5012dc95b7e3e896deabdf57bc2954ecfabee11e43194f03b1262b3cbc44f15ac161c140f44f1b865e02ec15b830cae1f431c2119178b8332fc45f797550ade640aa84c5a922456006b998859061168e67be98b6a91b288402696faaf2328ac1d08a29047663d4189908321b66dca80ac7c92fb945be50f894b20e14e069c0907aaf8722e483a88bb2f85466e9869b42a49353349134ef186360954c9b512d825e44b2d71c13d2399701e5108c6126663b7ace9d591346d6336c6692709e1b28840978f0ca1cf14048735171a4ae6f648b89570b6bb3f747e993ce9e475a24c6c5379a99a4d02cc8d99114596c664189b18af8b5f145105b77ab9a546286fcf6b1ece437a8aed12f22b95886b10940ab2bb3c3451050538ef664bad12da2520a5629e3be8971314d5bc63be96f0aa0b227cb6753bd8742178c50f54fd996a32f277dc1f7081e0e94c6859df8a8e152c8815429862e6caaa13d427285242a46c356a5ad4a2872dc3c77d370d60de4b89836a8134304a0455f189a622242ad5147a8ea48f48a3542fb33e50bad21da43339d5d163e297449dbf31acd1958d5acc20c6cd95535ba6b628aad97c86909f66cbaa49ca032fd647c4a4959958836609c1609994a97f1c9ca5f57b7a04e1f0ccab5b5980e64e52a78db7114593c5e0d29646b78f273c3e489a0ad8704f405d97ed14454d4e9a98a2ab0c3289c18d98609f973f2c51351479112451cc4453bf945a4efc57f93c2b77b28ac2c98fdf0db21b4cb3e9364ac2b3dac50e87332c2a2204dde5a5592da6952ae7c639274d42ee6608cd6a88f15ac8135c1b8e4a1cec51c5063943a) (q (ReplayFast.packedGroup 6 0x3dc4d4d545f94421de41a48a2b28be28941aa83d107b622d420c902f2d966d8c45e983312e23dacb6599c107aa0f641e883db06aa0d245158a2704be16944b8877b205e53bc3f089cf0f2e21f489454efa67a1f8451385af144a273c4b8877b1ee253bc8669ad906060c048fa8a29308e222ca4e89ad266e5bb423e928710561eb496e94d5208660f2db1d76f041a5514db180892d05517e51689d128bd6fa61f49be8b86f1064d955c35b676523c50f584393ee2584c215c3384be6b62e18c39725e149a69348a26b85f289c12f9478b85b02a4b4d5c2b944e409486a998cb8534304e038c4eb31b0c6ccc65c2784760984b8a59d398c2674ad52dbeb34356766d0599d9215342a46c156e7943a0cbcb734ed3a73e4082dbad02126626dd2a60d4c11439649651382a732493cae77c8f2b1da54bfe51382a7046e4bfabfbc46f22993b4e76997f6aee7409cae2846f2b4e15d49d35bd784d20eccd8d54b194421cb42ea932cb0e74b7439681e2b3e7106c1a48388a23f58c40d2911f1445417eb5f859514560fa482f4f3ba906056c11c8f3b27115aee91e9850a78728b49e196bb33e5675e45e9810a1834304d1999d730e650228e7c88b239e2a7c1825c258176084c0f15381a70228829f8cc9d14466414ce79315196a686a7e0ca2d2cc2096ca67826121f20954a2e831b1f8228849f88fc11442097ce128a2b113a5984815825b299e098487c82552e660c6ca589bd7084a0c1c4459ac32e86287424197731452288ca359aa4a7e310749f84fc1883a097ce128a2b12c6517412d94cf04c25ccc8e5998b143d536e80b94db1f82207ac41d88329b56f36b3c86d70dc21ee451c51cbb7ce4a3ae12c25504b6533c13090f92cc2517418d9323384a472c20e9bcd27cd472ee12841d2cc2098487c825504b6533ca2e831b27e22882de6c20b083a258c81597330efa5f944e78f972e8648e4c2c912f272a031c8ea99d1099247c489e93b9317a6f329f8d7332fca6b0cba18a1d247259049f88089018e472a76cced927197096b30826121f24c8c81c8a229fa321f48945323945208ec1f48fbaa9b7405c9e052a9ab324cb2d3fc3f307ea58f2a3dd3e51f725446813949d2a21663601b94aea3c31f94bf35695ad2a6bbc6eb52b59442013410992b4aa1328745ec9508b0c34554bf35509aca64312a5fda3320fa42da8d5d15537914bbe97791ab13396c26d0d907d2c7d56e6c3883b3127d62a626498a8a94328a44df93aeb0db3274a02548d9442084ca46532ba6565712d90d0f33261507ea05967eada32224c2c5789af1243cacf4d9e92a4145ce51184bf137e45ca898c1c322614e0e9c18a8f27095a8ecad8f212d455cb66b38a2734166764b348d831d92653c6b79a1f2e5957f63cd95fcb2ef28742859976a16f42dcd1999d730e653a2ce9cf4d18d6675ce038c4f29d1506ea0d99d2a0ff505ca05942134b641fad45d41728165084b3f907ea9ef53dc51154e3a9c62882aefd5df145945c61e39170a09b3d3482659d99b3a6762b07cd9d2c1d67566ce99d4a84f366cb075809b012509a853d8091b11601ec039426b593601c6c450cf99aa433ace7ccd5339d416e82d8caca58f4b1c655540ba58e32b2a0bd2c7282d58feb1f940aa19358fc65450c1a1824322a09d0c1282542de85b90c8af275e4c5165b1fb63e289abe6cf792f993b3e7678a1cb177197cc5d50b1a1626b22ba4c65f2e9145463439150af235e44513516da2da288278dc41d1e35460612b91809d73098475c59b9b372288a768c04b1da146ce33491b2b4d742c4d355acd95326b32b71c8b72dc570764589c1cb193043cc644f018fa23c02781cf031441517ea2f8a2ca30f461c51053ef84aa4fbab61c41f2d8568bed178a26b1870d44c615b7f9efa6dfadfcc7db37f15aeeb5d8a2cad975b2c5165b2384266c8a9cfc259273d46ee1c791baa3d347a450e5af59ed66bd277dc3211df56bee4409afaace727e4b3959d19ed26742cf3c7c733cd5436331950cb4733dd4d1c5977b2ee2872d67c8812e3e218ad39d42f083a69ccd6782c12a996b1e12f8419358d5f36ae2858f0c255a4e6b39692a84b31ac7639a32b14327f4c5057c18bc64124df391cd373e56fc15a97c0aa031f8ca8059d3a842674ad71c1f535c541fed1b907eb3a7674c83f50bf84be492ab49ca232d2642fc66f94252f9a313cb4b92c7193a32acac890a7351642dcdd68bdaa25b17acd2a5693af9a313cb4b92c7282e508464e8caaaf9b5f349639413216e2f6482d8c6101425a5c62681f50076318c18d942f14463274a0d9693225a5a4c85b96d117b544b666f912d217e25b42ec9863283e58c451187132b7e56349c9822f046228a4d908a2aa83f28946599315283d5a4e21289fd2d255f36a0b8c9d1956508485f942519be5644be689fd19bd5f36be6986d294219d43848bdb216e504cadc9b09380e3134a5f9bdd2a12288ac36ca25196a33045118cd70cda61b4511866d30c23b1cd199853329e0c6c8f08a23285e66347b48f671ed651ec9449a7f36116636a17825f083e288ca3d8c6318d65a5c626803b331a0e5ccc592a9145208bc9a051e1a5ea178c51591e129b62f6c85b95b9189a00ec0fa812f07424c8cb9997ab1459478697a8a2b1d8e68ccc29994f0636318cd848c6b216e5a5c5ed8c4d0076) (ReplayFast.packedGroup 6 0x287499e920b20413bce50e80871de647141768eff1df144ee5158a2907d20e8411d831338866dd412a8f2121aa5a8c01c8282b82728b4e09913b1f8a4552e2ec5f132d970567608ebf2cc263f2b28da292c1d5fa625c97e8b893533c91b5b0fb61e28a481c8a2cb61f289cd87831313fa6f84515823b389215342a2847b0902464cb289075244626c451689fd0efa70548c7914138ba4e6ae24dc490c4a6c3c513831313fa6f84515823b0e0e28b44b19261139e22bc81c91f326ea67048af87e50fc65ff4be590611fa6442c9cd8efd20963f84ce6999b27120e0cb5f8f7f34b224fc99f8f6927264db48058fe32bd63ce48128f1d021e6324957865b289642627f0cfe134b2613ae24ca27361e712479e8a1d0a9a15142408a2d1dba5d1a79ec313145a437e4fe9261115e47cc3f287e320c266dce22c25f34b15d1e18989fd382a463c86c927d2e8d7126d879b531459524612d9490a19f289c189823b36ea710cb98d84f2e62549ad87c41d361d51766b79468a9e305840ab9152b8bb4ddc8fd5c5fb5b2717ad87c6f3145a6c3c81c8a28b61f28b4d879c5d29e2289c44e86ef28b9713665a8cbd389a433a7a9c2b7144e0c4c11d83e928f23d4ca405601935e5802dbac23b07d23bf2a78dc5d140653c2e2eca2725ba28ace2e8a2904760fa4dba8729143a7124abe8313056e5ccc12a825b38863bf4e209c4521be0e84d3a98f51e425a8c79e9661267a00e47748ee521a64e3286fca2738ba287ce249b0f21bd711615b88bd06a2480c99e8a2d0b4e1ac4569830712c61df44458f9738a5437e51499d914597126dba9b0f389222f4516887d33ae480c86f877d2e3e7112e24ca033892289c51583a10a026dd43949c5d14520fa411d92dd247263d4bb3979106260bf417c966126a371047729350a623289c12a9790b8931c1c2808a1f1456178cdba8a030e561c74e2e8a29144e6c3c3cd887d2ece71241899c4120961f6c431886d10ca4c42dbadc5d1452289cd879b751e861bbcc0e4f438de628b445e86ef28bb696476e90ccb03b6dd451688bd361e6072972ca29064601cce205b75944a28ace2e8a2907d26c3c513870736ea0e84d0e92e52d7e517451692390c4a6c3c5159c5d1452289c1d092e5025e3d0aa2ed79106260adcb99825528ba5984e2083df20563b9c82589fd202e28b4b19830726aa6764c7089630fc2707444589ab20196dd6e2e8a29361e289c50f9b7533b228b27a1ca030a02289c1d083e904764b743778edd034a3bec0f781f102b2058c886976730e20f7c7da88af07ea3d0c49b59d993fa178c4579a591dba4332dbaca1f361e6dd29f8d9051d8e4fc2e25ccb538962892a34cd6728d1462e6b7918aae5b32d45128d67323e5cb4cec95ad27e235bae2fdb3f0a4962ae9dd82fb2b955aee4b196baa8d351a4c5595ad343551a66b38a271b0662acd1494693435717681c8a2cb8b73f0487d5b0f88321bcc5139b0f1452716c12f8edd2199716ee2d9b7114596c3ee2d9b0f1459715e5158349144e0e3ce2b5c5b944e28ac1a4838f04be5b3c81c8a2cb8b31f1ce0e5c5784be5b3ae2aca29144e08ece2199571f963bf4b985043b43e410ae29d1fb103d47b6d0f91ec9f230b84b585c458d621acc40e54dbb76a4daab17ca2d2af258bac41d88329b53e4e7c99c449f2b3e547c89360b8a351acc44507b853241eacd9c2693365462e85399d8b8973274a8a9c4a9df33be48c55c4f996a32f45129ae9219e3b1ce26cc9d3435712e9f88ec732094abe7ca8a1f296a4abae24c95d128e24eadbadb9114595d1e4b19746a1cf00ecaf590e6b75f28ac513823b375e6dd2e23c35131e971167c8852cb757227cdd55c43945208ec1f4939ab88328a411d83e927914cfe9eb933f387f412cb575a59ae66258c49b5a6397b642dc64e8ca7197a288c50e90cb34c669e4d2c4f19834a3c62e1eca1d010e03b48e25c3b945651fc9c55ba1b742289abb3c87d2ecd470645e996b070e24da76dc3a1144d3b5e76b8edb238170e6b1f97251ace289ccf69469258960f63e489a0a9fb288c64e8665194e53f2d08c349342228aaaa1c2b70626550ac29d9ed329e614c934515da1e64572821ccbd27e1535611d8282b80322f4e0056ed8ef23e5adafc96336bd47d6d2d8c9f2b2153be76e91b4b59335bcd64518186924602c19c41d38493c3e4448f0eb6f706bcb41581fa812686cb928d7b33da706496256cb88321de4b65981f14560d24513825f071e5b3c3e490c30292501ab67ca27145628a41f483132d9d51363bc87e11edf2224ac0545f9fa644a2dc9c5a7121a23cac0fd81f37261d747f7945f139e289c12f841914520adc189830b111622d43bc9579293a61c4ce0581f8f326bd2967cd71259d517e4b1879937261de420c8f971116289c12f945f14520adcc0f5b63a5ba1ca40f151d7a636475adc9c87d37261de43cb88b512c63e5ca4e99c0b86f097c18d9c36ad973dac7b896cb36c628847b7944cad9745543bc88b50f324f1aa26ca27205e1de445a8971083251347f78fed299a5b2aa26cfef1fda1de445a8a2b289a289c5149b7b1d855b2edbd89cf2d9660cc2d2825f2d0644a41619854b0673b0c12f940714516dee4b889cf2d9621f4dbd517793a245dadb1ca1d1112288450e87993489517e3e4944c9edf3dbc510945f143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6eac20c9864b7572894dd59b89289670849578a27143a6bc47b695f0a8976eacdc48a2538424abc5139c35211e0d54d965b89944a6eacdc4944b14594abe4e99014b7136eac5128a2d37123db43be89db144e0c6c12f889d00760e5c957936912c61f1443e96df0f8658badc4ca2d144a287cdd58a272ec64abadd5ca2514526eac32f960137116eae5148317384228945169bab1eda0adc91d9c33143a6bdcdff946d36b6289ae19ca27145a28945149c2137560adc7b69b5f386570865128a2d38424264c358a26a133512c5145af1b86a09a4847835335e1512ecf58a1cb843280c2109c211de2289ae10c421145a2894e108a03144e4abe3be865f2b6a3db4051831b04be51dc87d91cf205a62d44b1923d0f557086c328a03084228a418b9c21014628b415b98691eda48ecba15b89b7126192c35ca0330ca097c057986ab19321f4af5c7770f6d3f8e7b99a24a71f4e3c886905525ba4f4a99fd17b222157c64409af6b873134440e55adab5a70e2d7bca1d0a166bda7d1cfa326c160d60209152aae7222427991930cda1c1c512957313a6134c39498352a0e57c43f088b90eee1e6481388291ffa4f1ad40c2553501666e5168f6d36bd64ee5138a1f07424bfcc9d5c47b88e28aaaf8c47b0abe57c2dadc313056e4334dad9bd2b1d3289c18998e8a173318cd429aa71992332cd1c99ed0dbe6922c48cd7b17b66244c0f5c19b83242e2885dc192c7d5b9643496e4b177494ccd35abb93626aead31cf7f34c55b7e3d68ae90f61663e44e998ea6df54f4b8d5bfd808e6ff2a3dd53d28f55c262f09708b27764ec8125b9baa426d12862c8e51f2d6a96d529724b60f504c6359b07218a6e6c9b759d9a5265c92a55ca2b137e426ca4e94aaa4db1d849365505b8326a9ac48d9ed3472653cb3453f9a04248d408493f8b6236c4486a58b1ab5a62c4c4850a992ca42d2a13d4272152583a7bfcbf10aea2fba79dc5eb12da68c2779c5e3129a27c4db6598584b666127ccc7051eea3df47cc598580760e841189340a4d34b343d655bdab7a289a765d73328f142c62b280eaaea335c46c19750a197432c8585a39999668e46644ecd9d9a3b2c93459f59ee63dd4d2450d99ef63df4d2450cbb162432a86fcd67231561963369864b7572744dd55b07b60e4302c48d8912d614e5e9cb9026b2eb289c01d8323047651e45499974b3bb47ece2159c3945a258cce1578f87e60f7acc7ca1f0e0a16547dc9b1ca15b280cad256759f826caad8eca2b143e178c4a5859530826c72d11c9cf2a61634e91c90550c464e3a95ad2b531a53be6d448db6a97f31aca5f586593fa6f82b35d23920aa188cb3551a3a0aa4e027b6cf6d145240e45165043996a410a7e9ca2d0efa258c9e08fd321196e6e864907d343d6d4e2c790f2ad670d24a03545f939e44a2cc6ca2704aa0ab4cc65c4f97b242dc50e9653324e3d34a0f9c4d29e6287c62690c9389d3db67b6945f145a5acc7b69b53144e1074dcd56b38fc65acae29d4cd26b53db6a2f866b1ece3db45169c530e0e517c3358edd144a082c259902b144e0c4cda98a2d24720adcb5e81a5083a468c86692eb2e66096c13096611116258c3be87b52d12045c7cb98651df228ac44e91cb3446287cc3a9675266a454c856815d331e4acc9c6823531065e3ae29c9fd32d9517ea2f865f38a61074cee5c5393fa714c27e97e8b8a728b44fe865f361e1c1c3808f8938b95fa651688af302265b2ceed45f144e6d4cdcdca2d2346258c15b83130e0e1df476e97e52d7a636c7cb9529373628ac44e99dd33866644d1188c511825fa2dcdca2d13b61df44b188af234e480c7e99003204e6e6c2659c533885517e5129b53144e28b491c945f28da13cc27e90df28be28b427e91f1083a436286fc66d21be28b44b189fd0cda287410b91f1144e0c4c3839c5d28e265b48af89cf207247cc20f893f34b228accfa998520aa6f6477981df30ea08ec8a9939326da3cec50f905520c222bc4fe841f03be3dfcd2c91531f864db4bd38ee3032a4f2a86fc4f3143a0c4c86f50d9b6a613cc50e8a271d8628b4a36896331b66b92b3ac6232ce9517e5169b0f0e0e517c33689fd0e023e24e2e545f883a517c516877d12c60adc513831336a65f9476e90d924fa3e5c3da98652a0a28aab3aca2d113a258cb3a9909135e2314db7550593fa273ca8287e12c6561965139b531dba0adc189927d21b228940d2820b145a1df44b1923907d2273c457908d2782688c82a86231fa6400c4639875204e40ccc3282b71dba4364cec5865943e04bc77c933522a605640c79864a8bf289cda991a2a32328ac44e9190a347095420e8edd21993f367e695019f72409ac55c4bf21cd4e7632585610da64e72da9ca2d0cda6d4cd878a270e0e19b42808a010e023e24c558a2d13a2540443e877d0fb6258c3cd91a3225162ae91c9b0f0e0e19b42808a010e02187c0a58a25041628b443e877d0fb6273cc5588af211a258c3cd945f2ac5540676e841d0a021f6ca8096df145262ecaa1922b143962ae5138255238a28ac2f193bd143e40e499a98ab219f433c514581794563ee4c0b4ef984163b740f751c58cda2804db85617935e4d92c0bd49d302d7136d0f9c4ca03f407cb0b5c5594520fa4e2a536f997a4fc2d87c6ed361d5e3e51290212f1e045c9b79152a417) (ReplayFast.packedGroup 6 0x4b949cf8a1d0426444c50e92e5273e06b4d965113ae22050cd9652e5883a4b928e7c3ab363565ce3be887d32e54b96516949b143a028410992e52a46287c8e7910502925554889915b2c62582c51298ef144e276c3be9ac70f8a258c3cd8fd0a39f28b43be92e529362874a9180a10426287c4b191cf145a4b94a4d81470286287405082132a46287cdc889cf21f2289caa69ad903d23fe4b3051cfa226456cb88960b144a58c44ed9605239e63bcb808f2b144d63be36598ee9e5706b4aa6942f21f15c063e28fd09ff31df450e80a125d65f5c4458ff92e015f5e0fc877d143a02849759ad911165d0cb309859247244bcbeb8f2b23a95daebb59426a5cb526c50e8213014228a497291050292106caaa915b035e2894a39960114560d2451483e9144e51dc19190f13116435ce2a5779944a276c50e8213014237549a19a252ef241427d1cf9d1f45666e17293a0a5cb526c50e9523143e4b94dc88a2ca8bb359ca2e5c3785ba0b7c51b577990164c8adb9c94b2bae6dca972ca29143a4b945158a272936548c50f894b0142107415b954d285e60cc9f3814b02865ffce2d8a250a3e26bcbbc52e5943a526c51380a114521074c3482b725ca55340a19832acf31204dd35bcdb79a1eecb3c5c578d6a1adc40e549ba93658ece2b56e7943a028cb7352f7b5de4bdaa4dd49b143e28a4e1b8a2b32ea666ce2b549b945a715ce1b87db14522804515866d2936289c11d832310fa6e44e00838f27163c8412f8fcb2dae01dc9d095c937a16966b309b729dbf1df47b7507da0fa3b7a9fbca2906467102826d0b720fa4132ad0c8892b42463aa1fd441287d70f69739b0ca3a3503c8e85341a81e431a8e8d0c723a23c267129440a5ef46dc9648e1b2b814e3e70d938ead2b0dc4b4a53759ace601aa1fd4451c72431c964940eaaaf555c71656fdadfa50fa9c7d6fd1c596bae6e68ddca86b372ca1a54219b963772a0bd417284151167359444a82339aca08540f9cd6503a95ac0b32569605ec0b8a22aecb5d94d755a11917a6842829d053204545c62129170a3f347e49c75c5d95b27172bb3c5012ecd70b675e9c2caf9b3df4be658c98f2e63228ced19d14416dd6dba8a28ac031994b005c4bb896288a78ccf19144970061a49c009e57031c7955177a2ee28b2b0acf671ed25852969d0c925a55c2627e97089f333e645115491856a52429c1d38314555b8eb718a2cb18704dcc615b7f9eee6dfa9cfceb7273d615e2129856a1934304864557f94523bf4bba957ea53b61d494e5c57b8ae28b4e1b88af0cda27f48f992610fc6418481c8a29062e273cc3c8a2b2f964dd451397fd04765abc7f08efd1f76556497b93891e1259840689340b5d76bace1e888b27ed68ce15c95b0b17b3e5cc5e9026affb258cbfe9a930f3e47c2991ca1d01de01048405c57b8ae40e45165c57b86e28ac51482b713fa289ce2b93233466287c2f18a2d326622bcd2c5a339456289c11d83e928f20e84e239660a49312fc924504da09a68caa44c29b291155ce11790a4a39f5ccc3be925b247a473cc5a5433a37250cae1bd865386e530cab98a250cbe5802d39c29f052e0c22a6ac3a129a955cec329c37298655ccc328a2734e670daab9d573143970dee1b92f5143d4b9651482b704b64b94c6a5c37b86e1064c325c37b86e4b54ada97633676287ce1a9bab298e3cbccc555b5869228b433695b4aec76194bb18a1d386e26fc96a88bd37560d4c1aa8a2d1eda6c7479297a12cea28b47b69b5eaceb59d412f8a26aceb1df44448a27063600ec1cb967526d2258c3e687ad315267c2d8ed2d5145a1df41a983552ec628744449c37137e22f4dd58a1f0e0a289c18d9b1d143e165438292d5145a1df47b69763143a2224e1b9475137e22f43e294950a1652d4d9a9763143a70dca3a92d5145a5254a5a850b0f8a289c12f831b0b2a1c147b6835306aa533c44489bf117a6eacc51895112a670bca5a8a1d0a161df4334991938066584b1c9bbf20d64de4b705c2fb85e712416181ab21de28749ca912f20ba3f949a45c49944e28b43be88bd246a40a4018896320464da43d6957533e16cd6938953d366a6efce17866938056c76b3a87cd31526c72cf8c7c333e14de69939378b86f6194e1b8a2d14524b541a98355238a7122e1bcf6d30ca28b451482b7144e4b541aa835336be70daddfc77d143a222446e9bbf29394b56bb18a1d144e0c6c12f92d5137e423c444947b02663c9401d839726d228b47b699d112c61df4e289b4b0f5a16349bb891f25664d4c0fa9bdaa8f7289c96a908f2ec62874516947b0cd26744e28547ba5aa28b450f894b0b2a1c144df889d0bc651eae17ca1d097a132434c8fbd20b94b56513825f06365d8c50e9bab14524b54a63803b25c270bca66822f374228b47b69865113a6d7cc38877d11120adc4d797a130d21eb4d9580a9015a4acc0d493f8a5ab61947b68a27143e16544d792d504be252c3828a2d26a65334cc19c0b253a54f485e9340b307289c4d78a1f129628b42ca92d526a61c14cc18fed331e19accb4598f935e289c50f8a2d0b2a4b54cc75983aec628744b19b4aa5ab28a415b831b0cda4b54e205763aec6660c51651cf90fa473a9f2d53d1f724f948135969b2323e14cb45763b0ca5d8ca619baaaec761945148a1f144e3b0cbb18a2cb757)) (q (ReplayFast.packedGroup 6 0x55a6ab48149143e6e445165569945205240a381430296287c057956922ca1094b799569143e289c514823b015e050c0a390db35020cbc50e9165084a0954191814b029269cc148929f25f65a24aeb902b2f864a6ab79ca2b114a252c94d5a59944e1ea4148912525f555a60a181471452436c057814b0292287c51689632ad228b44578143028e28a486d80af144e0c8c0a58149143e08ecd2c973330ae1e643cf987f2f9569660a38a2702863274514823b145a1df44e78963115e436c0578de306460524720814b143e4a44c2892a325425a3470c842534b25f947d692572cc25d0cb18898b2de66d62ab4ca2b12964a3c899928cae8728a4039965520561df44b18a2706461094bf28f972e8668ec4f989cf015e36ccab887e12ef256fca2b9663225e55a2bbccc4d2d2e4b1c3be8d7b1b8668ec51396931ace287ca4d8cdf144a32ccd2d977b346e6744241937517b65de463191b9216e53a4a188ca72eda5cbc6b790df28d2557c6db97c71b8e46dc70d95572b824b248e85c3993a670e2be5ca2925365f2cdb95a59944e28a41918fbb34b155a67cb881f371a47ec3699568b86f503c8bc576198ea31dcbb096b1032e70da9d0d1932f8569468189a50b2e71f14cb952db87ca4ed2bc3c9ef2f0d6c0e44087c5360565ce4ed9972b6cf252cdb358438e6e2214c215717acc25c5a9f2d60b03ea4f9283ed07d21816eceb0581f537656b6672092c8b4771074d1d5bd58f366f52d1dd49b347606941059ad925b6289c9d087c525ca28b44409361273e02bc18d825521f253849f3830d03f20cb47af89cf238640bc3d191151e46679c897955d272a28ac06794af34fe58f486a81c326e5470e8e19361144e0c6c12a949b015e4e7cd1d820b35b243e41868329065a0694b88812f143e3c54a70814b25b64e843e292e5145a6264d94858f253a5574b4498b928fe08c41438fb52031470e9729361145a4b6c5139a3b293606949d0820b2e2204bc50f8255273e6b6487c80af1e2a4f9c0fc831b061a0cb47af814b0f8a22048e195a3225e133ca618f692bf6252caeb8a2b324a6cf4aae93953856033c88e9b11295d6cf6a4d9a3b034a082cb88812f143e252c51595d7144e0c6c9b08255015e4e7cd6c90f9061a3c5496d93a10f8a4b9451698992d1262e41189b3ca3874d84513949b015e4e7cd1d820b35b243e40d29711025e287c78a92db27421f149728a2d31322204c2c877f317240ac8e18f6913f66b1a8e1d2db25ca526c5139a3b27422204c2c877f0f8a28b48e1936104aa02bc0978a1f02960694c67939f2fd66bf4ad190353652663488995d7324a4094aae9a4b2d116c460e19b10a9875facd7e529d944e095418d903536524354e1594af253a6492c5cc12f143e052c4d89689349628ac8c885953171444e50f858f36da4d7c4f789f70c9a444a7afc7c50efa3d7ad1dd2db145a4b94cf58a24a5b7526c96d812f34764b6c5138a2929862a140579522a14338e485054c394520adc96d94c329364b6c097951b34771074d1d551ba5b64b945169a8d26c228944ed84d314520c5ca4d81af150a04bc51480af2a36523cd62960d26fa51fca44537da93606bc5428a2907d204bc057951b291e6b14b06947f04664df49d5829d1dfa520c8fc5425996a507ca1290baa5b74b6c50f949b034a633c9b08a292eba6e4451652db883a4b6a915c7d924554b6e057949b26c2289c9cf8a2d143e2894b028a292eba4b9496d8a27145a287c512960513b64b9426998e326c2526c514975d113a16544a58f8112961654516889d26c24e7c512960513b64b9426998e314525d74b1881ad035e4194828912b21ae40bc11796252fd64b7cd7e95392c324fdcadc92350712527caa897f33262582c8fd981724ae5baa7c0d3e71f02582c0a4814b2c3242cca9e87a32fd65c7cb048f552bca449cb6952db94564b6c96c971136c6084c3ed950aa5b328a49b0975d145a0524dc852db945208ec512960513b6134cbae9631035a06bc832905121ae44ac81793f72c4a5faaa91ca2d14562274191949b26c24e7c0fa8f17144a276c97284d3025e548cbae888125b65fcc96c963127a640bc11785ad2dee4294afa949f945628944ed84d3293e5314a4e877526b63ff4c9853f7945208cc89593f72c4a4b7ac71d361145227ecbae5625ac4a6becc7183c92aa13e064a58a252c0a134c440949b27ce5c44db182132a161f743ec971f25be3e04bff53f784a628a4117902f0646134ce2193f7069e412caa896252e0264c28bdc72322f5542e51284d31102542ab80dafd23f5542e9159609144a276ca8593d2b0d31c8c39b8a38a1f75584b9f56279456229cb135361944e4b94a4d9361145a67ac512820b034a43ec9b0949b25ca28b4cf5812f144a4e840d298cf3722287a87dc41d2e214e86105841d015e4e848e49ad9028e43ea9b0d361144a61a4a618a1eb0d3526c9b08a25034a633cc349b9114594d86c3492e5145a1f6c76f554fabee553c9b05b39b6724f52d91c481364561a651492e52936107405782b730d255349f381f5143e4e845128a2d33a23b7cb029154a74310741059ad91f815726ae48077274158963ee9624b5fb5824d7e4ff99f3a54d2d6cc143035a5c42bc3c8670e2a5e1ad63c9b1115e61fcde35113943e4b9c386911b26bd4b96513841d2936) (q (ReplayFast.packedGroup 6 0x28a4b798317293602bc4e79733253e22f450f842530ae2464497908b367258b415d98cb2d122664abc9711135e3c4c51597172d3648e402396670f5a4c1450e87c326465682a17db47235650bc91185df25365abc0689220a0ff41fc5148a2d253e22f450f9a3b2936258cc288383070a5ee451298b32c6250beb7989cf30f2425abdcc385070622f433289d130f25bccb0e507f94524a7ca4d842513f602bc18b907f2a323ccc15c968928de3c8c8e697c92b1a41bc06997b8a0ff41fc5168963293627ec05784251452289cd9c942f143a6d2c91c90b7292e6f0285bda3b13f6378c6d9949b19be41fc0578425193a3134b4b92c71452289cd9c942f17b242dcac89a37143e28b450e9ac318c653a4a3496051edd51a6e2590df1af632d46b38d6f28d236dc6e18dc735d65f1cb499375237250d43be89cf12c64a7c45e8e41239628ac70c976d1c4a3f4ca1f546fb47628a4a4d89fb015e1094b5b8a2d062e54644e7929f117a0ae4799968928de266492b99ef143e28945139b151de20954d7f8ed327aa28748de8f132bae4884269888b2cc64db49da80cf1046666cb1e53d5a9360c5c057951905724a7c79996892d6e68ec77882551da646f4789888b27aa5c42a1fd963287d50be0579a33285e563479151cb815e4a448e59049326d41fe5168a1f144a5814a4d89fb015e1094514929f1ede2874513942f20fe555478990dca0ff370c6d9949b19be3134b4b9a3b145a27ec0578a29084a287c51296051ede2f6c85b907f2816696cd1b937523723274653972f21be50d46b38d6f0efa32cc4b18d7b1bc64a7c45e8e412ad228ac70c976d1c4a45dc8d08c6329d251a46db8dc735d65bfca1f5569ac0a26bc948956934015cde51597370eba597ac65c213143a082c512888927a9709ee138a26a53f526c50f929f319628acd1d88a5129626bc2ca936529526c5c51696a7144a02bcdd9961f2c6219c4b40946f327a44cc46e98eb1fde54e4c3f51339d7a44cc7f692deac3f22949115bb3943e4a7cc658a2b347622944a589af0b2a4d94a549b17145a5a9c512949b041602bc212946f03ce6eccb05892f12466dbc7ca8fa32c3e273cdfc9570ac3f1ec43bc88e12c3e55c2b53da3b114a26bc2ca949b0cca68044e896a72cda1f947f79bbb145210944f989ed015e0c5ca7f96b72c3e615c44592dd0416084c4b18a1d2556531486293deaa734b7ca9c8f852ffd3e9696f929aac3f252c0f39bb32c3e3e9496f5bb3b766079a75ec41f084a6142aa7c9d32a9d5dd6bba9024b4a313fcba2516b939a45aad52d03135495ac66e98dd52eae0b8441d96b134a15c5eb8b9020b197632c4578a2cb197526c057929f143e68ecc658eb71d7a3afc8159429144e0c6cba18a250416068cda681ed327a105c0f98a2d2de66f243e487e50fc228a496f8073362a56c4e2292f934be595450e930b24460fb479f866f1eb65f84bcc9c22ae871994bd789d3244661e451480732d5d50a6c65902b1d7e3af475b949b015e4a7c50f9a3b084a27ec4f6946f369a378c64e8a252f5e28a418b82b900e650a48b29857144e593c97c8e412f5a1f8496f92a1145a258cba1928f1c31632e0578a1f347628b4b7989cf319668ec51689cf2de6526c057929f143e1094a379a2314520c5c8af98d9239a5f24b058a27367256fcac68ed331aa0c148148031285e0aec4459221272228744b1877d22fa6f4491c8ed12af2133c7fb8799125e48f4afd9322b19763ac3e487e50fc61f8451492df062e28a4c65902d0cde289cd8a96612c9e5f2aa96d1fb204e1dd4a9658cbb1965212991d575204d64de0579b392b7e56340188ed12721457e5168a1f144a5814d1d949b015e4a7c212946f344628a418b8db32de6378c4b1877d1ede28741099c25193a558c8af99a320aa64dc5139b15367250bc8108f0726460aecdd187e30fc2593cc2b8fad2fca4b7cde98f97251e3864bbc5323943a084c3be8a29062e68ec4e780af34024c8c92b89af270a6734def95c901da4f92a1fd441287e51147198e35218e0dc497b940eb26f64dc026907aa7cb6f44d69888b225e53727b7c77d289a3dbcad096b733a167be0f999eeaf930684c6c554f93f61f6cc7555c994525724aac5b399d763b0412d969aa7ab2874269866513a64f5496e97ad36721a24342954eaad317948aa5b15a99a08ec5158595135e6c5294fd29f2ad255ac50f929f145655a4b1897c8aad729ec50f8a2b129605240a588a52536109405789b10b2a52a49b287c92cc63c54ab593e52a7a5d647ea898521e65c4c7d99ad2a53f68ec94f96f314594a7e94f88af14594a7e94f8a2704aa0c6c0579a3b2ad21f244d88a7b0296052450f8a2d3446273cde489630efa58c4338866f32ca27cc7788f15060a287414896d123c652bc993923d22371f2450f92a325425a3497d92e72186446c98c93cb090241ac34085310a7e4f4294fd29f115e28b294fc143144e55a45169a3b344658c43e489cf353e26c4cb29bc913e602bcb31866f0ce248f453d97af144a287c78a814902964a840a3929f2fae258c3be831b1fa644a44458889060a598477780cd2e795f5e3be8963139e0c6c3e48a1f2fae5f948f19b4b2da21514299912925ce1b4c88d93d0a53f0c6c05790db2d365f94b309a73a66e515e8979456ade71f6c4fd88af3791) (ReplayFast.packedGroup 6 0x6272c00c9fb37c158fe5e28a1d17b2594cb1f579398c6288450e9653361142d65168963234d432e2af96a89dff698c77f90cab4d7107c05d91bcb4c72f6c65a8bc528123274d0d8a2534c669aaae7cecd21b26faaa33c55f28ce573ac4ec9cf0cca16bc269989d216a1b2c7a5554fa0ea553ad21ccb5178a43045ec99272192690adcdd0c9197947de51286652cb263ec36491f69fe728b44b289cf0b4a3fcc9dc55eb92da121444495eaa15328b44b289d1215216bcab79b9b2f2554de2f49536a08b4114811551db00a13d4a8e558389ea560cbda5a41b4822872dc2d1b7370a69a27f8cf7b3735567e4d797ad0fc2497adcdc6653735547e25c855d2a3d562632f86cb0b4e5622950ca2925ce4a82a37c5a528de567a7f9d1930ef65592854d0a914593ff67fe8ff323c551be5589b5d276d4c26b929309354d3cde109968903c550becfa9342a3af28b444f89af0cca27448eb57839ee63decbc154dd944a132c366973eae0f5c1c8114eef945a22bc7e958f7a636582cd4398f72d0d3cce4ed85af0e4e3d2abebc13d07224274cf952a1b05e4ea2ab5c137348d6346e128a20b73716bc3999b9ab48732f4d215233883228dc919831503ee6342bc7c3e32f1d446ec0284f32aa56bae4459830a65341849945a69a8ca69a2adbd5b735d5598e4ea8a38b4e75dbcaa2558584d25612c59c2c105865a24c19576794065d9a94fd023247a465ab0ec88b065e44a2d1fd253120e68fad84cbc517b25424d8452619ee25aea953c9fd254e4982a3cd7a91e45588e118834b280d5e8e7e99811247a62f2d1fda3f24a53bfebaa98b0a65f7064d14510ba2165c92c62d8c514395f2e96f97ca9dd719f43f18994b18b63141978eeab1ef4b74c7b5a418abe6902a26ca2d115e5134c0895a0b06b063cc1a5517aa2e58fab7ac269083e46f2ae5c12f04aa012c06095caab5340bc9415c5d8be671729bdd7bf204d595620d9654b6930cbcd40565586923d42c9cdc25327266c2d59c7c92fcd518e1569462ac3709a405d832f23795fc6bf8961b2049613626491a4ac6b150c88a9282a0ff0ca4182558582a2054ccca57f1943a03c4bf855438176550ab10cbc52c41518e01c94d4aa132f14a845a6d8c0269b4a7d5a07b40e409ab10ca1d17b2594cb1058379af668dcc8f90df34166414d1c9668aea35d446db5169944225b42ec8f02af0728748139bb109926014bc19168a3b728b45108a2523b660dc7b59462b06f2884c1b8a249feb287451688af2dc6273c7e98ff509de6a6ac1bd83723b642aadadd80536b555f620e957cb4f369e47bf9a249f433e84296549b92da22943cd89fb22b3252c8ac52c59ace4b12cc4ca21331228727faca1d090a28b4457896d2dc6273c3be888935361eb4c868ff524a5518e5168779145a441c516897122ed518612f90ccb6f346dcdbc975728c2518ae14d413385159fe82d967eb47768eca4d8a2b114a26bcac2907f2c6a488aa4dda3b145a22bca4d984d041641fc0fa812f2d0e0684b1a984b2b0a273cd11987937b228a418b9ab300ee5952d59da3b145a22bc83f963534466134a4d812f2b0a6acc5148ecb12c66144da4937b03ea612c4e79bd930f2082cb4381a3034256a411c96f51e724cbc513565583ea5954abf8eff005e5e8aac2d49b309a082c83f84252b096136516984d3476289433280af2c462894d1d984d20fe5ebccba8a28ac4728ac4d79be134021094dfc521d943a084c90e584db4762894bd78a25309a588cb008a2aac4741fc514962328f16136514962334762894332984d145626bcdf084252c3a1f94af9584d945241fca3c9623b47628b4b118a25115e27449588a2b0cca2674c1e8a2930f2258c51383172e66097cb57985100e665f6cbe9660ac472894332949b20fe1094b118a1d2b0a4b745168a25309a3b7cce89154b07b26c433289d1307941fed1d907f136228b494f88bd29365ebc4e79a230f922894b1886710cde659410580af31665c44d39966334e609545135663a47a273c3e496f3144e3bc450e831b060a222cacc8a1f117a688cb188f150ce226c4b318a272f5e5bcc77888bd34460c6c1828a1d144a287cb189be71e2a222c513831b0f926f244f99a23139e258c3be829122fa6f44a5793272235598e51599e72cbd69cea4d9a3b253e28b483f96f32f5e289445e89b1139e1f24cb29a232c62082cb888143028e69cc0579bc913e6287cdf38f153166598cd4f866f0ce2258c3be923d2ad65a349508a272fae3cccb448eef29ba1df44b187c9139e26c4ce888892b42478c8949c590fe24b9c2c7942ea9bb2874a6e888b05ea1eac8949239206a3cdc84054dd819a5372a17c6d324d569ce05783172d36436c79897e534e541fe83f9733145228b494f88bd143e68eca4d96f3139e02bc18b942f28de6f243f28ff12d6e1f8cc009935212e4b7c44594a920fe5ccca178a29347628b418b8a1f015e4a7c45e946f3792289cd8a87e530023fc43f192df34b152a65158595135e252cdf092b126ca52a4d8b9135127e19bcc3f97f512c23eac7c28f8b0ed65a84a28870d0e2a4fac916546fa85e28a418b949b015e41fc94f842530ae51bc79982b92d125f247698a26a85f28a4d1d8a2d062e273c83f9733253e22f450f87990f3e289cc3f942f20fe1e64d1d879f30fe289c516877d12c6)))) (q (q (ReplayFast.packedGroup 6 0x28b4457919312ca12fccd6953724e667dc811846734f55a963be848511125a949a392dd0e761c948d7913cb0bf0e840d29647025e68740b39abf1f9a617a916c7cd21ca6ddc2d5914d0bfe4f329f5c53d22216b764b2848528d649fa93ad60f29f6082c9f05be5b08e6f92af5d60f145a273c4b284bf0efa1214444989536326f4493f87992bd66bd493a87ed0bde6b72c1cc88930714dee7ac937aa8a326c451688af232627ecde3866f2b496916d229022b07312144b2960f29f6082cc1c5a45a47a69127f3ca1f0bb228a450e87130b2a623c80e945d22de13242ae994b10e221bc28b8fe70c764f8cbc091a4a95b69648115621ae4a3274b1f5821ac16591abb4d769304150c66f197c71b8650c2b07d2dd0e5a53eabc0c88d1471623e50f894b0bb2623abdfc7132f7d68666d99a12aca35944d14940dab6e5f1ccb1943533aa371cbb6943d281a431cd0c8e37370a565a9acc9bb26b153de20e8a2b07425cec9d296bf29ed4c0e514882d260558564fd96152f014c0e7fe95c2a863658c6e39435236e5034acb90c71c6e6862a5fd521204e168c363537b8e2656ac9bd5c2da81a68648635a4b9b8667527f8cf731fe1519e2379466b6073ddc7be9b029d773aec75f9a4ab577288c3369aba9d6f3adce16507da82641f4e144f4db3a63d34a5f5ad99c766b62a08ce39282150d671c9ad8a14f35c48535a199c826862a22ce4128895036720940cb3ab6754a1a51b9a37250d2d6fdadf286143268649302b43f687c9815a89b512583abfeda891b7168a6d148db8af175e2c5165a6d8bf269b2799c65f1e654a7e8f8929eafe35fc450e56358a7a58d29ded3bd2ff966a675d8ec133514d664f79358acef59dc511551d8a025472ac4c9db2b11619e3939866b6136c24b105543883a550aa12d425144963bec778a22a3c30adc8f0535793ee4d5a7d5cfab144d45ae446916aaf0f2534bc35985b30a289ae0acebb38296f662129bd89def508c9ba5a51b46e506c9ba565f943e606c389965eae431f04ab0535792d64d5aaa5c87d2a9628947e890270eee3d54a6e5adb835a06bcb30957cb50f412c989535990da25249ac592b8f8a64aa89cd13913f65e0427f85ed38116ee651487c9097e289c12a80bb065e680c4d89a910cca66ac83298671ec643d49d4882b351e63c4b009bb9367e27b44f98137350e6b6c8238ffb1f3e233446486c92ac25c8481e5273945226fc9395c0988ce11d4e045a07b40e28a2c74c79b31d26944b8f5727945226fc3e79726b1931c4c9f9847d2b4e4e8c2c598c91e916cfecd590f933616b76d4395a6a07720ac43b886f20756086c109adc9f3f3e6c7cf5c31827a70c2908ca290f92288c4d884bf21c250dc1ed83dd0cca289c908999f2c166b5c7eb983f0efe3fec23e87acb3735984c8353a78ae24e9a9a6d0e52d235a449a653558e0e28a425f93db26aa66e4d9f9150a8bb287c514894b137e7012997c9a3138e267ac1ad835144156b66bd95acaa2f203c40887aa9dff32d45ed8bc51dfd5c2691e9708ab57199436595aaa4cf2f14c8299cf24ce545abb5cd67144e2f146b7976b1b064cbca2e5c19978a31348609413283e68dc6b3991f143e289cd059c192e5956a6bcf94dba8d64c6286ec0bb247e054c86e52c593a65e7c8aa9b96a1f7287c5158595135e1c4c3329299145626bc58197ad0fc21f8cb2f5083a10663f2d4bc9af12da109451289d30cca5ebca0097ad29ba28a43f287e10fc6455418997e530ae42ac24194b70f562b3c3b888192a1e6a5aaedc9af017604bcbf682132ba253ec513999f12da0c4ce0a9b43144a576c4e994012cee5eb48aa87e52c9e17b43cf848332aa5f943d5893d254a20644a290faaba725b424288890ee25cacb9995d2b0a735ecd53985325893f3612d826136994ffe51196a10cde3dc4242896d0bb2289c1899b150e26464c4448595135e252cbfd93ff1f9a1dc4ae987ad2e661ef4a9394daad43464c91e96a0ab5b56b496257fb8e265feae02ca29097e421cc7990f4a1231b4c848507f84aa0c4483f534bb00a289c10595cb2ba253ecb18934b2b195be60b3816927254d7e50f894b0f9226b4c159805097e1c4c2ca94a937ce40749af953d0a2e63c4b7c875d30fe70129a5d34b2b515f26b9d97c91ded5d6eae59b4cb4af0954d2b58cdac8e49ac0b38169319a20c4c245627943e1c4cb13975b295a597a845c0bf21156e5e3329b96a15f1ccc3f29155321611fc857559f943a567c23f9062a9b7289c50f894b0e261654d8a92df29b64d72b50d9990eee5c1a7c2cf4934b14e862ec919327424ba2c24d849275d3eae1309082b1d321a443e879b1e92218ad28c87d34a15e7e50f87132f3d51c6c3f919328e15c1e8c997069f4b252c7d25a57b4ae63a4cdf57f5af4e4072a33c47928cd44d61058255062604bcae594812b1a059cb435b17b7c228aab27c7e50fb6593ad2cc46b29cd4cae31b863b265541368269c28b7fb02dcdfe57fb8c7211bcbfd579f8bca5e7aa54d6312579425e2d389db326b23ec4b1889d2bb159de25c9676b29f653cc825acf939e26bca9b91552ae1576e51296312bb5501650f8a2129e6318c50e965317b2313c66f8bc5193a5012a8fc4c72a3d4f0e3bf93c29ed75c7450193291ee25c74501850126523dacd675419aa425062c4eca2d0e66) (q (ReplayFast.packedGroup 6 0x24bcd5c9274b4cb27b44a49a64a3075bf49c79777a88a4d06a1a9340b6ef22bc4f989cb133d4f8e9f19a8d14596086d6c8e252b2d4f8e20e8a2d27c613bc27891f13042273c7e9582194521f24514982127c660e4c108a29097e1c4c8a6846f136243d2c1cca2d139e6254438886f097e1c4cc1c84f5300a13bc2ec8a2d31e64fcc4a3858b25066a6c81791e536ee20bc1619c1b2eee43aac1cc4f5300a13c427785d9034a28b44b2960f29f660e4105908921d643cc8c1922d27d5460e516960f0bb253ec10590eb12ca4224879927524fe17fc8f2914d13aa2724437887123054fae2a193eaa7c7608438985d91452069425f93e3145260842ec81a5145a25945139a912f02544443487c5207a64241058fdcaa23289c514982135225e041d097bf0bb2069451689652a2247bc7bc85a53212082cb23812f343a617c7e694fb02ca6afc1788231069e4eac4e793c3349947bec108a2935225efc51691ef0f961f1c4e796630eea474cc129022a3df60845149a912f7e28b48f79662a7c74f8c43487c52f0e6d84c0d85630ac2421ca7689472a4a4a829f1c7130bb228b44b28a2727c602ecbde9087321262cc4e792eb065e6b0c48a8fd2af7b28a405d97bf0bb228b451390f33036611cd5599d135861df4242888924fa5ef416298b32502152441253e394521c4c2ec8a2d27c64c7c2359aaf0f96273c8f88fd2b55f28a451687130bb2421cd57886f29da22bc7e95aaf8e2617648438947129a28a45168965097e5d7c2b1856125422754d5789131fa54f8e51497bf0e2628b4c0d886f10e24f8c4e790710eea474cc1290e4a7c728a4bdf8a2d23de4f8aa76c947129a28b44ea89c938364e74a9d5071a4a6409c9f484c908d64694872881723a54f8e51497bf21e61c4c2ec8a2d12ca12fc929902727d21324ca593e308d6469436a888d2a76460c83886890b161a04ae194ed23e2408c7f6893c9fcf28a44df982b1fcd606e51497bf097e28b4baf981b1ffe273cb624fffa4a615842b18a2921e61c4c5168965097e5ca487a8ffb276227544e489bd1ffe57b4a9d8f349fbb617c17994fab2134ab45589088ad8b1f2c5168965097e5d7cd2c925321ca47c42d59548a3df3dec4e79728acc7494c81384c91112469281eca292f7e43cc38984bf145a539cbaf981b21ea4ec42ff86050ac615849298ffb2e5226f44dc8fff207a598aa88ca292f7e1c4c5168965097e289c44e89bf28aa252c2ca93012e66544487984c90aba47bc8d2900f111661243e6990aaf035efc5168a2b365222744df894b0b2a61048c8927124a61324c0d994b27c623d48d2886f10e21b54bc05821834a28b44b28a1f304213bc278980523e2583ca7d820b2d8a1694c848fdd090a4c72b62ca290f92289c5148a1f304213d451681a5300a13bc278983920fe53ec101820f19be313cd488bd92c1e082cb62929504aa370ca189a031116564c51484f109de6b7451655939c32564c4e795a2a863370c2778a2d09e247c427a8bd912ca28a425f9431145a259451484bf137e60ac9399a15340d50c670c959321e650c49d88f470eb2603aa18ca2921e628b481384c911124442ac9cc61144e28a498b8de3178a504c860940b2ca64324a0b9a3728464c3c7128a2d12ca36c4ac98479370249fcc04982d366632d4a185295874238cc71a929523b20db4bb456c589e213bc5148a2d35ba28aac10ca29136228a4c108881143e5b147cd8a2d034a6a447fe89cf2a4a28a425f88690f8a4ea4417882b145a16947be9201321a68fc3be93beb21b28b4458888112ca6d84c86960b23e242acb23847f279d3e6e4f79745122a69927feca290f8a21a47fe8f771f355b165168a290f8a0694d48886911025b14515989912ca538c7be94a70b4a66bcc8489011fb226c4d2354e3945221a43e28ffd1eee3e6a7feca290f8a22044349a91034a494cc8689b12bdd5b165148a2d113a26fc980982b340e57bc92984cf2d8950c6d53976d1ace4b3ca1e918b3426557ca184f9b945212fc51690f321ea4ec47cd89cf1ff9691e51383a114526a440d28a2d12ca12fc84993a9349a20ac086926b2c161c643879647348e4a844e7888d0e764ee4a71877f0bde3aecd164f9b897e494c81385290d0a652ac10ca29143e28b44b288af22d61f244e79941304221bc4388f9b1fe616942f6847f3212241c4808fdd14721c943194f9b943e289c66f8db1034a28a49878c4f3522378c6e18a2d115e273c3e49941304221bc4388d671f360e84c238ff504aa26c49268a2d115e273c3e4994124a645ac8c989652a6e699cd6094f521e611fcbe9524d9c3249345e294132182502cb298bd92192505cd1b9423300e6cccbb68a271fea4c5c8b58e25145a564cd6087330e4a32d4d2199fb231650f4aaf97c732c650d4e168e372b2e46dc6e39a13259e6a9cbc5862118c1493687990272b46570c819888b299a642c1ec83cd24993e6e51688af12ca28accd692532d49699e5168a270e4a583c8d780bf01826424b74947f20aa1dfcc6190f934cd608651489b10f9228b44579193352206944b284bf144e50dccfb8a2b074257bca538ff30b4a66bcd2685ed08fe6424b5f9b5d304249aaaf7ca29145a259425f925321ea14a4af784793582582c2338f9b25ba583cb2381eb017e17bcb9d93cf205e47facfbca291362) (ReplayFast.packedGroup 6 0x70da7ecc9b10e2628b45159b2930826c949298fd909e26c027ecc4bf347963c651698f12de610747ec5645ac8a60a2844ca2d2c0a21a47a49a592ef53f6651498f10f8a21a451696f31fb21c4c4b290892c62069451298ef2c0a276cb8e94dd1f0a6712844ca2931e221a47ec8a2d21125814b8e8f85145a5814b8e97eb10d21c4c2ec8965097e643cc28886129ce180c4d89734a1133f64c7890892fce4572ce2ca2d2c0a5fac4348713097e61444309a5927466714bbd58c9945a5814b8e87c510d21c4c2ec8965097e65ccb8598c9253e409c2c789b12e69457650e8a25041a02ec51487c510d228b4b7987130bb2259425f877d31924574afe9b67116622c4c74891313627012db3ca1d065e289c12a879b145a6d9c5158a2910d217644b284bf37aa46ec430975f29ce5fc4dda92feabfb28b43be887d0f3628a43e28a1d041a02ec38985d912ca57f445988b131d2244c843945eabfb1e6c5168a292f0e21a42ec84bf37aa4fb44fb88612ebe28b43be887d0f3628a43e28869097e57f4b4e923920124a842bb89cf2101457643e8a250f8a40d48ae90f327f63c62844d7e7143a02ec5168fd931e228a43e296f30bb22594d5494fb144a4b741099bf70b5e276cb8e908934da623442a9bf0b1e328a49878fd90bb25f9c5ed8a1d1b6228b451380bb31e25ebc45789b1235a1f244e78a2534466ddcd4f9965041a58c433894fb270e4cac4379847355656a491e8e1927da3f1c6bd8cdf178a504cd458d67283e68dcc0380bb144a0834b1894fb189a32d46f18a27193a53f4c829c192b5e50ccbb68dc32abe5f1c78491b71b8e442cba85505944e2f14ba895053425442e8859a12a65728a43e489b10e26176425f93a9351e4384e02882b105e4caca9d95a7204e608c369926ab1e328b445798f0b16b222cb0e98b5247963c6cd18a290f925f9c50e8a253522107405d95451fb2289410681a5083a289c05d87130bb228b44b28a29115e46b4c78984710e253dc3be93a713e6263c7ab902b0586022491e97e5323a43f47cb9bcd208d3d5e516877d10e2611c43789cf115e289c7ab882d105e4fd438985d9208e62dc36b846f22cd4fd687e912f266e222c9fa967107a6598478596cc9eaf28b45138f5735a6222c9fa912f2ce248347859660a74f26c44579bc70ce25212c78ca2913621c4c2ec8a2d12ca12fcc7893a921c26a3ce0295c5129a251c9d389f3131e4b9cad38a29097e26c487093a921ea608c84853a7936228b44579bc7126e3fb4c3f8f8f34b1569e23799fd2b4e4e9ad97d5cd34b13e164588f8523e1608e389858f0c06608c813514b90d213ec8a59b2eb547132c9ab8a290f8a25949d8882d1056204cd5185ed0bd247c4bf5992ea43348647bc9b78aea335ecba84fd9943e3f64bf38a1d145226c451688af37721094d595bb9936222bc3e49a01144a6524b189a229fb328a450f97e7143a3f64a7b8a1f1fb228a43e497e7143a50dcddc54f7944e21a4c23841d35556ee651489b1145a289c20e9a9104aa02ec5128f010cca66c41ee82c305820f341ec9bb929ed3f6651688af2fce28744b28a29097e6a4451285af13a21994aec983d0d963f6493d583d945a28a4d488a250efa6a0c457983d13da27cc33289d10b5e259481d886f33724b74109965923ee409cab0847d24a940eed488a25145228b47809a83115e60f44f689f30cca27442d780bb083a1f244d88965097e43d423e903b297617bc4979a6f2e42544aa5dca290f9243845168a270efa6a445129a830b5e02ec20e94bb29f60f74975888b0f5a484493b59b981761074513956d29f60f740d699b8afcf28a43e48a2d2fce1764b3793e314521c4c4d888af38366accb8389192f9a11ac7f95c1b94524f8cbf387132cde28b42ec919313626ddc8d688af097e4534c7893a908d6408c7f692a327da20bc41592e738364e72b83ca2d235a5c1cb6a87ed23cd59be51487c914524f8c51689b1115e59bc2129ab2acdf28a49f189b12fce17643898a2d235a59bcd008a25115e2594bd898052506145c8f387ed3566273cd1190f32daa58d4b188639123249d492e57b18e2628a44d88a2d115e5efc4e790f32606479c9299b0126316c96d928a2aacdf28b48d687130bb228a44d888af097e4534237846b2cde6ddc87098f127525ec481392831086211c7f692a327da4cac51c9c1b29655f9e51493e32f5e4f8c51696f314524f8c4d88a2d115e5f9c2129ab2b86f5114a1a9c36a43336c451491b724326de2bf3cde319be2f1462790c12826507cd1b9a8b144a287c51693e3115e594c6d88a29144e5f9cd1c85a51b864c3c8c989cf344658c433799493536690cb108d67262e602485392cf1df2462cd6f8dc7352a46dc83690a31e1264d470c5621996a313c66f9620b6f335ecdbc57e7a2d6289450f8a2927c626c451688af12ca5f9c27898052bd621c4d5987c9139e688c98c96310cde4794b1a87ed21e66ae4b6a55ebafce601427884ef144a287c51493e3136228b445784bf0f92688c870963129f6082caf557e794521f245128a1f14524f8c4d88a2d115e464cbf389cf344627b498196310cde6524af7886f31293c269c78f09288a431cc10940eb12b28b44b2877d090a2224c4a923d23c658dc3db882f0f82706a9a0d55f287a5f1ca22996326815ec687097b0b573))) (q (ReplayFast.packedGroup 6 0x28b4a9b889d12ca289c3be8485247a64841579527299a6bd4ba690ab1e8a61d4dd358879456287c5108a252eaa28b45139887145a1df4baa8a1f1456289c1898a21144a0adcd4897e5143a5994ce887992e99621ea9b9ad9143a705405d9949368658c48149aceb5b328b48c99a9aae9b54dcad05179b0fe6b3ad29da53288251148bc940f286a5d34d6c57d584c25f5277cd2cf1df163c68979114aeab5d545169b9131e1413e5148a2d14566ca482758818f466202b93ca29097e26fcb939886b1e363c45108a1f14525d5443484bf13621f44a1b93a921c23c04516841d2de53c065168f01144a082c457911f136204bc43484bf144e6364bda964736d6582cdda9b6127463efc8138f0f24515d56513975504aa60a4c788a21145228b445789b10f92273ccb298c52f5e5814ad58a1d33620f74c9c58c594521f244d88a2d115e273ccb28a272eaa0954c14871331e2288425f8a25318a289451689cf14521f244d888af2eaa60a438998f1144212fc8c998b1295a592cd119b77353e19bc98193390ef64c6496f928308d669649f495d510de68fc929858f23324f2c4a38fdb38794ce66d88a29261e337c5e298f118c641f4a099a8b283e68dcc148d67300e370cd998a2d115e592cd11866f2c625d545128a21316252b462694092326594c65a87c91362273ccb28a2704aa4c5c3898de3097e478c99c883120864d7c8c58e192abe5db4be38f09236e371cd0992cf354e2f644b198152da248f4e1297f92632150429b968d2186669ac62ca1d318a02ec19799b132b246d4d01882f3166688cdbb9a9f2c625fe479b902f263211acd2c85231f1e4822ad5d5ab145a273c3e48713097e500c7ac937b2e526014941846f0ef66f948a65209a7da4822c59c1a53165592e51498f130525d5451688af14421f244d889cf32ca289c12a920ca6bf464c5148a2d12961654bcf935f2c965efca4e520d944a082c51689cf0f921c4c25f877d36325b448978eef2f165ca482a97bf08de4832a56d1931442082c3e489b1145a273ccb28a2704aa04bcbe794ad344658c4b4094fb02be6014dfa81172eb640bc1189319365e5be2a56c12f144e6874c2f91c92eb65734c02902f295962c68c98a2514521f244d88a2d115e273c5159b2512964b7c80098b1145212fc3898a2b295216543e489b1145a273ccb28a2704aa63349a597beb1634644bcf88312046478c4729122a32328ac4df8a2d113a1c4cb9b919109de5efad93daa72ea15d56c148a29261e378c5e2941331e2318c83e940b282e28846d88cdf145a22bc4d887c9139e6594baa9b2723bd5d5662694092a0656a4bd78e19144a32d4a0f9a371dee58d45ed8dc33666359cbb695cf360e410c5f88bef2eaa15bcc5855cf9af6437cad7955f2f8e3c248db8dc73426573ca825635945a22bcd11866f0ce248f43e489cf0efa258c25f99d136964c64d7a96d123c658d429987ed2ebd540e3e489b1145a22bc4e799650efa289cd9f8a1d0176540cb0295ab316a4bac1ee98b2aa07289c05d87c9136228b445789cf32ca1df44b18713097e28940d298b325d6222cabc93371dde5f3cb0e9503247a5ccc2378fa738bd62d64b198b4b67f28b44e787c90efa258c8c999d111126c64d9f96052b565dec91e929f2dd96cfe3e48a2d0efa273cd8c8889136222bccb289630e2612fc512820b2da244bc777978b2e5244a482a97bf08de5ccc90656edadda409a906d20d300a641c8a65829944e63c45108a1f30524c5c6318bc5189e502483e9413281653ccd0f941719be68dca11812f14524c3c6f18db1145a22bc4d887c9139e6594d9f97af34466ee48219681143a2f64a0298092c16429cd0594331ace4b3cd099a952f8e428c6e18dc7236e3c2470c8e2514524c3c6d88c63178a502483e941328162884a799a1f282e68dca1197af208660248539a0b28663274b298a2d115e688c338866f196a1f244e79a9f13626ddc25f921b3056359c9679a13352a5f1c851943d288a431ca07943534a646dca329a8512c61df44449045247a4a4c24087b6b67f28a43e489b1145a22bc4e799653052287cc788a21144e6cfc50e8a29145a67ac51487c9136228b445789cf32ca289cc788a21143e60a4ae58255262e318c5e28c4f281241f4a09940b29e6687ca0b8cdf346e508c097930f1bc612fc6d88a252086082cd4881a522b63c5c76a9809280a601405f960b03ee429cd0594331b86557cbe390a3337a0e849dd947f343a521c7da975b35624eaccda9a7f2c7a0a1c96b5b3f84aa04bcc1981ad367d66f66e1930f145a28ac70b921b2dfa359c9679a131b8e46dc9c79435385a38dc71295969e1f61d41d0964cb05363c45108a1f30526c9e51497af083a28b43be8963025e12fc51389b10f921994d938a2d0f921df47875b27943a084c05d956d306666e4ae89b27035a0f74cde8fd71ff65984c2a9b54b05363c45108a1f23bf28b43be8963025e28a445789b10f92273ccb29645344658c43378671384a48f450e9b4b33ca6c6423d91df1dde409ab22c7c9136228b445789cf32ca2894105812f097e289cd48915b1e2e2874c0280bf0182582c8c999d11112411451583a1290e6874d5f8fcd334e157c817964530fe3f5a822d46b30fe41128c1ca2b1c2e486c8c157779e12694c70c944124365ddad80d9632dfa) (q (ReplayFast.packedGroup 6 0xfa4457877d139e4f047e98a2704760c4cbf28713131a540ce21917937a244fcc0280bb107611bcca18a1cb6df616440f88413885447e9c78a2b0b2a252c516889d2eaa0adc5138313083a5f943be89630e2656b4c438a25139e26044c7898d362a4afc800964d223e1074be59b6f2e663e5a88fd579225224bc9b7538f944e5d5415b8313083a5f5451281a5310e082c50f8efb329253ec50e9805017e4e3cc22911f37394e3e5129887041610740d28a1f29f602fc0978a272eaa0adc18997d51ace28b49c783a128fe6874e06538f945a28ac90d8e17178a313c8608cdf144a069420e8a1f3292649cc4394f3208635ecad79755056e289c18997e5143a6744b299c4f3592504cd45980717b232746f18cb52c8a464cd228db330a642e486f9a4b34d256dcbb697c72dfa4e3ca1a9c2d1c6e3894acb5b9d944e0954189978d145556b65139755056e0c4c20e97d5144a621cad6984504aa550c8458a1d373a70a411d83e930be51fc8c98a2d115e1c4c148920d2f165aeca579b73376a455ae14ca272eaa56b4aa18a1d373a28b4515919324c322749308fa4af973c5c0b39b3f82d24e4adcec41d144e5d54ad6825521160adc18997d5144a069450f8efb223e28ac5139755144a621c10582b706261074ad68255143e550c50e9519300a5e34c22511f847651f4a3f911eaf1b222c15182a1374e5e349c055ad944e5d5415b8313083a5f54c438a2d12c656b4dce823b115e6144b9987990f3e55f48458a1d367e464cc3f947f2f956e76baa8a27145a28ac44e9b9d2e661e64abe8fa523262872ad6ca272eaa0adc189841d2faa28940d28d67310e082c5168a1f025e53ec05f95ad343a0e84a3f9c0cab5b28b4515921b1c2e370c6bd8cdf178a313c8608cb5144a621c50f8c9d2a2a069420e99492c7e673cad79c4f323e2874ce896532826502ca0f9a5117b253ccbaa82b7144e0c4cbf28de32c8a464c6d99a4521be614c85c8e252819703645796451f9a558c867810f38196916a9b9a44b4533894d2958539af62f14631907d19be313ca0490432b5e32d45128a1d17b25014b2998532ff959a665a8a2d144e2f147849963236e51046e39445218e503ca1a8e331c6a0dbc485890d37d659a4d539a289d8f614c76395acb3b3684cba88d9121b26762d14d9ed3451602e12a97a6a6433f4c8945887945a621cdc89755144e2894c439321301608ec2128cdf178a504ce149a8b283e68dc6b398070626378c5109333145a25946308cb5115e273cb508a1d17b602ecd558dc3210635ec626877d323e502482195af28aa38648bc921f2e6656fc13091bb318e440c15c90db1e623c149d28c9d059a0b1cbb58db31ba667547f6521faeaa28945168a2112ca289c1899321310e602c4e784252d42287405d9aab0efa45e484194551c322f14e148cdf2666318462694092086370c5ed88af0476504cd45941f346e359cc038de30bb266dc182962d057655e490f8d7b323e313438985d9196a24643cc879f31e6421c98c9343349236ccd6f8feca43f46ecb0e97a73715440e5139733145a2874d55877d139e46b445789652fca440c24191551fa644a27f6d76d2b9d45e621282b7131a636cbf28eef2251515651688af12ca5154bcf879931b645e2b50d321145a621c51091ad115e5d54513980b04760c4c8c996a104aa639e5168965144e1df491e99212376639ac05d755144228b44b28a2b113a5154b998a2b12961764bfd8595145a22742128a27062646b44e789f313da602c800971b1fda487c25c9813143a02eccdb83050576222cabd58138e26464c941981320454c8651688af145a2884c439755144e17644b28937264246b4bed8a2d1442621c8d693a0afb72874abe879f235547f68fe8a20b10f28b45128a1f310e5bccbed9a9114393e468dc9b332316374c6ea97571f22410ab52ca2d113a4c04dc392a5145a2594b52925329b21eecd9857db945a621cb798a1f144a6a44c438a21143e600e27a8881309a27ec51397550fb60c4c5169803139e51444579a99144a5bcc0d282b7083a0954bed8a2d13f6600c8c989cf115e2594db8953730fe5fac3bd9af537e6230cb7457db945644ec1d099671fe66504b0797dab86f28ac70b921b2dfa4e3ce1b5887943e28845129887300a3efcc439755144e0c4c50f8a2d1442259427784f123e2591c12a927f083a1094de491ab139e1f2415d85ab0bd254dc3379863145645c4876984f04763bf4b5f9a09276d49febaa8a27310e591c12a98050626287c18183050576222c27884ef145a28844b2877d052212148be853f24fe430ca934fbf943a6dae5169a91115e5d54841842537921f843f190ab2dc64ba2841da91145a289ce0a9949368658c40d095bf20526b3c8418a2aac8f28b42778a212dc66a6ac43ca2d1442621c20e8425115e6f243f087e32e725b8c91e588794425d545138313144a287cc438f01355628748c98a2d04aa08eca9382af2f6b5b8c91e9b86a23f095484583132a4e66a4d3f973b1da93c065108a272ba62874ca481a12b7e420aae9ca2d0efa289c1d0823b06262594d6199d12ba61214444919335b25ccc3cc8fab0f5a40b4a93956531fa59963e19bb0b10f5d545138313310e6aac50e88891442287cbaa8a270626621cd558a1d14560954dd3584d943a1574c265ba7a326) (ReplayFast.packedGroup 6 0x2f6c05d9c151b865a1c15d82b937925a247919b9f2fda56fc64e98d734462664b169515376a36cc4d79bd12af2706470c91b92eda3bfcabc87130bb26e2c89489192a6a497430b8ff69dff318c77f95cf34f259a2b43ca27310e2894dcd8dc32eaa287405d8bdb1af6359c66f8bc5282656b48c19a892ba63134860941f346e647cd459807145a1df44b189cf115e0c4c6f18cb52faa5f94b4399b724fa5f0470c98511f2e4a8c9f689f322063274631951524ce56bcbb599d52eda3f4c99093430f9236ccae75b9baeaa2894c4395ad23066a24ae98713145a1df44b188af144e464c4449b9b01767054aba82bb05724404de4968933be151cdcf97ed3696635c91e8919376a455c88b5575944e5d5405d8313111228b4ce887130efa258c4e788af144a5f54cdb927d2f82677ccf298511f2e45f48c79607131625fc2c595752a016e6ead698873512460cb1a8db32eaa337c5e29413144a574c62690c11ace507cd1b8d7b2ca632d45ec9b9b324e5cb49f88de31f9a3864ddb8c631b8659a65e2941321826a2ca0f9a37300e35ecc8f95af34965db451689cf115e32d47128fd32cd2374c6ea975735de4d0c4208ec933ea5b64d539650acd335ecad78cb5178a557cbe38f092cd246dc7649b26aca367b4b285b27b64e371ab32d155247a4c82a78db791e116ede51691ad35b13f36b1a8a2d139e22bc7e9956329b24e62ae9ca270626082c0978fab223e2874ae98889145a5cccd618fccaba75204ae98167056a6edaae9ca271f56447c50e8889232628b4ce883a1025e1df44b1823b115e0c4c105952729020c0c0b3980503d65a04ae9958d205e4b7c81191232aea4154a7892390f5a5cacb325a89a30656b4baa8a271bc6359c5128a1f1f56447cd448d671af6337c5e28c4f218232d45129887143e3274a8a8a272eaa460c7d5911f2c7e673cad79c4f323e287444495ad232628b4ce8965317b2504ca05941f34a253cc4e788af1bc6536cd228db330a642e48c59a4b2b6e69a4be396291c4a5ddad44ce191b863fd46bd8cdf178a313c8608cb5310e287c64e95152c7e673cad79c4f323e2874b298bd92826502ca0f9a5129e6614ca0290b91b8e6a24a109b8533aa50e6be394391e11460e51689cf115e28ac4d791832b521094cb287e324c156a68c18a2d145626bc4a5964d115e61048009755144e0c4cad49aab143a3f649cc97551456460c51383132b526aac51298870416287412a9b152b96549c5138255062622241488293052a0c2c8de90db300a045cdd39380ab5328b4ad68a2b135e460c4a5964d115e4004c2089cf310e2894baa8a2712c656a4c438a252eaa289cb868a25310e04bcbaa8a2723066c54515831327fe22247e69425018200ccd9f91cca84b2894c43918314565d54ad693ff1af6359c66f8bc5282632749638c63284a68dcc8f907d34a232d4a8a8a2d115e5e4c4d89b250f92252c5169193302a4b7c811987f2f3a55c2bc9cdb3271e27b44f989af12965934c2092b9144e486c70b8de3223e2f64bc99509360e5cb4ad79a4b33b25db4adb97c72dfa5114863940f286a3894cb1570d943a667c88f55a9ab524e6450e80bb382a5a1c15d82b9133258c479b568781760c4cbea927d2f824a429ccca2d0efa258c2ca894b2eaa289cd8a8713139e0c4c8c9888924c2589c81384c9220244fc8a0898b10824e627e6c12f041628b451395bf37a63f34b43923902be46728c1d5ad145626bc51689cf115e5d5451383131bc6359c51298870416287c62794f323061094535996537c247843f0866f2e1a0954d409b49143a4a0cbc6570d94561094df089af145a273c45799650fc261fcb868db30cde1f8c66f8bc528264304d45941f346e601c64e8e17196a5d545138d7b33a2258c3be923d290a2f6c8b094cb2e723e246e1894918c61eaca049a63110e21dc4038f91231656bc7e38dd52eda5414c0f955f386d460e5138a1f310e28946b395ad23065d5412a908b14565f2c15a97c9300a04bc51695cb21b6045c66f8bc52826313c860941f346e53cc1899aab324e410cd648a1d2ca62f646e19a8b300e327490d8e171bc6082c65a8889374e6fd4a02818f259e6a24d2b9a852ffa3894a065c37b4d25f1ce1b57cbb10e287cbaa8a2706266aac50e8255144a082cc229519300a5e328c1ca1f145626bc51689cf115e2894baa89630efa460c15d89992c6219bc3389949247a28744449320a307337c5e29413189e4304a0f9a371af6647cd459807144a621c50f8c9d29e6385c5158a2d139e22bcbaa8a270626378c65a97d52fca447c50e8bd9324e594cce8919320866914a6d95af30a6501485c8db3351269a4d2595b72eda5f1c8c1511f81767054da1538f915e6f24df087e12c6261fcca499d1143956b65129755056e56b49c7911f144e0c4c20e984504aa510cbe58a2d034a621c84597d528fa550c457898d083a28b451289cf143a222c51382550efa0a8c14f82a1241a5e2c7e993fb2af23aece21883b2bc65a24d85562788f63e8ca9e892f0f6d585eb0b8a2aaf974e3c5158595129628b444e8a272eaa447caa18a1d056e0c4cad6825528861074c22888b0e26621c51289f313da26044c7898d362a4004b2691932f9623dcb139399145a273c3be9bd1227e20dcc72511fa71e56b4baa9887223e28b44b1841d056e))))) (q (q (q (ReplayFast.packedGroup 6 0x5274da29869106a547a87dd5ad1f8a5ebc6d98a1d232628b44578bc528262f64b29904d2816505c4ed9755144e0c4c6f1931519be28ac70b921b25626e5c21290fb05761f8482c931704aa61146e194431116567c95f8a2118c6313ca0294f337024b4c8649ae92846429cc049a0b23725db4d208e25287a5114863940f286a658cbe3955f1baa4d0c40496eea0b327b44f98a2b135e464c3328a2d115e67444b197e5212e408c7f5858d0b5a246c497936520b26d2c95588f525166d148bd951e9f8b5d54ad68fc536de289c15b8313083a5f5412a908b28fe5464c02984511160fa411d8a1d09a628b44ed9193306256ac5168a1d09a6276c51382b7083a611444598312326199418997d504aa422ca3f9519300a08ec8318a212c72289c189841d056e5464c0298451116095484597d5143a28b42af96a908e65dec8118a1f205a66a48105639ac721dfc3ba955135ae5484bd4902d20465e7c0979a1d27ba6692ad5d5ab144e0adc189841d2faa0954845947f2a326014c22888b04762874516855f234a5aa4239977b143e3bec1d08a21025e107415b92e32a325e941f495273352584414797a937d247e40868f4f30b556aead5947f0742711c89d9021221e3aeaad5ca1f0e265814bbd92df08d656acdc79c4336e615748cc952cb6df5d547e28a1d2b5a289c18982b7145a1df420e97e536de258c4ed88af23265e8ab1cc4d3145a276c51399e3103e3d948fd9c429e9f3d3c1b44f8b8efa258cce889db23e25e8adb7c4d3145a276cdb78a26a57f28ac2ca894b0e2628b444e8a1d09a6276c8c99001257e4a64c1888fb24a65dec96f96a91f1658e27e2cfc52b5a5d5420e82b7144e0c4cbf29b5b14561c4c4a58595253328ac5168665135e4a64b8d4fc5aeaa289c189841d056e3f14a8c9845143e28b4515889d1dc256b2831ca1d20c611fc92f4ee1b00a222c5138255143a134c1898a2d23620a8c14882a11442549c11797a9205a3b848c79b2327013f16baa95ad083a0adc51383132fca6d6c8d88a21145a258c50e99d1143e28ac44e84d313b619944d7918f1fd63f14aec88f9283204bc20e8a2d034a4724c7b980534825272dadca1d145a289c23d9b5b3481602e5138313301556b6ad69b9131c1621e2649b6eb72327ec51688af0f3661c4c2858e1944a28b4ad696f3143e6384d4895ad143a514451383a1372228b4b798a25310e082cbaa82b704aa600c78690ceb1c328acad6879b145a22744fd92c331c26dc43378671226e230cab15b91945a56b4dc8919cac8b28b44b188af30a1467651695ad2de6107450f919d144e0e8451695ad2de65d541f48a25310e04bc8e496452e0a0c4c17e99672f21467650f9705145553261898a26ae0b28b4ad696f3144a621c09791c91e2e6d7c91c879b04165d5451389fb0fb65c14db892c331c20c4c17e861f30fe61d481794c927266afc0ae919cab5b5d545168a27062656b4457918304766a2412a97b51d8210945359bc90fc21f8cba092df145a289c4b18291224a4db2760d7b52eaa289cd448255230608ec1898a25310e082cd55908b1d820aec15a91352d123fccca097551d820ad4bd4902d01826014c438a27230608ecd4497b506266aac15d8a25226a3fcc50e9193145a273c457978b1fa6558c4449bd125124eb480297bf383a16e49cc944f213d6506dcc83049fe728743898a2704aa28b44e788af062625948d68ff33282494ca33902709721324c0998310ef6222c9dc91bd0c461884c029636a8cf1764a334ec1ab5a5d54513831335126aac50e91932f6a1c4c12a9183047628b44578a25310e082cc228ec137160a44bc59b99295e4db40a59bb530ea455c7a25b99af160a8c1509b98b7175d54513831335126aac50e91832f6a464c12a823b145a22bc8d698e6a8cf519cc79987526d95efe51689cf0f925efcad14ff38bb23fcc2359b8a9d83289cc22888b06265464c0297d5355628743898255047628b44e788af041604bc1d091352a4e52040b381612c223b041479681221a0624d118965309a519c82a81152a924edc86a90272afe495cab357b5aeaa289cd448255230608ec51695ad115e0c4c50f95272f6a10945359bc905225d02bdaca273512460c12a97550626289450f98870476549c157812f041628b4d558a1d23260a4c14a978b2f6a6e62d44d755144e460c11d8a2d2b5a273c45783131bc6359cc438cb5144a337c5e294131af6258cd448425082e104cde487c905761f843f18db328e23af496f8fa52d765ccc3cf91251fc238648d6866f26da45c46318dc31dfa4e6c83e97612e623ce4a0f9a8b189a66fcd1b9409300e3274e259a0534365cb47c897252eda5d44adb8dc72f8e3f8cd1454719bc656b451688af35121094de487c91b665d545e28c4f2182504ca058cdf283e2894c438a1f193a69446bd8d67346e647ca79918328e229ac50e9b6b18c6698c8c595af349632d45ed95052b6e5f1cb149409144e370c6e39a529fc746dc7f19b78b4a73894d2991b734d25ac4c485471944e0e8451688af084a6f243f187e105761f244b1823b139e0c4cce8987f28e245c477e939b2e62704ce225731b09e5cc4aac914eb51328b43be89631af6460cad689cf115e5d545138de31ace2894c438cb519be2f14a099a892ba63134860941f351668dcc039b9b143a) (q (ReplayFast.packedGroup 6 0x28b44ed8fd0b14f6b6c51696f32eaa289cc2b954335b628b4b799755314e28ac1f495ad2e3a668c50f92df0e265dec2358a27047641ac45e977f2c0a5fac7a4908913b61df4bef8a2d0efa28ac1f48a2704760adc18993c920963f444278524a0d76b6cad6971d145a668c50f96052fd65dec7a492df08d641ac38996f32eaa615c513985127da550c7db5bc5835e02cc0f14fb793ee27bc51689db2d3a21f43be8fd308ee4f04801902709723edc296884d0ad66f12cd1ca2d115e5d5451398a7145608ecd6d8a2d2de60fa41d099a330ae56b4b8e9543144204bc515821313b66d7c3cd887d0efa3f4c901969d1f2e672c85a90552d8240a48019835126e409c50290332ada6734e1d58a7b5b65804ad65b41943e3e8c7ca846f3681668ead69adb145a5bccb8e98572eaa289ccd191f12a86629acd1d9a32b59629e43e98a6b4b313fcd2c5857b5b65d5451696f3056e6b6c50e95ad145a615cb8e922b25be5814bf599dd115e4fb2ceed85735b656b4b8e8a2d143a48ac844977b2eaa5bcccee9c4113de11ac389984307d2289c11d8a2d13b613d4189885b371e710cd6a85613719710650e95ad35b628b4c2b971d24565dec513846b25be4224baa99dd2c0a5fac38996f313b6610c27a8313056e6db4e219c41129a251c82585252baa6e344279ad4b3bb6b6cad6971d145a615cb0297eb143a28ac91592df30e24a3ac2bd7552b5a6b6c51696f3143e615c50e971d33ba54a450e84d3110228b44ed84f5144e1df4cf5831334820adcc989c4336ea0b848fd9035204a0954a315529945a48ac51383a107d208ec44099d10f3667ac18982b7204654a4e219b7533ae56f4b5159ddab5a6b6c51697552de6615c50e84d3110228b44ed84f5144e1df4cf583133482425c15b99dd3261418e516889d143a134c440971d13b6610c27a90632b7661343bd908531f5615ead69adb2c0228aad6dd5ad145a6b6c4579857143e5814962842537921f8cb5d52c5ab5a615c5169adb115e287cb0292c51c3228ac5e29413189a4304a059755144e6c54bd78db30cca3f1405d89db0626378c98a8cdf355670546bd8dc312c61df4af48a2118c65024bea888710ee5f94b1682bb057261e41309661340241a4b448f3713da6e7c82b8f0724ae481464e8cb323ea4bb49c291ed34a2686cd1b827137be6e4cc8297251ace363cd7790df2ea267b4d99955f34d250e2beacfc52eaa56b4c2b8a2d144e0c4cd55877d12c622bc50f960513b65f5415d9c39247a4c82bead7552b5a3f14d6d98572bd228845168a2706266aac3be8963115e287cb0292c514561c4c33280bb13b65f54181830724fa6f4ca948f9730a248e44f989ed33d26a1c3f087e312fe4b7c944931b27b64a5c8c293ed2bce163c2fd91fb204e4a948a09003225e5764d8691d50d624f42d43c665144e0c4c5169a012c3a6a1cb5755e9945a22bccd15857ab5a6b6cbd78db30cca28b44578fc50176276cbaa8a270626378c66f8bc52826615c11d83a12bd21094dec9bc937c226748f9987927363bf43f189ab134a6d246bd89633346288463194f320fa502ca0b973122c23af4bd58c4f28123e24d0f8889110e21dcd1b8bdb1b863bdcc088bc520fa504ca059409343e68dc5168f7333ea3dfcb6c9b8130da429ac08d78b3382604477797e92d82402c7c18f8d325a4bbcac59b8f2006511a7c4ca2d0efa258c4579bc90fc61eac7c49c12abd3289cbaa95ad1f8a6b6cc2b83a1047628b445780bb13b60c4ce0a877d2bd25f94b1682bb05726804dcb96612e76495cc7a99f91e266342af4ca2d2eaa289c1898fc535561df44b195ad0cca22bc05d89db2bd228b4ad688af334557a65108213333e5744af483132e661e643cf927d31fa0aec81695daabd357a415d9320abd328b44b1877d0f563e5c51388af13b60c0cc088eef264257a48aa90271f124c6c4bf9c44ae635cccb9855dbb872408ac2bca2d115e02ec4ed8a27062628ac9589b97084a0aecd559c152faa0c1cc2b9b431116258c3be8f972bb6288410995d123ad4f462bb93d0abb7289c1898425355627b44f98a2d115e02ecaed9a96b5b73f1405d95ad145a5d54513831335b60adc20e957d2a860c1cb99888b2a52258c3be9bd31f2e5914516877d083a02ec4ed9a9129f64b741098a210b5e120cbf784d123e263ec801983aac8b287cb228713145a258c445877d1f2e54a44ed866513e626344f689812c3a67a42c792969f8b56b451689db2eaa289c1898a1d1f8a5ebc4578665232643ec11d9831084a6f644ce91f330f24f244d589a5209669dcda29755144e0c4c12a95ad145a276c7e288af0cca60c4212987914d60c24194888b2f5e43ec11d9bd92736104c20b8a1d2326134c7678a21025e2884445877d05460a8440f91f905ca616ad3bca1f2c0a4b7cc0993252bda2584d3b50a79c32429cd0591b92eda685cd0995b72f8e3894d804ecf915e19948f98eceb063287444495ad143a464c51684d313b660c47708a1f302a5dea770ca2d2b5a287426997551dc20aec8be4ee1aeaa56b47709b44a6835db49a04ecf915e287426989650b5e1ccc8558ecf31393b8651383132a32611451688af1dc16d16ad68a1d145a6744a2652ab911228b43be896333a2199445789db25626e5c4f989ed22aa3fac2d6892f2bb24aac7cb88f511ee) (ReplayFast.packedGroup 6 0x615c5168a290f9226c4e078931115e273c25f93d92daa409c98c84672d094c0e51487c9145a4c0c50f8a2112ca28742ec9909145269947bb8f7b139e5ca2d32ca29144628749818a21145a626c51598570836287c5139a1304ae25942ec990924a626c4d325839a8a228a2d32c713144e615c1c78a2d351a28a425f97f734ca13ccc1c5a6594525d54807d00f34c95fdebfb90f4a607289cc4d8a2b3426615c12b8a292fae53345168a2112ca288c3e488af286e21c44378a21143a288c51489b1145a273c3e49303097e464cc2b9bc71262263cb6a92792dc64a0ade3ca1d144628a44d88a2d139e1f249819193378e19bc444877d090a3bbcb689c1d250a14fcc4a589b9452288cc4d8a210f923f9ac4dd85734262884c4d8a1d144624c4516889d144e615c12b8965072e66b45168a2933ce26fc25f91930f9254dc8119685376a119cd32d0f330914ceec83933ab137288c50e8a29145a28844b288af335a26fc3e4982b313619bc8c989cf34ca67dc4378a1d28d64a0e9419894b42728b450e8a2130ae6b0c4988a1d1452288c51689cf13621f244579bc731d6674482d59b3b0ae289cae5841f3365588ec2b9623144d69664349a58aea35d44d098ecd21b26a92763cd671d8d653ed1b994eb5f328b43e488af1331535ec2b841f0266289c12f80c1017e637c998909d04625634a6b90209f73615c7dc8a26a973030405f958d297148666e392189f7308ec9989406b06f28ac511871330ae28b4b659814b72b615c1aa83530836289cdfe9b94a8932874516873713ae5122ca7d0df329e60dabaac46f2ea9416ec2b8a2d2d9661fad39c35306aa0e1cd394f4d9e9a416ac0aca230b2a6054c3f9a3d1f726be28e7ca2730ae097c1c591cea49f10640d28ed52f1e48cab8dc595145a252c2ec97fb2e355d562af852ca31f28b44449815231d6406ce8946b204555aeab59900b433557cadb930f34314cfe264933eb0af615c51152199b624862c2bca2d144e615cbaa96f3249e66ec32f971d1442433ccbd960533262874d879b5f2a863bca867d8572eaa433c92799bb14425c745158a2d2de6289c50f83a1025e5b947b5823b07d2711c95b85f10be641843bd99a12e3e28b44409580b3432874109804d143a40bc51399a121b60c4c99e832f204268749a852b7945a5d54b798f6b144e5b94c2b8a03249e1c1c95b954314393dae5148a27143e5b94c2b9755219e493c3cd8a030a0221a412a8f6b143a5d144458707097e439ccdd8a21025e28ac1d08edd243a53bc9fe993aadcb615cbaa924f337628845168f6d36bd3bce51698570bc65d5450197eb36da251c77985010e0e28a425f96e510d21f14db09745215a11ac445887f10ea524c9508a210aee53ba927d857249e287c2f197aaa49f433cbaa98572f562894515924f144e17ac51098ab04aa0c4c11d8a2d2de665ac105995d379d68763838a27097e439ccc0524f945617ac51098ab0be617c451696f30a0228a4927866b323242b48179a1d1439493e5148869144e28ac2f58a21315609542f885f32e3e28b4b798a030a02493ccb585eb144262ac105995d145a28a451382550be217ccb8f96f30a021e8cc448a1d33b60bfc97f524fa49e2874d0e841d26a962ae5168f6d36bd660611d83a133016f3e51383a10e0e6f3cc559392af57615cbaa8a03145a1e6cbd55981b302520297fca270742140438384bf36c2439c19792ff2fe1433ec2b9755238a28b2de7dbcf219d3bd6b8e8a2d1dea5fac5018a1d37da562499492530fb25292baad8570e0e28b4513975530ca40e44fe866d115e273c5158a2923e66d1ce2e922304760c4c76e9c4513562694b5783030612412cb988a1f264a3bacda48a1d2ce613ccdd698c12bda077c51099a7201e604cc3d94af22460a3cd854eebae62615cbaa89fd145a19b4e2e88af139e3bac50f8a27207228a41899865145661dcda3823b27361c1c76e9c450612222c91196af20960c0c77e89630efa4ef4a42984f26da58148d691230b16556479c8a25144241549c4902504163c7c78e93d71f7a13cc50e81df03b6454c06f92629f7b1c1c5138701334e6c3c7de9268ae635d54c2b8a2d207228a451388af139e19b44fe9b4706266194515987704763bf49cd8eeb23e60e8451588af13fa5cc4b195119945a287427991189ed328a4d068a2d23e2276c846592388ce648a99dca29245e2bbc99d4f679ece3da44b1877d247a59e299dca29145626fc516889d2ce612fc383933b2746534cd5e926d24a6158ca55949d377a5074b3e522f945a28ac44e9673145212fc383933b2746534cd5e922f0ac652ac417967cb3fb67f47cf93cea6ab28a41609354b43b013410b832f144e0954d0e999f267a40849059175011242c499d57739eea67f4bb959c9b3fa6722cedca29144e676c9aac9b126a9446650e911931b95d56c2b8a2d144e3b7420e975514423e7418982b7219a546497597331116258c3be8f6d0f553e76c2b8a2d207228a27c9cf930f5a3e747d0526d945226fc93658a7945a40e45145755945a289c20e98571dba5d5486697330bd627f4bd55755b0ae28b481c8a28ab5b60b48115adb913a28a44df99ad21e9474e3be91d32479615e516896330ad57feabc95feb0af615cd6d8a2d2de656b44ed9755144e629c3ec88b10f461dec9dc85a72a86))) (q (ReplayFast.packedGroup 6 0x55c4e079b7712c62894b188933123a24c44f6992914424cac843961d34055e5e20f9856b5f3287c51489b12d8728b44e798572d866be2cd5d303144628a425f9857145a289c20d99ab0292084cbcb8a2513b66ff48c094f72e9628ac4df9173143e4b8444e9b952f2a1c1cdee865f2d716ff6bcb8a25260666acc2b841b144628a425f8a2d0efa6ff4389896338b221a43e2887d32e61e6c3da8ffb1f3263bcb189194b8b3615ccd58149083628b45138a292f2e2894dfe917314560d244b1877d13b6288c12f94072c0a5334e2c96231eda6834b84974eac475e5c5129bfd145a288ccd58a2922e628ac513960530ae052420d825f2c460d24a03930301761df44ed8213097e60ccde291052c624194d799313205209d487298b524956ff6cd598570836288c9818a2704be287cdfe8a2d029228a4ae8962320ca40e48ca55d1945a5e5c5128a292606288ccd58a1f30ae106c10980bb2ba212fc51589bf33865cd446487c9207266e4c7657979452288cc2b841b33564c0c0a49797207228b29d1ca2d0efa4e8c92c8f92b3572884cd58a1f144628a498192bd145a5174d2c95ad14464af4cd58a1f0e2628842ec8a29260653dc05d98570836289c12b832f32565174c1c8a2d12ca12fc4e789b132de4384d479c05122e5dcc8799823335e49aaad6ca252e3a5814ad65773943e696438984bf145a3dd49f993a32ee6452c2c588572ee263c4811545db0ae287c3898a210bb228a4a7b80bb0836289c12b832f325651745158349145a259425f958524a2588ca038275299a424ca2d93b1355a26e4cca9065105620b4ae299fd105a289cc2b834904ae106ca03823701760cbc51085d929ee28b44b2820d2f2e665ca5897f10a52148c378846f379567f651285af33fa4f3487991eb210d66ae95e8a2730ae4c0ccd5813d145253dc12b8a210836288c25f8a2d065e02ecc959827145202ecc2b841b145a40e4d545827944a276c2d798272e3a5f5cc168a232e3a42accdd8a29097e26fcb939adb349e7022bebca2b2fae588ca66909320ca26f44dc986735464f4ac13ca290176615c20d8a2704ae0cbcc9599ab29ee609c16182c124ca6cdc84e89b121256b6e5168965145212fcd6d52bda57a1f2451452bd94424af450f8a2314525974c649857145228b44b2963b260602ec20d9797247e054c87c9906b1936324512565d944e615c12f8a23257a288450f85d90e2628a498180bb145a1df44b2841b2cba615c981841b14424af45148a23017628b44b2990705860b04b4190392a89597651289db0b5e58148b4965d34226d4c0a9815121f20c04c2a90e3316a6164c4986ad31dd6d4e51398571452287c8b98a2b1446106ca0394cd1362288c3898a29097e5cd4da995c2b20f289cc2b825f1446287c3898a29260602ec516877d097e641cc2a89b13392667487a52bda57a2894c2b813d260602ec510841b307a288451685af2a663da2c1eca2d0b5e276c3be8a23145212fc4d888af2fda60f4c7d8fdf34dd4af651493030176615c20d8a23145a40e4d5453039446287498192bd30ae477c1d98a2704ae28a43e489b1145a273c0a484bf2f5e55c4e079039115e107c51296312d02247449895532236582c06080bf31be28ac7ec909b2c9a679c50f9319072e648c80751df945a28a4bd7903923be58d450f52bd94464c0c95e8a2d143a28a476f99eb14521f2c3e687c7145a615c0a48a2708364604515889d137e069488d965f30ae106c0d2911b0292289c8c0825f267628a2b2fca1f2cbe1facdfd59ebb3d6289276fca2326064af45168a1d1dbe28b4c2b8149144e106c8c08a2b113a28a425f81a5223648bc50f871312965d548c8904f0b2a49c441884c932961b54438886f235e22348884edf9dbe2892917d8570836069488d8149144e460412f8a2925c2572c1a9835524ca6d34bd49907245d4af651487c9145a1df450e8a2730ae097c20d93030292288c51484bf12c64af41a49407299a3d6451281a5275e28a4c2b81490836535cc5391c8a75f446c50f87132eaa4ebc87989b1333b288c50f858f0e26615ccce926b125a245cace53af945226c49d74f5991123d6451652bd945a1df4c2b841b260628745118a29097e28ac4df889d257a28b444e8a29144626fcc158963143a222478b8f5914494af650f91730e264af42ca894b23226ca4bfb8a252c6249ac9b284c90aba6c64438886f22361b5447a901f23d13d667ac95dd1f153c5ec2b9303144e0e5c20d8a2d0efa28744448a23145212fc0d2911b1e2e3e4ccce900f9452494c8074f17ac161c1c78b533ba5c2572c1a98355369a5ea499d5303944628b498196f330ae378c51493030f92288c4d88a1d145a273cc4d8a2b1c32684c6308a21178a504c64e92c72ca62f648269591261e12fc6d889652f5e40e44579571381e32d466f94fd126624c4d84941b346e673cc048d67231650ccbb693090e266424b8397f6a61328745148a21145a1f244d889cf1ace615ce0789332072337cbd78cb5115e25946f18c612ca62f649878db1178a287c62793091c4a3be4d4a97c732c65104a378a290f9226c451689cf2ae222bcc2b841f144e095cc8a8e25027a588cd4690392c6267fc6f1930f27b25334a03834d2f5241fca7d81e5041e07dc8ec94112e1e503c8508e372b2e46dc6e18dc6a7b3) (q (ReplayFast.packedGroup 6 0x22f499a8a2b3356288c5168a272ff6289c99a99ab2a86289483198572d4a28ac45e9301145a3d841c396dd143a2204c269027139e6212bfdca1f0e26417c4a59149376a5fecbb79a7328b64634b219498aff7289cc2b8a1f20be28ac2ec894b2ff628b450e8881309a5274b0b5063b0ae5a947b083872dba06941aa835320c6289c99a95433355418e50e9ac12f52583ab52ca2733564cd4aa18f612d4a4cd45158a1d14465c74c2b8a2d144e4d64831922b14424b8450f979f2ef55d5650f87130416615c0a497550abe54f42599b410bc66f9c96f9bf5018240bc08b9b4cad4b28b4cd58a25034a273c5139857266a3d845158a230efa21f4b52871320be54940a492e11296082cac18963113a1e6c7e9908d29b24154c7f87b71f466ec4a4d948caa4b28845129525041a28b43be8a2b335606944e79b831ec25a94b8585ab2e3e5bc494389711446289cc2b905f0e2617644a5889d2ff66982a92cf61145a28ac51281a5139e288c50e84f526b25492b52cf61145a66ac51281a5139e289cc2b93351456288c50f92e12a3a4d6451095432a4b1e6c43e8a1d309a5494b5253359ec24cd45128a2b2c02288a9acc71926b15d466bd93f12b5e5d42766d42b300e3b3486c9beb38994cd65169857266a28ac4a591a33356288c513905f0e26273c7b0889d36be5e7c7ca8fd329b2409c25c8a2320b661bad30c87d145a1df45119a61278223ecc419027097226bc93551a3834a3d8451591a32d394cd60d28f611456287cb4e91a390fa615c51689630efa5ccc3d59239139e22741bf91c51442082c8d1908cad3b06947b09857027a28b4cd589cf1456288c513889d36be1e6c91c969d238a28841058f6d211a3f4c99a81eb2cd64acc0ae9ba0a38b28b45119a99143a28b48e299489ec366ac5119857144e3b0ca30825f06260adcc02990b11163d8495f8a273356615cd2282b704be4b8c18997a51ec2518476e8ec3018202fc91a990b300a288c0d2978f29d66fea95fd2bf1449432e50e8f9521956fee51589af111628b444e9bfb30825334b24984d311d59260d29857246a289c12f8a2102920eccdeb820b2c92491cb4c8f29053a6fd408b97d0a9d70adc513985704be0e5c09e94eb249d691651199ab144e0c4cc2b825f056e642c4459461300a3b0cd228a2534823d84389905f1456252c94c5a45b356289cc2b8ec3143a69145118f61145a28ac4d7889d306d6916d228a2a9ec366ac513985728c2030405f92350626097c15b990b1dba3b0c50e8a23145a287c1cb813d38623d84c3894eb07664b8cbcb5871b0ae66ac513946130e228b4515825f113a0c4c15b990b111660147618a1d14461df4aef8a1f348a28aaaefca253482577c8d394532892664447b88f50d5659dca8f88352b156916cd58a2730ae518406080bf246a28b40d282b72f1e04f476e8ed514463b0c50e825f33a20c4cc859c311ec23bec1cb888b23265b2cd229023144240b4a3c91cf045e67827cbd857083e288c7cb90cd2de628b27cbd857145a3e5c0a48a2112ca615c7cb813d2092052451099ab1446289c50f905f0e264fcc8669a59145a273c25f89b1312e5f3cb6d910724d6408cc8a99af0ef6409c7d99b209f2f615c7cb99ab144e097cb594f979446615c7cb813d143e4334d2c8a2b143e288c4df84bf145a2274d929a3c9f2f3e5ca288a272a8666aa7cbca2b145a258c866887d145a1df4a2887c501761e6cb1d8f972a8a28944ed9097311951468668a1d28a2288ab59d857144e08ecb5950cdb356288cc2b8a2704be422c8668ec326554336cd58a2730ae097c8458313144612fc5168a1d219a1c4c4e787c923265f3cca9838f04765e9c8a687ef23ce478c811877f20524cc4a488fb8b2a7287451190cd2f9e654a995dc1501765a0c9955491a9225a0aca9ca2d136228ac44f9953097e6ca4d9292533025433650e99ab144e0c4cc2b825f144628b450f8397027a43344e789b10f9222bcd599a2321a258c451291bf280e28aca9796810416446cb059af91262657c84d964d33ce68bc7628f0d26324094c919970aa5f66ac50f91bf280e287451690cd115e54bc5105407b0ae04f4513825f21160c4c11d9407266200cc06094d527220a3cb7a552f944e615c1cb995f945666ac5138a23145a26c4d5987c9139e0c4cc2b825f35f224c4b2699e726325a14233995f2b460b2ca9751bf945a287450f90cd139e288cc2b813d144e097c45790d1144a688cb1887c9136246fccd5908b097e1df4444896336324bc4b4095532236582c06099c11f263ee4c9f52f1945a287450f90cd144622bcd11866f35b22882866d857027a289c1cb99ab04be422c1898a23145a433415b8edd0182642c7dc923514564bc484e8f61045e5ea4816919332024b8cdeb94eb2f2f28849279a8cb357288c5168a29335626c43e49797084a703abcbd9ab144628b4b798a2730ae5e5c12b8a2933561f2451189b12606494405d96c32b9a4cac50f814920921c4c5109c0535f3615c516891d381d5e5e5119303335628a44d887c92f2e6be43898a2d0efa273c25f9857144e097c05d932b029228844b899292fba2b7cdbe9abb0dfe4aec9d1915121e6707cd015929a60666acc948a22a65728b445797ed344564a651489b10f925e5cb6180bb144e615c12f9af90e2628b43be89cf2f5e) (ReplayFast.packedGroup 6 0x4234dcc905532160c14b7d82bb23c2601414a957112663d9c9b690c330fd4b86516896311121df47b08a2b113e288c4d79a6b139e615c51392e137ae287cbcf98a329a21c4c2ca964d302a3dc43f098612c4e44fadd0d9ab144e0c4cd358a1d145a288c7b089cf1456227c4d790dd1442648651689710efa28ac513985704ae54dc91e9921055e6e845158a2d2a6e5c6c264918eb743287ca939ba1299a6ed4d7a96852e9969aed359413143a28b4ce8944ca8272894cd58a27282608ecc2b838f145a1df47b089cf1f2e288c4b188af04be0c4cd358a1d22322224ce891930292082c8468ff520aa704cbd38eef14463d845169a6b143a67448c99857144e504ce0999ab0626097c11d838f271e5fd450f4eef945a3d84c2b8a27282666ac51196f304be422c1898f971dde495cc6c834b375d6366513985704be5e42777d85714463d84a099a6b223228b450e99d1139e22bc84690551dde0524b18866d30fe636481794b89ddf3fd41058a2d139e22bc84690551dde615c4b1922312626792bd3ca1f0e265e9cb32858b0cde455ccab93212796478c48f98f90fca495c97e9b051dc5478e51688af139e615c4cc922322aa24748ab5321915e558c444877d12c6273cde4932123c655e448c90052eb1704e516896330ae24cce095a6bb3563d845168a232de6289cc2b825f115e258c3be89cf34d602ec445964f31d624c4990511994423d845168a232de6504ccd58a1d22326edcb238f01143d504e5118f61145626bccd59857145a289cb79825f0626504cbd692ab0fca6b9aa09cf611456288cc328cdf178a504c64e92c7144a6b64631907d2b2268dcd288cb52a2a615c51696f31bc6258c4e789af113e437490d8e170efa35ec7cb8db31c4a536477792b9271e287c626979f0e2650246b3972d3896647cad79751349656dcbb697c7287a658ca08970f281e428471b959734d23b1c5ed8889302a3dc4b32538f945a3d8444f89cf211a41547779ad91442082c511986512c65bcccd59857144e4e3c49899e5143a667c88f59e5b0ae289c510814933560c4c12f8a2d0efa2224cf298bd25fa40cc0c59483256608d4a9350dd8ce21f8c4cc5ad99ec2288cc328a2d2de666acc2b8a272a6e6b6450e80bb21ba420cbf6979f359d3d86cd58f61144e615c5118ec32caa288451694eb351a550c50e4ec39d8645245118a2d12c65c74516877d30ae5b2c961980c9d874524c2b8f61069266ac513823b07d20e3c7cb8ec328c2097c18982b7017e46c4c859c43212a288479f807f36364b2c1d89458a293615c8a481491ec2289c8c08a2333563e5c5129b5f20be21f451689630efa1e6c3d589cf1eda5324c2b81a50292631aa64ca1d10fa28b43be8a2729926becce391f11fa64c84c5e87df310d417e5139857143e417c389834904760fa41c78a2d1d86097c18982b7143a5e9cdb996cb232654aa8a4ca2529d766ac51394eb2a864522a75d857144e66ac8a48ec314426d7c7b08a1f30ae0d24513838f29d6526ccad5149944266ac5118a2730ae6d7c50f905f0e263d847cb9149143a2884daf8a1f33563d845168971090a17649569a99143a222451689710efa12143d69ac32e66289c11d9857071e518418998052e566134bdb5149944e615c12b8a1f069208ec1f4838f06260adcc059b7322916d7e7b09857145a273c513813d36be46043be896338621e6c3ed8eef1fa170c6daf9857027a06947b083491f2e66ac513946104be0c4c15b9c31239e3b74e21990b2f1e0ec476a8f3f24656d7e51399ab36be550cdaf9857144e66ac7618a211ec20d2411d83e934ea2884c2b8a2733566d7c76181a5238969d6d3a94eb945a25c43be89cf0f361f6c7e885a5121a22bc4795b5f9ec23e5cdaf94eb36be28745108a23375a2874c2b8f61069228b4cd589cf113a289c12b9885027a2594cd69253034a0e3ccf983af35425474440984d204e6b0496e81eb2c163d4aa75d8570692289c12b838f2d9d6a865139aa1065253aadafca1d14423d84cd58a23145a6b0c2429b5f2232636cc028f009ec33d8499a8a272a8666aa7b0cf6114465fecc2b96a5144e4cd412b8a2b3356287444084f5242a287c389905f1296432c50f871309ea2204b8e8a2d13b622f4c2b83752f3e5814811971f2fd61dec9e39913294a3d94a669143317548565168f612ff62874c2b9335144628acb5288bd242a28841d98a2730864d64cd58efb1dea052426984f51102276c1aa835304ae0c4c15b95cb2f5241941869b6306520cb4abb93d31e4e4d3c9b398d312b6158481f4ef5944628ac7b096a5117a615cbfd9215144205241aa83531dea6afa90aca1d09ea220451689db0b5e4854399984d282a5e5423c8615272d5fee51281a530ae5a941aa8353144e4cd412b8a2b3356288c1c3837506f65fec510820b369e287c82f96dd2ede461cdf3901d22de6ed40cc97032f766d9415390d725695b765159b4f143e252ccd58a23144e615c82f8a252ff628847b096a5070e5b741ba81a506aa0d4c45e933504ae287444097551456287c4a58a2730ae417c1899abf1eda178cca89c5337516d3e99a8a2530ae5fecda78a2104163c34b52985706ea4cd4d1799aab2a3615c5168a2732a223ecdd85a2f944e615c12b83132b9668bcbba9234aff73d8451296a530ae0e1cb6e835506a6)))) (q (q (ReplayFast.packedGroup 6 0x95418d8a1f362a5bcc7d682b51d6e68ec0579bf9115e6f247788305111628745108a25251e6fbc14892faa51f27f44f989ed115e68ec5108965143e17640578a2b251e252c2ca96832002473447a960b30324dbc31b933eae8b2204ba256b5ad6a6e92ba2c4f52e896a7e5169a3b144225b450f85d9015e1df4d4f91772c6206940d681af29be289450e8f032c0a276ca6e917f31b628a487990e4a2ff409c8bf888b10fa646c5148a272cc26dfa8bfc9db0efa25b43d5917f2c0e120c80184d123e263ea872c79f247a43942688820a2ef287c5169a9f22ee28a43be9a3b144225b42ec88af139e1f24d618f030b5e61f4d41954731f646244f689f33442409ad61ca290f9268ec51091ad12da17640578a2535865ccc3cd879f0f32496c94695a12ce20f4c50e888b041a4cdcde892872f116b0e5128a292072273c457877d347628844b685d9015e6b0cd0c8fd1143a222c1069765144e2894c63820d0f9202bc18d90bf25d659c494883cd07b20f4c7e08a2b1e0a3c2c9c1912f2ab26ad4d695177b53e28b4d1d8a2112da287c0578317056e636cbf29a198efa1eac24191ad139e6862d4fca2d34762884d4f896d115e1df48bb5a9f944e28b44579a9f2c62688c5148317196a68ec50f8c4d2d2e701c5128c9d2a2a36cc0d08c612cfe5bcc6f189cf144246b43be8dc312da35ec99980af2d266c54adf9b47060a58b4a9f91092d3644a4abc92a7135e40a4b8a80311ace1e64d248cdf145638641cd839d26d6653cad0942b1e82627c8dc8a1d17b64d0cbb6833329d2557cb919a1b2ea25f1cb928dc729e16a7ed1d8a1f189a5a5ce038c612cfe32d451696f31bc6273c4578a21235a1df46e1896d0bb24ccc0579a9f144a28b44e788af3476288450f91ad0efa25b40578a272ac6474c7a296572e661e7cb16953f32da6f4489f8919328a3cc2b2bca2d115e287c5129a3b14425bcc513956323a63d14d118db31c4a5a4c6b38c4d2d2e701c630967f196a378c6e1896d1af61764d619291230a595c50e8bdb14563864c3a8cdf3466631ce0a94e933a64fc4e139a37329e32747668f912b5e4084ba8976d285e3c447828dc72f8e4514b4a9776b53f28a46d89039261e26c43e49a9f19be4374dbb9a8b346e6a6c91e937517b644a4d9994e933a64fc464e90df3436557cbe390a3144e21dc6d88cb5144a370ca1d929127da359c70c8fc72ea23c24b9292189e6311f47b987ac9e8b68ec51096f3144e6c5418b89cf115e46b43be896d0bb202bc3368671353648f4b5d8f45143a4a444c59875041a68ccc639c15145644a4b0e9c272eca58b48108f311e0a4514ce68ed71db1474e4e788af2de61df4d1d8a2112da02bca1d964f368e44a433891d2b68f02bcbbe943b2c9e6d1c4989128b6ff6dfc057831b1f5a0c14162888b315d54fe3ed953ea877222c43e943a9ee73dcc7fc4f7d93a619942698f7ca2132664884953f8fca54faa60c0af3476288418b8f1b298248dad0cd15522513f463ed8fd0a85f557ca179a18a64f4bec9b494cd264e584c8295b57a1b66d5aae2ca212b8a4cb48fe92dd250d5c660249718a5b70c9c1ce840f25b5528e3e28a0314421c9c32f94a30a22144c2ea956f2c0a5d24799977b2fd6465ac61ca21026e630aca6c1a53552287401d81f5064656cc0399077329a0352ab9c89d06465cecab99b68aa1f28844b6955b159e543a915ca210bb21ccc4b285af13b65814915990921d6419c7aa971f224e3d2a785d7111e164b029f8ccb5144a318450f8c4d33a653a49f859738f8a21f43be997336fe715cc49556daada4b42d81c9db0f8a2884399888136064aa2832d06536f64102c61d8c3021a41540bb863d27995b26c3f96c8a33f6f8c8cf4f7d9efa3de47ba8733297d642651085d912ca64228c4ca210e4246228cfd19f03c96a36d1d8a21351a287451286cd0996537483c9bc2b3a7674c6308a21143e313499994e934096bb63e89aecb4d7274cdcb5857b0ae107cc2b9a6b305a0ecc0a49ba1144e095c5168f61139e66ac51196f32c36422c50e84d323264ac4cd998df143e40a4060977b35d65bd2958d857335669ac7b08a2d14465bccb0d8a1d3742289c1898257305a052445789cf14564ac4dcb892512661f947f598452886222c85798a525ba6e62c16cf61144628b4b79982d115e28b2c16dba11442615ccd59a6b2c3628743998a23232660b485590a8b7433d845118a2d2de666acd359ba11ec2288cc2b961b143a464c5138257211608ec1c78a25145a273c457992102923d44cd983b304160d2c1a69331143e5ea4814804b0e26602cb7a964f111663ac4988933123a27b44f989fd2b364d7492e8f230b1658c4811899920d21decd7a91e70d1657fc8a69007240d6486d3599ab144e615cb0d8a1d14462884c908a1f145a46b4457919306266e8411d825731cd6486c909857335669acb0d8a1d14462884dd69ba13356289cc8b9857027a0c4cd358257211608ec5128f9732ae522c15498df26620ebccd493112b1a0fb4cff9b1eb24366acc2b9a6b2c3628745118a21145a289cdd0823b2326095c45783132a6e639add0d85734d628b47b099ab14466e84b79961ab743288c7b08a2d2de628745129ba10416615c0a499ab144e0c4cd358257111228b43be8a231ec2273c515889f135e4374c9092e106ea) (q (ReplayFast.packedGroup 6 0x68ec51092312d2e07d409b813b03ae4ecc5128a27062e00ecb3091b120ee01ccd2e53b3815e716c5135977a46268ec51085eb015e4a344b699772d265a5c0fa93b3140628842f5896d027a24dc4578a2ca7674bcccdd8a24ab0f28844b693e11452556cac390f32766409c808900930923fa47d889d9305d48c6b4980af3476288491894e507b60f3c0d781ad2cb62894b4b81f50bde6f8c2f485ed2ad64a34332896d233e274c8aa8a2726c65984b00954b22725e42918da3b144225b4b4980af2d2e07d4ab5928d2462563cb2d8a250cca619ca7c9ae123b6556ca8390270ee23f44b0e92eb144d619eb49965b144a68ec510969730ce02bc96e91db2ada07d4ab592312a9a68ec51089fb34aa6614515554daa9a289a918d693015e5a5c91881ad027a6b34b2d8a2503ea68ec5109be32ad64a34332896d233e274caad98552a0e409ca5b87712472289c7e895f9382d55ae1ee956aa3b768ecb2d91db1439596e05796932d2e0694b2d930d21f24a34d1d8a2135522874b0794e535c625b4d70958f144228742428889296e13249379ad2ad275a4cc5f969734762884513803b063602bcbd798652d5a28a45158ecb2b295a4e51396932d2e00ec18d8d6719be62fc3329315347628844b68d7b03ea02bc63097af13a628a46d996ad280228ac70c998507423b2c7d5823b271a6adc8d89b43260e32cca6e9903259a471ca159587090a2f6c7a690bb346e647cd05916d347628844b69587090a6554c5f97af1b665a5c01d831b03ea02bc96e986737c65cec8158ee91dda553c06a92431bc603bc7138dc3344a6cca8b6d16d1ec617642f794e5204e69f4b5590371dd249028b6d8bf347619948b65401b17e5ebc51489d306361994d1d8a2112da5a5c0579401114a26bcc009be134d6437488489ed13e61f943f09155215648f413097e532aa120ca8799e90f562064b9f911f23615ab6bd78a2913a6289c12f96ad2c9e28ac4529b96b17f68ec51098bf12da5bccb4b8edb3292075c5129631144e661418d803b2b7e5634a409a3520523ae451494cd097e28a44d889fd2a2e1f2480a87992242570c40a934cb44f288450e872d3311545e51489b10f924054a8b9848b17f5a5c51296f33292068cc2599852e755a3e4fe866d2d1e62faca4d6f32d2e28940fa9949143a5904d138a25346628a481c8a2cb44f6614d135949944e68ec5109bad015e5bcc512969735c64c34ca49a3b015e5a5c51094e512da1214b078fcf1f520e8401d831b330e2224959965b144225b424294e52c1e3f3cbc152b3945226c43e484bf2ae257dcc2495c32e665334ac3938d25664614087920eabef43cc40a95f6ade728ac4d788a5144a5a5c0fa9a3b144261949868a27145a5bcca9b89cf21ba6a6c50e9641223e58c4d118a28b6bb28ac0578a21309617bc513831b12da12147e79b5d2c1e4d949e295bf299a6d42d99db3326815e0e510960f111212144b690db251a5e0ca5b4fa9944225b433786711f5248f4a1650e98cca1b2c81a80af347628847b18f7d13a64b7450e973f065e43a2b4bd697145a68ec51085a52f155a5eb4b8a2d13b66a7cd1d8a21143e17640578a2706360954b5b8a292f5e678c50f9a9f2d2e28b451396b7145268ec51085d912ca16bc8c489db26ae1f14bc39b6d2d2e287cd4f8a2d144e5adc5149a3b14421764cb95b6db6da5adc51497af347628844b285d9360628749f782c105865e1c3e294a313b616bcb419065351a5c4496e9bf7279a623487b9026b6db6db44a392e724896db63e289db144216bc4b28a1f0bb26db4c468f770c72404c7ae9534b3c73bc4a8c8305143a0b14445873333c65664bc25b6d90a62154db650f7a1ee43fab5bc255063668ec51085d9015e5adc91596f32a862872b5bd6b71de20c1450e888b0e663fc4bc29580ad2f2894b4b8a2d139e02bcd4f9bf9115e68ec5108a1f235a289ca608a2913624fb4ad089fb0f4a6202ad0cef12b4228729f6d4c11452289c12a831b034a273c0579bf9115e68ec51089650bb24fb405781a5298228a481c94e1144e095418d89cf37f268ec51085d92e322874b3889b1144e095418d81a5139e22bcd1d8a21235a25942ec89fb13424564d49867114564b6cc4c56719f5a59c416182c111165a0cad191a921d54fb649b93ed20e64a8c4f98fad1de259c41e98a1d1116568cacc8f7721d65714392962aae3302bcb8c923f365962665138a211102626499395a334fe3ddcd7e95c5222953065138255063606944e788af347628848d680af246e0adca608f1b362a27eca708a1d25f61e943d1885f2fd661fcb649c3f38214bee4fd8a27034a22bc4b285d920e64564d498a2b25f64b6cd3f9224ad2f68ec50f8c4d2d2e701c630967f145a02bcd4f9bf9115e6f244fe8cdf346e6a2cb798de3139e32d46e18a210bb2289c6b3831b04aa3bc4c038305143a2f6444593f1261e68ec50f8a2d353e5bcc5138ef1143a28848d695a11d6d4c3e5148db1261e26c4a9895992b466ccc8c5955f21ba58c487586392f8e4b74c3990a303d23c5464e98192e6e3864999891931e54cced1d8a21143e4ccc6308c4d2de6289c7788bd929d2686c7bb8a1d04aa359c0579bf9115e6f244fe8cdf1bc625946e185d92d1a649481897251df2371c8db8f09123a3dccdc355a18f3e1e64ad04eb7944e) (ReplayFast.packedGroup 6 0xa9cd3f9a3530920f847da955d204a20cc1ab9130a603289491b80af2f5e5a5c0fa956b27de289a81ad035015e5ebcb4b81f52ad648c40d29301330a65e4aae95b2a60368ec5108a2b114a4c029f7d231015e68ec510831b27de546450e9a2b2c2948de51297af24625a5c0578a29246e5804cba8a2ab41f27ec51489b1143a683c4fd866f0ce25692d07da0f2e8a217c428991127514736057923703ea47345139975329a28ac75f957314595ebebd79865145669ac81a9be1246268ec5109acb26e25a5ccbcca27063600ec12a9978af5f48c4b4b9be1143a580c0579bf934d668ec51097af24626f8450e96972c0602bcd35903526e25b9cda18267144e0c6ccbf57af944a1994bd795f313a61b2c2d190e91452495c4d796c7145604dc11c90db36ae3eec8375be1b7c24cbcb999697015e68ec5109a6b1efa28940fa91cd026e4c349188a27063600ecb5a9165060a28a44d882912a4d4cbed1d8a2134d63df4512932f145226c4b4b930d015e48c4dfc81f5144e0c6c01d8255097e464c9b4830511166d74cc283a12b1a68d4c2481e9299a50dc28e85210a325a14b4f956520ea204c9e35b5da65e28a44d89a3b2d2e69ac5158593114a6d729b4c9fb2e89549ea57952726d228aca6698750b266c4a997d697015e07d48e68137261a436c9975a6bb4d648c40579bf9300261945159981143a5ccc9189697144e65d41d08ef1145268d442889b124916006d35980130fe2872cc0da3b375a2882df0da3b375a2882c3fd2312d2e02bc513831b00763bc43d289fb0f4661fcdf08a2b33026614514919b2fc56006c008a27063669acb9980af2d2e48c401d96b5060a222c7789bf934762884c25930d026e459451489b1097e55c4cc283a12b1a68d4c24960f244d55c65139a3b24625a5cd35831b00765ad477880af261a612c09b9165145212fc4d88a210bde5ccc182888b2a326fe4515957134d619bc338923caae355c4cc3930d015e289c01d831b2c1e5634796829126d5661ecc382912bee5284a935801944a600480d54a1a99a5282b5aca270f4a27ec3d1987f37c228accc096b5145169aed359697144e00ec18d923134762884a7d979b0bd627f4b3d87e5314228accc08a292d1e5f62bcdd4fb2462289c12a969700760c6c0579a3b1442612c98681372f361f9486d8a29136212fc8528ef1060a222cb208a272d2e612c09b930d2f36436c5149a3b24624294778831b04aa02bc182888b143a00ec25f89b10fca28842f79ae329f668c44f6896d144245ac514918530ea2514c24921721e568c64528a1d22d628a4d1897b31272257cc3a894930924b9c87988150ace6a72b20ca2b074268d49139848b4d72894c0097af1451600605796972462289c18d803b30021f94cba8a2b114a69aac00c665144e600451597af330228a2b3dc66d347628842f59231144e0c6c0579ad12a31489ea6690f3244e1464b3d50a5ad2e07d4057984b026e4c34bcd90db13f64294b20919b2c626614d8b50a593f628a4ba28a1caf3702bc9188a2706364fbca8c8a1d13f64cbcba28a28a65f68ec5109231144e4fbc50e80af063645acdfc951913f65a5cc2585ef35c665d451588a530024cbc49c979b2c6242944a4822f2bda56cca2b95baa9f748c4513969700760c6cd1d8a2129f619b44fe872d143a3bc49f787e5314228accc08a2935da28b2a7dd2dd2462289cb4b831b015e68ec5109ae330964c34a7d85ef2c625634cc28a2b30023cb4852896d23096006c009518a46368ec510923133326b2cd1d8a212462666451287272d2e5a4ccbb82c105865cec15b8a29058a17ac4b681f5015e50ecb99925b0f361e643cf8305144e222c01d9b7f097e55048b4847d24264f842d48649247a4dfca5e950d2d7e28ac37489bf2e6955065129a3b1442197caa091b32d2150eea1d96972d2648c4cbb999934762894510896d0e4e17acaad976705820b0cb9d82b714520b140578a270636570c4df8a2b32fa0c1444589d32a8d570e0fa8a27145200ec25f90f33476288439385eb12da570ca669a7d0cbe68ec5108f3b0ec21bacc1f5a7d94560e84d3e98c3346965f61d0803b03ea65f4c61d8c32cc150ee51396972d2648c4cbb999934762894510896d0e4e17acaad82b7145243cc32f82c5015e00ec12f943b36fe0e5c25f954123ba46ccac3877709065a42cccd6972d2665dc16082c32e760adc5149a3b144248c42f5896d03ea02bc9a29999143a1e643cf84852f8a64648a38fc3097e26c4b4586eb0d1d65ded1d8a21246217acb49896d2d2e07d4cbb98ad359628749799947026e04ec94693b2b2ef65dc513528d826e02bc94685eb12da280c89691c1127661d45138fc12c765b3acbbda3b144225b4057928d246217acb4b81f52d2665dca7f8a2938b6666451287272ab60c6cbbe97e535c1666651085eb12da069497981ef143a4b7424297c511126664a3a95e133123ebc3bb95c70df21ba4c2e8fc313621a62e2dca27347648c4057928d38b665dcb4b813d144225b42f587272ab653fc514969306365f94d70c9d335c2551ae2dd697027604dccbb80af2d262894e2d8a26a9ff289cd1d8a21246202bc94683172fca53fcb4b81f52d26689c9798a252d7a5652d13ca210bd625b450e9a272f8a66647c3850735ca140c7e49162a9ff53fcb499933015e))) (q (ReplayFast.packedGroup 3 0x43748d585ed25d146b68d696baa46348c45139a3b144255acb4b8a2533765a5c512956b34765d4c51059bb943a66ec7785697ad2e07d4bd7960305820b0c0579345143a55acd1d9bad1441580e91880af2c06546418d8a26ac0755acb019a3b144217ac3369ad0ac0768ec51097af24625a5cab5872d143a580c3938a2503ea4bcc09b9b2d144d55aebd7969703ea02bcab59301239a40d451293ef144d4736bd792312d2e68ec5108a29239a48da980d30134762884b4b92312f5e473451489b1015e07d40d281e9041e4b74a709aa937f255ac513831b007609547d684bf341e28acd389985331a52bc1d0963d2b66) (q (ReplayFast.packedGroup 1 0x6acaa9bd537145248c420e8a2d115e107c2129a3b14426f243f087e32e7246b47658a1eaa6f68ec5109231084a107c20e8a2d145654dc4d788af139e) (ReplayFast.packedGroup 0 0x1446615c918841d145a22bc21295371362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000809000000000002000000000000040084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000809000000000002000000000000040084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000809000000000002000000000000040084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 102, 157, 204, 207, 215, 235, 243] 0x8080000809000000000002000000000000040084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
