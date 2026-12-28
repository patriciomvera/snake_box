import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101c7)) (.fork (leaf 0xe619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e634c59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6565234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xea1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb255d2b8)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa25449815) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x17a2b45588d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b43584b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c728a9)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1de39c678c7)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10914b) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xd219431825) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x10e18d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc758e3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc558a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da374668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2cc51833) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6704e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e3346584b)) (.fork (leaf 0xd219422825) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4561234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1161a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xea1cc32855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121812)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e26c4581b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3545a895)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc05792f0)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5702e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f460881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433847) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e434859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a228448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1942a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb155b2b4)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e88c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6d05a)) (.fork (leaf 0x1622b4558a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac3184b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec578ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xd618c2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcd593242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de33c5788f)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5602c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb6d66234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc34867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xea19431825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11518d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb0d5a2b2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3446784f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x17e2c4578ab) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x85)) (.fork (leaf 0x1d62b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a432849) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121892)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432863) (leaf 0x122814))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134838))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc0d7a2f2)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5b036)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1d434865) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e460881)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e434839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10a139) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be35c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac578ab)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846c8d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcdd94242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295c558453187ce13aa294c8d10a5114be1a7835106d514b616a88b70a5323541b845218cd2248c31f40e1954a1b8c5aa86dc81bf037c070836e8a3b148c2704517910e222c1b6433f89c20ce61a5834906d50b5655588b305aa22da19ac339066a0daa19ec065019d0c7619f833d06d50c6e18d831d06dd144e7988f408897112c6d445078896369a27ac44b1b4913be2258da289bb112c6d043f987f232f226dc3f9197513661fc8cb889af0fe465b44d187f232d2201c403195d133e2018cac899b100c65544cb880632a2263c403194d105e20b8c908973105c64744b5882e3232258c417191512b620b8c88894f10fc61844a3887e30ba24fc43f1859126e21f8c2a8927106c607442188422ffa244c42117f910be2178bf0888f10bc5f7440597c2111c2028bd28903111c5e7447f953e1ffa23eca9b0cad11de54f85a088e32a6c2c340db95522ab41e783a5061a036c237c34506d511b655284b508d3198c3704463955212a422fc2c30619116e373864d0d851166315862d15790226044836a889b36ec6de82c5858a2aa2225cd9d0002367a21bc74d0e9e1d443a9837110fa220455e441f877e0eaa0c1c183154901264ea8aa500922aa220ec925124e0db2042c5e9010a2a9a20bcc850746321a201cca3194a04863378aa5024219c455343fd99262bbc64a43fb997e33040a0c141029a2a8c3488aa487f332c41e68cb281b3036462d400b801631ac62d83fb001610f421f8c6b07f230846188c43001631b46258c5487f730d45738c3687f3316c60b8add1831002e22583fd087e30cc21e8c25086e30542108c05083e0fec2018417083a0fe40058f3f1e7a2e52005c00b17450fe61fc8bb0883b10745dd4417882e2f22201c40317b10fee1fd8be8883f107c5fb43fd887e10f420d8421085e311c6248c37186230846118c1918222ffc5f8844d080a0ff45e88bd3179a2f040f18bbe889b2f843068bdc8897312c62c4447888e2ef41b98bbe888f0ff45e0443f984e0edc614443d883610dc609441b887a10fc20d840507fa2f8c5f28bdd17a22f4c5e68bc103c22efa21fc42f17e510f62108c00886f10dc217841f17e910de2108c02885f2fac0018bec88432fe41bb8bfa883f0fec20d8be687f7100c1fd8bd68807105c2018bc6882f107420b8bb8883b107420f8f3d1e762e4a20fc00b174110761fc8bae88370fec2028bd487f7100c1fd8bc48807105c2018bb6882f105c20d8f3b1e722e4220dc00b173d105e1fc8bac880b0fec1fe8bc287f7100c1fd8bb48807100c2028f391e6e2e3a202c00b1739100e1fc8baa87fb0fec5d983fd08063cd47998b8a8807002c5cc43fd87f22e9a1fdc3fb07fa3cdc79a8b8c87fb002c5cd43fb97520fe654e8ba480172a645cb400980122cec00543f380122ce400543e380122cdc00543dd80122cd400543d580122cac005400780122c3c0054005800a2b3400343cd800a2b2c00343b7800a2b240034003800a2b1c003400180022b1400143a380022b0c001437780022b04001437380022afc0014371953e2a6c55c436f953a2a6455b436d95362a7c55a436b95322a74559436780162a4c004435b80162a3c0044359950e002a1abca7f00150d56533800a869b2994005431994c6002a185c9f300150c264f8800a860b27ac00542fd93d2002a17ac8ff00150bce408800685e3203c00342ef901a001a171c80b000d0b56404800685a7201c00342d1900a001a167c803000d0b363ea800285971f4c00142c98fa2000a163c7cf00050b063e6800285631f1c00542af8f8a002a155c685000d0a963418006853b1a04003429b8cfe001a14cc679000d0a5e33a8006852b18f400142938c72000a148c63700050a3e2fe8006851b17ec003428b8bee001a144c5f5000d09be2f9800684d717c4003425f8bde001a12cc5eb000d095e2e3800284ab170c00142518b7e000a123c5bb000508ce2db8006846316d4003422b8b62001a110c5af000d08362d58006841716a400342098b4a001a0f7c579000507b62b9800283d315c400141e78ade000a0f1c56d000507862b5800283bf001c2b4800483bb001c2b3800483b7001c2b280048353001c2b080048347001c2af80048343000c2ae8000833f000c2ad80008337000c2ac80008333000c2ab800082ff000c2aa800082f3000c2a9800082ef152c00441718a9200220aac5470011050e29c8008827714dc00441358a6a0022095c531001104a62678008824f1334004412587c60022091c2d5000903e6169800481ef0b4400240f5859e0012079c2cd000903ae165800481cb0a7400040e38536000206dc299000102f6149800081630a3c0044097851a002204ac28b0011024e0958004812304a4002408f824e0012046c1250009022e07c8000811303dc000408781ea0002041c0f3000101be04b800480cf024c00240598122001202bc08f00090156046800480a7022c002405181120012027c0870009013602c80048087015c002403d80aa001201ac053000900ae0288004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x24544477d94462ac23bcc92d155d1cfe5168ab08b0b28a4558454f944a2ac2271c4e3156112d61bb85c8893f00242a7442f95461a3c4de86c0807700ec2c28aa2814712d40518c7918f631c46378c4b1542039c62d8c5f189e10bc057cc35186e02bc55640a3893e316c39f8aa11896313c2178c35014630da3bbc1b904e609120b0c161154502d65588a590e4a195a059c0b501660daa3b9c3bf0ab11dbe5528115031e06323b6ccf50dde33da2a8c551155d1dae1f8836a8ecf2a9437384688ec32a9407082970dd60dc23aec8db11c62af23abc9d50e9726a45bb89a08d7f1afc5ef449f893e318a280c5011e091d062808f028e7f127c63246898d12302a342c68518351ca655587e711da22ca36dc6db15491c6e0fb8af103f51c4655583bf0fce22ea383cee713ae3ba218fce0f063e3842381cd470eaa3522372ce5311ae395236fcd470eb6352236cc6fd036a0dc4002836e8da7360c13b8d808d9f35546ab8d471a9234ec5858d328d97237455e469f810a0204304c741154d0e9655683a515c60eba2c4c52f09d5062e0c58aa48af70cb41d5457191a6233c55e44e9903a160441c44a38d2a1a6c1b6449394f2162213bc2770f7e2a9a21fc253047510f60ec81d706d50f661eb83d90bce185a20dc4e91561105e552866d0bed100e08785f887fb00c40b043f98b3a0c4e1898aa8871b1aa4355836c87130dcc2bd41118d4a1a7c1b6410f821e0444551437986f2390a045c08b01c60daa195c571154d03661c68389157502fe707832b1c21002e1fe86cb07f2100c2108ca1082e128c249800b083610f421f8c8118de320c61a8c4b01b230d46378c07017e2a8206ccc0f1846036461b8c710c12306206ccc31183e30bc6228c5501b2319a249c493187e312c62944a39896128c62a8c690016320a365c3fb19950ff666f8cdd0d9633341fe8cce8d97108464e84cf09b612e61fd8cc8884312e4365849f18d210842518c568d9731fc24f8c6318b631f46388ae918dd127e2108c4b18a510be2028c3a884310142498c40880b127c36586cf084210bc35f84048d9f1a2460646cb8d0a307235fcaa90d7e2f742ce8bda8d7f2a945ee804b17b51ade6c780071b211ac66e480051b951abe5548dd7155a0ba46ec46919cfe0f7c740450f9dbe26fc77045018a1e3c042808efe8a1f2abc2878f0109fa3bfa287c50f15611a3679083f31e45129e79480091e55128e2498c45094e1a1421e8c208927128c346868909251a363428c1e8d13301c550807318111a1e553866d0f621d22342cc17010a3062341c7e511751a0633186de8cff23ac4748abc8cfb29ac4dd89a28cf7269c50989a48cf326d44d3453f8a7e0db233bcaab0ce62dec45c4675955e24cc5b689348ce722c45554671836e2aea14bcaa50bee0a5c36e466f80f60dba32ece531caa0e444728aaa8caf2ac45118b7b145511be1a0846e842b0854553465593462d7c4d544fd89fa191e2808aae89cb139455846459562295c48c8a2281e70dec07983808c83243c488836c8c7b1afc551435386a62ab2280ca3d0a022ac231dc1bb037a0daa31cca39120a28b231bcaa3020e063c0b346358a0a08740fb462d837a0172229c45308aa0dba315c0a501520daa311c87b110a0dc2310c1970d9e2a9230fc23b048a2c343ca461b91662aaa30cc92f155d183e10d836e8c1b3b144b98ec68c0b238447383708bfb1bdc55e45fb936a206c4d145f983ea2b5c0fc45f78db22a922facaa1000600dc1b880d701a22b6416a45f38e061c1c55e45f19e0e14ac784450f9dfe3c042878a41155517be3708b3f0dbd17b640d8925134517ae57981888bd3247448d836c86230c4455445df99f634422eecd47043e35222eac6890a7d00be0178aa08b8f22ec55545c584a20a4c1b645c3954e1eec2f0872b0ad9170628181f88b7f1a4c324863e88db12cc23645bd84b209bc30e45bb9dde0f7477845b9960e08ea2b0c2710ac10e4672983911ca916de7628ec712f225ec1b845b586e21f8445d45b387ce2aba2d8c33109c916be5138b6714590ea655683a916420e922d6c68f134d16ae7168e3e8b533a2c1ea8e8c8b433c2c2d045a7955a0d0c1d245a58e962a9a1f1c3e31e2916861f18f128b0f161c555459f92da25ac55e43df87be2aa22a1c6890cd2150a274c4e9160a13822ccc23d160608e2156c2ad0b31166e52c866512b916663f58aae8b27164c5514597879e2aa22b6c56d154d164e152829b0d750e9e1d38aac8b2306fc272458786c22c441b145798dd21b822bbc9a7171226922bac6e90dda2af222bcec508ae3b1a287ceff0a1e3c021f1cf0f07c63c422b9c66d12b915c63dd856c8adf1cbc396836c8adb296433687408ad729c45444569851e0dc22b3c72b0e4e0db22b2cb25074d158e34c89a88ac3074411c455f8d1e26b20c6c18d1549157636c8b590db5156e1d28aac8ab30ea4556455795461af45ac86ba8aab0bcc1b84553865a0eb22a8c7e7147224ba296c52d155515365548315162a0c4218ac3151551152e3928ab08a770f8c29d454987ae2aa2088c1110caa2aba03ac0750baa2aaa2a3caa30b061bac362454387461c74323863e8a83093c0e2823e8a7f2a9433486d88a7b0e8c32386950c7d14e61c7838b06dd061e0c38aa48a6f1e843d18abc8a6b2484491836c8a67)) (q (ReplayFast.packedGroup 6 0x214e12780ad0372091207dc36b0c7603ea2f5c96f12e20dc22e4c5d70b910856553821315be08520c3caa50bd6061a428c699136e26b2019c2dd015600ca3b5c3ef0ed520c65558831105201ac2c3484f806202ac099802c909b04240b3484b8f2a0744424c7b3154d211e558852309c221160ea81d306d5210e55884fb0392138a419caa104ba018c0674831831e064c29c482d82321e72415caa3093204340af8af502c120a60c7819306dd208e038835c904309c41298131048918b604080630c59053e5588a39121a153a019c033029e00b240fc60109690f1e1e388ed1555206617582ed06d50b3648a891706d90b2e16082cb12b90b1e16682c712b9205e72e8e5f0722391c7188e3680db01b4400c22903e11f4671a8e488f9f38d472247cd9c26389a226c44d1bfd1f2e6f48dfe8d6f37a470246af8d6e1aba385cd4d1ac11b666a68d668da716ec69b46bf9a4234da358cd211a7913462688d1087f70fec676468d99a633b226ec3fb19cd13366698ce68937126c3698e14893711343588e00889b113424d84cd09ba36ca226c44d1bd5126e346849b0fa235e2346c6890f9e358a344c5bf0f9a353a2dfc5bb0f9634e22ddc5bb0d7e348a2ddc4d10d1a344a268c4c709a233f2263c3fb098e33a21fdc4ad07f633522c5c6f5035a1b62287c3a3122e1cb42df448191f6162a1f0ca7b10010a1e53c870a850b0a1c14240f187c203c2202c40518be12043448c76895b101425685bb18c1140628785008d231a4428048159d823b4a409cec31da120467608ed0901f3a84759480d9d423ac2405ce6f0a0d20267288e62900f393c73148059ca23982401ce4f1cc11ffe7168e408ffb38bc71f47fb9c16387a3fbce0d1c411fd62778df4889735b422547f19ade112a3f7cd451ab11fae6a18d588fbb35146ad47d99a3234b23ebcd1b1a5d002e0058d088fab002c68344058faa101461e47d598723142253cf19094d136e78b84a6899f3c6478e44b99e2e3c72051c0a319e112260518cee8017028c0058cf28843122466b40a38faa12e426d84cf0146108464f47d58912336a3e9c48919b1129e78d84a687c73c341f145019dfa14023a0cefb0e81143e76e850e8d233b6c28746859dae1a12283ce7d0a0d13d673d84f48b5339e42d486911d0916a62d48e908da737f4358c44d1bcd13be6dc84ee89b336dc26c44d79b6a135a357cdb10999113626e86af0d6236bc2268dbe8d631ac46e646af8d5e376a225cd7f0895132e6be84ca896335ec25846b79aee126a26ec7d109ba1adc6ba86d31b091ade35b8d928fa3357c3e7cd4b0f9b34d43e5cd1f0d7f343c346ccf909a33394263c3fb19a112b663a848087f71a241fd84d1098e325c63984ac87f70fec661468998ba16ee61c8c4c888f2f3422345139796111a253c513094e1a3479344a7894e3cba289c5130b761a3479245bb894e3cb2287c5bb1dda143c77245bb8b763bd2342c6851dd6143c77146858b763bca283c5070d223a22283c5a91d2913d627a86911d0d13d62d48e9289df13bc27a844d1b8d13d63588dd489df1abc6f144d989b213bc2268dc489df1ac46e944d98d5e378226bc4d709b211346e144d98d62374226bc6af1bbd133626684d7089a370226bc6b11b9d13363578ddc8897112c26686d31b19133635b8d9a8997141c26586d31b15132e35b8d98896313d425886d31b1112c635b8d96893713bc24d86d31b0d126e35b8d948913122426c80a319361332244c3fb198d120624084d7099612c464c448187f63312223c49b0d0a1a24244844709021afa2fec03b1541152646988cf0bfa14a219fc81f0a92156a0a3cab10a3e0cfa07dc3a3028e046407d47c9849a04340fc46cb9ca6395432e86ca8f8f04fc21f471187721c422e6c3b9155628e438845c986ee17342e445d186ee17442e44683955623643414681954a1b9c340405d86ee018c02e47c587460fac08180fa80fb0ddc04d807d00b918e61bb808100b918b61bb862c8ad718e455843d587aa236c480433386ee0194199805c82370e8c0a2811b01f50026004856a8bab1754552445b88b62a8a141c277050514861d185208f870e0458b83828f7f08ec57c823e89cf139c55845439246150a04cc3b701311b7636e8aa48dc71b8c55247bd89ce2ac2270c4e115611d263a48aa68e8b1d1455347478e8e2a9a3a1c743154d1ede00387ca8dc31b8455246c58d8a2a8a1aec35d15551ebe00087d68a8b24c455743f387e61512069c0d315410ebe1d78aac875b0eb455643ab87562ab22ffc3b70bfd1eb645c8aaa8f4f22d4555429f80020a7a3d2c8b715551e8e1ea8900884b1094557479d874603ea1afc35f15550d861b08aaa86cb0d94555436386c62aaa269c37700b9035e06b8aa0819f033c55040d181a22a8206ac0d5154100b61b9802c83130624552442d885a2aba211c423155d10a62148aae884f109c557442b88562aba096c3cd02590f761ee84d2830b0614552416982d22a8a0b1c1631545016e001805a82bf057c551416582ca2a8a0b3c167154518fe1d1863e841f083c553421184222a9a109c213154d0c3e1878aa88f3724cc5574791926a2aba360c6c115451aee35d8aa28d871b0c55146bd8d7a2a8a3c7c937155d1e361f98a82862f0c5c554430d861a2aa23c4ca2715611e1e5158ab08f03) (q (ReplayFast.packedGroup 6 0x9cc04f823e93ef111c48584c70bbe13443b68ce281a32a840688ad701a915f62c6857d071127d6034821b03f524de286893693e737ec5548e1b1c3a27c618f8e031bca37b22a9caad0772154a4f7c74316c618224abc7b30e46255a4f6c9bd116927ae056824f0f7d27a655683af113e0b8443549e795422ab41a08b2510d61dca16ecaad05ba278e1dd85658aca15624ccc4b30ada2a923eac9b51355002e48587d513c633844f089990015278e244800a93c321f466649df9d2e247c74c490b9926043c64a4447888e2a8247fc8ff12162aaa480c9011541277678f84a693331084051491382922a8c12989991225276604f813d00890b4e2c084e905a620ea4ebc13f13a712a4242454d8c4615324e7c76d199d27365518031091e272e086816093872ab40568616807f04f445b402f807e00bc01643c187820f1455d49c1829605344d1484d831e2132431c8e510c60dba25fca59123228ba255c4bf095626aa3f6c7ed0f5d039e63880e718dd0b46168896493730ee41d849b385860f3c1c24999954622dc018817310c922ce4598aa4885f1a3c217453d86da17a4335853c808b011445bc0310059185e45b8aac83c7078c0f08616932b2ac452d88f6929b26d44a6498d937a157a4c5c99f13321df24c2c14b130709e42cc498195462714329855692cf27241848966919720ec16988388cb704f4551462786da044432d88ca857b0af414f455d8aba2a9202fc07900bd0b46168895c89db145427684ea8c4b189c3128abc92ef2ab417288d7879e0e92373c09106dd1b1648287888c9b235c4204325864a0dba22dcaa30dce193422d8b3d0d8901de03b805e917f09c445f49758dce0dc2041caad015a020c44f8aa8926f01c449b41a599ea069467b496b82421d224b4cd470ebe35224afc7a10e71256e7238e5892af17843044405989610124aac03b019d144e16f82db1229111e289803b088d252e6f68e028e0333d43808cf6806b034c01a80ce91cb2aac035838f0b0d21f667a819719ed0e8672983a11ca91986551836f105200dc432408391ca2ab40568083155219841e7855b015a21f4552886d05ca093c11d89d50aee26f455181390c5a248a1c3c52705860dec59483869197107446548f1954a198c4b282a50dc121f612787be8cf7160c43e88948cc32ab405681cd039e252a227cea91d71020e55683b9155623940568aa7155219ec51f8a39155e093c2888083155a02b40e081c31295020e3df823b047e2a9443688f3079e156c041895507722aac51f8a39155e093c2888083012a0f3c55283bd07660b0c330844f0a4a15b432388f08cc30b94288894d13aa19824aac91914b22754336895d053a25943a482d1129f1d8c1b8445380d2114a4a6caaf137a26fc4968aa281071c6c0fc80630106248a4a5c3cf1246156a479c8f31549082e55284170cda082a47cccf50dfa33da33dcaad015a23e412787bf154a275447c8aad015a2a9c12787bf154a21b411d8aa911ca19ec52c8aa68cf723dc1e7855b05ca19ec4de8aa30272248c02e866d0d3d252668e8d24928f282c50489a091f32aa455680ad079e156c17382e11229198647c89a4853b2a9455386610e920a74370494384be0dc249bc10d03e524d627d84ea926709e411e4925924a249a498cd470ec63522497ce530c0a3952496c10d085524ae4de89a28517171c145861a924f1f6c3d7492385ce0b841b54921839a073c1b549158382070c1b5491384a604c411e491199ea1bd467b490b9b560ab46d649019ce60f1c73a48ff9b561fa46d648fd851e1d1a227c451089d23ee3f3893891f327f44d348f78b0a2e243c448f38cda275420b820b84161b82478c08506f5230e3a688c291cb2ac455680ad15520f3c2ad82e51142138c12784fb0f7e08ec5578aa50d4e240c4da89d5134d235e59e883e81db2a9c3a7886880eb01d406740e998e231bc07480ed06dd234631f836c91970db4321863e91871d4c55e48c19c963972371c233041a1b8a02fc05f09a522fe0a582389177011c42748b9955a02b41dd83a705be0b6c21e48b787720e9a110c6bd04421b0a45ac4a3134510be2178b4d0c7922ce4ea841691633ab4457cebd1d9922ae0a58aa4914f1a4434283e30e8212e42d084da889f113c55d47518ea20dc2452c27b1575228617382e10879227e55683ab16360e9a44bcd251a7522562c189bd112720ec5b4883c8d830504360488d8ba622f2442caad015a0ee41d5429b8c320a6c3c748818b0620ec43ec2330c7915fe2bf838890eb0aac14c87488b6b26d43f3822b907208ac420452d955614b429485d30b6921ce55789b512061942438c5e3096921be24e848490db1a3c353843f1545092e1258267047d191e553866d0bce297c30445118a22191a328caaf0bd6194242dc85b154d17f62fe8aa1005a21ae05380ab06d508461078af3042121a6332874890cf074442b48659546058c576816890c72aac154838b06c921860a8815308dd08565538219022a085235ac6a10d3a0db234bc27104891a4e34b869306d91ace35986b50c310a36146828f0f6d217e2c0838887d30fac1f4836a90672a8405388328c5b0d14053862c90bb0404097879c8ca32abc3c787910fc619441b842e38f220b8c30c485b8bb61d4442cc5a516ae1d1a42bc0ad10412156291852b0ef9) (ReplayFast.packedGroup 6 0x18a4317837089ab144426a878695f301c412e81f315ef2c040f84af3954600ec12e8168957f246455f484984ee09142cc81b910912bbe1d883bd07662aea19ecaa106d621ac19e4ae98c02180c1b64099832a064455d4055921a15bc517404f80aa0164027809895cf052c122443d887a1f4c3ce4ae5999e1a345518cff1a0221f467084cc92b3256475a4ae3815a094c2dcc5b904792b76126891504752b6e530851f12b92b665538a590e2603b43a8874895af2a9408885f68d2f06e434b45a98b521f3e72c8e5b0dca390c3e74ad3849e18ac11d4ad18cda27544ae4acd8092060a565c34715592b2612780ad04751906509864093f32a943dd841685bb02b416e4791955e28e42f5879114c6193c4fc4985816e2612561c50b07e522d651c8ac28f7b2ac427d87bc8fdf26dc45a47dd8fde1f746a38d491a7e34cc5858d30958f093c0e28244958b004400b846f05760f3c1bd4ac39562153c5b2873e91ff1804301841c8237041408d47e9955a0d0435a45079c1e220c70844d78a0e1fa2258c4b109ad12262448d02901f028c68247e98fd2203a277c7e91d5d136626c88ff09de37da560c4d91be52a4626c8df089eb39b427a46f781722a42365c391155624bc37d86f70d95130e4ea84c3154912f625e8aa884c7098c55045fd802217f2320c19f0c8126364ea891913192afe55881c71215276e1278915047d1e463c88aae909b093c056814b0d2d0dfe444837e90472aac28688228013276c004409d909a2a8a022c09d0089289655683cf05ae0eb2362c6c5156128465088ab0924b206c492486d8d4621b2501c7170b9e207a4bccab114722414512453d834214f23d2c46712f102a63d28aaa807f02a401f4957839e02e41a286388baf255c55345cb8e2e175c2e5881e89fb13f450184e48d1b1abc3464ab984ee1ecc11e49ef93de2a9a55bc7e7136a20e255ac7190a9d2ace51c8ab0953f39ac27a4a9d923e24642714297954a275414b4a9b82922a66023802c952f02ec21e4a9395262ac254ac90d14721cfa549c889147e1c4c4ca4a9181760daa547c88915612a36325863e9467246455848f785a20dc2406c8f715610dfe51f871306fd1f4e1fa83f706d5134e05c84d28a7b066c0bf870f0a790ca63e9880c864f0c9c1948aba8b3b131c26885df10fa3382025c04b0b3a2a92027c04f00a207da2f9ce590b5328cc73485a8842333d42f98cf6834f33d40d38cf680cf0844553405980b201bc0fb405580aa019c0fb49758dd625d2545c7b30f291ebe391872106d90ca670783291c21190632087df0f5d0c9e7088e0f064e2aa2194c32915511ef655884e3164e1ef2544c74716a61d12543c139027a0daa069c0d315412a164ea8a8382222682174c2e915512a0607c836e80af07cc02b81f894ff2a9c6988703116334ec6a840e79542312c07347c18fd222c2004c7c10011183e10c860e90772abc32786188ecb02b450446df9a8e352436f876515791b3e6ab86cf1a6234ea371c83b11961b8c1b84a7d84822b8411c431395520c4c589831094f70dac315802c92d325a4498837094f32a8c129816283670e7c29d41af835e06cc55d4a4580fe134a4bcc46506de25e45224a699d9a39ac75e84f514cf1fa4756435f95560aa41af40b181622aea1bfca5b145d0d961c08b1306fd0d7e555836515b20d7a532c7b30c1129365268aae94c72abc51c8905149901ce0398aa0949f1c6451f8a2e949b15145a7878e94931c9452c8a2e8007000c1cd836e81fb03f410c85f8948b000c1b84a418ff21eba51ec101137309740f9433b955a0ee419d889e8457210411582ef06e1242e52c877c90df121c4374901865a02b41e789b8835b33d467b81ad036a0dba046c1f3011a07da091c12306dd0cce04083328097012c55444ad80ce01540f840e7880a12b40738c5a914f13fc1ae4117954a045c0c7818890170f341b844219216338c5528aa3199e21f42108ceb19fd1c1e38388a68fa7240440545a9920216a2357c90b0fa51a2647f86ae89af23fc26b44479216111c3448d6689b323fc26c47f591fe1fd2244c90b091128de485842087f7111c48583fa8147242c051444d888e242c47f844c8da7242c22386d28b7f242c22385be8937111c48588ff0936389a26ec447121613724efc44712161a246b044d19216111c26844c79216111c26344ad9216111c25644059216111c20245bb9216111c2dd8d3c8fb3002c3ec47d780161f5a348c7070d21140638385008d0b1c1c342480f93be203a406c9df101913d648084f48a0f240473885069467277c74e47e993be3a7a156c7e9055a2aaa516c11d0f3911ce23989bf0aed00f60b0803d02cd28ae0a2814906d528a623989bf0aed289e555836d14261f6c30d4a2382a2054c1b54a1f8bba355235ac3cf0ab50b2e3908723154a1ec433682cb06da1ad40f6841694372a8c129813f02c103563da86a30f29034e06a8acf01a51e963d38b690f49284e447889106d9284652c86c594721b12415caa300720974415458795560cb429c8586873b351c1148d48872b0e541ce8aba941f29dc3df4a0b85b60b7c1b5457b955a0ee42bd4a09849e1efa2c8cab10a461642500c139087d27fe5538a590cda1d224fecaab0772161a057c0af15411e4648285eb0f2127ee0a58271048127e63f2837084e7)))) (q (q (ReplayFast.packedGroup 6 0x11ec4c481c70f822a9c5718aac93132a8c550847b087e02b455647c1956229645088461101917f62a7897908c32e9455742dd9562246416e8a77016a1b8c23081b9154d1186558891914ee02d4550847508d61184558891914ee1a64261872f0e5a2f02230c54f12f21f04557810b020a093c5568aa1015a2a84553862d08d611d45ab8127155e11e423d8aa9095e0f3c3f483cb0ab20dac1de802f042e1c6c034836f08c217f455d46e3956228fc55a45fd84ce214a16ecab1154211d423c847b178a071c0dc81c1154e296455f898b133a262455682dd015a166413b808308de279c5548aa714b211e423d84c309662664552829d116627fc336804b04be17f43714bc5954211ec5648aac978702b45564bc1937a2cf44d64bbf8ace15b25c5ca5917152ef6082879c977728c440640d58ade03525dccb3d13192ede1388aa6976b2b245564b5796ae2aba3b0c767154a0dc42c78760976702dc5814b5d86da17a45ae451d868614725d8c7e70ce5273e67089cf15492ebe0e38725049a08ea4e7c4dd139d2eb61948810817702ec48a494387420dbc1cdce5307363952080c1c902011a1e14e868705a2250c30449cf8bbe273c2ce478191ea1e02001ce531caa0e84001892e8dfb1f9c30d46f58dea1bf41b84bab9a8e08a46a4410182021e725d4c34308352e9e1db8370974b04343e04ba388de156a35acacb0d692e863898a5910192e5644487f912492e2e5ca836c8e8316d42f545a18e8216825aec7f915a12c0e5c58aac8f83144451c842481cf0d0c4bb40af815e039a2f8cb030be21f02404c5f1101116765ae80af0b3927de5ae80af13ed1c1e2f887068f9b2c0c3e64447815e2d7422347ff96061ffa2d5cb030b550fee05783fa889b02bc5ae844c8da702bc5ae86d28b7f02bc5ae85be89bb02bc26e49df815e2d744ef44d1815e2d7426844c7815e131a202c0af0809177e5ae85de8b772d7405785ba8fb32d743ec400b96ba002c68c8d2e87c717c41f145a18be216825cfcb031c512e765ae8d1697372d7468a4213960638aa03ccaa7042e084c55d406180f201842694213812e06c410981210dc12e6653b84c3121a26d44d686a3154a12cc5544b978a2213ec2a74b958bd219ac4ae4b938b2a2b5a3a8c3d7016e156a3a7c74f0ea12e46081879c971f297c5684b8d821a13ec2124b8b87a6169a095c425025610a224dcb5d160602bc6fd849a9703248442b42958bba34c2149c293052a1862197caa50b1e1bf41974b7f9aa6347435f4b0786622c1a5bcc9b70d32268a5baca3900e22aaa2c6c9190ead15fe2c6857e8db31b641314b73824217da5b8caa300722daa5b7c91901692db65588a3b15692dae551810302c312640b04b69820a25ea24fc9b5121a268a1edc3db093d17c62f88f0714c23c222f8c5f1154d1f5e5ae8d170fad1b3e6a086ce96cf2ac453b89190f0d08a6114822506dd2d9655682e90c0e156c1e78aa896c707143de4b5f8d4e04dc552482d820620b25aecd0b038e343250fcaa71a6634fc50f4b5b956213e419b84e296b32ac41a1852316572ac459584e096af10b4578842896ab183c38d4b358a462cd25a9ca671d7916b64de85ac969f1a8c3ab4adf8e161a22526caaf12de29321c1c38315be0e125a6c3a515412d2668e85dd1a4a22c20fcc4fb03f118ce086825d13e918c66388c6f0c6618c455e4b47815e039a3d2cd271a761e922d8c5230b612d0e5488e06925b2abc247892c96831e2c6ae4b3d903620741b64b3b821a2be259cc36b166f02041bd4b3587da0d0c49a4b2f955e26d43c74b2b965e1392594c7150e2e0db2593caab0ab2156c4768acb0b8d2c8e03980710f4d2c864ea8903134d18fe354863e92c7258c5b98964963f043c086861887972ab41e58b1d87661562323caa70f76191a405c39b11c2202a3e2c2631aa23592258c4df0475047608e87c484c7098c258468984c61a22265c26309951fc613187f08897098c225444d84c6113224dc26309352b8652c8ad093bb2aac51f861a9017202c1b7432f8d461ed436e42b5865e0ad414f423984e208e240bc0ad1541081e55387bb0cda176c4f74205840e081438d4053870a014c1bd47fd849a1a5a3e0cded1c12205c3fb8e2b0ffa38ec4018e4b065239744088a9f0f821c1a40bce0913e501fe0e5834b00fe0172404ce371c9a202419488110d220f8c4ee85a10e821a147668ebd14ce2a7c72e881713f71b9472149499aaa1b3c381894889d713ec28f8343038a13aa4bdc50d03e524a64df8929123e109245fcaa50cc61bc4370466793f62b8445f45a5954e1ec43d7836d0cce1692382ccf50e0a33da3d2c5dd1aa10c967628ec712f61e9205fce0f1c2202fc1924b1b842e100a58cc00506e108762ca89f8842f087410b8aba8ac305342b04b178e3a1c7c1b64b159c1e188c7084b1384ee1ec42a04b118cd618fa587c4a3071a04445518aa5049a1efa25fc713097d2c36261846b13512c2e48c89a0961312ec5544b0795961df2582c51109f21e1a407c7e111b21eb2131cd7304c635c2051c80f01462bfc67540a38146340a57fccf519ee338c57f8ce0960738945658e228f4b3b143d28ec68987130c55448d1859a23423bccaaf0ca61f9c3bc8b7f0c312c0612680b7027e1dda57dc51114720d82317caa9056e0e1407c83148c53) (q (ReplayFast.packedGroup 6 0x2b24550417781a22a9c0dc8aa3049a01bc29384c3156206bc5588aa3049a2a9c2938b5f155a0d0c0bb841a835f2ab41a1841b165610040bb8aaf027a051a068c0d1035e10d453b84c312321d2a59cc91504892ae617488d7155110d603780d10d462a9425d8aa888530a142ee8d50873f29dc261890d0e961a8c55c41af81a201bc55881af171a2ab20d7c4c3123e0f9c55789b515d62aa45e38aa081a301bc55184c3073e2d7c09e813916722ea45568aa115522abc5518139027a11bc5c0810d16be130c46b82e9145210e4214404395422a8c08684b7079e10d401b815f035e010c0684ba9888a01ba5c0cab107ce2d8a59cc9b5028e15dc1748aad155211bc46b8aa0828f26d455881c5028e240c4d38aad15520ba41e78b38873f2a8c126806f17022f1411d81c7038a2f24557810d17510e5e1cb839f15752ea6558843917512f26551824d178a08ec0e281c714210586551803902c12f1655680ad15412ea648c8a59084e14443c44b6396c62ac25c6cab10a3e2ea25c0c44500dd05de0e2840107fe05da59cc40107fe1bdc2d340d18766034222ac1110e9510d621a843308aa048a233c7d508ce26aa59bcd6909952c2655683bb015a2b24289c5130ac9165e2cb85a683f304340fc4ab996122a92026c053009a2a024f1ccff17350da629d8369041d07ae040863903d6083a45ac46f16710d96558890d11690c0e55783e713cd0af6161846f057a2ce2141c58b19ed05de37b823a82ab0d2c59b413587920ecc1d541299c2e2e7a037c06f156224645518aa1155204a453b80b5154e2d3c5528ad5155a04d414182e1170104d655483cf15460e944278341170104a6554806f156224645518aa104ba130c55680ad008a2d7c09e8131027211bc55288d705d2248c17085770386018c316805d13b626d4553808504ee2abc52c88f30cda27bc38d88af0ec61d0a022caad015a0f3c551825d159208f457181c7038607045538a1112462abc1d2846f122600c4022809710c902c616b89e2812b2ac452c85670cad024626685de80df02545518aa104ba130c554806f16be2f1c5228aaf021a13ec556812706860b9c1708b9914ee2f241b287bc80df2aa404a8aa1098601bc17482ff0606291455784fb02ee29dc556834305ce0b8404889bf15d6247c55c4091955a0d0c55784fb1546043412e89e7007a059c21183f70fa604a4048813513d2072c031812307660ef40fe8155016105de1748a45155e13ec1418aad06860b845e28a45155e13ec551810d171a05dc05387d297930d0c27d8591154e0fdc3e9886b0396018c02e8b2b03e607f40428a610e1a1d543d98746978f0ba40934bc5923e246455cca9d06cb210c1b2417786862a8c5228aaf021a13ec0bb8aa504ba2bac5c689bf0fa618dc01e84230396018c316805d024607cc0fe8aa7010a1c343aa8a6115721d1a494c1c906cb072c1b5428385ce2ab20bbca45155e1a8c4948b4e80df2aa40938aa080a301440378364824f2ab41a188d6812b0b740e28aa3154209742618bc505d22f1c5af8131027a04e44d38339137e26d455789e7021a13ec1fa87d3084618ac03f805d00c6049c11f808103fa05dc04a8282978f17f45564bc595522a8c5e2813d02720ce446b4bc58bfa2ab246bc8d715592f0601d803910710ba61748aac95d7269c5b089aa948b26d44818ab516c2269a2f8ce551c6217c2232c4651d8d02ce0598a4483eb07d457581f6974b177c6934b998e9624a649489a4971b1f544d589bf08492dfe2ef86be96170cb429c866e85970b2c4d0480b879e2aa2283ce0f1c22141c43f8abc8743394c72a83a110150b065528aa70f621a8c55882c114ee2c2a5b7cb6f15612dce6f78e029017239c405453f954a044429f4b5d96e6083a597ce17173e38da37eca390df92b5e3f38b2e85832a9c5588919154a2b841608a590cda132432b87490c12266c12f8a7f841622ba264c5670e5607b456b409782ee130c04b44c5975600144b442859a4e29fa04bc129012e0a0e2628283050a1322343c687154929fe6988a7f1a762dfa337c38507020adc3374b1d9aca098a091c38500a6048a1bdc2bb06f52afe15d829e826b145409a8384956b240c3ea44f18a2a13c427249838fa624d247bc9bf135522be47888f68e0f204453388af0e0d119e4df89e685bb247c48c890305b91196232846706dd114e05b898281a72ac43e987bc81a30344550803708a6034a2b2c565155925ce3f38a39051521ce76289731d8d197e3358a8c8b9318042e4464390e62aba31fc6430cbe18fa416c1d3105921ce5238872897f28fc25f47cd86860eec05683b08eef027c127877681f703ec5508aad068625dc5544307860e0a7a24dc5e314051136226849b0f9a0c7e18f8de493cf2e345574999954e297c33686470bae16543908b5c90af0ef41f947db923229dc52b8a4e8f831f2c3e6473f8fb629022fec1c515910b765b18aae82571f9449c40fb88ea11ac558891905ba2a8c3e08a770bfa071c5568ab105ba1f04396872f123229dc05a8aa715422a8c12e847508d611e423d84c3167a2e645578b57139a2e9408681270e7e059c09584250a56142431680fb015a2a8207dc85708ea1a8c1c68aa5000203ea42bc989154e215c3bf885302ee01e22fec5fd156126261e48b1c8f832a8c550847508d6) (ReplayFast.packedGroup 6 0xa7e2618025008a01b4300829e83f3009402281f900d90a7e2f48b5b0e9507e6553860103f21c84112c5e906d907e65538a5f0c0229942f487f8815f2ac448c82b280db2a84554806d12322ac44818aaf155a0d0c55884fb123e210c27181cb09e501b6556806d015e0a7c261804500da07e438681c714ee2ab4057822516b22a9a14fc4c3004a01141598aa315422aa45b0829f037e29dc5ac8100853f2a9c52f84c3053e2b54183881b103a2cf43d784238cd62992183c25d148a2bac55789bf021a13ec4f387cd05ef072c03181f2853f2a9c552899913f107e62618025008a0acc0fc8aa3155a01b455080af044a29dc55482f7053e07545ac42f79542011455684c3004a0acc1128aa305ee2a943da8aad06e60b9c1b681a115da00fa17bc2f703aa074c3e989230a5e098a17bcaad16b2089214fcad50f9a0ffc491884f0e0e098e1b58307074901f6031807c844b2abc5228a47167a192c56841f9815e01140368a7516c229bc2618025154e297c2f387b314ca1d143a3866b167a0db4575857f1362149c29488c30fe62332057c04500da399453b8aad199e28dc05187d7173a130c01282b3015e2b945cd8d2b0fba37ec5548aa10dca2a8c76a8225038e1c8c38b8b41154e34cc50f844b1ad22d2412e84cb1aca13641318ac11c0e1fdc4f982130ffe16c471881011c7607e431988050bfa086471b80bf173e385c7018ded1bca126416b829e844b01140368a77155a130c01282b315522a845518225008a126c012422585ee043427d8225037e2d6217bcaa909860acc5578bc714890a7e01c83bb05ed089612e8377154e17942e881f3039213ca074cc7118de10d4074410195522abc5e38a4480db130c022874b0f0a130c012804505661d2c5ad8b4f15462a941bb8aa915aa2ab45508b810e962d6c5a78aa3154a0ddc5af82b315522ab40368423024d01b6551874b16b62ab424d825d10e201cc2f180ab06ee2d7c5a78aa505662a9c52f87b30bae1d1c0908ba9172e04343e681f100da119c08082250cc20ba4435852f053d2e0627b8b4f154a29145c04ba9955e2f1c5224b95821e2b42159cab114ee2e5415986448b6313fc2d8442385d2108c5228aae9703119c3e68aae96ef0b840454b71866e0ee444f4b5b8d521aac1b64aed8986012c56a853e94cb2a9c2f38a6493bf13ec27142b38e5e0e343a5429f85660a7a2fecef90bf91ff609887fc91df04cc097836a8d13277c34441d7815a075c12248cd91de2332232c4651d891c1e1a887068f2b1c343ca47078a5e1f4c1ff465f9aa21b621dac3b50f4917f67268e5d153e135c5ac8706888f111c13145f78ed20dc2165caa50d462a9c3d888f30cbe1e2c165404595462a842fb81310bfa011455445fd95462a842fb81310bfa2ab2568caaf136a1f9c30c4963907e2ddc41b4745954e297c332896305561d123fcc66b06d91c3e27d87d309c50cd61dc8335113d152637d8548863b240c55784f9063a2a720ebc1d7114214bc1d247079d6a2abc751860d0e0d0db659e873f06d91a963e989e68c8f177c35845f7804a191c5508aa309862ab42fb8ae3027204f42378aa911ae18b449145f7954a2a9c3fc866d0f761a942ca85f68c8f009455184c315622ab416e8ab106862a945508253015a2ae43238ab106862ae405681d116b221b43874647954a2a9c3238a5f0cda179c0e3886d08822abc5528aa70c8e26cc3dd81c70e8623cc4578a298ec607e23fccaa70c8e159c52f87f912362b424d9caa714be179c3dd866d13dd256e4ad84f482cb059c5678164884310845cd49279c322e7a473c2d711ad211e551825302722dc203ccded00f10ed62218d50870b0a3c45e404d809a0e1218dcaad065a0ed41d640b181622ab217bc31b05ed10b655c886d134d109e557842d15da109a416c5d311ce02a2279c923024d0fce24b84f3077a09941f947cd87ee1f4c491884e88470b9c2118922812f2a8c129813d0062025a387c441155d025e432809704791c2e354838d167a249a343c5e90e95197e5538aa50d461ec433686868b2f2ac453b86e28a4f216c076837089ef0ba42cb44ef879e22842d344b794c22964250cab106862caa1e6c3cd017d110e3818d32824b04943444441936a2c8221ac0050c5110c64328169021e1862211c7d310591006543823a87ff04bc416408b95620d0c5ac884703aa022a15ecab103a22caa124c4ef1d7907ae1e782d70f9906be124824482ef1f4c5ad412596fe1c2a068c70f0cbd025e0ba809680df333c5518aa519c621f40484027815a10fa012c177004a130c53b802712321d2a013c06f02ee009a03cce030251009e3518aa509762aa2012caa300de03440bb8aad154e149c2618ab1037e0d0c0d781eb09fa2d645c6859109e22abc48f844107fe100427b89b50fce2bac58f8aa905d212ec25084b7079e26cc1d785a7154a22d409287b5004e009403c824d02d107ae0d7806f155a130c3a5891f171906be03781770d462a9425d8aa882ef0344553806f1546130c0bb81af155a10d409c813d03d60af42bb8a29136a10e45ab42bd8a4e0ba455483cf057907ae09c813d08de2a9c0dc85270986110c21881eb027204f42378ab9154107ae2bb8a29136a2abc08683e9084602e40f54435954603445568aa715c62a820d7c0d1154e2a8c5af8aad0372))) (q (ReplayFast.packedGroup 6 0xb041a9820b154a010c4f28255154e04043518903154608ec20d81ec84172abc5958a61058e1a843d741ed954e2a943d8841704ae1e2c16589a10e7a1cec16481ed0b4904065518aa70476010c12a841b04ae071c55289e50cda1eec12682d115620d4c105823b154e010c5528903020223245c7410195462a9c552823b0086095420d8257155a27943dd82d108ea240c08081a10cf104065518aa7154a08ec02182550836095c55689e50f760b4423a8ab106a6240c336889911360f84080842c84172abc59584fb14c22a74163895d0222082c4578479118e27bc514874288f32a943368a61058e2ac444c889b07c2040223acab10d4e192c55042d184ae2a94336888f0992246450a8a828203298456d82d10201087610e8aa488372a944f2866d08ea11ec55084790e4a2ac41a9841b14c20b1c35087ae88f3071c0138aac85bb1f9c41c425588f22abc11d804305ba2a9455387b10cda162412a8609154a27945568aa7096e2a9c55286a30f6213840e28ab08b132a940218aa705ba279423c8aaf1552162435085e88b132ab455286a3154e27943d884e115621c8425b8237846e13ba23cc23b00860b7423c8aa513ca2a9c3d886a309c22ac41a98a4515722a8223ccaa513ca2a9c3d886a309c22ac41a98aad101611e2270c9190b110b7611d85b309c22a9402189e515462ab43ef8aa7154a1eec16e8aad154e2a940e283530e4212dc557844115722a823efc7df15411c865528aa70cda082c273c60909ce1d2237dc2e1157d16ce2708aa50086279411d8ab111222a9c52c8aa50cda1eec4fc832b0bb6082c2ca853510e913862708aa5155a1a9c3258aa08b132a9c52c8aa50cda15b44ff820b09cf097c43a44e184762ac4447889102222a9225ec10d02cd11e623c8b4c88d72ab440c880e88c302fc1db8b14888b018c3fc44399546123c0868a1a885b071c59584e509c22abc288891f0fce26d41498678808708ec0218353154212f45528aad015a2aa42548439088a247c1f38aaf136a13bc2164445815a1c82021c445155212a455884bd04762244552888f02222a844448acb157215dc4da8aaf137e2ab4056889f077a2a8c129804288a30eec512404396ae114402144558a3e128454b84ee887322444478a1d142e1152219c4fb038a138a213caad136a15dc55482e90d6908ee11d80fb008908ee11d8ab1105a2a8c2738ab084772ab421c823b109a2a8211dcaad102e2a8c21c882d155e16cc55681c509f60934213823b086604f409c858888731114553887108c226fc556846b097a2a9455080ad10962a8c5528871155a2a9c23586fb14b620342888439084d212e0e3872b0e4e2cf443685768df72a9c25e8a39132a071c39587270df62a82230c44508c116ce41685b288c32a8c2308ab1105a279a230caa308c220b44f34461954e21c45518461132a2a945568aa10e4e1cac0e3846b097a1bec21c8b568df702b4486886d0cf32cf433c446b9546212c598847b08d62ac45508461132a071c3928ac88ae314a437d857091cf0f4c2bd48cd8e4a1e22230ca3908c1223612e89ca90eb2594168887506e121c601280fa848f091c3134857922a2b4a253c50910ad0f8e1f184a6909b212c261884d137e2a9435188710aee02b427b4871828e2abc425804507ce2aa4056872089cf2abc1f384e68e4313bc39044e789f607142738426909b2a8c0a38aaf109601141f389e69097051c55783ed1546123c4f34147828e03ea221c6d90886111a416c14701f508ae145822b0b8d203e5d98aac8fff07b40f789f88ff30bac05988188feb04fc57147f39582381a1e6c3cd16291fc646a888c8fbf04fc32546a1954a1ec43508595082d1f5e12681f28e9f1f7c52046f38e1a1d3c39c44db8a2228e427144b98cda0b421cfc4b909b505562918154828f011426189b5028e0e7c3798aeb123e2e3455646f395520ba40938aa08c5331c43148c6e8de31bc43798abc828f07145518aad154202b45008027027a2d7c4da84c3008a051c05684f6828f15dc0a347a59666138a3a2c40509991c8e70d85e48e430d0c28f84e08b531f442d444299a3a349435884288e2f393472e41b199ea06c467b46899a3a16fc56f82950d111c565a287ac89cf10cc2734283850633d2383ccf50dea33da37ecaad079e169a36ec58f0db910f600b8013087913de27b8aac89df13bc556464183320684320463f923a1c5431f464b838a2b22313caab11d2203a08dc3eb0382046a26cc7f109b1112e22584d88bfb1fc43fa44cf88961fd21f1c3e3099d12e61f184b88427084c3ff45e5842638ea244c4891739028e0518b9c899735ac26545e39a022e6a295ca610a562a9a2e8c3a9164d035653b80d480ab29dc02a42b385662ac20bbc177156113ce2798aac8b632c5c313452f838e212a278cb71155913ae4738aac88ff20b4555447d8dfa2aaa23bc4f11561119e4c48aac886b2e8455843ff92e62aaa1dac1bf16690db61f384ea856b06e442640d187ee0ffa04dc90901a101fe04d807e85430a8415a4307937e2c3214fc88f12490a16025847683f3043c23e4101858a11fa057c3b5050901b63d28284808b01b402281011546130c40e8a45155e1aac01280af021a13ec3c98b98820307e42618025008a02bc550829f14ee2aa408082b3955a0d0c46b82e716ed) (q (ReplayFast.packedGroup 6 0x3fa12ac25515591cfe443873e8fb722243ed469d95621e1c5be854e8b5f2a2455345218b5e2ac20ecc69d0a4102961a581d9014a017a1edc9c707b506f617388ba80db1d8c036407d837a01f224dc88b0935210e00e801903391906011801f0339015648c8aaf093e2ad451c86ab0e7624ec49e864100a91b9e29c838282cf10ac3738166823b0b84173892105c2248c543811c907726f434785768113243432a402981c600a4044402b862e00ac18647cf921a2db2352c6a5156113d63e784f4905b130c4d44091939e024240bcaa9062a2b5418b422984522ac2248c4911585086610c818f0259203e38c8a3b0f0d1b9e01e86e690030b94554464987ca0b94324406595560ee4032835c83df093c0f7464f95460974086864f15ea057a28bc51713490e3e1c783608ff324345bc47df9562296446642bd95620d0c15e446395520f3c2314555907615543c747d78d3224aa3e6c51109fe1e1a3a8c751155919564da8654812333845528aa3199a1db404847af838a13fc046479f955a02b4278472d920a2aba290c72d0a411e56039808c8f1b043c3eb4517970a268a167c2cf05e2258221bc51710ee10da3bccd25143e35044a4475585d20ea23a7c87b106d1cf64df89bd02cd1cee56b8aae8b770ba424f42238a06088a057cb470d5e33ac4f18d270b7602bc14a41ad8d0a06b238ac9b71345138e55884fb07ce138a37dc07300ca02a2379c8ed077208aa2dfc3d308de0e92221c5bf088505960b28aa28a03018c2f843bf94ee26320d6c5010b420e7a0d2c3bf1541067667a8cf7035a2a8c3b68aa5034a0672361cab10e4a242a352c7250ef90b4e1698370874f2ab443583b9065a0e9a350c1c314111a1e0e38a088c9f223455145df954609744e64447832601040c34429849e06e41394295968e1abc67589e3099a177c2148d1d0b7e111c14a86d88c93123c4eb40b5816a0b945564427884e2aba28bc8c310f210da05ac0b515590b365588a39059910b603180d6816b2a8428b842d016a0ad4553430390fe0c0a30cc10b009d129e2458261094d17c608689b8859b0b342a7441b956214d420d4517824e2a82112c517044916ce29a8b108277105409d85f881d70c44075830c8b4b01a440045898f661e522a8caaf0fca2932296c3410df512f655789b7120612f2283c5ab10050f6e3cf83da89931e6432986c2897b2abc32789710ce90b4614082d088f709a445244798ba61bca216c42d155911d62c0889288a7241c3a7442d885a29dc558443d947e14b2213ca47084d10b61a189771541109e55789c50ef1108e5588719147e08a2027c60f009e0dba20dca570cad02d6558891901690ff655789c50c92245c2a843e1829612120cec19d06dd0f7655789b7121a18621edc8eb14da28d43c643b1952a2ac2111c22303e103fe07f81130879089e29685290e29088e113822306dd0d4e22e83dc8607220c55e41cb83960172027c069009d0bde28d8aba85a3146c1ed42cb9a4a22c458e42c7813e0b1a085c219021617e2019c04700650b261e783b0858f052c13c8ac684c703dc307423b9596235a114c585170e153a105cab1120a02d2099cd510995010e40e804280db1d7c58c8228808b1a945574043871a1a1a012c4c300da010c01280450266222c44382c6828f2a9c52f8422826703ec25d8aa8808b2a8409984c3047626fc0368aeb00862aa425d8903155e0094022891d0a2e0dcc556820b06a6246448f84fb1086138c0e5892304c500961058aa9004a0ba40938aa0804b082c11d8025026626fc261806d028e2bac48f890316c62aba099c13315410b1e5538a5f103a2cf43d784228583015c1b74133841608ec261806d02662aa45e38a4485231d54042825790b22a9a0a3c891111e0e3404b41338086082c09984c300da2a9c3868aa30416051c55687b3155e0d4c021825d13ce13ec08683f707ea21ac5548ad50f9a072c03184b700ba095c0fe4133955e2a8c12e89e709f6043417b87d302660ff212bc0850eaa1d1a0a3c20b154603ec0a383028477010c11d425587660f241d5423b89662aa2105c4c300da2a9c558820b16f607b2105c04301f612ec55441ef922a2b9a0f6cab10e4a29645b3406d808601b425d8aa883cf0ba42bb406d9546010c098806d155a192c5504097943a285c4d040958036006400e866080db2ac407d806d008602540f3804301f62b2c04a80971541079e5578aa1155a02b42134097955a2a8c0988453012e2aa204ac4b3155101be70d821280db2a8c021806d155a04c43258aa080db010c03684bb155101b6558820b1dee2ab45518043026234c45538a59123202540368657038e009c550406d955e183475189191d6a2a8c43e8ccf146e223c448811119c633ac4f180a31a5634fc4a4800b0fba357459b84d91112390c732899f1336261c76a8b4700de01b458e8ac103ce2a8c0988b091541079e6f285510fce0a4450981e71072228c44e85f0812b2ac448c8aa714b22a8c126820b111e010c09880951546010c1058acb155a04c44cf84531552025c55040958cae02540e381ef048205d40f688f70201025e5568aa3015a235c04b82e115b9082e02180fb09762aa207dc0fb008907b6551848f02032a8c12684bc800f141c0038326808708ec12a81c7154a010c4f28aa70cda2a8c20d81010e4a) (ReplayFast.packedGroup 6 0x107455288211545074e0e981d509e62aa2307c91f1232128a2c1c0210032093c307806903721c6a2a3ca471761116e55189750d161e6422d83710b06151c31e810f137e109214dcaa70e1a1ecc42d422b853608aa3cdc07112f50c5e5548323062d1e3e48e8a848f0f249c6fd87ca898b2b7c4218705098913864ea84e08f0312ec22f40b3802a004c059475f8a6a2ac231ac0710c691a4e551819902f227142c08692875b0ba41d6471f8ebe087c553471d9ca6237472a46ef9bf62aa41bd87fb063e2a42373c2e90ca9117e55483cf08bd1b6655483df05ca15620f7c27903dd1b4e1e983410ab5009601284848d8f292c5dd46c18e5e207a35dc13f0b7119365528ce10eda193234ec779166d100612684008cfb2ab40d2889e8123024435f44b189622a92266c6a313aa26b2073c0e715590dee3fb8dfb1c0d0ce61b5833906f510665a384cc8827104c20c8164871f2abc3f1896f071d199e55688190749193667589e2871f0e3c55745f79556171c47687a68b3f019c5ae459385ca15a653b8919169d158e09f80b7175e2c04553456184ce09d455d41b7836e1bbc55142d98372093c11f42c385b20b0a2afcd3f1aa9153e55080ad155914de67a8cf70df21bfc55e446d88da0dc2206c2e5081914c61c68b3d093d14b638288a28a3b0cb437344f994ee1fe2275caa1015a2ab2274c52b0a4d0d762888b7506b9137e4db856289ab2abc51c873a89a314ac2918786896304540c7818a8947147455844918eda2a8a246caa1015a2ab2241ca771561107e08c885c881f07dc0fd8511172910361748a44878b2aa46fd80bf0ff50e3e3c78b510f350e1636985dd0db1026e354809a86b329743dc89d10f010d5634e8ab086a3130c566434f881a103c0f9434d879e2c2a18cc52b09a90c26551810d02c10bf635189d513410bd628884fb0451079627c81e4858712344e942af954202b455642a7854e14b2155caa70ebe21a2152c10514590a6616282c315c101ae555806b071d0a3e1b78829006e29e212fc6530d2508ce1e2849084630a2c2e388df06e1079628f853082831d2412f860880eb2ab403a87190e3e1c7459e81c70e262a9c0a08aa1046228ec0f2829904662b2413b8aa50fce21ec59084d109061592119c1e5049e08fa118c71903ca1c7c38e8b3d0e262a9c0e38667093e093c507414195421a3c0a08aa504e229f203aca3b121a0a6403a8aad03ca08c44cd84f70a9d08c63f38a3b0ca6243449c8075155a0a64174881b103a2aa40f282310f122ab451d894511a2173c1e7856507521ca2118caad09ee07960568aa080eb1f9c51d8653121a24e414c8aa1083e0d6417a88ed11d623a403a82f5155a23a447588ed14760a64550841f06b21f9c329890d127220bc18481e5046608c4554828f06aa10dc33f8aa7055e1b1c35d869916be2b8a147caad121a0a643298a3b051e194c3d087b70d8e1aec13b869916be1662147cabd063228bc3c48a77113e093c1a8834f09be12c433286c083cb1f9c3298939061220bc17888e911d623b4550838503ca194c2e987390f42167a0f2c37112fe0a9433f87a10e72164c36380730b9e097434c8b5f019e128c018800115b901d6449889500ea28ec14c8aa1083e0d643f38653121a24e41aa82ab03ca0aac20f87e7053228ec3b4837105e6093c591895483cb2af44be83710ba60a3c0548aa1049e01c44aa407580762ab43f38653049e01d44aa873903ca2c8c3cc87a115921efc1a68abd154a0bf42d684830ac90e1618482f106aa0aac2fb867e85eb28ec14c8aa1083e0d643f38653121a24e42da864d05e20bd415583710ba60e1217aca3b0fce194c486893905320bd42e987e71476194c48685eb12710d664868a71145e153c52a8359154e21444d6855f0ac22a9220fc0ad15590bd618488bd0e720d3417a85368533194c51d88911596223c55688b1121a26dc25188bb0cfa1fbc4d38a1514e22a8405684eb0fce24e417e8aa9079e0cec20f85b50c9a13a417888d105320dc42e986730ad2257c3ae44eb95962a842758aa88ad324e433b82f30ad122ee5658ab9154122c65658aa112ee2aa2457c91515912296552858f0dd6038239fc88906762aaa0c6c91b0e7d062e552818b15aa0632451c701174e067244ec1c513d5226e3928a8a913324644ea89a884871a3c0a08699154a09c412147b1827a2b8a34ec90d0d39161e55583b90b0d08f613b87b104791ebe03887ae859b2ac444782cc8d3b28ec34e488d849a2ce2441caad05ca1bf20b5c18f021205aa199c33306d52206565832d14222aaa43fc9411d691e9e3d38073019d21ee55289d50ecd1996543843e83072a940908665176e060a43cc1b902151e9655887a509c91af655883ed16c51a4e55186930d79107653b841d0fad21d612e893685ef145417b466f8a4619ba400caa30212063c0b246e39562284c37144639002118a048cb47012121c60dc824f13e916764fb859d154521664ef8ab0909b17744988aa68e1313ec0e287c88913122467a80a3146e333c6668afd19ed1bce5528aa3032e1c22238caa1007611c2268c3bb0de5075e0eb8aac83df02b40f7444388860a52113c227155502be26880ae8b6705fc2d9484b91022a8a387c70f156116ee1f6891f13aa16b2223c4471549104617285ba8277104409d40ff801e))))) (q (q (q (ReplayFast.packedGroup 6 0x9142168a2287c3031455043998c3e2a820d9c2e509660f8209dc13b015a2a8209dc3cf05ca156c1d48861155604ec13880b50b3104ee0dc8aa105ca119c1e7855b10c20d143f4848f1546122c2438ac910a606cc13382750ac21e6409d41b385ca119c1e7855b10c22a944ea83a915560d141a38559034a1fa437e848f1546122c24389bf165a0af45648853049e1ed4345826704ea158410b85190a060e642c0803b027628fc22d80730ba607f43b084150fc206cc2fb445b834a11f45558aa3147e27743d082d5055a172c22d439995562a8c1ed868b0aae18f420186e90dda28fc21189810e6e186c16a80a914e60ab43ae845a8277140c28c84870916085c12788790b8204ec082853b06d60e64017804e8703148c1a18380857b2ac429182bc8f4306943d08543155628fc513402f82a600ba1c3c3870df51fde59b8b428fdf18b41b5442d9542093c21640bb848202ec2cc47e385d21f5a2f1ca7716dd14fe29f89e30bc62bfc20c47df8986061a3e7c51114761392095c3710bd604aa3e5c5dd0d851efe1dc88228a3b278c4f08404803b0f3c00e82b70a391e9e17483ae8f430ee4550431b879e0b5c18d478f96fe2784335431795520adc18b478d8a1a2be23bac193031e0d323b8c93b128a1b82398c9c511f51c0e51c801f14910e4e4148393073202622b8c8d30de215c212fcaa3138a097a373c54f048913262648aa28da72cdc37746c78eba25d212fc58104bd1b0e6988b7e8b832aec10b85c08c332a9c69985dd1a7604ca17ac24f03721e643ba82f50c31101620289e30bc62bfc3a246bf860233ac2f1864d199e1d121c5c7d907150fee18083fa8bcb38742f242139c3a084a1bdcac106f51aee5608e088d632a441bd46af95223822265cd5309951a766a98b1c8913122469440a3814634a2346c0a31a55002e051800a8b3b1674358466b8b3a1afa334c59d1a4d14fe5a3868c89db2d1c3574405880a1a320bfcaa502fe06840cd89d50a7d103e4e284ec8593218416443858e36103a057c0af070913862708aa4846308c45554443815e110a22acaad08aa2ac204bc523012d0d464ea83508a8f151c555461f85ca2402303c2e50dcd16ce3698aac86bb1b1c55842d189820b42198c80f15610b3651c835c854b06ec15241e5866207920c1c663030509861a18880833f067c166423384c208ca2d3c7270b65112e2258ab0830b061455840b3868a02ca20fc1bb083d0d6653a8358831b206c0c64453910e114a07fc14501fd14c61bb85e88a5f02b455644ed8ca617ac3f38a47127113ae48287de84bf2a8c3cc825e893329dc47f889a889729dc3e7438b8fba0e2a21fc2530d750e2e34e844a8603101435742fd94561a5a16fcaa71a6617742af428f828a1a5a0e4caa71a621c0c2af416b893205aa0c2ca7712321b0a0b2c4891a3a002c69487dc8207144427d8520813b241426840978a562d9a03bc2df0cd1007e04b87a10f4e283450e8a21142e22444478acb003e284c0c28aa905fa2ab41e786ab06e607242a782370dfa227c17485930822268c5528aaf154215fc4df8077138204c44de8aa280ef0fcc1298867076601dc0eb809d0ee209ec2938005051e017c3e9892309da040c04c816485fb153c44141858d562aa45508b3d0f7214c44d182fd155e26fc552864f09f62ab4056889f038a181a03bc253015a14bc30f401f8f4e285c448888f09d6007c03b87fd154a1e3c4418aa880ef13ac17486fd1551007e00f8a21012e223c448838d0f4e285c55381c5155a16cc27583a315521bf44918411155e13ec3c680631541007e550843f1122285c5108a0d012e0724447838d07161e9c4448acb0b4e0e8c00f852307462ab455483cf05c20b9c15b88b4803f01dc554801f0a462ab41e7873105c20b9c45a8aa505fe0c041388829030901de55483a3155a1cc45528077113d169e0938aa8830b04540c2438b954e1ecc44d866b0b4e16ca03bc92305c206f41e78523116a211431c807705f20c0406280c9071510fe55680ad1541025e3df8aad0f4e2aa43e582e911422a84056843f02622d7c55289d5012d1f2e554812715411efe55487b915411e8650e8a17155a22444478aa1015a1e8455447a795522a8c50e8a171122223c55087b9178e27b23d0c8830dfa0ba44f6466987720b6c01c833c86a301242618aa5030a2bd41a8450f8cd2143a303c0c90be114d600a800d1252140220ec9d1086d074e0388a3c83931e9c553860715422ab41a18aa90f7229dc3d086010c0614d40e9812709e2227c5b282e715560ef41d9841d154607245508aa90f7218043018607155a0d0c5b2841d154613c4555812705ce0b843d38aa714ee14d40e987bf15422aa43018607155a0d0c2788aab0f4e2a9c3928b4b03a6284c335869f03951efe5248a4f0a22018c49485f100a9072627983a3025e284c0e48a49149e01542888a3d0fa6040c12e8983019213b40b4851b01311e9e5508aad1552180430187a10f721e9c20e8867154511462288aac8f732ab41a189768f4f2a8455482e9024d1e865508aa515521cc65568593024d169e3988748871720a402d836e8127024c2fc435f86be2aaa12cc25905121d1a1afc38b06bd059e2d3816683a7074c55045a781ee10920e9caa9155a296455383cf03a6180430186070b4e0ba455488830b26) (ReplayFast.packedGroup 6 0x254c49d8aaf1d4a26fc0c384471d6a3b1c4008775128638c42d58803065220440b18ef7084606b45658ecd1d7a299c54f8e5d1c961c8c70782f90099058e0c88195079e0d0c1f982b282c30b8417483cf14ee0fbc5538719123228fc26886a90d56284c371805501a2248c45a8377058a1c2a03bcaa31542094c5508aa300722ab41dd8919009629dc0b083bf109e05ac5558077025e0cf455483cf05760c34261874a80ef05ac5558a77155a24640b081b315422a8c01c804b0e3201dc5578a3b013a2aa43ba8163137e0c1c44c818682d729dc5568aa1077e0eec55483cf02d62ab45508aa310ce06ca0b5c42315960eba0b0caad1546012c09b82d100ee025c557407795560cb45508aa300720eec5b5809502d60584143807710c6213c20582a106790b463558aa30d522ab40d98aa114ee219c1f042b385a219bc1ca8392836729dc55383ef15562a8405681b315510a1e551883110c9097e76a8ef7035a3994534411795460254472835f10c620a408481170e7a12aa03cc0791011077e0118021017d068e0d181a91629006e0ee81df1629006600c801b017d07a626188f6812f025c0a58097154201d40f481311545025e55680751542025c55181e9155202d4555832d12ed07a655884f908962aa41748acb11ad025e12f8aa1155a01d4554828700962ac451d8719089629dc4868209012e2b2c46b82e90822181c0f486a90faa284c261848715550a1e2258acb12ed0a1638c888f1122284c1c68a8c84bf2a9c03a8ab1147607b2106c4eb15610826558871906a907865588a590661076e58c819c832f0834104883680eb071403a40a78c8203a2045c86b066501d62748aa9155a2a84093840d13a20b9c17082d7079e0d0c5e38321120626d4053807502f206640f481e104be268c4498ab714de29dc1e384a1011627a42958aa7025e0fdc5c8870d0f6610dc4b5407589d20c845508aa9024e2f1c5568343014e103436b89b50fce0b5c13183cf050a168c2498197056601d4551847101a22adc1e389e8832f2ab448189b515422a9c14d870d0f6612dc207852708e2232c056867c814f2aa4556840d1392274436b84c3136a1f9c16b8263148e240c55084270c861cec0ed838f154625b414381e903c2268c55b8a6f14ee19f433f86250946029c3cb87690f5200a40cb87b6850f26d43f38263050a168c249828708e21bcc55b88eb0cfe18943cb87690f521eda0bbcaad02ee029c278432195562aa43cf8aa0861f0c8418744e99542039c554438f954e0a6c38687b3071d098e1068262897f173c44580a8895f189430e449d8f022aa220ecaeb083a2102146c28d0eb90ea61e782e50751048602581210daa0622245c14106e10e3e5578651071e13a43e744878eea061a242c7871c6d11f6675851c88db2a9c52f80ec88cf1e2c3c2851686ab29dc1aa419780961b440cb818683b706a40ed865088b70b5c2a786fc887b2e9430c431b9556222418d44398fe60da2080cded020110b65d28646844b126c11243ef87de2dba20ac2e50fc51026157855a854f0fd415343f99246235a1f8c5e315610fbe53b801f097d040635d810087c32ac4509842286632ac44828330877f0b5c554420b920a1c0c10543998cae007c5174125954e34cc2ee8124846308c42ba43698e4627c42f242cb8bba0b2a1a9c5dd0f890cbe3728e431c8d0c8e03888a6863710f455543178d52268a02dc1930082016a0e4c1c91a3a1de2184cded0d5d0bd63df8aaa85df06942ac42679bde1ada131c2091079085e52c8572841f027c49941ab83560d4a05fc0bf1551076629f864d199d06ce18d8aac82ff1db43a28b7e8277338435f41298a5a2dfa080c5e51bf6380a06ac64f155d00be0178aac819704a432f894a807b04fc1268244805f0b941e7854f0752153c1e782e515421dcc0178aa31542094c15e80d50a9e0b9455586b51232192409f813b03720ed408087fd021a177c21c862d06122124552803d0ed600ec4ea84850d46165c19780fb0b060ab406585c712c60a2c177858b08d903560178aa30fea2a82065c51114721f24131892c819303641c1402f954200bc17280ad079e156c430824f0b7100be172854f0aca0af41cc8aab05ca153c35a813b005e06cc552868b079e1ed455083bd07660324172854f079e21842ad40c992322754242886f14ee0efc25786fd0ab6206c40e859716de15bc5cb88550372093c10b85f916361c6c08281d900e603242378bb9005a1b0402580850b3d00be1f783f10dee0b9406589570ed600bc1cc8aab1446083c1338aa505ea1ed41b986b507da247c18b81b915420ef41d98853049e09d438d8b55042e0adc24e80d506460fe40bf43178b2e2aaa17ac3ef07e21bdc0658957144616e41278aa084cf09c405a8598841f0fbc1f886f705ca1592065c2e507de0fc437b856503720f841388aa504ea099c13b807305ca0fbc1f886f7079e2a8406580c9041e21842ad420f8b722754345855b068a29ec025855d0baa27e409083ef07e21bdc17283cf077a0ecc2ad846f005e0dcc2dc82bd07322aac35a80d51576085c1b48519041e1e840428a0281ab1a2c17289d5057a0fbc1f886f70d6a247c1e7849d137a29dc4d683171772206c17a860101a90da62e08abb042e2bc4204851906d10f861f783f10dee0f8455080cb0192)) (q (ReplayFast.packedGroup 6 0x2a9c386801d0bce1ecc12b807906b2126c04d8209155a114c5548ae9071a01d405683d901860eec16b8558818702bc48189b50fce268c53787530e9a19fc20e40c195562ab4056801d041213c455440af920626bc4e48aea815716ac4024051815e01e44818aa91546007455680ab14ea0142055c4df13a201464818aa3136e082434c87990ca6088402881bf0fb6291c2648427031a1a4c3f3840f0e622ca446a85d3061625b439c82b10cfe1fc42a3833b015605da028ca470ca61e645538051081d02be554801d04121e7c555409d95d2162203cc079016a2aa203ccaab155200743cf820880a3077423c401d955a00740a5805104e2214c550405180f21c64556801d00a22a9c1308aa912ee2a82045caad05d616ca03cc01d15622aa403bc54f1105014600e8aaf00a200bc554405180a22aac157801d155a0ea4554405180ee01445534077803a1af4557406f8c4a0f52035c0710b0d016e21b883e80a329dc1f7404182522b7a00ec05b0d3200745588aa115522ab40f583430a9e19f41e783a505d226f428b87930f0622145558427057a119c11b8b2b0a5603b414d806f00d614c4550801d15622aa42a7805b155a0f3c1a188851556109c34c83a505d226f428b8783057a119c1738051154200745588aa90a9e08dc02d8aad03d60f3c1a188851556109c34c83a505d226f428b8783057a119c595852b01da0a6c33e806b154e01043cc884b06e21f8420e8257010a072a037c9bd0afa0b4a035caad15620d0c1e783a505ce1c3a033c7010e0a076a02dc05b154600745588aad10ce2a82032c90f0bf5016e554801d1562153c02d8aaf12062a845568237079e0d0c22d857b0cfa156c55582e9136a16d41c7405b95462aa42a78aa70f661c3400e8ab1155a0f3c1a1855b05ce2a84028c253154e2ac40e284fb021a1c3c03181cb052207f2026c9d50971008e32e871d0045010634c89bb14de145a011c6f10d95007600e8aa314ee2ab455489190fc6008c555832d079e1022011ca77079e0304204401d809a2aa403b871914ee2a8400e8919155a008c55781310e96130c5a78079088e010413884b080830ee4196834d00ca14ac32b88e4804729dc00e804d15522a8455683cf08220ee419683ae803b13b40058aa1009a21f455480770e3229dc35486990d461aac09b8ccf0842338c20c868d174a1f7436780511bca17f4556832d0772246404583e100d600741388076803b12c40c5801d023e3ad402d86ab14ee1aa41f08e330d321a8c09b8e6508422aa403b804d072221f46fd87191c8628ec306809d03c20d3421e801900821bbc5a1806f0e46019c4018e4b004639747518bad04bd016e55788e50cc2016c032408b95422ab4433807680f306f415380d1108a022a028caa1009a2aa41e18aad079e0cb416b83ae809b04c45508a7715562ab45548077123238c443e80c3019201345558aa914ee2ab40608aa1079e0b5c1dd83ae809b37945a784b110ce01343f18050809b29dc73284ed001624645a78ce319d6278c34687dd07de287c2fe8719147e0e643a5893b09aa3b1c4a98eb512a22a846fd8aa900ee01346678419087a1bbc5a185ab02c2012462d8079103a268c4df860315420e2401d864e80f329dc1f78c4b09da24645a78ce319d6278c3468a1f083210f45a184231dee2a846998ed507c20a1431f8ea508c203a439180af00f10326138807681872ab45508a77155601dc35486ab10ce0f82035c3b9065a1dd40c9818f063201ac03240c186860d1c2114097879e154a03bcaa9154e1c6453b8aa112320fbc52c8aab160e2ab41e78884809b29dc0268aa1155a02b448c807714ee246455487e300a20d0c46b407795562aa43f183cf0aa5014653b823b084501365518131155a2aa4550804d14ee24645a7804b00a2019c0118097155d01465568051009a2aac55483cf154202b42a940239546094c555832d077223941e78aa3012a019401188010ede0a1c24a849704da0a0406c8553018227f202dcacf04ca096c1e78aab065a111c26084a501b227f41c180c305f6016a033caab1546246438c8a7700ee0ba41e78aab07720cb455188e500ce00740328661088e096c13284c1094a0bfc0644077955e28ec04e840d0eea1f7a033caa3022a063c40081e90311019600e836e80a301440268077154629dc48c8b4f154e29643d98aa915422ab438c825315560cb41dc8aa3160a0d7c41888e505d2012c3308117050e200401d89bf1356130c0c481210226248c03282ad04c620f4167852680a3025c557404d954604c4551887d09da333c29f868d14ee246403b8b4f19c610645d286cf07de10f46f28dfb16862ab4550800b0fba17f4358804b02c2094c0258aad154201dc276800b199e14fc34687dd1bca2a8c43e8a7712322d3c6718419174a1b3c2fe83ef087a1ac45548dfb1686013424e81bd079e2a9c38c8a3f09a21aa435583e114260d0c3178163154e2a8c06880510cc220a408a88010ede04240c389bf098603ec4d58413167a04b41bb806682c7025c5574161955201345518a7712322d3c1f78aa70e3228fc1cc874b098624ec0c384470e76063c0b1823b0845019e0ff833880a32a9c03d805106720754033404d954606f41e78a7707de2a9c38c8919147e13441cc8b4f1daa390c1748e6502c21d2c20885170986) (q (ReplayFast.packedGroup 6 0x1e8a158caad15520f3c0e78aa7156202b42bd8aab147e10d20eac89f03aa1592130c1cf154e2a4c5558aad015a2aa41dc832d113d073e5588aa9155a02b400e8aa5039e09842c986b484c32ac40e78261155629dc21141cf955a076c57181390f6202b4554826d0c5a248a08ec0ad079e235c08e81cf01020e1c31c426195520cbc55641db95462ab4056801d154a2aa413081db09ee0ac455584270b762d8c4ea87b910750ac61e780ad0af5076e29e8aad079e02b400e8aa5156215ec55582c3147e05e421a81db05ca1ad2130c01d154a27545548aa30d1e2ab40568aa7056209844de84f701ce269a130caad15522a9c1978aab003a2a944ea83cf15461a3c0568ab1147e09845548aad15460cbc555802f084d09860ed858d107622442e78a6b14e20ba4054877305aa27740d5826106450cbe1e780ad0af50c8e55189bd085d0aa65a182a885a704a410982d302990c862198ab086371e245658616859319f418d41a985ca0b220cac6250329051e08081a9028d05fe5518ccd02fd078e55286eb0db9063e558852303a22cac1a4862b15620744291866506962caa0a3ce431c622aac460814703c60e82080ce310202252c7188aab1182051c0c7892e82cf2abc247810d02ce24b218cc1c70f161f1a154cea5162a16dc154430b843a17a2183caa50f5615e2103c20714fd058e54f80a78e2e0cbc0b1409198b62dfc053809085f7093409f86e685032cf414041df93aa0872020cab11426284200dc1df0036006402042d385a6113a16bc7a30ae90b4e3068ea4859f10b416742d18ace1382167c3530d861a7200cc1df00322eaa0ebcaa513aa075a150c8c10541062e75a818a85872ac451f8a1308690a861948a9f02ed099e2f78aa48313099c2424161854227ec0b04187955e3a8c306818882ef2d4c0bb81868563240c48c82bd155d03a60748396834714dc4718706830f04b410981a282d705ac0c3812d073e0ac4094418982ee05ac096821303110ace55387bb10b6081c0e384b68563084c0a684571d6a113a157c681167e1d9a0c5caaf1d461834408818a85531c8c40888c102422a7c1cf8b530426047a030c34503860182153c13b060211f20a6cecf0299084e766814c82433b54090412d9daa04b20b0c21302c10a962d581608543084c402405180a21b3a05cc0b9155904be0978ab08503240c14040c381862a8a0b4c169154502463c78090801323d4004429b99ea33dc0d886708523016c6fd41ab8dd21bb4363407580ea06aa05cca87027a04e405c826c835b06b455842879c860e4446042858a56098a138cab104e21df2140c9b50999041e08a810684e32e0c2c2426d955a0f3c5d141db93aa150c0ed426585c21fa2131caa513aa1c82130c827106a15da0d7c561035e2aea12fc96910ee1b7a10cc6ab103a268a083c1070431096e38f894e84732a9455387bb09c1019e1ce8066844f33345518de5089a1f04320870108c1089668e8ccd1a6219ac5538aa3098a1a2210acaa704e206e410a4105820a07043ce4221955e1254212842b01ee11741b7412f8ade106a068c12f01a103a6074836e818303045584169849a04c40b44209955212ec02382e708bd07f649180ea80cf213403341e9855e1ff20f1ce4700322cba0dfc1c7037e19120f0caa5154e1eec336855d0b1e139a0edcb3d10750766391836903be00645d587c483af044410e4023954a24bc0118468839b0a7424541b382661f2c26540cb819638da0d6ca770c8906ae27681d8833704442c640cd908e282a00ecaad0356007405681b31552066c55381ad047216e40e7892311ae159423780cd1531066e0cd8ab1147e007405684350d6a0b9c17081cc83ab0b9c23741cd922a28220d9caab15520ee419680ad113d017e056891506d611bc02f400994a600220d6c1cd047106ae00e8aad015a05140a4846f1552235c3508922834704a41f1419f866a2ab20c5cb531daa062a0cdc01d113a2ab20cac45906e106462ed84ae829b3b54342414b8296053428b418f9c8e068c5974075880a278403a418b82423b341cf8685023d0626094839e830f20540bb84571d6905ae754816a82ef299c409416b94ce3afa0b1ce4d1cbd05867258806828f392c72f41378fb21faa005c00b0fb904b677b869082533bdc2d041219df21a4208fcef90b41045e03984b48227233c2b84109897e2aaa07dc323155503b61f282c281d312540d540d980a21672068c3eb054903260cc819e8137066c2d3405b88722aa2028c53f0cd1007600e805115621c6453b864515521f6c555848d067501460288aaf00b6007404d87db057a2ab2061c9bd0cf5027602f836a80b72ab4056801d01362aa45568343154e1c342f387b304ae11b452f814706b2027424d8451031a089459e838d15d215fc293852909e219f43f08227118a030c2c480c914de078c02d40c38e661cd4339409d803a2a8c068809b137a1a643cc8aa70bce1ecc386849b06b2051c12b818d013a089459e8a6f0185034606c8aad003a026c5538aa301a2014455783431172128206ccaad077600740568aad06860dd41d540d18d321e6453b849906fd032655681bd07ae09e4098825303ad030e21b847481830714271409b95521e7c55540798552067203ac3fb13c5014600e8209155a0144433801d154e026c060849b167a) (ReplayFast.packedGroup 6 0xf1412b85070e8a1d8c19480670551001e0738de5016e26f455080ad09ee007434c8343006a01f462d830100123474051800b038a2abc751890309f21c543f38aeb08ee312c0cb8a7514de1dec3c98e6501b206941dc83bd05ba16d44208e31060a37ec25e892f010601442888a4309fa16443d286310a362a9c6988eb500ea001c12f855f112e110430685fd0266338c3fd8b4309ba1c8c04880cb0149020e5578903097a38c43f3811f155e240c25e892f08ee1c5475189bd18b60c04051800b0a22290c27e85910f4a18c428d8aa71a623ad403a800704be06442af8897088218342f583710bfa04cc671867510ee1fec5a186b904221c8c66684430105047e39d86b305e20dc42de828d0ce5036655080ad0686227c5544051937a2abc3f381a5108216d44978dfb077238c416e8e6518963a8c6f283011a3a028c005811d15a21cec35988c50d7221fc1788cf71c86333431484c700a2036403385fd0d62141c4398329102204841cf811f04262d4c54f8101052a275467140e7954207ac554401d86862a84004889d015a0714552886d0a8209dc32580e7155e13ec10f8237126a007438480e904020004553836d03be0b4200ecaa3016e2a8444e824280372cbc00d801c84872a944ea8ab9107508de55084fb016e071444e8aa50c960fd407489d515462ae441d421f95422abc27d889d038a2a94325832107ea03a45518ab90b7503a60048501150d039e05b89b51542227405681c5154a21b427b8b20806b2a8400481c5049e02b4555833709fe0ee403887af01d20d8402c80f5006a0dba05bcaa101ce2aa203fc21f04b62a9a03ecaa1068602dc03e8aa504f22b1c0a28aa90ea201fc491422b92461d420cbc2770f061502041c94b165e029203ec083068601f455780b7038a21b419f844081c32a94375819701c1020e04180b71605020e1728aa880fb08ac03e864b02a201fc235407d84560b1c5528343038a0fb442c89350a3e01f45538725016e2c4c27d86a3010508ae03e800909f60d0c0e280b7153a08dc27d81c506862a7412780b7067e030413c8ac700fe08aa11bc64b113a1504552827710da275419f87570b5a11044d38aa3137e1404543810d027a0fd4215870f130610ec50c84e0818313ec0e28a9d154e2a942b4886d0eae2c4c0608b2b0f160a1203ec4fb0686071412780b70eee10a403e83b5153a0cfc1158aa50ad2275438785ad0cb508ae098814915461c3c50787d6843b2aac1e680bf11aa0a2c3d685110f29083601d80d6840f2ac452c86a483b705440e081db15922ab20edcaa9155a2aac5588a3912ee2b2c1068aa7056a2a945588a39120a14840a881c10746076c0a7872f050107964e288a50f21076e503810915922ab20eac1d51559074e0048aa083a3143439687cc839f2ab419689768057205c0158a8083371c8c05c4097812e2ab20c9c1b90485063e1248815025a0b4c1cf4169806e064c0b4411d834a0ee408e8aaa82ff2ab405683bb0a2501de0cc807682ab00240e081d2813b245404e414783822da2033cd1d0266019c0d9411d955e1f9c11541139426053a084ca77029d03ee46c88db0e0d03ce5af849e812b13ec29a409396be0254552408f811e024a074caab077203ea02dc05b1bf50316670817f1549020614380808173141c15040a581561c5c1948a9f10222d4c0908213023e0e7a040c94b1c86051a03bcaa502f22e4a00ecb7303120c7c5974009955a02e41a18081003a2a9400486a301722aa455689d5046e01dc46b856905c210345578b5908aa2cac553852b0e1a098c5528aa70cda275435185d70615020e55384b7153a098a040c009003a1ed4552400981722aa455680ad09de044c55680b91552076c12980ad003a2a944368a01047e09dc0048aa709e60ddc0528aa9155a02e41a188d705c202045558009154e02b40ed8253047e09dc0898ab908aa0f9c389801f010502964ea84b70cda0acc10e85e914fd02060048aa7155a02b40ed8253047e09dc013813d14020074552886d022602e40f289d5063a12dc33682068013002455680ad03b6094c11f827714021f1c00e8aa510da02e408983f306862aa455c83cf031e0cbc291824b04ea2aac00f8a3f11ae19f444f84f3023a0294040895702aa2754307838101e601cc06286fb05fe0be44a388f108fe17d40744009803a2a944d98aad015a076c129823f04ee28043e3801d154a21b408980b906862aa455c818f065e1cfc5558109147e0024164858f09e6255c4ea858d01c21bec2bb83570a91044e55680b9155202b427780b9155a2abc1a18ab903b602b400e8aa510da1f1c2204109947e2ab405680b903b6094c554801d154a074421f832f10da08fc13b800913aa198c0c682970b1a099c45f859514d6044c08485b081732ac45568aa903360ba44808aab015a1ad405c8a77084502e60cd8aad015a2aa4174890115622aac35a81db0fd202e412985b9154e28fc21a419b95622aa400e8aa505622b2c0cd89770ad1066e1588acb155a2aa40ed80ad11ae0b9c170819b02722b720cdc2b1155a2aa456588d712460ac45588aad015a2aa419d8aab111e0074552889102222b2c33e826112ee0f3c0e78aa70e261eec11c89d513fe066c3368a590ada105c47985770e9a1d4c5358a710d3e2b64309860b13622af421b87c311c2)))) (q (q (ReplayFast.packedGroup 6 0x2aa449183cf056e0c32048caab00e20ee42bd832d0a72185c1b183c906c202f4282850b145611ec05d402d955a21f455189bd0a5a1f845548923079e036c0168773062200ec3a7408d954200840448a77155a1d940e080ad0d42014423783f91551022655880031559021e55080130069019e53b8bb480732a840bf80391562000c55640399542008453b8aad0eca02b41dd8aa50aca1db416d8aa3080200e44194051829204f42488aa4809f03bc078822e80432a840278ab1123201445528021155a02b40278ab100ce015c436858c80db0024031895709a607ec553808500da29643a140838e3607c428881c70b09013e0018aac80432aa40338021038a015c0e2891915610086010800315590086027802100a22a943b68aa300ce06c467b8cf5036e04fc004824d155a02b456482e507960bec0418aa704ea021c1d88aae810f043425385c081072ac448c8206809f2ab4172823a804300845588003155900860288aa50eda2a8c09f800900ce0934320884314b22a9c0dc80830a2228e40278aaf0042177c28080888107020c1728aac8107296455380670106021c0568aac810f1594033823b03720144552876d1546002412681b119ee33d40db891111f20bec13a802f155e1f9c04385c707fe0a0c1b8887105e6043c486854481131dac0b340878c6a0f02041c8ed155a02b42b2407d81f6068a033caa11556190442180710106021c5588067038e06e45538a5903a214e41b083b9155901ae57d80f50599019e0438ab100a22a943b68aa300122aac43a8aaf010601ac0418aab00e200240288aa50eda2a8c1268233155a02b41dc888504aa019c03e408780062ab2041caab065a2ab203ec3d1053501e604b8aa880d72aac0288aa501120ba44e14067955614140fb814306c101460338aa110fa2a8c3828aad000602b45588051155e26dc03e8067155a000c5588051155e243443e8aa3136e2a84320884319ee33d4041800315622abc48689b7154202b4127805700d6268c4168aa905d20f3c07583fd0bda207403c856f0225020e5558071077214e4196836315f60ab41ee86ad13462aa41e787a680fb067429683b700fa2a840348ab1155e243443e8aa3136e19044218cf7077214e41968afb05c61ab44d18aa9079e0eb203ec791155501ae558869b0d2a064c5098365154d01460288aa880af2ac40e381b90cae2964553405180a22a8443e8aa319ea01f45508aad00d6000c55880ad049e003400882fd154e296402b407d955a000c55880ad049e246403e81c1028a04140b7824480fb2ab4237826d07f21054350405195422ab403580031562247c028800d002201f45538a590cae071c392876480a3019c550891f155a000c056887d1546020c56580e5068a01f40288aa681072ab44de891f15422ae446b87d70296038c457407d954202b412782fc80b32224565805880f305b40b9824080b32aac038850d13fa0bd402c807880d71904421806b155501d6104846e80cf2ab40018ab1154202b415a8aa714b2015c5508aab0c3e2aa202bcab11232195c1f8868680a32ac452c877d040e1a1a00dcd1d003500d6006801510ad002e00581aa803b000c556400b95561f943418230800f26440f14003803a02dc55080ad09ee001c5578903136a2bac03380b7154202b427b8007155e240c00e89b515d6275455080ad0686000c33e8aa880072a8401a8007155e1f9c05b80ad09ee26d40018aa31782007402b8e6514de29d40048d1d00fa316c18080a3199e10143bc800b10ce34c444b887d19c61d140d984d916fe04c4563826904f62a9c1a181c51206014423b8aeb1d46093c5548dfb0dde07ac44f84f11bca16d442083b3077a38c45a1830504be0c9c04c865f0e4610c44a5851102c22cbc3d28329014e2a7c0c5406793aa2a9202bcaa1001202b40018aa302622b1c05b84f7000e2abc1a1890300a200744da8aeb098600d40e283171346086402b80750a22290c26d8aa903d6020c49f8675021e19f416e85b515e605cc0c1806681072a840018aa3016e00740038aaf068602b427b80091206071455481bd03d626d457589d1015e1e1412781311092219c55380350bae18243a48b0f010a00040e5836b010e05a42fc806d0eb619fc2da40759542071405b8035003a0d0c00180ad09ee001c5578903136a2bac551805110ce093c098884913461e1402b873b155207ac49f81410cfa1d02033c1f90cb2120423840578a561394288893b0e75014600e8035016e2a8412780ad14ee28e432a80f3093e2a9434b8785154e29641cc4007816e2a840018aa3003a00d400481c5049e13ec280810d00ae001c53b8569154a07a40b48aa7155206f43e9805104160882028caa10012071427d8003154614041a18aa9037a260c28a87d3079e02b40988ac704d209ec127810d00ae0fcc17b8aef124603fc5de866102fa05ec15b830e800f2a8400484fb038a02dc1a1800315461404056801d057a034c06081bd1551000e1a1801d006a02dc03e8c5b06022a840048d1d0146002c0e2824f015a1a6427b89bd01ce379400384fb06da3ad454e84670a2e3994575819714ee1dec4ea8aa91bf6128415e87bd19c613c4093852b154e34c41fb80e3054e38c4173889709e602743bc8063039602542fe871b069e02340428379199a030c1558ea50006) (q (ReplayFast.packedGroup 6 0x965528aa1155a2aa42c9823a803f2aa4010888f112200941c68a771542007c5bd823b05d200a44de851680532ab40568aa30ffa07b4553402595422ab40568acb0eca1a840e083f9155100865508acb12ee2aa2002caad154202b40028aad07720cb444f8aa8800b2a840048aad00062ac40108b8914e229ac0168aa50eda2a8c012828300d21c1c056824f19ea2aac3f0803900a204e40ac815710e22a9c52c804d000a144425680d6800b001407d8088800b17dc50a8acb1112018402f82bf00522a943b68aa3050601a43838005155a210c557822310160eac02983bd0766149414d4039805a2a94012870700722aac3f08aa100122ab40018ab1004229dc5c48a7114d61db4551828300d202b467b8cf50df21bfc1278067010e2b8c0e381c1154e29640148aaf021a00f45568acb07f22aa201ec80d06ba144429b867f095a21dc106896280532ac451c8789015e248c5544025955a000c5588aa1005a2a943b68aa3004201ac2888025155e29dc01e8aab0fce013c67b8cf5005a2a9437c8aad00062ac4010802914d629c437f803d15561d740128aaf0fce26d40358511154202b43b68aa3049e1a9c09c81590bee2aa45028a15159602bc33e82e9124619dc2bb862d0c420962027c067010e2b8c0e381c1014a248c554403d804a2abc01489b500d614440168aa50eda2a8c0488139011900a65568059065a01ac02c8505005a2a943b68aa3027e00a467b8cf5036e013c5508aad015a00f413a850b04aa06ba02cc02d154a1db45518aad009e2c040108003156204fc5508029004e29cc53687930f060094557806b0a2202b467b8cf50df21bfc555875d00b22b2c4bb8aa880b3173405485bd0db1013e553802d154a00843b68aa3027e2ab45508029004e1e0c056831900062ac452c866d028100a655681c10386206404e81c3155a070440c81b900422a84056802d154a1db45518319027e0094557806b0a222aac3f380a4804b01ac1db819d155a00b4552876d15462a842868aab005204fc2ef848f009e06e40e081c3122a20643b582a30049013e550802d154a1db45518029027e0084556800300ce2ac2014c06b0a1a2aac2888aad00062ac455080ad005a2a943b68aa319ee33d437c86ff049e008453b8a6b14e21d7401487e7136a01f41ff85f70cfe056405b8066805333dc67a802d154a1be4556800315620084535806b0a1a2aac37f8a710eba2e2453b8511076e06740ee8aa1015a1db455188f9049e00240608027140201440ac802919ea00b4552876d15462ab40018ab1004229dc550802702b2093c056823f19ee1be4535806b0a1a2aac37f8a710eba2e2428485030a220edc0d881b7001219044218059015201cc1378289070a033c06b83b30ac22aec116827d009d00a6014846f055a0a8c2fb836b140a2854031805d12ae0e14042807f0b5d00a655680031562008453b802d154a1db45518aa10182009c02880ad1402093c11f806b0a1204340d88cf719ea06dc004846f005209d409a85c080532ab40018ab1004229dc0168aa50eda2a8c55080c1004e01440568a0108de093c11f827719ea056c5c488f900d614242818843076e04340ce8641036233dc0db8aa713aa0264405855b07560ecc55d817102462d5c014866d00d903065508aad00062ac40358511038e06e40e081c3154e29644068acb07f22aa2035c06b155a000c558802114ee2abc55080ad005a2a943b68aa301822ab45508015002e0d041fc8aa88183030400680510f6210042cc8aa7038e09dc52c866d028103065508aad015a00b4552876d15462b7448a80e881330b1415c821680fb2a840108aad00062ac45658ab9112200b4552888f02222e244ea89a680d72ab40018ab1154202b40168aa50eda2a8c67b8cf50df21bfc1278009004201ac04c8aab0fce030404c8aab0fce01ac0ee8aad00062ac455080ad005a2a943b68aa319ee33d437c86ff004204fc18c81db018600845508aad015a00b4552876d15460c6409f8aab00062ac447c824f001233d440c82ed05d6070c0318035111a07cc0fa878314da29cc0ae807f00fa17dc5028acb00ba02140ff874681870294580843f0f061e4c5368a730eba17441ef85bd015208ec55440c1936a29dc5358a7117122c7c3ae80c305d20304447889102222c82061caad00062ac455587e7154202b40168aa50eda2a8c1278cf501862ab40018ab100422e240168aa50eda2a8c3f389b5163e2a841278009037207cc554823b1645030e5538a59015e20342fb8159175d0306555828b0bee2c8c33f815903e602de57181c706ba2a9a057c23b155102965558aad00062ac455080ad005a2a941278aa714b208f412c856511da19cc13588fc813301ac550802d154a1db45518155012200845508aad015a00b4552876d15460c6409f80031562265c53b8098813b2a8455680ad0772159204cc43f010e2a9c40c8a59063502465568aa1015a26d40468051033e2aa2046caad00062ac40108b8914ee2a84056802d154a1db45518cf700ce2b8c2cc81c7154e09dc52c814106361b2436681e680d70edc0ce8aad00062ac45508a3916ea2aac1dc832d00d5022646f8536805b069c550824f00421904421808914ee2ab405686a101220224550802114ee2ab43b281c1015a1a8467a8039011a16640b98175005a) (ReplayFast.packedGroup 6 0x316c0a280671bca35740a38023151e002401380cb155a2a8401b8aa71aba37940a2827318b602b4718862d1a3a338424482df166e0a9c0a4805b1a66177409b84cf06f639940338aaf02063a9451989d5028e1b9455480ab079e0ca40208ce1155a2a9c00485dd1a3a00146998aa1024a2b7c3a280c5199e04f409c846f04862ac2020c189007e2a8c2d68dfb05d20bbc02080a70f822a7c2d4811e804700245568aa1006e2a9c3168d1d19c2122416f8b37054e05242ee8e43004600fc55440239d4a032c73280371a6604dc267837b1c62016c152832900fe020c4ea814715460314452811315be37ec011810103122a7c72385f3023d01067088825043900fe556813d027211bc090402795421a3c3538aa3004e2ab201bcaa1028e055c1f88aad015a00fc127800901ca19b44ea80af010601fc0a2886d047e09dc37088f3006e024404d810f003e0d744068a110a222abc036840303e61e6c551820300e615d431381cc806f051c0ab83f1007e02bc0a28aa1155a02b4436824f047e09dc459804b11e6275433686e100fe020c02b800901ca28cc01b805902f2025c020835d101a14440368aa30b5a0c1c376857515520ba43aa867f00ee080c1c285e100e6045c31380cf0c2225d418a830300dd01de05282470399016601b803f028e055c1f88aa1155a02b412780af047e09dc436814500ce039451989d5167a19e42d68aaf1546007c406851100b101b65578277028e0fc40a28aa100ce016608280590406035a01bc157007e2a8455680ad10da28cc4ea808d167a19e42d68aaf1546043401f8aa102ae051c1f880af00ce28cc4ea85ad011a051455680ad10da093c11f827711e619b404e8aa3027a04e42378aa1049e0004543806d006e01da036c06d15610276094809c815f055c01f8aa1155a02b451989d510da1d2a02bcaad101500fe554814702ae0fc45198057155a2a840e181c11246071c0dc83cf074a0d0448a823b14222abc056824f01ca19b44ea803f0d1e1a9c4cd8aa3122608f445b8031014a050402588650bc21b6c37a81110fc21fb201fc157028e28cc1f88aa1038607045568923015a0e941a08915019e00fc51580470b320604186403f82ae28cc0a381b9038e033c05780850cda03943dd814100ae2ab455081c30382248c1d28341122a02b4177823b06ba01fc04189d504ce27e406c88f3053a012c30586130a9a117c01f84491546049c16b408f811e0b020abc003155901de3708aa3036a057c4df89a700ee17a208dc2a513f602aa01acaad028e2a8c001801f006a07a40c28aa6806b2a845578aa3023604c401a8aad00eb2aa403a812082ab2564362414b91ce2ab20a4caa71a660b2a0a3caa9154205245558aad0772051c44f4149955a0cb45554147955a02b4550414595421d9455640d5954226fc4da80d480cb021c4da82190f0a0194016407995420ba403c41438cbe00145bf413583a60134551810d0f1a38c4477836b0c7618dc0688633017e250c75a8465165e256c0bb412d843607c2037c36706b601ba08fc053023d04a60cc817903ad00d6009803480af071402b40e981d2014c09641278a5218141be4123844e2aa208ec3bb0239014634c805082430fe4556411f82d6061a089c2af15490426004814681a7000c069410580121f22081c0090b0503fe0048d1d09da028a07dc77907161b4a07ac7bb11562122074c0e9073d03ce5118ac881e3338c0e9816481df338c0e98d1d091100260048aa081d3014c09440e795621cbc2e4403980722ac2035c06b1561017601c8ab080172ac437581a51472002c38840599562017409c8058803f007c558406780ce2ac2072ca591561038e0848ab081b715a455840d984722ac206bc4e11561034e2b18ab0819f0a64558405580aa2ac2065c58d1561026e04d8ab081870ffc55840c194262ac205eca0f156102de4ff8ab0816b0a7c55840b38b9a2ac2057c32b156102a62e18ab0814b15b4558409d8ace2ac204cca311561025e4488ab0812728d455840918e4e2ac2046c72b156102263978ab0810f2434558408394d62ac203fca71156101f6558872f112208a2035c05307e22a9c53b89191542295c44481bf0206042a01ccaa900a62a84297803907e22a9c48c8a77049e2ab420a8569154a0a3c34b814904d900e60298aa1155a01ac01c8aa880d72a9415a83f1154d00e603e806b007101f603e8a7704162a9c0178aa880fb01f453b805315422abc4828a39041615445538aad015a0ad42b28aa507b61f9c3458a63003e25e42b587110efe29440d5877080fb2ab41728aa88073014c01c802f07e22a9a01cc54f0f6a1a2c05a8aaf0a1e284c5508977039e2ab459285930ee600e2035caaf016a1a2c2ca860310be00bc55389d50ffd0186597894b1bf5017e04b83cf0ab21ad41e3828a80bb2a840048aaf0386140202ccaaf021a04c409e8b5f150e0fa455289d5155a2a84405846f074a2ae405e84730849014e0018aac80a31a8c049404f849e2a82026caa3006e193a01ecaa1154609740b3403987fe0792016c56f156100963e884f48037252c00d4021843601a4041401f9552008400f8aa5154208ec174802513aa20ea012caa1155a02b411d82e7003e009417089db04ee24545658aa51122223c55184010c5a0174553808503ae2efa014c0630165))) (q (ReplayFast.packedGroup 6 0x2468e801318b60c040518d31112e0724010400d954e00c40e38003028a002c552400395522a9c021806115420b94056800300da09b2001caa100862a9c032800d06e600440a98073001e2aa400184c3095212cc00a8057002d000e5508aa9079e02b4553800d002201cc1768153049e03d40218065004600ac55785df00a6000c5508aa7001a0044039804300ca014c0a980ad049e03d401980ed00bd000e17789bd00060824231804b1165000e5508043154e01940298035006e2aa40a9837300be01a40238a99004e0c4c186803b133a00944c982c5119620e4449830300a200a44b380390006166c5584039832a22a445686230eb217642ff402980062e2c558402380862a9c032804e802f177c557400f95420044176800f074e2aaa00acaa700ca2a9401c81e080272a8400b80131552093c011820f1456005455640238046000200bc02300162a9200ac017068200f2009c00d002600540148aac807b08ac556402395420104556802303de005c01e402995422454014836a80470104556802302a200f6550809f07a6022c237803d0cce2454222403d8b7e2a82011caa1013e022c556806f00822a84011805d115d008e5508aa5013e010c004824f154e0194551813f01a608f40118aa1013e2a8c09f808b122a019a011c063004601145578511123e043401e85a500a90106556806f15522a84553800d002201cc1768153049e2764551805d130a02ec552827713aa19b402086150ab901ce55081c7006203ca037caa11556027c0a5406d9542004c00b81c101e5010e55680431556007a02ccaa1015a093c02c404380862aa202cc17f00b1010e55080ad067500f6551813f007900e6021803880bb000c02e406b8006120a034c0031465007e001801e80cf000c033406580060392031c00304e10186001818480bf000c06b405b8006030a02cc0030179015e00186c480ab000c05b40538006262a028c0030169013e001880c809b000c0a74049800602ca022c0030cad010e00180a88083000c052403980061d7a01bc003013100d600180928063000c2a5402d8006021a015c0031565009e001877c804b000c03f40238b0a000e0018aac80431fdc0ec40199a6208946f28d1d0f820064091401d814e0ca42d48025089e092440a814d01d1006e68e82cf003500060058aa503a6347407880ef028e2a8400e81a1033200040c6881b1c8600840018aac80430fc401c848301822a9c69982df154610840278aa91bf601542ee802101a2225c086882b004604cc0dd841f1d6a1e6c4fa8de509b21bbc5a18e651c62119401381d30216101c0834027804e3a9403280c8804f250c05f819a80432a8455681bd0fdd0076556801d0006120a00ec01d155a051c0108aaf00062acc03e4021955a051c0108aa700060fc2011c00b154a2a8402880270a2d0086029800b154a074c2ee801d155a05e41bb8d1d01e203bc0a38aa114660fc401c809700fa022469982df1546108441580230a22195c0d6889704ba04346f28ea5006a2cec2958e43026617f475a8e310d6200840158073155237ec0de8b4301ce207c7328325079a02143918ac501720dac477863b073603f4330402b821a097457b85f0804301a4096401d80162a940e98d1d01e203bc671814715420e3400e802b0a2e26fc4da89bd155e3a9401a8aa3199e108406a882b004e3ad412e810d0ef200ec0188de50bfa00b451983f113422a9c6998aa91bf617743c688971c6204cc3778b43155a39940108aa100162a940e984c315520974050827f00920f5c1a88119022a00dc10280dd01be03ac31689228043316c3a2814300b6252c0b083290c5a0f3c020814707e22a9c0e98aa1151e01ac299802108ca02fc02281768083390c0408135153e005c0bb804100d21192020caa9028e0fc455380410c5a2a82020c92306d62a840e9810d0f1a38c402d838d1466268473284c304ba01040258043025e180c1c440439bf62aa4519800b154a074c0a3808108de0aec54f8383102e05dc07c8ec700862d52022cb2f02c5010e49d81c70cad0106554836b12460aec1864037955201a403181fd06dd00b6005838d003a00ac28b89bd154a074c55089b5155e009c27d8aa3021a035401889bf012a01143e9894d01ee09740e2808e80572ab4001801d0086130c59e83a315522ab44c7881d05d2002c552814715420fc401c802d025e2a9c55186570c5a06f4295846f079e0dac56282bb00f60e0c10a802a804f2a844df89bd0099008e0a3802d01c5007624180031559002e00e8037154e008c0dc800a8047093c550400b81b600dc5538aa11aba002468e80270046015c033808300fe05140208273046a09dc62d80ff02760b7c1c58149166e0dec0058aa900ae2a840208067046a02c2005cde5001200dc68e813b029227546fd894b08820ba40a38aa1155208ec40e881b06121f9c4da8e65155a2acc55385dd146634cc316856500f2017c01f88ed01661ca47188aa3018a0384148887b15be14a40b0808100162c5409580610f822a7c37085c50b52135c0aa818e80af009c51989d50e9501065508bc3047d008e0118037154e2a845578a3313aa2ab405683bb0c5a159417485ad0199008e5578009146627545508aad015a008c43a8aa300f216b2011c037154e2a8401380cb155a02b416c827704e6) (q (ReplayFast.packedGroup 3 0xa4c2b28729023a094459e4005800a00060018aad154200040018aad056a2a82000c001037202b4504400580062a94017800a80072ab45548aa1028e2a9c0328043001a013c0158aaf049e000c718807102120ee405681d48007000c002800b154900160048005155100260068043154e01940348059004d00165508e651bf6004400a8d5d1bca000c0a38aa700ca010c006804f00563a9405680091a3a004c62d8301014600146988a090d420704491807503aa09b475a81bd1536002c66680c719c610143a28c6f1896003c07d801b0032046c00e4015954202b45518131037a099456e401180060002007cdfb1552) (ReplayFast.packedGroup 2 0xaa9028e000c5508aad015a06e41278005155e000455287e7005600b44da801f079e18b4436857b001201ac033823f007e09dc551800b11da012408e805b000e1552005caa1155a02b40008aa50352002a004caa1155a0f3c2bd8005155e26d4016802b0fce0004552804d0c0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004006000000000009000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004006000000000009000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004006000000000009000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 156, 159, 205, 206, 218, 231, 235] 0x88004006000000000009000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
