import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xbe1642b847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da344668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c29817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c678cb)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12622c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba1540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x202384688a1)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb5563234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbc5712e0)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642a849) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc3d802fe)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842f851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431845) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1131ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6588f)) (.fork (leaf 0xce19431823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11b806)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba56d236)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21842c855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xca58d240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc357f23c)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021842f85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc35863)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c23827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xce595242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18622c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434851) (leaf 0x139842))) (.fork (.fork (leaf 0x10c14b) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15626c45883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1a233c668cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x121812)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a452889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x122894)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61d439853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8569236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124898)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446784f)) (.fork (leaf 0xe619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc21642a849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba354668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x1722844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023f478881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6589b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4f01e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c436851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10114b) (leaf 0xb5d64234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c678c7)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61ac3184b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x85)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c629451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c578a7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124818)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0xb215c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c4784f)) (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21642a849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61bc3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14e29451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219431825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b21842c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x105145) (leaf 0x1da394568a5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c63867)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xce19431843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb6d66234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e43a839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c668cb)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x13a2544681d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121892)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e31c61847)) (.fork (leaf 0xb215c2a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd618c2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x1722644a889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6d05a)) (.fork (leaf 0x13625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb8d6a236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca29451825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd7da8248)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e34379428f87e62be41fa42838ee21dd4549427b9d6213bc75942799dee173477c426f91322c9444b426d8462169a095cf0702563c2201cc03914e21aa453f42578ab62a0a12ac8d104a9088653f884d04410956467811484a71aa453f418983122a0a128ca750e7e2cf439e424f94862924549424d897a2be425f42459a3a0a4468f423b94f622445a6888e844b206c516899683e707cc53e422194fe232c4aa8936843b234c08a421b825617fa0b7c16f0e122a0210cc59f150d01ae54084b9098201ac2758116842b047c3c986f90de5084e5198a1684230b3411c82bc841b29dc3888760841708ac1604207885e10ac08b42059456279c52d42038fc61f9c549420194362a1a0ffca7101220b3407841fd9302260c08a41fb9146227408c41f994962a1a0fbc4750b4d07d62f1859a83e3241c0f841f3821223bc0f8c90b023107be38889830de507b653b876b16761d920f5c59b03d30eec1dc811283cf0a0456c827c83cb225453d410994fa23ac08488ee83c33ca479c4187830e36020edc1871afd07560c38d7c83a7061c6bd41d1830e35e2098c131192d073e0988c94839b04c464941c5826232420dec131191d054e0a98c888377054c64341b982a632120dac153190506ce0a98c8082e705cc63541af82e631a20d2c17318cd068e0b98c64834305cc631419f8016316a0cec1771809066e0bb8c02833305dc600419782ee2ffa0cac0df17c5055e0ab8bd28327055c5e8416182c22f120bdc1611785052e5da817b02962e9a0c8c17b174501865368060808329a4020418f9506292c41a89ba831b2a0440b89c71335062e6c98d95031320dc1a68a7a830f35d40008d76830b047445f88d714fa021c03f418397b62f7404ac691012a29f20b9cc5f023e31820a9cc7d18fe05460a88713030a2a0a0a8c18314ed05366368ad118dd052664c8c9b026706bc0dc8a750e5229da098cc8b024a323207dcc4b189230745648c1e81c330cc07d400b80163114619812f0016053c0bb8c4501c22fd46028c15001605dc06f8c4501c2311c6158c2d183a307c6088c03030e2fca097cac7181103866198beb15762fb2005c18901c205dc603814f17f205cc5f4815717b204cc0988149029a0544097800b1e6e3cd45b4400b80162dda097c12f170905460a88b8e829b05345ce414982922eb2098c131177904ce0a98bca81c305dc0a780df02ae058460d8c0517ea2fdc5f68be517a62f140c5814b02662e945d38ba1172a03845c9418b976a2ec436a418982ee053c06f8c2f1862307460f817d182a30145fb818797c62f6c5598bdc82fb307c60e8ac3181105ee0bd8b9102362e4a0bdc133172905de5fd812117f9053e06f817317cd037e0bb817b029e052c0998bb717722ec45d28ba717422e5406f8b9282f705845e3417782ae2f520b9c17302c2054c5e4417382ae2f5a0b0cbbf00062f020abcbcd023a2f3a0a9c131029e2eea098c14902622eaa0a4c14d02922e6a0a6c151029a2e320a8c15102a63cd47998b6682a7002c5ba4151825e2e0a0a7c13102962ea2098c14902622e620a4c14d02922e2a0a6c14d029e3ccc7988b64829f002c5b9414d825e2e020a5c13102662e5a098c14902622e220a4c14902963cc47978b628297002c5b84149825e2dfa099c131170e04cc0a48f2d1e562d7a0a4c00b16d904ce0978b7a826304c40998f2f1e5a2d82099c00b16dd04c65be812f94da2de2005ca6916d500260048b1d001504b60048b1b001504ae0048b19001504a60048b170015049e0048b0d0015001e0048af7001500160028aa3000d04960028aa1000d04860028a9f000d000e0028a9d000d00060008a9b0005047e0008a99000504760008a970005046e0008a95000504665378a6b151d045e5368a69151904565358a6f1515044e5348a6d151104464ff800a821f25c4005410d908e001a085c843000d04264208006820f201400141059002000a081c7ff000504063fe800281ff1bc400140fd8dde000a07cc6e9000503de350800681e71a0c00140e98d02000a073c67f0005039633d800681c7193400140e18c96000a06fc6490005037600386470009036600386450009034e003864300090346003863f0009033e003863d00090306001863b000102f60018639000102ee0018637000102e60018635000102de0018633000102d6004862f001502ce004862b001502c60048629001502be0048627001502b60048625001502ae00486230015028e004862100150286004861f0015027630d8008813717ec00440978bee002203ec571001101ee235800880f30d84002407786be001203ac359000901ce1aa800480e30c5c000406f86260002036c197000901ae0c9800480d306440024067831e0012032c18d0009017e0c5800480b706240024059830e001202bc1490001015605e800480a302e4002404f816e0012026c0b50009012e0598004808f02bc00240458156001201ac079000900ce0388004806301bc002402f80da0012016c06b000900ae03480048053019c002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7340638c750371060e0a48ca082f705ec0e281b5034631ca0bdc149193d02a60cb80a90306064c0bd819106f511a632c803f14e1119e2468a83090225ec540419b9dae066c76c446592fe1bf43c983c283d72a1c2f081ea88c72a1c2f281ea88c30b2c0b5825e88bf000442a882d101111760d6817286c729dc3b7836288af2a0c2f0819486cf00041b34155823e11e40af815485c7047c1714339823a029403f4335823a0cd20b3ca8109da059a16cc339150d002600482d885db0bb453b420b859a082a229ca87145e25f450b41ef823e07ba228c4251572107a224ca7f166624da10ac983042909be1378a7a817f048405f44378b462a1a218c59b150d109e26c8a8287df0fbc53e44198002202220bc999150110464478a7a881f04b430940f181e229c2206c6d114e1102e4788a7c881323b453e432180020c82203c89914f5101644b8a7a8807224c53d4401926e29fa1ffc4b915010fe608f815487db0fb453e43f187e229f21f9c3f314f90fde1fb8a7c87eb0fd453e43eb824a1c821f4c11d00fd03ae0758a7081eb03d453840ed81da29c2077c0ef14e100de08d803686d300141b443e589822a021f0c4b715010f7e25e8a8087bb12ec54043db897e2a021ecc4db15050f562718a8287a7137c54143d1825215e20efc1df14e9078e0f18a74879714d454243c78a722a121e1c11f0de50c3e003830e877f14f454243bd933a2a021dbc99f15010e661cc8a7a871f0e3c53d43b594362a1a1d5ca15150d0e6e4ca8a80872f2874543439594322a1a1c3ca17150d06962ce8a868333002430e416189e213dc548403f807e197453a40c7834a031c6298c551896312407d8161018e314c6248c4b0db105865388123186630e46118161025f30243628a7e818f0e1c0cc8c33025e06646198395070e031c0b08c251816065c0548183032605ec1bd8191173e2a9c5d04395833230cc1c38a71183e308c0638160825f3074611812f02c1031e0638c0883bb077453a439386d60db40894391999e1ddc6684225844a2a021c6c47f02250e2e00486090c390dee1bd8bb28333066461e427984f23bf21c4c2791df50e1e0cc8c3e8307060c5ef40a981522fba1c2c25d15a609821c1c81b11e50dfe71c890d1c750df63c282270232001408b43519ab60bd46ac42499a5a342468841f59bce22946f4419f80020eb41b3419b8ace29ec4fa855f150506561a584e282fb07d45434177835a0b2c15f417385a20ae20b7c2d10572092c124811282db06b415c4153872a29ea0a7c4dd150505362b68350826305b40b78a7481c3230445e811481bf10b42148a9081ab379c1d58de8801705341be813102a6055c63d81730336065400580df029e05dc62d8c4918ba30240be80e11812312c6248bdb17ba03543668a7081c32f8c5fb80e118962fb436940e1980a2fcc6018c17185603846204195832a30440cf80fb184d066e0cf80fb033630ac621800b18b90df60a48ca4829b32e465b837d194e0534654437d82ae31dc0dd81cf035f05246514157835e0df40cc8c4302ae066c616437d98b2066461e8c3318ae312c5658c488333055c6148c2702fa05860a58c0c82af052c0ca8c12829706641be837f02ae05841bd814a86ff060c5f0437d81522fc21bdc37b175e19ac5d8437b94f60dec5d88669175d0dee53b8bb100ba2eba1bccd67000e35a21bbcda1000a368a1baca7f1b5e0c6c6d843739cd20a74735435786ae2a0476789e51d990d5e766824d1d9d09e613c8ef9067a3bda13cca8104f23be41ab8ef684f309e454343719e3204b478d419d9e420024791419b832a305c0ce80a9029e2fd20cac19b06e2060c0ca437181522fca0c1cbdb030629c40498bdc831736540c58a83069e364a035ca8108e601aa054cbeb01522fb21b7c121022d0d9e1a2836b06410d9654388bf06710d8e387876686c3229c08c435f9d6213d4759435d9502266c5a3899c86b708a4548427d8bda09f413bc27706b3027c08b427d82f209f21abc5b906ab0cf454043538b422a1a1a8c34b09b10d364618a7e867b28c42de8a86867328b44ba8a1c82cb0a1c0b28260866f170c145825c866b08bc03f4159850e08b40ac826086672a042a3847d09710cc627584ed022d0cbe06480cb02250cb624a849302250cae2a1854b15210c7e45788b502310c7653e881b127a22fc516831886372a1442c836f14f50c664758a7c862f16d423d85a6862b265c540427d850e09fa13bc27704fa017c189c289022d0c4604880ec861b3ac44e58eb28617247c49281188613096c557825e849b1524542416782ce0932183c36f0a710c16542853b160214d2136c5e504d90c0e68e82991a3d016e02d8116843b235410e430190a2045217fceff0be63c0213ccef71df209e451a8a7c85fb2a0c2ad853885f70e4c53d42d992be0b6217cccd519d50bde68e828d1a3d0bb6391820c85d72a14243855b059d0ba64798a7c85cf03a407c811485c71bec37942d98fea297a16aca850a662c4429b42cf8a662a12162cee102523b8a15acaef05710ace71c84311c750ac67588eb313a2274c08c42ab9c163882093ce75024e39da153cf03054d0aa658385a2825704ac78642a782563c2a150c84d14f50a3e1478a7c853b259422e8a7a842b1c8c388821485370cac40f8a80852b16ec11885a08523)) (q (ReplayFast.packedGroup 6 0x29c432d81e08a5714ac29d8a7c8a73397c72e853912a229c22c6cf170339162e0ab80c68a7f06b42ad853e8b1329c406582d1007603b22c3c39119511616541834b0b03156c213457f94ea00ec2a3816b03b900de0248039006d05360a68a828afb276c4ec81188af7112c2268a908af3251c2244577853a2564212414382862a02091cc4b024631222bac811062915ce35d86bf0229014e029803b006d094659382e88133279404c424d94ea278c383825081330934540408181320202036c06d022d0e861d081168a83150454842b785de0ada2b8c76f023115560488554842f333c10b8cd08adf13a40bdc5bf0435052e7168e4081f7052c07d817a82230444549403f83c200fc05445699b8a376a2b3cccf0f1233422b1ceb113b63aca018c0f1006203b2104cccf041233422afce39088238ea2acce931d49155e667878519a115560b582588a9f16dc2d3430b9c720c2c71d431982d60f6a07bc2e901ee0c622a6c80f0831090611f82410225152611a82370225079653d84031692079229ecccf0efa334229dcd830536361229cce5d089e397a295cd83103a3612274c4e90a550b2616982c9152114de38289c9073504e66258c49027204fc08b453587860452299c70107d50fa67188e44810302041f445319c8a395215bc1b7056d14be2ad83be8a5b13741b9812b091a06bc15381ce8a57139c548407b80f603c2294c7230e4e0452293ccfd1a2114964f18a7481cb21b407288748a472a140d68521950a151c182451d85920b9415e43558b9e0d5228dca7d0d1a140a27cca8109e213e21b0c3610f6e1eec28d43618f661eec3de87b706c22a4a28dc8ab0231050e38289db073503be538803d027e03ba0a0c14302822a420bac28702ea09fa28cc7330e62045228bc1a90225145617782c28a2700ec188450f94fa1a1c51e850394fa206c23c4407823207ec413840689f32a041db83bd102e1c1408c44f792ee25e408a44f39022106219ec33d0b6a0e52278c9c713920462140ca2f070d025604a8a7084ff09fc55e8280871b11f41c6431194e20b6c18844e386920c8214ac295150d1386193832089bf0294254c08506690cf619e85cd1501113e227894d14f912464be897f022912064be882b083111fe7228e47056638b47078e1888f329f449e8318840b2a0c27485d707a904b64a1812d0fce081223aca830bda05fc21344719d223a8a0e6ce851cc20732237ce3d1c9d062e0c58e2e88db3854717446b9c2a38a21becded1c050dee6e08dd686eb37046ee435186a20dd21bccd231a710dde6918d3e837b06f4686437199f234320e8ccf91a2506ce0d98cea834732b4663411d823a33020c8ccad1981062e0c584811c2d062e0c5847f1c09062e0c583791bdd062e0c583771bb1062e0c58191034607446c5418b8316370a0c8c371032211e46a8437186e211d469d437186e211c46924371837a11bc68741bd837a11b467d41bd836611ac67641b3829206f466b4149823a06cc661411d83420524657407f823a0324043824100fd0d5e3be821f06f90a463988979023e1c4437e8290828f18340a340438c1a010a0a5c14b095105ee0a58c3902f60dc462841a1829606841ab8c3a84f30dec13c42c5858a124226ec37b0921136e7568ebe89b33abc75e44d79d5a3af226ace8b1d39134e7458e9a89a339640ea44cf9c6e392a266ce351c95132e71b8e48899338d472444c79c16388a262cde31bf113066f28df8897f37946fd44bd838a37320c3cd45030d12ee6a381868973346469744b79a3634c2257ccf31a09002e0058ce28957002c67044a9987206820a5c4a90296303a254cc0b18490676788819c839f3c3c0ce41bb9e223c520d7cf0f1e29031e0638cca8307031c664400b818e002c6664157830632c2063c4a9035e073c0dd80c702ae31e2254c1831969129e0c18cb2833b3c4c0ce412b9e0a04aa13ccef504f11246779827887133bc41c4448d9dde0e22162cecb05890dee76482c486e73b141bd41db9d86076a0eace6703a9074e73281d2824f398c09383731cdd049e0938e7a8903380423fcdeb06f337541bbc18b1b7d07166c881c48373363c0dc41b59b1a06d21bacd890345062e0e8837506ee361c0c58d9686ef0ddc6d2437586ea36ca0c3cd57030d065e6aa81968327354c0c943519a9e06420e8c47903a20de46a683511ab90de61bc8d6a88f334dc23acd2108e3342c237ccf708db33a4235ccd3037b32fc0d9c14919550686627817a82930dc40a481bd036631c462681a08293052464e4371986e0d5e6058c2081532e8405441e1973e02a20cec1e1033a0dc478f419d833a3c9a0f0c1e106ae0dc478e4357833a3c92162c2c51dbe0d5c76a42c5858a3ba21bdc37b1dba0d5c769437b858a3b9a0edc1db1db60d5c76841db858a3b920eac1d506e639ca0eac1271cfd074e0e983731ce1074e0938e7c839b07341b98e6c839b049c73c41c5838a07340c58d9e839b0ddc6d641c586ea36ea0dcc1b9038a062c6ce41c586ee36aa0dcc3751b7106d60da81b90316366a0dcc3771b5106d61ba8db68347068c0da818b1b3106d61bb8da683470dd46da4187830e068c1a88d6483470de46b9419783b6065c1a88d62832f0de46b8419383aa064c1a88d6083270de46b7419183a606441a88d5e83230de46b641838306) (ReplayFast.packedGroup 6 0x84a267c16b05961524044825888ff386471984cf0c4a135c26e812b0b1a0a9c24683731d723aa430086291c8a11fc32ac37f1c49194e2e582588c9f0d5451782588b1713f42c5811688cf119c54242b78b462b0415b464d999e1e2c66845d585ee349a1d0ceb11d66274c2ea40d59bce37a406a83a08c932a140298add05d507be0f78649078515762ae8a7c80cb2a0c2c0855b00ca0f52325c55b09c915762ae81f28b0316045414649950605442c0442795060604213464785160a1454846458f261e5408a431f9bce0c7c6f4452b84fe0a1c13b42579a96095c6a440c78a56031c3218cc4818f031c66e4643999e334465e8ae7197517be6ff8dfd07660d3453e45d59d6217bc759456d95021c1c40d839b87362d6418a452f86aa28b41f940fd8db61b7408c40f381e603f408a43bd845a122c2ea407580e601d41fa4053890e14ba027c1b100a5012e5408417168a0ef2022c04b009e011405f414d950605342b6834b161e0f62320ce1d1d7238c47548e450c52180231fce9f13723a8215ac2b5057518f616585490571145611585148c77014431cce411c860dfc712846a8c6f0b3419782b88b4b0ecc53e85a1917e29fa04aca81145a13c42d280950e06168212fc25f156a09821fbca7d07ea2ad41fb45d78b92103a0d2ca870b6e069225bc4b71a1234522c9c60b065a10c2176ca7713e60bb226ac1b70b25134e6f388b31bd107860f084d483ab075426a41b583aa134a0c9c1930369060e0c18cdc8a57031c66f44d58bae13520e2c5d71d3106e60dc852b038a373a170c1b91b950b760dc8dc883a7395c0e9425785ba29d417087e914e104060808256880f101c53d462781a2189a30dc49f0946186a307c39302260e3430745a58b4a2a02255c4ab1501030e3608a7e80a7030c029454d90961532240c8cf090113865438a2d12ea285a23bc477069213822efc8d30bbd18167588eb306be18122f7c50d0bdd0d9e23e83ad064e0d9a2dcc5b91509068e0cd81a28c6b1aa453f463394960e5a318c4890916044a317c791070d18b65168a868c57121c54146299caa074a2f8c5f1072d189e54084f10e0a105a0f3c2f103cd1216166825c8907120c24281128c4b07842694623861a2a0a2edc3a507522a420a4c14903660be41048cba80bb01743348a76808b0114023825c824f3904028c5db1ca2049a027c04f00aa0972025c04b00a209722b8c7730ae1188646f88e10629187e010801f027229c42d445318a62074a1d4cde7075237a21d2cde91bce0e9430ec1f514f511be6f38b031bd10ea645283a914f5073623781cc8827104c712443791860ebc53e430190a60c020d2ca87034a2c2421b440394f62574333840289d313a409b813d0661186e198804d84b2013412f46199a22349a131c5cb0122098a091ca71183e048a181ca7f165e1002122c303048a2a42189c2870625185e2dd85a68c2b2a0438183148c272324466811480d72a042e5832900d518463608a7e8a8315142a04317875e179418b42fb84560cda0a9ca7b02a62bec17d460f868a0eb4270460d94960b62271c48909c5181627d8a908bdf13bc2858a83022e27442f746018bae3a5a2ffc091063915763458118884f2a0c2ae842689fb13f44e58a828bfb1b24363811488f3024404984788bf7108457d841e8bf329f41fb8ab107e117de2fb8a80812b2a0451689750bed024e04980948bef105c59b83b68007000c21d81168beb058c12c45ef800604622f4c8310831095e240883104ae29ea2efc97d0a7116be4d289a08b1f05742bac2db04b114e642884f2831f27cc0c7452d906220cc1ea4227950204542488574843f251c49e83ee821725d45258a1e81cb21d4072810b0231077e6678cd1043e089c08b406783ba019c0ef406984b201a412e405d80ba19ac53d44bd8c160e1a0d5c1ab03b9048e07d81a1024630ca1f6ca7d097a0fb2268ca7d012216bc2e584bd960a0fba253c1250231102614d858f0831079653d89ed11420792128ca7d04a21022054c0a90a5909e6054827883c314e426841cd83c214e40e641db8152076a093c539024d066e0cd84a686a314ac1a841b58a5606d20dcc52b037106f629584bc8307066c0c141578336055a063c19b018d00fe0cd803f0379047601f819b023906ce0cd803f036505260cd803f029106860cd803f034103ee0cd803f01f512be00584ae8317066c295803f0315137605484dc858b02a4162437381520dca26ac1e109a9134e0f084d283a714e40e941d58a72396c0ea45db83c23a1a2ebc1e11d110a6e40e829b14f917560bf83f88b9f0bc410545cd8d7629fa019c1dd0066078a2dec1bf0382044a2dcc3c715c60efa2dac2f71a550d3e53a82d1035a07720c4c34f03111536416854c8b6329ec33389f3082110f668e82a31a3d10d621a843d152116be53e80910b960fb22d4cc4b0db231222d2c97509e20ef2255c491095604522d1c1b705de0afa2d0c8190231167e17880c50579167601f819b02920be40d983911979166e16881ad05811666045828904c115562e585548b270bbc16045919bb636f46e2458f9096213c08a458b939613fc54144ab950228b440983148017066c255858f197614ec2c5800a8b1f060c005453b8412329a0f0ca851d02119c741419b98da04c463740a983362a1201fc0a9007e))) (q (q (ReplayFast.packedGroup 6 0x17ac0cc46ff94661bb2022c313008a045a112ca8113c61bec4bf8224841f083c08b413d827a045a37cc0510d5a3902306ca871176183216bca910c8e0b5c12e46f78d8229fa234c30101c90dce7608372808311a402040458116011237aca830bc216122eec5dd0331186667e8619030d1bce0fe85e88de30a1c0b483088ddf22fc53f454d93021532376c39516ba0e1a330cd270cc11b1e16e86c68dd3048c37446eb9bea12ba235ce0f08d51ba60d181a68dcf134c00385da8b43182c2d08a868dcb206c436466d8cda29ea371c47b0a41157653d8dd103ea0df21a7ca750a8e05ac1a742518aba2054128463d94ea0b440d6857f0c791b562a4863689871b1453f419d8a8e05ac2e584c2825704ac0ce468b81ee039417441d39c82074a29ac2e11bbd0496092831e8a33146429a44f789ee14e408a45bb8d16242c47a43bd83520ef2136c5bb075e09b20e7cddb0cf6371a0d7c1af039d03f662580fd18911b2e07d81908d8f377c353cdf50d2d1a962dd809104b90506625814118911976236863a899f38cc7224223999e088c66844bb8d96333a20dc41b1d69041e00a800d099d040608388cf020106e625d81b88afb19740dc41bd897606f20ddc65d037904ae09581ba835f04ac0d744af8afa12ba34cc57d1c3d1a5e2be8e1c8307060c34b40c7818e1a5a330cd430cc11a5666d8694890708c424145938b262a1a2a7c54f150d10664bb84188cf31a9453e46278d5229fa213c42715050a5614a8a8680a7014c542447781a6189a035c021003a01aa204c0bd018210221bcc67915010cee191833a81e70eb423b40e381c603ca1a8c37906a108f611e808504b119d66258c490dc604e205fc08f017d14c63538eb086ef349c1bb450d9c6614c2285cd090ce90be617c81d086f300fc17b83788297052c0e944039be61a620fdc1fb08050f966258c490d8e04e21eeca8107ca2b3c1ee4125824a03521b7c6d506a10ac67588eb305621434285836e8dc7001407e43619a3a0d8468f46d9838a3aa2163c2c705851b5635983788da720b42d846d1865e05ca367cddb0d9106960d28a86827704ec27446cd9a821982253ceb10b163aca220c441094d069e66c869482ab069c0aa40038006049a365c35719a11b266f886988d8f049407e46bd8bfa29fa35cc19105f11ade49e844886370c6c53f45cf818a173a353c6a71d65096e12d8acd04b91ad617c8cfe8d670be41b844d39bce37a426988b115250e2671c8e3b0abe129a153c389054d120e2f284828d63371c6ed44a7924a129a357c3710cf51ab671686ab9be21a6470c459d999e33440ef81210b39174e716812686b31094210833f06b1061e69e81868b5b0be467f8d1084272a1c322821280c30174030446184561704145846086430d14190454f8ba616b41a944838906153a353c50b0a1a045a352c81b145a03da351ceb107da3aca350c3b909c5043608682e88a07140c540437d86f60df234fca770cce0bb21efc3df150117be65d8a77023a17ba34ec0e902291a6e11585a28d0b157c08b843b9c7210ec71d45ef85f2161c09740039c7238ec2af800306151066409882d08310b662f985e505b109fe323827e8b3b1df43c28118877b05741de448d8be6178c1cb429f9a3a0a7c68f447f8242046215fc2c705ca0afa088c15f069d043e087811085ff1234153414985fe11fa097c685025e0522054c5ef05fe02a2263c685025e16721bec5ef06f912be2f784c6855717bc155403f825e1a1401f411d825e04720d9c12f0d0a06ca07dc12f01f50be634282f884af1a14257400b8d0a002c6798d06831717bc342812f04ae062a095c2ff02550a9e17f82a68d3317bc70346978d0a33c234ac68519dd15f62f78e0887f3057c1fc450382d616dc1ff417182e20fe21f6c58b024215f207cc3550d1a0fb2070ca7d1502206c07c811501c203a428140f981f203fc18a46938d1a193a348c20714f91a36516809114f91a262c583d8884f17b4213437786ee061a317ca87145e18ba20ec29d12b21072329c1630ca5066622c81988d0f060413f466b903619aa237c16b0ca50a8e6e8846f1ba5092668b8248853f0a8c14f8116834b08e40d2468599ca08cc67345b59a1234542da43df87ca2b4c1ef468386260e1220dcea51c82106a340c6011d5119fe42a8857022919f610383f08a2f2a044e383b6836306c428b467b86f20d4203fc0a5076201fa0e6c46b0399108e2118abd084919de0b586768cf311ec2db83188cef0b6c2cc41a19896312437086df1525048e09781a1024519d667f8d110ba919ce4ae889a8ce30b746ef43199502151c18c42958bca0ebc2dd8219162a0a522d4c32f08b906860d085a88cdf0e342dc466d950a11ec30585228cd729f449e82e88cd329ec19f8459073114560db85148ccb0b2c11c816c835729d401d81aa894f10ec48f84a68cc7029c0cb465b830e349c69e4641875a044a20dc0511d25065e20d8b050839064e32d83aa82ab05fc0aa418784ae064a054c257096e345c0c38d2b037a3504262819705560b742648ddf0c4a37d426b8e090c8202a21a8c25706a1198612b81968977095c25d465d84ae061a32dcb41072d19661aa8396894f129c08b433b875a0cec190418983120d241a285b115050ece1d988c314f9163654284730a8e0f1a109ca87117e) (ReplayFast.packedGroup 6 0xf3e25b83ce89d70b4427543cf879e15f2397cd0905ee12e2396c0fb03351c4668482f70c9905360c0814c89832a0c23984c08dc304c41cd46b998961b84624444f94e2113c078418f8e22063a2c7c0910b1d0ffe53a8a81066615fc089406d87fe01b231cc46d0c710a660d8829887ff01e41ff42638d8229fa045c02100320b34189808b04560e1212ac0c104aa1ae20b4c1690626098a348c2f70cf513f67088a7d08da1a4227cca81145e25d427c8119168a11da104ceb11d66276427e8ccf19a20f6c23f86a314ea1e141048a76817f0a2421780be862f182c18b420f909a234c1074437886e169e2d28a868a972a14305854a8807182c24385a686f71b2420182a306f50bae54281c105d51cae3248a828deb2a0437d85f710220452315c4870c161caa290c38d0a4113b631586f4829f2a0c0bc84ed029d1cae11c85168bab2a0c3188584866f024419b4517875e145a21ac4bf1b7a0b72114c2290869165e1cf871289d706b415a448f94ee32ec1c88728879f16d4366421986a62c5410c43718b2e0dc20f5c3cf079a096200bc01700222a1c24781ea89832a0c1a084eb07a512fe25f84c10546377a208ca7b12ba20b433f84108323048c0c841878baa061a039c07300ee1092369c6d314f51ca666281a68bf329f406f85f88d4b1aa460f46598122097435286588e2b172c378465f945e17b454189750cbd1c161a684488bff024c2ff46f385ca0bcc548439b87362a02367c253183d08ee333896313ee08ea057c0af0c8e1c12357c2290eee29d2347ca7d116e0ba2326cd151a5510862cb86ae855329ec6e881f50d9d015654382430551011e0238055084110a66678cd10f021e1c54940f9945a03e2211c4550852108a23fc64d08fd193e196826c87df0d5434683ee8c2f027c2c14035806a054a2f0c4591521145e2f08616831b2a044ba8817031a145c098864e8cbf17cc2f283b485532a1c2f182a88c2704541808612888b38e42228e3a893b29ec6e980d50989126e24d849d04b110264c0882d081107f60fe86f28aa3013403641718122194c307415b82b605c2167c133059d138645f84e085fb119c4ba82fc89cf2a0c2a884e707a5115e2b98a7e87bb11341ee43c79506156c243845683ef17840fb42a1950a0c6c1e3855b054229fa206ca710fca1a3c595840c8caf29d432b824c8c0f29dc32f877303d9159e5428393059d11fe2b3847f03bd177630385dc881f0b4c207467d8e2a2a1a182c0990609184e30985e880d301a433e4727875e0e1a392ca87118a0c2238ac491145e092a282ca7f0d810fe638a83f28533044c1c683f88437141414c821a84df29ec4b0826e8de7292c3198b4107551bb602886918566390205fc09f017d173e36287cd0581167e2cf8ae30b9d06765408117066206720d2ca8708f6182c0d245d7950a122c167420d94ee199c4f9820c82cf2a042a381668aab0a2c2aa45a9843a2a1a2aac50504350b6e16d85548b332a0c1a584748b2f048c2eb44c784560b342cc412f898e04bc53a4583803e00642d288bf0d2217ea07ec0d901a603f2215c46708f6121c2cb858315022a0c516881b14fe22fc21584950b2e124c30585a914fe1b02215ca750ada278c18a84790262096416641838306333c06381571952329c5728cd08083010453a425194fa252c1284427917e10aa0d9c1b3084d128e2518a7e8d7302f4379420f92ee083a2f4c9770bd1026e24f809a8a6f14dc540466b8cd629f2154ca87055210c2125ca87076a2d5c1c340818776092c06480808a9b23142a642bf84860afa319c633150d0f6e00e801903bd0e3e011801f03bd078e1aa8a2f0d1a163a036c3db00da078a017c399005e0e3a1dfca85059e2b741df44f9950225d451784f88d3b15c40f645ef92ea18ca2ebc5ef0d71152e2de82ce89d31bb454340ff81fe1a721eaca7100621c0a199ca810b962a04193833287a72a0c1ea8ad907a50f762a585d6833b0ca41ee413b88e6045c1988329033901b6019806c826b13a409d81350661071e0e481c701d91c863608a7e84b71244543408f811e096a0fdca7b109a07ea38fc493092a165c36846b9997629dc53a8ca707221ae22f4c8110bd11c7635f821502291c6e119824304011c661bf8e10884f109c0c340e594fa24f45408a2d13c619ac33c80e48e2f390c02847158062081a02dc8bf14fa0ca42154035806a016a389c39d0c8d1c3604980688e1707f408a821d08bd013e1c9804e8e1328bc2488a1e821728bc08545198f22045424886fd0a31042e465810a8cdb02641e34333950205ac199411194ea151c088450b909a19b2046ca71011a112c09b80ea884f048c0cd8cc5034e142a1a4ca830692122421345759d3e26a4750450f810a15d2279cdbd0ab9014e18d884d00a629ea10bca7d1182143a107c82d09e5077e6678cd103be29d41c88a77042e083a1d9c3b3089110ae2d2842b0bf115fe53a82db0afd167e166822b0b3d15b62b68a80881b29c44a5865708190c265438a2d061103d604280f48e0b170410d47038de201122bac16b0ae90c26248838682c7058c18444a3927a0c04224409b8946026c18446e585561322328c34107b10e8e18983a30c8d013e02781128c2b29fc36045eb98961b7c62440e5903628b437280e50ca2124430a456d947a2a044f1856c8333)) (q (ReplayFast.packedGroup 6 0xb1217fceeb05fd13fe77684dc87f33bb417f40a3814615ba1f0c3f914f90e8e2f983e0834f0de40d34169803605a2057c0ab015d0b261648a8083cf165c1d140bd817a079a207c603081d0a5614a8a86830b0db40c24347868e2a0a097c1a3025d063e0c78a82817302e42c141a38246068a27ec2ab099512966de84a4880b29ec4b08404855337141548e18881f15142e2844d081d13e6005872e89cf037415844c19b7a29ec6e881f50d8d05360a6867a894b371415444a19d623acc2b184ff0ce9110671c8e3b00320374220447f9ba229ec29a847e813f027c21785fa893f0ce439344759a22068c23a86b4851b347c1468d1c8903008c01080d481bb033c068831e81b3036406e831e8033006400d80d488ff07d435341cd94fa384415981cc88eb0e3c33a445b983e06443598690886324f434743ed87da012a20cc37b1c31104e662858085f3342417c440d85de0b0e36182c287631ad439b433d8d9212fa127c24f06790dd629a83b0829337140a442f98d6a0dd2153c6b505f10526399814883b70a9c76081da852b08c414a40d381a2034c06e84f887e3251c2004241909609020d8ca75022606c42bf43df95020cc41ef436f9a120bdc1b743b18b221a5a1c5c2f70c310dd6688829385ee196a028c29300a10dae541855b09810d361bf8e251c590ce621b8a7e83532a14009800f03521482114cccf19a2088c11481de861f371439242d38d5229fa15ecdc706e904160f481f68207041415e810314f6153439d8a7c820b29ec05c80bd01821c2c53f4103820a040c53d860b150210641368a7c8593151c28142bd94f611ec540820f14fd0a961a688bf08610a4e31c84fc85030ec4320422f845e0ce2132c281150d09561608ae3057909064088480806729d42a3803281ab035430e42198246123c6544205869617b422d866283670e4436586b2811f0a24047414f99761cd20a6c47f0d65052635386970546376a05fc0df0bb20202054ca7f0d810206149850702f500d60bc84e4805b00b405f8a830696156c543860b04860bac23a402d805a020c538402d94fe02fc541834b08e60f4c04083310ab6052453e893d117e090453f86c515060d2c23983d3017e156c0a48a7d0b7217b426080810662139c1028455059211642a085450de604d453f893d0b0a00b4541834b08e60f4c05f855b029216e425085ed029e13042cc80810662139c1028455059211642a085450de6086427183fb1c72104c3508eeb029a32ec22d8c330e6a077c2a38ca70d961ad42528e8f048a36f476086f501aa002c13d8ea115c629fc53e893d1c1e3934224884d0d82374c69a80a8805b06cc1328449061e21340168034848300bc4268448843329fc1978185048206cc57186c10a3906ce53f86c1058106160e08036829302fc541834b08e60f4c04083310ab616641b3807f065e16f401b860e817f2a0c2ad84730b320e4c05f80c90c4e29c205fca830696156c239859906d60e4c1b6824108ea02fc53f80a506d60db4120831b00fe061453e893d089102fe53f86a914e1020e3548a7e810302043608a7e81032a0c00c85ed0ab60d2c23983d30b32053c1c58545093e128410c808106ce081c115808314fe18243548a71026a02fa041c1490a8e29d4250849f003216f403f808307620fc419c840d054a186a0a4c56700fe189c5384081950636f469a85ed029a32ec00582d318661cd437a84b7037629dc1c5854714ea0e4465386cb0d6a092436682dd1c1e0aac53f8a7d127a0d2c23983d3094a3a3c2508e4d1d82027c30f855b0b3209ec12a86890d5205242ad80810d2905267758c1f036637143998449109a374c6ed869702920dec68483508433156c54382190d291cee12183168d2b0e4c39d46898d5229c21c5ca8314fe0d2c239855b0b3216e41b5836d0726090423a838b150617b404f8a7f04aa16e418d807f14fa24f4224438b8d5229c2169c2d30b3e29c2169ca7f0d510b2616982c90de611641c5447595062a1c243860b08ea118a07aca71059a03d21f0c9a90d110f7e540847307bd069e540854702d60f7c1f0846708e60d543198a828247048c0d386950c8606420a4ce0f14fa3a840a4435386aa28bc1a9473f8cf6077c3594581834e14ec07d434789120d1c2c043d39506156c1e943a78d860b0a1d1c3a3074e0c4a389c6cd08690e8e38983a28dc71b8c2da4055950e182c02a473d94fe25dc4bc85728caf1f9432b473b950a1a842a54739851a0faa39bcd0905ee3444330414d829a2a0a0c4c95d031103ee07d81a70d2a190c36547358e5a331434a848f0dd332a4365469994ea329c1c886e8879f095c1e746979bee1a5a25fcdf70d3112be6fb84ae85c30b8425f473385c2378216ec2dd097d1c9616e8de08307060c68046f58306340a005c1830015031e0638d008dc7031c68141d1818e002a097c12f03a1068e0978cfe8247048c0d1419b8246066a07dc0fb034501a60348a7c815f028c05741fd83fa2a1a290c5211509104637a804a83cf0304208418f9306063a053c0a703cd185e3718a848bdf17bc54345cf9196185a1f7ca2d07dd15562e085548b0702f439243dd85be0f72119c2330b9d13862708a8684ab232c2c14247817209520c9c193150d086654385e5048e0eec10c45e984322a1a11dc23b14f515f642888c90bd1) (ReplayFast.packedGroup 6 0x1aec11343c395021c1c5178a830ab6082c53b80bb023e1c8c4bf8793078610440f7838702a2122431885cf08060f62167c20b19762a0c1028c33029e1a543008a85005a3a3454080551d4201fc1598e251b7a393453f8a7714ea329c30e83910d7e1b043658c1f049234d40de86cd05ba12ac542802d15022a0c2ad836d00aa29fc24384ed0c160b3c2a58151000211942b944ab9a120be4255830f1c221b9424a80dd09420a8c38c44ab9502278c3838a7f044a1aec25540dd9c4a19c4159856909963a34540849501ba0a7a201c4ef0b1502b60d68243075e121c305856b080611a429f8543015a0caa29bc0fd09750156543848700a9111e36784468a172a04747827b0c29068e0d185870b5900fe338829f0d4e15a431383770c52185410484a1007d0f1e23a853d0b590c16543824309d6032c2c9416f950e090c54281ad09d60324065859302de10dc18283c688ef159c54244698696108a1e3ca7d103624f451e868b08d20c6c285884d0dfa0e6c3958a7a82872a1430b8143060a119c24384771505050e29b8143078d188e15e84190162188a2c1cdd114f607d46de8d350d2a06ec26286f505663a347128e4d0dca185431483e90b6a160a0caca830ab6065238ec6bb0e39159e2ad856681cb085c0724719853e1ab61a882bc88d329f410b866b127a206c23444c3898613aa311c6230c2912e6712833d097218543148627096e383c35645d39c4a0acc2e946ff856218520d4c2d1035a148c0d482b508fa0cba37cccbb14ee29d465383910b2e1aca376c6290c2b1894162420b85de2a140db8615019a082a375c7930db1039653e88bf044a0c0407244cf8d8a29fa1a6c4cf069a13322fcca87145e1afc35d867d0f26089a06fc0910bf2170c06f44959c4a1b940a4849486f70af41bd463994f621344ae86388d6f22fc35b46d9950e03143ca84a283fb1afc54388cb0d7607f223acc3301f611d2363c4c10d8d08fe16385071d3e09ec0e240c5950e22fc37f404f818a166c11f804e817f0ea42ed80bf01a91b2642f889a82470524091865a8d8f15a433886a28d87173435f81148247048c29346b5927a08821d3c2cb035a0e9c0bb46a381621894355862305890afe6e884a50d6216340588625057d14760ae825e88e316f415a42c58d021474162429f8566389419e86270c5207543558470851b0a3437c814d8902036414f814c892b189424a42bf89ae0afa13fc22b04fd171620c85d3058d125626b8627057f137431482bf025511c67168127058d07160e282c580860b1424a42c78db2136c26e82c7025506be36c84db09ba06bc163c2ff00860dcc2e28558857f1a8417f40b59d6a171423840ad815a02d405982bf0d860b1a350c681008517162e28e8e8017111c00546978306002a34ac6f50015111e22386f48c03104c37a4293854e0a4a14fc48100320a7a0e9c46d0b1a074a2bec3e90b1a0dfc30044bf9ba229ec3588694821715f40854419857a1062257c4bf0caa12ba2eec27b1d3e15622b5c56b05e6177234ac1f506791a460fa86608d1f07d435546019c221aaa058c2b3097d02ae1538600814702c405580a2888f066c22382188827053c396841286e73aec1b942c59d720b12021ceb906e5010602180408d133a5475246879b8e1cca27fcec109fd137676084dc84f33b0413c44b98dd612e2257c4af09710aae15584b889931bac26444cb895e132225fc4af0995092635a824886f70dec25f466386f6386a330c6c91c350de61bc8a8483bb077453a416f962a05ba0b4c02302d10db61b68a828baf175c54240af816202ba0aac23f02a9195e0dc84d88ac70f3c26c443d9442290c50f442199ea187c21e842086b7333c668822306b512d65438a2114860e5a001ce2d0ac6000a0eec547096a0772320ca87145e124410046398da61c72313ce2505660fa20e6ce2503990eae54386270755074e15981d28c4f2d6c1ca438394fa28b41c140dd80320374351461b8d4e052424080d90b3a0be20d1c1a31a210db62f6836d072605fc2ea45d1824e1c6430d45ab85de1a1a201c5ab0ba2100a0a5ce250566052a311c58d0c510b1e37982c71521187632b8a748b8b1714746461b88da1bb22c6c2b3099d145636185148abf29c43548a7e84a3094453e417585de08ac0ba45558c3e04ba2a8ce2d00321aaa21dca850ab6163221cc4390aa90de62de839305a90b26540847b14ea0b241bc80790a8e05ac2db8239035a0b2c2a8428d99ea157c21d828d0e7d180617b8660894b129470c45d7837e175a13ec3a909020064379827c84a307c4128454d9d2a15322fdc51d09b60c3475045c584f6188a0b6c2cb02d908660cd821888a72a1c469845282471b3c091459783221b3a2c2c19b0d9d01ae03581388a770ca4268449585fe04aa0b7c493092a05ba296c84d14f505be197816e81bf29f406f857b07e913be1978184888f14ec091410b8c8a042a0d0c9a109de14b2094c14102520682221c443088e2a422c1c6cd098114ee29d87288b0338b406e86aa8adf136c28e827b1d3d141e749850689b3374453d81f509890aa66de82a888e311c475b41c5838a13622a6c1c51d55147630084d88a0f180475544cd9c66391a25cce31099912de7188e4684af095c25c41d183a212da005c00b096d140e12b84b689bb3bac26e42c59dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb437186cd05ba1b943128a871482291c2f98a7707222a1420786710d4e189c314823f024e38b4355856905f2047430f80fd0d7204a41d08283085a02042df82c5027219d431f8575043614ca051c6a914fd027e0338a85007e2a1c69a803714fe29d465386bf043a064c2f98a471482027c2cf8c32813f00cc7478e4d056629fc01b8a87041629dc35f821d0db238447128dbd1976055c1c887290d2a06ec37186cd05ba1b94312812d15021b2c17c81490c4e18a411f81271c5a027c6e9884d0d8615e420484d0813f2a142078dbd0ad21aac1d284810032134c04f80071d3e0b34115816904fa0c4c10380a2815b0acc71286e50ce2027c30d82f90c4e155c31486fe813f0acc71286e50ce215a424a84e7053d019e53f8037007e2a1c4c0857280cb134c18f81250dce1c0438787af085e176414b817b0a120faa027cc3305e2013a02ac95d0e1620b4364403f80662a0439d8a84806700dc53f820b14ee00fc54380330f220a4422985fc80672a142cf8037007e02b4708820b14ee29fc02a8ca91b7a32ec27c8d35037634245438975145e0acc7128e4d1866053c30086cb0b6a1b3416e86e5017630cc05b8037007e02b41058a7714fe01545428065035a0b445438975145e01fc1b38033150a02dc03281a90c1200dc01f8dbd041629fc69a840f0d7e02b47088a7f197618040a785b50d9a29dc02a8ca90d962a1c5178975086e0e5c523849f0f261e5418083b3127629044a1842905f2052431382b31c4a13e40dd82dd0dca393431481d5128a307c68480b309ee187c4db83511d3e1712019c0670be6197c0c9871b0f26087408d8113071a0a640af811102b609d401982070b36035c06d828e80cf2a1405b8065035218241598037007e02b47088e251b7a082c65d8a7f09f234d40dd8c330c02053c2da86cd05ba1b9453b805519521b2c2078a8712ea01fc04f80c106ce151c0d682d1150e28bc08f87930c1e0cbc1c3803b030a06ac0ee8067022e12cc21340c18d7e02ca05dca7b1ba207d4426820f12ba094c33885b1183e0f1c0c38569053e3a7c4db82010f26115a059c0ad1c222a1c4ba8a2f14fe393410e84e9072e1e543228a4714820c0427b820f089226dc6e9893b12863a7c338842905f215a414f80bf01661b9a05bca850b3e29fc35f8037007e02b47088dbd041632ec53f8037007e13e469a81bb186618042da86cd05ba29dc02a8ca90d962a1c0698e8d1a1225d4517830d056639343548c1f08ea061c24a8e9f016e1bf43c9804b13520ed205bca8712ea15cc10e85df136e0e5a056ca8714fe138445f86ea80ab2a1c38389e3042a1afc02a4065806e00fc5438a7f041629dc53a870713c6085435f8055950e25d4517821d09d20e5c3ca864509ee20442d7403f94fe1b045428055007e06b4305871f04d9015614a8a84807f082c53b803714ea090c2f283af150a182c39d835313c61c1c1cd8811007e1c7453f403f852a2a1201bc03f041632ec5418037088e29fc7508253183e086405d8a7f0d822a142cf8dbd006e374401f8a7b03ea3a845418a8500aa29fc42686b71c2239341598e250b0a082c65d844703a234d40dd84c50dca094c60f82190b6a1b34338829f0ad2342453b8c33016e36f401b8dd1007e29ec0fa8ea115062a1402a8a7f109a1adc7088585041632ec22381d11a6a06ec2628253183e08642da80ad05a229dc032811d1896312430f84a1027e160c1158169027502de6548597016d02ee3608a8500aa29fc53d884d0d6e38442c281d103ea37441598e251b7a393469a81bb098a1b9428586290c4e130437186cc816f0f1c0c340ad807e2a0c5428055006e29ec2c2820b1976111c0e881f51ba23a846de8a7714ea329c1c8848f0b2e09240de84c500cb0e4453f8a7b109a07d46e882b31c4a36f472686b70d82384469a86e50d9a19c414f82f90ad100fe542862b150500de5418a8500aa3a8403f8dbd1c9a29fc1058cbb14ee0db4016820515023a34619814f059e02b41e18ca90d96342401b81f5109a094c35b8c1f1c220f1c01f86c11a6900fe1058cbb029e1a5430085b5037a34241598e250d9a061c16e830f092a1b9414f820909421ab201bcdbd041632ec54182051866053c34a860114fe0b3c2da81bd078632a43658a8500fe0db405681ad00aa00b45408a2f0ab60d2c2f68e4d14ee00fc05b80bb0182047c37e897f0f261904109804b070e127c70885cf08d201942448631065e00dc1d1815102f21464103841f04e209cc2cd4065950225fc6e98a83150a156c1a58ea1032a0efc03281ef09f61824301849d0e620d6c69a83b105f2037201fcdd31b7a082c65d8a83040a30cc0a786950c0229fc16785b5037a34241e18ca90d962a1403f836d015a00b47468a810ab601542f68ea1056638947268a77007e2a0c53f8a85005a2a0402a897d0ae500fe13288bf0b4a173c10e8e1108d2046c2ea863102f205fc1df85b901aa127408986090c06150c372833b048a020c09c81df183e068c1d8803e84cb36f41058cbb15060814619814f0d2a180453f82cf0b6a06f468483c319521b2c542807f06da02b40168a8100aa3a847268a7704ca18bc3ca8d350602128c36684491c220b7406e8945030e307c1e343c3950629fc35f8a8500aa01fc2f6802d06960db416780ad07862a0451789e30e0e) (ReplayFast.packedGroup 6 0x189c15986e50dd904e653f81bf059a08d409c86c514fd04e636082b881d3037454340b9817229ec53e8a8701b902e654380e912ea004c0078a830c6202e42cc40e9950e29f453f88bf145a047c0748386817306fc11a80b914fe04e428882cd0d8a0ae209cc0b9037e08d453f82cd0272147c36282b882732a1c2ad8a8312ea2c0453e81bf14fe22fc516811f079604e425e40b994fa047c3e680b90d7902564f18607012902b633f80ac827329fc074ca7d063a03a4251405f8eee0f4202cc05f00b2097a097c0070abd04b62098618825315242fa8112806f03ec53b8cbb072200da088c57914fd042e4a2844e82031aac2e940ef94fe0c0c1f880ec81cb001c11a858e81bb29fc42686b681b7180c1ee40d98456135206bc2350ca5034e38b85d308d502ae67a872d018e053c2da8cbb14ee29d465383910d9602aa035cca900d629d2062c09105be172412e40b18d4e1aac05840b79c5a106c05b40b5808617741b940b18162163405a40c186ea0a8c35340bf8b22132a05ec5910d5501b665d806d14ed00fe313803e816b189431484d70d0213fc05a40b784f202da05dc5d10ba502de0ed812a816b010c1fc812a807f15a4712803e816736f420c408183aa020202aca7d1c221aac0e9403f80aa034401f4009949227dc00440ad94f6257453b86d30ae5028e47d8e24810f383c353808714f9027e7078a7d08da133431481e10c7606ba043c4af0d5612e430a837f0a1902062a6868909b60dcc13c812b016a076a036ca75194e06ca035c65b0aaa196c1498537025d019e1dd84de80cb10cc114403f9c4a383c53e83e9096e15441c4401780860dcc1868ea10ab1001e0038a7f0d81001e0038a7d14fe005c54388bf007e2a0410b806510a2214c322830880cb001c53e801714fe2a1c45f893d089100fe542800714fa29fc00b8a87117e00fc01680c50f261b6201fca7f000e29f449e8017150e22fc53d884d0891005e53f800700ca005c542803f0c1629d436284ea802f2a140328243000e29fc30580170c16001c53e8065048629fc49e884d099e117453a856d1506121c0be8704802f29ec00b860b14fa2a0440d8a3d0bca15b453a81ad09d6050c064816f00ce0c1200bca8309da121c0be801702fe0eec2de847680cf10dc28d4065950a182c033820b000e29f40d285e5048611ec3058a7f054a29dc0328a7b005a085435d84a280cf130c53a406594fe213435b40559c1e05242b48e0f14fa0fa425b8581061500fe0728a80806f1b2c149400b9502151c0b5806d0631001e3088a7f000e002c0fe8a850486001c01b800b14fe00fc18b8a80807f1afc085400b950a3a845418d3514fe001c01b88cb1b7a39341058cbb14ee015416881ad05a61b1435f8c1f09d6066c10c800b0c16182430181bb00ca09ec239854702aa0a8422486b71286384403381f50102374426280870c8a08cc68486e3048220ac17886cd1d1e059c137823b18661304338889d06c21a8c2b4865b00d600fa043c20b14ee001c01b8a7f150601540d68d350d8a13ac03284730a8e0a8403382d10c1618243018155119611242bc80811b7a32ec1698c1f001606ec0fa8dd1098a199c0f286b71c22250c49d827b0432066c35d86bf1d42393433e8e8f02ce021c625861f0bd603bc127819c810f167c619811d1a121b8c0d186cd030e1b1a040ca7f150611cc36282d308760e4c1c0808707a604d4227406794fe015436284eb00ca00b453d4065806e001c3058a7f0d761afc4658a810cfa12443228193120214e202acea1150634d453f8007006e36f4726820b197629dc53a8ca70722055c39486f50d2a06ec16986bf183e064412486cd05ba01540328a811d1e09ec03381f50d6a3844040800714fe00dc53a805515061afc032802d150102066e884c10ce21a8c17c856880cf001c01b8a7500aa2a0c53f86bf00ca2a040168a7a80cb29fc35d88cb145e1c1c4f184910cfa17e4246864508e6177c40881010341015601b8007041629dc39d8a7f0d7629d435f88cb150228bc38389e30922089c18a87930e1210f4524805514f621341108667127621a40f28203049901563c9872305c60544276404f8ae629fa01fc219197629dc08e81a2806f0a54542403394fe2554426893d116e1002003c0a9006600dc03f8a7f041629dc01f8a87150a001c2e6863914ea06b4027811f07fd013e53f800714f6082c53b803713e6199c05e8456800f2a1401f8a8700662a0401b807f041629dc1b385bd000e047c10a83fe800f2a140198a8106ce01fc04f804f150a00cc540809f035229fc033820b14ee01fc1b385bd007e2a1c69a8037000e015401f8a8714fe234c2b9405580ca374c42689f30cce173422486bf109a015408a40659b7a082c65d814f0d2a06ec39686e30d9a0b7453f80370db2384465486cb150a00cc7478a8100fe393453b806505f20f6c0568e9f02aa0ffa032ce250566393434a81bb0e5a1b8c36682dd0dca189436586710c36189c314823f024e38b46848a7f0ad21064355848101b20f942ce83510d52307a003ca850c1200cc540840f150e3a3c01b8dbd1c9a29fc1058a77025a1afc10e81930db2291c5208e110102134c0038771017e048403240818146307c0408dd3109a27cc33386c3089220b422f885f0ce502061598e25041632ec0a786950376)) (q (ReplayFast.packedGroup 6 0x206c0bb806900420e741a08357073216ec03d4075886207cc128866b0536024c0788a81026a069a037c0470dde36f4321800719ea1a5c0de822b018629dc29e839114ea06b42ab830b19520f6c66780730976046433b84c7150204c40e582fd00dd01ce7078e4d05ee001c67a81210cf203dc5408e8f053600b405482b10a8e34d41ef86cd02463a7c16e84fd07d21bb2038c93d14fd01be5408819021a105a023c55f045605b453e8007011e030c53b839114ea088c6688ccf0d5e0b6c5408047150a2a1c53f88cb02fe05a2035c52f00ee0fba034c1df018629dc1c88a7501b606b40038ccf098e07240be4047950a29fc53e8047018629dc1c88a7502da001c16d8a8104123a342f68d091d3e04f2023ca7d00d20d540618a77072229d41ed838f040e05b4543808f000e0b6c540897502a202441658ccf00de030c53b839114ea29f406d83db071e081c0a8822319a2333c3578071018629dc1c88a7500d236f453e85c301b60f6c1c782070d0a38940b6808f000e0b6c54082091d1a05443218cf503060244708822319a2333c357853d0aae0f8c023829d020629ec6e881f5109a27cc203812103be01d42288c330d8234d42da86cd0ac6393412984c10dca307c313862500d618a42b486ab0ba6141c0e2407187ee037c304831314fa030c53b839114ea0f6c1c7820702da001c16d8a8104123a340a88cd1199e1abc04e8e9f1a1204f2037c25f026205740e4806f0b86030c53b839114ea036c00380910596088c6688ccf0d5e112c2bd86090d820342037c3f50536105c4e3859d06460cbc129831080d3030c53b839114ea29f406d83db071e081c0a88091000e0b2c6688ccf0d5e039412e83f304b201a422581cb00de1824323406f818629dc1c88a75035a01bc0d680110a0a1b42037c5050daa01bc03883ca808f01cc02381de82db030c53b839114ea2a140bf860b0a0a19920a8ca7d075e29f40b68a7d011e05440618a7707222a140838a75000e08ac16d8e8d04120ef474f8d09027905b61408cd1199e030c53b86af14fa0e4453a8a8501220eb40b7822b0122001c16583c101ca09741978505089608ac06d816d0c12191a0b7ca7f0b121aa20a8cccf018629dc66886af072229d41118a85020e0ce411583ad02a20cbc0b4ca8704560b2c2f7869301b60244003850502da05bc22582d3038d041e048800714ea0b2c54083330b96035c08381b0827b36f43218cf50d2e060c2da81bd07220bdc7088a7d195204f4282409d868629f40d6844b089a0b2c3238a7f0bce109404e8168811f29f42af8007018629dc1c88a750596023c226844b04562a140d6833702ed023e0618a7714fa0e4453a855f059602440bf81870abe030c53b8a7d011e2a141c88a7515060ef401d8280830f03b4169417f8d8a29fa047ca7d0abe001c0618a77072229d41658ccf04560cdc0bf8021011e131c2e481c9038605f4542417f8abe08ac00380c314ee0e4453a82cb14fa0cdc1118cd1199e1abc54281ad14fe05fc2bd8609015505fe0618a7719a2333c357839114ea29f42af822b05962a1453f8a83077a036c0d681df0122088c055860908860fd4191855f065e024400382cb0dee0b4c1608589038e044c12f8269066905f604880c314ee0e4453a82cb071e05dc169808c82ef0e4453a82cb19a2333c357835b0de6182416181768187030c542417b91962a1a0bcc2cd05de050a0b7c60905f62a420b4c6c50d820aea09ecdbd1a6a1b340918e4d0279053629d8a7c827b0b7409d40c38abe29fc06182cd0d8a0362081c4550bc103ae67a814c811b112c046813d01d5034617d822b0de605da00ac00d002a1b52067ca750c7a11f429140b7867a2a0c74f830d0d4502ae36286c10571010e2af8263150a167c53d8a850086121c11c81690c16037428b8a7c8087157c11c8a850c16059c53f8a850c16157c11c82cd00861b0436282b88087157c0038cf518661cb4063814f0b6a29ec5418a7713e6199c65d80cf150a05a40818e25061a3a7c0e8860b1c9a06b40df81c1026629d465380ab03d20d8c1c886cb0cae342415386b305ee193c241837714fa383c746830b0dca11fc1f486250c52135c3408043094a02da067ca8314f629fc06880cf02de29dc4f981fa82df157c11c8a850c16059e1668515056d040e541810314f629fc0b782cd0472182c0b3416f94ee063c2b9416994fe1b0411c8a850c1605a40df81c1065a118a0b4c55f14fe0b3411c8a850c161b1415c4167836e10342d1415f9d4215d439e835c829b1aac0a680b280d732ec65486cb029e29dc67a82f700d5056e17a87ed04210556278857102321c3c39c412594fa049406a890b01ee102c1aa870c82a32a1c0f185ee825b1afc30940e985ee33d469a859f0d9a30cc096837481732a1c08f82cd14fe1b1436085730d7e1aec06c8a7701d205441c880b9027e2a0a0a8ca75077a083c54140e981d23a820a1c6c50d82095209fca7f041e15ca09cc37b0c4503a653f8a87023e1c2c4088114817334d40038cf5077a329c0ab80c70e221b342cf8c3301f60f3c17b8d090a4e196c1708a7f150e047c10e81390c12180c72680e91c2202e404882cd01ae3a3411a867f022a1b14354857904aa0364078803105ca32ec22d8687027e04dc120813a826f129c09b8604827f07d4353413b9c4a) (ReplayFast.packedGroup 6 0x64603382c4831f019c25c418d80ce0a7a07ec06701f9061e03384b482fb019c1d540cd80ce0332061c067018502b603380ac8157019c05540a980ce02a20bdc0670bdd0276033809c82ef019c270417380ce092a0b7c0670c65016e033805a812f019c04b416d80ce18320b5c06709d105a603385a682cf019c12d416380ce0c74543415f80ce16a2047c067011d0226033808882bb019c0bd407b80ce01ea03ac06700e901ce033807280e3019c038415b80ce18b20abc067072d0556033838681770df405d86611c1e197201dc03b0abd04ae257812a823302441d283a90902006408c40bb8cc602ea0a8c37d00a101de6e88a7b1b7a07d42b480f080cf2a1453f855f02a20b3436282390c160ae40e0807700ce0cb203bc60b0472157c16682b9038206fc03b415194fe1b02023c051002f141c2fd8017008d04f61a6858d14f900de01b8a74806b11cc2f68034816b3a3c54085070ade02d402340159c4a00842b48e2d0cba0054093844106f9008667a8293004104de0a484fc824b37a442d8124826b0aac32a84fc81a7389453d84f30d2238b40694133809a29d2086ce8d0c5206d474f8a8315023a34186810c825f18a40f0812e817738b405d40f1867a03c2097ce8f15022a0c750827b021904ae7088a7d056613f2094cd090715048e16680d68243251c4a2809482330c4c06282d6821b135c3508046821312fc15f40b18d4e02c435140dd874a09f2068c235000e0372023c04701a21372046c08d14e1041e09b855e820b001c09440958a2629c2035c09500d62a1a07eca7f0d6e2a1a07cc5e30be103de0af8a8081af001c06b40f18afa189a075c0070909022e003808a81cf001c26340e5800e118206fc5b5079e1c4a06ec2cb0a3900de6538036808f011c0954007800e157a023c2ff008e0fe2058c0470161034602384fe819b0e0c54340c3831e2a1a056c247150d02ae2ff8a86815303e4543409d831a2a1a02dc05b150d025e1128a86812b1a34543408f84422a1a044c97d150d01ee46a8a8680ef011c2314075917e2a1a039c975150d01c64bf8a8680df066c38880c7025e33d201ac55b06960cc401a40658abe001c54082370a1d011e0238a8480a7312c62480fd0dba0552023c55f14fe1b14037860b04da014c5418065026606b453a81b70c1629dc0ad80670b7a0ee453f81c114fa120c023406f80ca06fc0e0849308561654196832f14fa022411740678192019a032c2390c1629fc16680aa80a7182c243823100a6145c53e405380a6019453f884d14f5014e032831b0c16014c3248a7480a7014c037806514fe21444298225022a18ac073831c80a701bc03285b70ab608e430581f7077216dc18d8a7f090e014c258854b0abe001c166823c80df01943058a81063616dc2ad823905d6175c082406994fe24fc22440658d6e29fa026ca7b0d3e02b2023ca81117e24f433c8094808b0b342384043845a058a019ca7514ee0e446538157091e32ec14986a5032100862b480ea802b33d41464013845618240b3400b8abe2a1400380c314ee0e4400580210592010c3058a75035a004c00a872080432a1c0058a7b008e0372005c22b001629fc30580c314ee0e4453a81ad059602aa005c045018629dc1c88a75035a001c1658a7f0016030c53b839114ea011c010804514fe2a1c0d68007059614f45168365072e2a0c233855b127a17fc40d803308de151c4c283070d1500ce0bf80c314ee0e440238021008a333c53a8a7f00ca180c3048007150e06b4516839708ce0d94541855b0bfe0b2c1d5893d00d20bf40e5826104b2025c1ad866d12fa1adc42980e103d60f9c019846880172a040b5857f00de0d54287804d001501be02380c314ee0e4453a853d1b7a041c54380210c86001c67a81830d2e155c65483db072a0e5c3e68d3503761adc49e8a870616214442980ff1a121c4408481f3023238940394069950e0c6c35b406594ea06b40328a75035a15fc054817301921482032ca8107561f340668172808b29fc02385a1018622fc45b8437150e179453b8391150e153c53a83a70bd216cc0224021818629dc1c88a7500422a1c11c860b14fe06b416580aa808b334466786af072229d41118103071e0f6c179835900ca1bca010c0c314ee0e4453a81ad000e011c165838f07b608ac0348355145a011454080210afe143c0054069808e01a418d8a7f0d6d01a61158643000e33d40c187111a12030c53b839114ea06b402382cb0a7a155c377807100d21b1453f406980ea01a40f88a4b00de036c19b844b02ed01be1c88a7505d20e0c40a8a8106d61672034c0c314ee0e4453a81ad059601dc712822b000e030c53b839114ea0b2c1118cd1199e1abc305860900d201ba03bc2b5015101d60618a77008e01c41c88a75035a0b2c03a8a4b150600cc15a850480eb334466780c314ee011c038822b0c86001c67a81830e2234242f9839114ea06b416582230d5e155c1c783db1c4a01d430586030c1201bc083833705b6081c1ad810306b20f341e481eb008a04c40e5833f073a0bf41f6836880eb030c53b839114ea06b416582b514fe1b02005c38d001501a619b857a8067030c53b8557008e14f40f886ef072229d416586030c1229fc03a80470066180c2ad86ef0456030c53b839114ea06b400382cb19a2333c0488107066e))) (q (q (ReplayFast.packedGroup 6 0x3a3c11582cd1a6a053c2da86cd0ce21a9c09a8025010a39341c2812903ce15a42e385450d5609642dc813d08e6125c3148eb1035500962af86c11a6a001c67a859f18661cb406385b50d9a19c43538cbb15023a3c005838d0b72151c65380370d9615a4355813d036a393431480b50cba0dbc1be40058abe08ac16681430abe00f418d81530d82167c0018a8101160bbc0028029004a045c030832500c6214402085730a8e047c2dc811309320192002c55f0d820bbc53b82e505ea0c6c0a9805d0b3e000c540808b14f600b406a834f000a157c36082ef14ee0b9417a803d0636054c02e8a7b00a6000c540808b005a08ac0078011019607040c28637022e180c19f80790732214422a81030d7614a42a0805f03d90016023802b022e0184002833f00c60e64428814708aa15cc0a287230db61a72023c55f00062a041a782ef05ca0c6c53d8053008e0c6c15782ad05a9011e023839908aa18d42a080f5071a16e202ac55f01960612027c5d9087101261ce8a90807b157c18d815314f6000c540808b01aa015417782e500b200f401580290092013a02cc55f06361b040038cf50b3e30cc39680c700062a0453d808b01aa007c7478dd3059a34d408b8531067e19a41cc84550c6a39343628541183e03641ef806f043204a474f86cd01be14d40438dbd0ad101562af822b059a050a029c60905e60662027c04f0d8a011a027c003150229ec18d839908b2115431a85410d8a03d433740478abe1b0453d83451c9a001c67a859f18661cb4063848f0b6a34d406f8cbb00062a0400f8e0f1d1e374c02380a5095210541fe8e251c72342409486e501d218941f48629016a049c05e8e2c808f044c428811f0ae5007e2af86c1011629ec18d800704560b34048833700fe035c38a8385050a2a14307840f0196061412a8207022e0bcc19f832903ce0e641b485010205000e6de855f10a621443608a850b3e30cc18d800719ea0b3469a8003003e04a40a7817f01b1007e2af801f1c220164226844b1ba61b0469a800719ea2a142cf8c330e5a031c38886cd0ce2140c0dd84351c9a0b3411583370566342405580551d1a0bdc2b4808f01ce030409b80db195218940bf82d3009e278c06c8255183e01c437d8a7701f21bcc02380b706be0df4058867b1d420dc4033809d00a61962047c55f0d82001c67a8a850b3e30cc39680c70a0634d40dd87110d9a10d405580551ba629d465380e7012e013a001c55f0d82001c67a8a850b3e30cc39680c70a0634d40dd831b015601547468b4f10a2214c6e9822b059a29f47078163019a056c38886cd086a023c47d80a301fe055407082e710ba278c0258a75195215d4726816501f604a46f48002803f157c02c844d08961b04166800704560cdc5428a7b015601540d1815b07ce007c0bd825901d605fc0278a8302620954038834b00961bcc13384f507b1039e2af85691a6a001c67a8a850b3e30cc39680c70e221b343388e4d05663424746822b059a002c70880c1026e18940bf82d301b2095465d80f908b60df402340bb8abe3a3431282cd000e08ac19b8627017501662af86c100fe0acc05580f10abe1b0403f8a8514f602ac02a822b059a056c40d801f02fe05b4169804f04aa2a0c018809700e2039c53a809900b103c62af8e111c9a001c67a8a850b3e30cc39680c700aa3a346e982f704560b340058d3502fe0b4c06c825501da32ec0a780f901be16d40948d090d9a03a429a8569026e02dc312804706fa19ec22d806d1952076402c40db8abe1b0400380ab00aa3a345428e4d1c4a0acc67a859f18661cb406385031a6a06ec38886cd086a1b943128dd3059a08ac19b8d0901b603c42af8a8504560b34177814281e332ec0a780e90252189c2b480bb8c52043400b80dd020101662c481a4803f157c6e986c11a6a001c67a8a850b3e30cc39680c70e221b343388503037610d40d18e4d01560154746822b059a03c405d801b003e008c143817500b2059425382610a5629d401b813101f2278c2b480f7031d03c60ad815700e215ca05dc55f1c4a374c3608d35000e33d4542859f18661cb406387110d9a19c428181bb086a068c72682b301560154746800b007e1324312817305de32ec0a781290ad203c4314801701760dbc3658ca9012e15ca0b9c55f150a08ac1668142807f08ac240801901f209da001c5690ce21a9c09a8625007e18a40c786ab0006064a07fc0710ae5023e0be80ff02ad01562af822b059a001c24d808f0b71011e70886ab00aa011a07cc55f059a001c115833705e60b9408c85c90bb5039e2af8a81000e08ac166831501f205cc1db813101c2039c12f858b0626099c328412f9d4204bc31484a70335023e2af82cd000e12c42568258807b157c53a803d069d00ce2af8e4d0d8234d46de8007012233d41668a811d1e035c16d8393006629ec26082a9026e023c09e86250ba618a40ca41ab9c9a3a7c0cd41a99d3e064a0d3c55f14fa0b3404880d70b96251c4a2821f07c20c9c19741a58c6216e20d1c5ed05b22a0a0d0c22b0b5506763478687018204f2095c33d0255019e03381f88277019c09d406b80ce01aa05bc067016d02e603380b8827f019c09f8a86813f019c04f413980ce04e2043c067010d00260338009150d066e03386148213019c084419580ce08fa0c9c067058d) (ReplayFast.packedGroup 6 0x3934088807f0566024402280170c06047c0078123022a1754009855f02f600540564013832e004c22a855b0916058427240178abe1b0469a800719ea2a142cf8c330e5a031c38886cd05ee342412b81b9059a03640a7812905c201fc08980951b7a329c49e814d01cd005614d80a8801b0eb419184e28013157c36080030012003400382f719ea342412b8a850b3e30cc39680c70e2234d436681b9022208ac166809104ba0d54039816f070a0acc7268449002a032c12a80d905ea053c09482e1002625743338303012a29d4176813e802b157c3608009001a2a142cf8c330456001c67a8d35002a04a40bc814e802b157c00186c10b3e11247268e9f000e0bdc67a8d0904ae30cc39680c70e2234d436681b904560b34048825d06aa05ac039816f070a0acc170801302f2157c36082cd0456050c17a830d00fe00542af8d35000e33d42cf8c330e5a031c38886cd05ee342412b81b905c208ac04882cd070a3a3405c815901a2374c01f806d0a6a073c0c7401582260004071820d0ae5004e7128dd30a6a02fc086893d0c4e38441ba400d8abe001c166822b00e61964048825d06aa097c09883851352012a004c55f0d82001c11582cd04be01fc684800319ea34d45418ea10342029c65d8c330306104c38881290d9a00340048a8508921b14009855f04562a0c362855b00fe0db41a58007059a024412e835504be04c41c2800305360f141eb83150aee026407785b90c6200ec29240138026157c360822b000e0244166838504be04c403f8a8306da156c00a80990b7218c44f1812114e900563108e1104aa0b940298e4d1d4206142af86c11a6a001c67a8183079e0b8411582cd01220e1474680c50016042c4a28121020e36f4653830f08b604e2009c5d50c62015c0cf811280132a142af86c1000e33d469a822b014e30cc0d08cbb082604a40c187110d9a374429a8a7b0cce25741668659079e0b840018111066e031406e809104ba0d541c28e8d04be34240058e4d08920c0c362814303fe00c407682f505ca0bcc083801303ae329c22d86b10212063c7088009030e240c480806911be1b5c20285f70dbe043a009c55f0d823744115800701220b341c28ca91b7a24f4073400d80e202242b940038abe1b040018075150a29f40ae8e4d1c2201ec0b482cd002e036406580150abe1b0400382cd0d36180c06c80cb002606dc1778cf50b3e30cc39680c70a061c4469a86cd037201fc1598e251b7a213418082dd14f6374c08f86e50ce20cbc1a28349084600343538627021a06042f686310542192c03e827e802f157c360800719ea000c03a8a850b3e30cc39680c70a061c4469a86cd0372342453e815d00fe0acc7268e111c4a08ac1668cbb029e04a417086e5109a29ec6e980e91b7a15a400285cb02e2006402d81850e0500562af807514fa01fc542800704560b340b8852c800b157c313862903aa0b34003822b066e2a0474680bb002e02842e485d302321aaa001ca850abe001453e80030d82001c67a8d350b3e30cc39680c7109a29ec6e985650ab6053c5418e9f0b6a037c3668129002a14d45408e8d061a05b40ad817710a62144070885d1b7a37a42b48e4d031d00562af86c1003e0b94045800719ea167c619872d018e213469a800314f615940a780df0b6a156c74f8cbb0ac2154c6e980051c1e29f40058d09025203a409a8dbd169e008c3018e4d002a157c3658ca701ca050408e82d3183d00561b780250abe001c67a8d35025234247078a7d04560b34005836f004204f431481d5032600540284025816629d409e80e50c52176c0ea81510325008e2af86c1000a167c619884d14f6374c00185651976053c2ad8e9f1a12001c67a8d3502521cb406385b51c1e03a453e80df026a36f40bf8b4f01160bdc11580cf08ba329c03686cb0cf639342af80071a6a383c0058021027a29f411582cd0c52027c0ea8193002b0df40928014803f157c11582cd028500160028a848033157c06480cb04560b340038170800b34242af86c1000e33d42cf8c330e5a031c281800305ee34d432686cd0372213453d8dd3086a15942ad85530ac22a0c6de800d1c9a0012006c55f059a001c1158337012237a424080190232217442d868306260d543708260800b157c3608d35000e0bdc67a859f1866053c293865b0ad21cb4063864d0d9a14d474f8a8319760b3411583370122002c19e812b000a172c237840f05ae329c0368141088a19ec1be8663027a18a40ea81a9024e062c1698c1e800b2a04746830d031e02c40b68e10800721342af86c1000e33d411582cd1a6a29ec6e9800315023a3c045801f000a006c01186f10a621a0c1aa8a850b3e30cc39680c702ea1c440a786cd01be04a429a847910b636f46f48569001a3a7c7268086801b006c01a4005950a157c0018a81003e29f40458a7b0636001c11582cd127a001414585d90b820e140218093010a013c08b805502260e341a2802f001a10fc205829b07f60c82006c0af013616e2002c55f0d8229ec02980031502007c7078a7d01160c6c11582cd000a0094006800f0022032c0c2837904aa045c30182e5073e0122012c55f0d822a04045800719ea167c619872d018e140c69a8a7b1b7a06ec24e80d51ba608ac166802505de050a012c55f0d82014c0038cf50b3e30cc39680c71502)) (q (ReplayFast.packedGroup 5 0x38440a486271c9a00241598e2505ee342412b81b905c21b94115825505e60b940b4807f066e043400286310ad20af46e8867b0726156c23486f9065616e2004c55f0566000403a8e1102ba38943608d35000e33d4542859f18661cb406387110d9a0bdc684825703720b3406c814f02520b843728cbb0456095417a800b0236057c7268009001a36f40a480050ad20af46e9836f0d3e1ba2006c55f00021b04166800700ea2a1406c822b04aa0bd41598e1102ba389469a8cf50b3e30cc39680c70e221b3417b8d0904ae06e40a7812905c21b9472680091d1a157c36080111c9a01fc02282b31c4a1b9411582cd04aa03e417982e501b2167c619800d0abe3a84541860301220b3400d801d00aa00e423f825302760234302400d81063a840038d35183e36f41878149031a189c15e8421025d00262af8075150a1b040e0800719ea34d42cf8c33029e04a439680c70e221b34708815d1c4a01ec684809105ee08ac16685cb08de15fc02d806d1b7a1a0c33d830f00aa0af42ae80b300ee013406981cd02963a84040400180022a0400181110892157c003822b0e2a0b3404880d70b9624f44a281a7029a0a0406583d48003157c003822b059a00042f985ed15062a14039865904d6050a000c55f00fe024400182cd00120a1c542811108920004006895906061b1401880ed0626081c00780270172044c1408323127a0fda006c55f0002000c3608a850b3e00242248e4d000e0bdc67a8d0904ae34d4619872d018e1c4436681b902220a1c01f809104560b340068a7b1ba213644ae81790606053c3628dbd025200c42b48313127a157c71282b31c221304372814d000900362af8e250d82001c17b8cf51a12095c69a8a850b3e30cc39680c70e221b340dc807f056602441c98dbd024602e449e894505ba374c7088c1f0ce21a9c37280050c4e15a40868129077a1a62000c6c50abe000c004811101220b34009855f0d8234d40038cf5150a167c619872d018e1c4436682f71a12095c0dc82cd01b2053c09482e119760024115825504d20bd400184491c9a0444144828700fe0acc048800b12ba199c05c85cd060600c41898207002a00041d68189001a15cc061841e802b16f40898637012a180c6de8a75194e24f422d8e11029a0af40a481371d1a067405d812f05da04b2009c00f0d5200c2007c55f14f62a14360822b059a095413482670006044414282870626081c19f841d0b9a0c0c35f8167001e0eb41a3806b02de107a007c55f0d822a142cf86bf14f60cfc6e98d35000e33d4619872d018e1c4436682f71a12095c0dc82cd01b2053c09482e10456095417980030892) (ReplayFast.packedGroup 4 0x53f800114fa000c07e40018abe1b04166800114ee2a1436280d880031b142af86c1000e0bdc67a8d0904ae34d40008075150a167c619872d018e1c4436681b91c220574712816900fe0acc11582cd04aa036417282f31976053c09482e10dca00240028a831d4217b4006855f00021b04166800700ea2a1406c8009000a2a0c0078ea1056638440ae8e251a6a33d42cf8c330e5a031c38886cd05ee342412b81b9029e04a417086e50456095407c807f1b7a0c3c726818d0ad237440b8800a801f157c3608d35000e33d403a8a850b3e30cc39680c70e221b3417b8d0904ae06e40a7812905c238440b4807f0566024411582cd1502172c38a8105034e00cc079400d94f6374c2ea817108d203a472682671d1a189c31480c5036a18140c840058abe000403d8075150a1b04166800701b208ac12a82f50012003472682b31c2205747128d3519ea167c619872d018e1c4436682f71a12095c0dc814f02520b843728cbb000a157c000807b150a1b0416680d90456095417a8009001a2a046de800a800b374c07480051b7a15a2006c55f00fe001c048822b059a11bc0b881328017157c360800100ea2a1405c815d000e33d469a859f18660b3406c814f02521cb406387110d9a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000020000040000088000000000000000480100008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000020000040000088000000000000000480100008a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000020000040000088000000000000000480100008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 76, 87, 90, 155, 159, 182, 205, 234, 250] 0x4000400000020000040000088000000000000000480100008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
