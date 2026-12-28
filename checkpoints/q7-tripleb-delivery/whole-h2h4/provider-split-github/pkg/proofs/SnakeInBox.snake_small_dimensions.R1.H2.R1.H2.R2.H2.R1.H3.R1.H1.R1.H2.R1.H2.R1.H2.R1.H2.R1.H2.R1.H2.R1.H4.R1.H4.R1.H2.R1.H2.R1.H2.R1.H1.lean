import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x101177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1822844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2c45788f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb8d6a236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc5a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1da2c45682d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd0d9a244)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a453889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdf5b724c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1822c456891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc758723e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdd5b324a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239462865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbbd702de)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de33c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a452889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc658523e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5602c)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744888d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b839) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd95ab248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x1c629451883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc5583b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdfdb824c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668c5)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x1622b448831) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a25449815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122814)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12689c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x101153) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbcd722e2)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xdbdb024a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18628c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x123896)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744d81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1d22c454889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe0dba24c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca31452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f63cc6d8d3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021f43d875) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c69897)) (.fork (leaf 0x1021c428831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x116a2b)) (.fork (leaf 0x19a2344580d) (leaf 0x134838))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360)) (leaf 0x1de37c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x102159) (leaf 0xb956b236)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd8daa248)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1da2b45288d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb155b2b4)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd159b244)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11519b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdf5b736c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc5388f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e821) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12681c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63ac6d8cb)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcb58f240)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbc5712e0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdb5af24a)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea19431845) (leaf 0x123816)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144858))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe05b9370)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235462855)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45588d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x15a29416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227448821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x143856))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xdcdb2362)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x17e2bc5588f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba56d236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18622c41803) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2cc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd259d338)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdfdb836e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc8589310)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758e3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc2f83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10e1a1) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce19431823) (leaf 0x122894)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x72064)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a453889) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdedb624c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x121812)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdbdb035e)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10ea1b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd45a1246)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1141f5)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28445364573873629b443e88768ae329ac42c844110b915be2ae855f862e0c54254455d8586142a2adc2fb060212b22accefb1e1513d627a8d448aaf13d46a1455589ea35022a9c4f51a7d154627a8d3c898f131c62d454f898e31622a6c4c718ad152e2638c548a8f131c62944d389a6313229fc4d3189514f62698c488a73134c623453789a6311226ac4d5185d14ce26a8c2c8a5f1354615452d89aa30a2295c4d5184d149e0058c1e89c313845ea452589c22f4a290c4e117a1147e2708bce85430a845da44d989b22e9228ec4d91745136e26d8b96899b136c5ca44c9970e13242668b788a3713245ba451994ba1d7a28bca610a8d145652e8538853b0a743ae8a6e8a272834287c773125d14364128a6c8a170dd41b145098cca2bb4331450794c6012406445058bbe198a281c6690b921902280c0a9095113fe6ab8d5909fb1dd453644f59a72000469d44f194ce09cc2f486c089df039401680e889d7241c48484aa89d3299432182eb09da012453144e7947625c20bfc17f0c85017653482ed00ba0bd2271ca650c822b9c31f44df975a2ebc048c537012229aa26acc23096e3092269cc410bd6310a267cc31154e30ca265cc5d18be056e0ad860b14c9131e62784bb18a113166088c0f17d62a845f6400b80163004606400b89c6139c2708bd709a22f2426f8bb909b22eac26a84c70996133c26984c500163c247838b3a8017002c5a444c5898a2d5a269c4d316c1133e2678b6e8997132c5bf44c7898e2e3a26ac4d51739139e5ec8be889c7138426882a117fa2ffc5f58bed17b22f945ea8bc7176a2eb454d8bae899313245b184b316c913262648b6689c32f2c25c8bcc89a30a8426f8bb68543138427184d1099a13245c48b8b17062ddc5bc8b7316ce0a845b244e389b62e62270c4d9174d137e26f84db09aa2e6a26fc4d91751136e5c88003172513665cf84b51741135626384d11719131e26584c716f9132e26784cb16d9133e26984cf16bd134e26984d51e0e3c1459c44d580162d1a269c4c516a9134626384cd16f5131e26584c716d5132e26784cb16b9133e26784d11e0a3c0c59b44d180162d12267c4c516a5133626384c916d1131e26584c716b5132e26584cd1e063c0459a44cd80162d0a265c4c516a113262638b590992132c77f8efd1661132e0058b3e899313145a644c7898e13247808eff166513260058b40898f2d3c262ca5f1695002e52d8b3c80130024572800a89870024571800a89830024570800a897f002456f800a897b002456b800a800f0024561800a800b00145468006897700145458006897300145448006800700145438006800300045428002896f00045418002896b000454080028967000453f8002895f298452e8a78895b297c52d8a76895729745308a748953296c52f8a72894b002c52c80088947002c52b80088913002c52a8008890f002c5298008890b292400544839446002a231c8e7001511863c4800688bf1e1c00344578f0a001a226c783000d11063c0800688771dfc00344338efa001a215c77b000d109e3bc800688431ddc003441f8e82000a1fcc73f00050fde39e800287c717fc00343cd8bfa001a1dfc5fb000d0ea62f98006874f17c400343a58bde001a1d1c5ed000d0e862dc8002873f16cc001439d8aba001a1c6c55b000d0e062ac800686ef155c00343738aaa001a1b7c553000d0d762a88006868f153c00343278a9a001a190c54b000d0c7629080028637147c00142f98a3a000a174c51b00050b9e28c800285cb145400142e38a1e001a170c50d000d0b7e285800685a7142400342cd8a0e001a15ac505000d0ace28180068563140400342af89fe001a156c4fd000d0aae26a80028553134c00142a3899e000a150c4cd00050a7e00384cb00090a2e00384c900090a1600384c700090a0e00384c500090a0600384c3000909fe00384c1000909f600184bd000109ee00184bb0001097600184b90001096600184b70001095600184b50001094e00184b30001093e2578008845312ac0044217894a00220fbc4a3001107d6244800883e7121c00441db890a00220ebc4830011072e2318008838b118400441a388be00220cac3a70011064e1d2800882df0e8c0044145873e00220a1c39d0011050615a8004827f0acc002413d8562001209dc2af000904e61568004826f0aac002411385520012088c2850001043e1418000821b0a04000410b84fe0002063c27b001103160a28004817b050c00240b78282001205ac13f000902ce09e8004816304ec00240af82720012056c137000902ae08980008153044400040a7821a0002052c10b0001028e05b8004814302d4002409581660012049c0b1000901e6057800480ef02b4002407581560012039c0a9000901c6053800480df0294002406d80f20002035c077000101a603a800080cf01cc000406580e20002031c06f00090186036800480bf01ac002405d80d20012023c067000900de03280048067018c002403180c20012016c05f000900ae02e8004805300b4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29a417a8a9105e1224e14c833a911f0a645354889930e1f72443ca6f13ea27e45358299078521d61b38acd06c121c64d8878f12e1219e537829908e60f0a432c87f10f629f2431ca6f052a0fc41e340d194c6034454880cc90c3276c4128a6a90bf2844509885994ce081c100423b82b2091c11d45278c1e185425544d7849a08d226ac5e90cb5134e0ac823486970d2c4418a6a89a3188c31284aa899f12cc26b41278c3e18642554125824a049c53244c78156043c25442a194ce178436786c28017133c42c84c709a6136461f84d500162f641508be10a4e13145fa400b8a4e13142688bf91816002c6104859899631a2267cc7d18f6216463584cf18d9216626c8c3b0a7e153c299c4cb18cd136629988590a42302c26c84d117f5216660e852118023022290c4d917ee2f6426dc4c917b9136626482a117c51326290885910be136426d88570991217e26f8bb290b320245e04857970213ec5c148539a56001c696483d9aca00146b3481f94d235cc1638d74873738d41cd8e36903b29a440f881d14de3a844ce8ea2903f299475084491d45207675084451d451b7636e8ecb0f723b2236eca6f0dba29c2292ceeb09863bb2270cef300123bd2268c2a117ce138440484d117890a86292881d09be0a8240ec8091785137e5d684df14c6023c5d741f983f2299a40dca6f075617f240cca710cf2202e30589d490132eec04f8bbc900f303c60885a70b4612ba402cda51b7236ec6d58dad1b3e2b4c6cb461194ce17a439486109007021403d47fd94e227744ef883d0cf11fbe25787ed897212b23f5ca7113e21a544ee47e589ca190a3f1c5df0cc11f7e515898b12e51f764bc8b1912e51f664a889388ea7298c1bf83750ea616621fece8507fa3a1a3ebc8f10fab261c4bb47d18f761eaa188c31114d11eae3d287ab06c51f3e32f83a505c612ba3e6ca6b0f9a2c7c42f47cd90ae29aa3e5c1af14f50e9632d83a50cbd1f26189830909591f1e534844900b91f1653889d5163e2772101c20314cd1f0e4b98b0112f51f063dc8a6e8f7f29c450688fb13a91ef647988f5095518f631e8a648f770df453447b993e629c23dbc39706c91ed65348207041208342568305085229ea0dac1b3036a12a23cfca6905ea017453783cb078604fc3cf47b38b02010406547b193de23ac4ef479f816a12b23cec49906c9044e08984ac8f371dcc43b459b8b36298a3ccca9d03dd1e5e104811d03e11e562c084ad0082034a3c9c1bd02d612641358232885329a4214830705e91e460da807a8f1f1e8c3d484aa8f1b29bc21783b107851e2e1f883f309591e264f787848f0f29ac42e8b0f10bd1e1642c8a6a8f07249c537462b94da21dc315886c815b07e40ff80ad0f03082c256477f930e2644537829905d91df674289431d0d1dee0f58a9703dd11162228a688ef329bc1f9811f07911dde2d485ab14f91dd629485948c1720fc305475f928e29f201ac03514d11b767648ecb0dba27dc535475d9122222c257465188e60cea1b9c945129629f2190ca6306e6194419083270b251d6e32989d48eb321c4536475791fe23f425547538a6229aa3a8cc9719591d36671820f19c90e7e4308a6a85cb0b941cf84aa8e9721dc578887486e7298c1c083730b251d1e2018a7a8e8709b407647418c1a1cfe2e285ba8e7b1794497473b9d6a12fc75b47398bbe12ba325c70d0e42192c39acabf04691cce13580ec8c570d74315472f9d0a3a1c4a88953095d1c0e5368773141a1c0a392c73301cd1c7e54f80e68e3b276458489de8e370d9456a83608e2b18244bb47139b9e378a388ce43097a3912387ced50e1d1b263648a668d971b2c76f470f8d963b72385c6030bca170a383c237157a08ca382c613147a25e236bca0d0dad1a4e3498a668e07194c436468994361a2237ec6050e4a1bee33586628df318244d886f192ee2cbc4ba46ed8cd619bc53e46e19d0a0fd474346dd9d9211d476546d98ffe2bb43fe46d78ee621b2365ced909823b6a35ac5e9125d1ab641c84ea8d571aa435384aa8d3b16e44ea4693941e1a262f486be8ca720e432946839462293a33cc6a50d4612aa332ca3f11f625ea18dc31b0955196647d85128caf18244be4653906e12aa328ca670d922c1c360464d8cb62bf432e464b8e4217c231cca650c762bf431c46499406282453e462f878e2b241e4462d94da21d4590886e8c57118425745af8b5e29aa314c5b90a25189e41f86a50ac6148a308ca670d42283c35f460b907a12aa2ffc4991352174624f8a7111f625e22a2c6a114e1122e260848a824f049c2e88a6e813f027c533854514d90ed6136823c857b0ed42898a70856f0af415b84a88bfb29bc1e183cb016a0fc425645fb90da10ac43945f994ce284435f45c3896e1a642e185ba8bef299c09482028beb1a0c34485ac8be712dc2e1860f0b7517c60d8823c8bdf21d458988728bdb29b4506882510d9175630185888ba71c4c38d8a7c8b9b27d44fc833a8b8329c44ee8b2313b116e64818905095516de3d589a70fe916d6536831910da16ce5068a708b33166453145b191aa236c53e45ad90fa16b22d7c57110ba16b644084ae8b3b16745314591813a07e22c4c5e5120a16ea2c1c66515f6197a2c0c0ef01e212b22bfca0d14d915ee4118827095515de5338203155607fa2bac09d14ce) (ReplayFast.packedGroup 6 0x298a017c00f001a12cc02b82b7005d01ee25a8083037e01ea189c3131022205c18487ee8e7719dc0d488a28ab312dc47c86a70e8114ee4dd87608943291c29d435389420d4a264c4c91345137e2648c0509be207460b452b899214ac2ac8c068dbb1cec36e499b8e76266a4cac995133527e67418e9293ef3a0474949f39d063a424f6ce811d21279e72f8e7293bf397c73849dd9c42155a4edcdf71c1d27666fc8e0c93af37dc70649d59b9e37924e7cda91b79272e6d48dbe938b15346c944f59a1213d24e1cd0b09e927066708cf4937b337c67a49b999c233da4dbccb5199126be65b8cca8017002c65249ab8016328a4d1cc050a5513264d184c917bd268e5ed8bf289c33b8c270454f9dc2138229fcee31dcd14ce7708ee689b31364646451b89b2322a005c4d90016323a26dc51b18e913664d185330a9e14fc26d84d91879268e28d8c78933f146c63b44e19dca1382365ced70d951b7676386dc93373b1436e48cb9d86232a4cccec111951cee74f873a932b3a7439d48579d36215a404ce9910ad1c4674b88088aaf38cc2ab45559c6215521cdce2f0e220e6c71e47118e22392a450cd99107b13fc6c2454d9aaa15322a5cd530a9514f66a8853c903f353429c44ff8aa2207c41e8d4b09fe356a41ec83d1ad1207e40f8d7689eb346c27a452d9a3214b228fcd170a3d214e689851c8aa326442a888531a222284690485390a634ba4c8ccfb131f339c4c6ccd1131332ec470ccab110f32542a3cc810a6f132c637452b982a137a265c81d0996151c29b8c35182614aa265c4cb18c12076601855997b62fba266cb73099914965b884cc89c3156427085251de113862708ef88ab3156440e85251ddd20762708ef68e771cec759881d1d511cee39d8ebc90af215c758881d1d4d215e39d8eba90132024757881d1d49202639d8eb88aaf155c1cd8e408aaf1c4472745558aaa0e6c71f45558e2239322a9c553073638ea2a9c7111c9115362a6855309fe358a2a9c83d1ae1153640f8d7e8a97152c2a684ff1ac1153641e8d6e8a97207c6be453d8a7a152c27f8d5e8a9720f46b6453d903e35ea29cc5390a7a13fc6ae453d907a35aa29cc81f1af113d627a8539114234a229cc8531a6d14b62ab852d1142349a296c8531a69147e2aa851f1142349228fc8531a6514762a9851d1142348a28ec8531a61146e28d854d09b630e429e451b8996319226fc4df0a9614e42968c3689bf132c63144cd8a3e202426f851d099a146c42b44ed89da0124531486191f2171c34c85ba85eb389c1bf8e24850f23845364113800229a417a805d02260a1a3f2c47708e62182056c0ad14cd1e4625a809d0f21045625b8161025e04523ecc247024607ba3b4c7690fb11d1600087a10ede1d123f1c6690fc5130e2618a2b14951ec625a808100f50f2e4f88a6f13f227d444783ca8ea70df43a9479994ca19b43f2479793e2221a39fc209023a1e643cb4683896e1cfa313c7b114e11756000828f075a0a1a2e8c4b702be04c408a400980121a0a15ec3ab0579167625a86268b2f12642e845038a062992278c26b09e1162612485f0894f12dc2c4448d896e1752218ca630b2e2bbc2ce4187846a2acc11c414786f6130c218848d094d04ae25d83f30256068408f8146830b29940c28aa3030d1c7e38f80ea8bf717ec536462f8c5e29ba385c9050e1502e625c80b88d8f1b1c53346c38d86299a362c6c514cd1b063608a668e6f001c39b46438c86299219dc33b14d526160008744925324a453749818986129a066c0cd14c516562ca8a628b27164c531497f8b2e298a437c86f14d921de43b8a6c90b7216c5354517813e145a4b0c001050d217642e8a6a8a23000c28843c3878629ba4afc4b702290ce619c8a6a867b0cf45354341868229aa19fc33f14d5180625d860092ab12d403d40c98192298a065c0cb14c5033e0678a6285db0bb4534494b896600ba175c2eb14d1250e1e58a6e87830f0453743c7878e29ba1e2c3c514dd0f261e48a6e897f12ec0a34465897e11920c5c18b14c924b60c28a6483030604532492b830e29920c4c18914c916ee25b85ba83fb07f453341ff83fe299a0fdc1fb14cd08061008a66924f0bd453442f385e629a2177c2ef14d124964958a6e8c7f18fc53246418c82299231dc63b14c921ce4398a6c90db21b4536492393b229c2490c9dd14e124660048a4e922f2754538490d924a29ba473c9df14e117be4ed8a708a5f275c53845238bde29b2290c4b50a4512c600484b08093012453444db8a5e148460c84c5183630046028bf117b2136a290cc010a4123960d888e384d608fa46ecdfb0eba37f20c1c18314c923565388a0f0d421f12469ca6d0ee617b2468cc910ce2324a44cc3b3095114163348504912b225444c8a7c90af215c5c245218a42302236ec6dd1d9d232e36e8ecc89bf137c5d8480990122efa464ca690086018c17747b58416082453484ad052a1ed417a48c785860b1c4d88970918b06e440148c183da2aa40f848bf9d5626ac75648bd824203140f748bb9b560c0c6d64803896a0c5c40146d599c61b5467248b59bf6220c6fe46db99c61b6c672413794d20bb409b82ee9163157c1bc8368914719fc0d684af000a12b2450cd1f04e6347244fccf119e6338c6728cd71582333a35fc6bf14cd0bc61788a68912f))) (q (q (ReplayFast.packedGroup 6 0x2ed6099895e8b1309ac2c44bb3881e111437840478306011c0c44bb182be058c2544baf94de12b43c5829507892eb60b5816d09512eae310887097531d346784af794ca1e64272866d15ed20b6416882f09552e9e5078b4f93de2d3a5d2ca650c862bde57b863c974736ac1898dac9743298c1be803b01912e7e534803b148d2e76671822319c92e6e531824901a12e6624f8a3d030d2e5e15f82c509512e56535808d08e60ce25c9ca710d422e465088916971f15043ac4b8d8492061a5c5c15309ad2e265338a0f0bd21b1a5c3ca3d14912e1624c855c924b23ac51989248ec729b425787630c552e0e135823897031334292852b11a21d425bfc8f11476239a5bec2fd05fe29ea54bc8d9115d033e53180cb152e033a5bdc087041607c25bcc12316f12c3e2398b0e96f30114221818c96ef36046c549f9917e39fc5a389f9133620245b7c6cb13321c3c5b74b7589a225c25b6c49f0f8926ae14388d90e35002e29289ab16ee31fc5ba8b6d00152dde28d800a96eb069c6354b739ca2240472945259862049461944cd96e61334276852496e72994534852500961332557caaf14d10bd617a8a6896e30e2c5314b6f9dd213825b6c4db09b12b961368ae496d705645b4c45308492d9e4688c6c96cb299401c842f0246060a5b1ca0f11f627825b0cc1101ee303a219c433126d17ce25587570bce17ca220c441084221da5afc457084e21da3c2ca7114222b3a14eca6b053a14d43c24aef95de0e7a5aec4570876216a027c035009e252a505c4550849085e53783c50786085c1f64009941600224b5c96f12d6245a5adc77312752d660b28b5784da1c1a467c44514dd0a9e14882a68b7f12ac09385d70b7d0a9e15389608717233c1c58a68919f233c5354b55807a252a0a0c141069e12b2170c2e105a6164a219c433125d2d4e05e84ac96a319a42ee8508969f23ac491407b813a01ea553c269154d2d365048008969719a42574b4990da2a9443b835d095d2d1e7468e8f0dc239d473c4b45858a0afc5764b4389562d063a48984961f023458744df99c61b7c67244c9887e11b44c044c58992131426f4b3f858a0afc5744b3d9b16367a343cc910d0e324a0d3cc91034e324a59dca8f0c792ce61f6894295bf29b456f8a668b7f13ac2df4b378bbe24dc1e68662966b39a473c4b338dc612ba598c76b095d2a36546863e8da714cc2a744d589aa17a43694b23992219fc6494b1f9972330258cca670bba198c1df86c8962f299c2ee86c7077e198a58ac347095d2c3e09181e8961b13e42754b0b89f212aa580c5270b792bf667186e319c9041e08384ac935b048c1e44009935a002257ac26504e20fb2168c2d1059612a2576c1bd037e12a2575c265046d2ba60db81b909511fe63fc8b110ff52b96126814b046d2b8e648867719252a865508a6c95c30a442544adf8a8221cc1ce86c495bb09bc1f6c3ef07d92b5e3b98ad190ee0d7443645bd8b7a16ea567c5ef165e248a566c5e913521354369c2b10cc51b3636686d294ab299c3678a54959716ec255426f84de117425845bf895616fc2dd4ac984da0392369c6d314f92b0e6f98e08957f0a0c13f82b30f9d2abe6a3829b1a912ab61368aa782ca08ca552ca6d0ece21dc22b87fe95432a642d688728347068c53d4a9b8ece1ffa54cca6d15e215045394a9186f20d8a166c63b059a1902547c983131629f2546caf50c792a2e4d484d4951339b473e8e8c950f1dcc4d387fe950b0d2c25643ed87da29ea541c6d1095d2a061b38acf06c529fe3018607095529e66608cd694ef29d458884f713621fea53ac4f713621fe2539ca6d0b5a12bc3b3887694c30de41b34a5f84662abc11c4a5d94ce177436786c687c70f8c1d486c694b7182431084d714c9091612282630471296613680e894af1c3452947c1851e12a223bc4770f81205613580e4902720544098a7c85370a7414d8a6a94ab17843634a538c0a1c0230dc9b509a9185e30d8617095529460aa84a8949f09a411f4a4d8fea1fe421387ce94970ebc1d684a8829312a40da81170292257a524c61d136225c2523c2ef158e0bca51cc05d0f8e26745324a378c1a1a0a477c8ed11de12aa51ac249036208fa519c93f128212ba048c09114c528be53281a50086061244cc613130e25f213bc3b11131099e133827714f528b6537812308860a644338ad9078128a61468960944f29a401e87b8944b06840d284ac9127023419d47b994d20a6422182ec88eb29ac23a89f114de29ac2af8375112511d63dc847514dd24ae5328043034a24aa444c6131111288e01d816912950b5e16a82d7095123de47b88f90955288647b8a178eda261245cca6911720e2c535429d853a29a2509ce651cf526ee7328e768aa7395c71585529347380470a49919bae37c24c7cdd71bd526366d88dc69313361c6cd48539b0e368240fc853103d23866748cfc914733a468148a18a8e334a443ccbd19a520f665e8cd88a6f14dc65644cb8996322240ecc71191115462658c828a7331c4641451d89fe22846d944ff89fe20f46ce44ff89fe147429c85511a9d13fe27f8d888a3b1fbc28e89911a291fbe3d9898f19fd1ece3b0898d19d51d862a3898919a9151e2a388e1197d151e29b8887195d14de2958547193114ae26585371909132e29584cb18e51d0600e801b0f66) (ReplayFast.packedGroup 6 0x25fe4e089b919c6339466d8ccf158233321b7c97f06de16524efca710a5e2c1c47345d1823617422abc55713cd14f62ab89de8a3f147c29e451b8a36327a50fc4d91941279e5dc89e68a9b2ee4737439b8736380470d454b8a962abc2a68d948e43152c6c845558a96363a1cdc39b177511f670f855482ff13b40bf425f94da287c23e8a6684b7096c532825f0e42298a5d3c25904a61ebc61148bf84fa241c3c788bf13092dfe53881bb17a12de61248ae9047111d624c824902ca293a165c9f508e90a9e1658315054d224e5358473112524ce23b893296bb2dfc5384b4d84ae2de2577cba714e1296e30e8a5a959f10b4221844514ca184c3ee4a21906e2882511c2c9144527f623b89fc8be709f42f9499f90221f2440b899e948f101c5f244c991be2d3221dc43b14d6115c5778b5c870f0e1c2644a3f948e29a240ec1bb02b61bd41194515811e145228cc29b0a311676292881c869f14a4198c5430b390c7e5678a708457026c0744225814201d41a78287063e089411580e8844b0c7c1a78a6d0662024c051807501420a1c1128c4914e220944fa8a0d147e239a112c1ed044a03a2624c8fb14e10cb66248a66863f0d3c536832d063e0d9a641c26b14cd320634d869918fb1ebc3d684aa98f728344734367850e23641b3443f887e10e453d4c7993ea17ba63bca110bdd0ede1db83b9095131d64f78a7098e723dc4914c718ad231be39486a114ad1d2e3a58a6c969f29c44128a0d169d31a670e855487ef29b42bd84ab07ee21da02cc05912952606223898098cf092c1208a7a98c313ac48b4c4d98c229c21a7ca6d189a0d3c538882514221dcc43b4c6591e227bc4734c6384e609b44d8812709f22932630c82513ea317e34a878498a729b44128a1110e5313603a80a314da31346294c5d89da0bb21cac395092e0daa62dc82514e1316653284dd178d171e2e385ba96db2db462bc8fb14e1315621984ae98a7299c1358577040629c42f58c5191f6269c2894c4f959e29c2626c1b114cd312e3368660989309ac2bb4c478ed62b342574c4584e6297a2ebc5d70b79310e02a874298830e5c1b64c3f84d60e5c07445f384ba095434885f2986f1ef43e142f585ea277a569cd831b150c361868ad314f514de29585370ea2069c63f4a95986e29b445a8a6a80e703a454a80ec80df01bc03981ec81a3298c04380d0987b23a44d388989877381461ccbbb1c320e6a573c093014607b203bc077012a07b2056c0210032299c13580ac8b37298c2cc8ae70b352d2e3368b4a986f37ec1a78dfc986b304407d8c0e95a736ac1888dac861b36b46d5830d14d1268e6d58ad31b59154e4d1855298671df473c8c319cc639a254dc8d9153530be31188ff12e130b645b88ae98571dcc2db4c2994ca062c54981888b470dd453540f781ee168c53146e394ce150437186c58d8a2be43614c2784d603a2287c9a70a1d30960a981570951308e4d48c21824e25c2163c2c714d1307e09e84ac80f307a403c81ee983b335c6764a8990122ee45444c1b834a063260cca1114cd1e061048780982f19a42ee86628d131a24533483194ce150c35285f88dcb20c441a84aa8db7338c67286db0dca29f2492ca6f13e2249260ac16d001a0b24609c03b180d303601d82ec913f33cc44f8ccd19ad302e4758a33126d30265068626980f252c2544c0589f2300e3038bff89ba133a5fec4df15fa12ba3a3ce851d0e0ff43a34be994ca09344964ac594d20bc456282ee89172fa42454be5880a12b44a88be4919304dc46484ac97f72ee47364bf98a6212ba5afcb5f0db12fde04f886c921b04944864bf591b221b25f9c6a11422278257dc5290e9e12aa14dc29b14d124ce5358389011a0cf2048c93915f624ca047c08f01212fc634b89f513c12fbe022818297d3220c5364be78082033a5f2c003095d184604f8610874f0e9c3304be394d229bc14c879e97c31dc44c24a9f94ce080454f81fc97bf045c5eec25703d12f6e4da85128f3723643cd4bd791d628344f04bd581160cf220fc0e700e2039218dc2ab083e0c6a5e9cd971b6e360c4c44bd1941e245a0d6c0c900ee032a0d4cc91192606a40d684ac8b9b27c42e6829914dd2f3e5348299085a0bb25e6c183016224b23feca71141e1ff25e5c1e9016607b25e4ca690526249a079c0f301ea29ea5e3ca650b9e261c31d4bc594de10b44334bc3852a0f025e0ca6502462efe01e8b7382ae060a34eca71141e1a724eec55f1521267e25d84ae853b29ac4fa829c917f0a6c534481f94d62bbc42d42f585ea27722a9cb7305ea154a388c8bf0e210e6e17a839a8a4b14944cf47b3955e207a29ecaaf0a79133629284cd0f66340a2a5caaf0a95271655789c48a37149428d44db8a4a136a265c4cd0a4a132a26cc52509b113fe2928aaf099a13fa450c525099a22823b0c525099a1d8228ec4cd0a4a2abc28e8dc68aa3133429285508fdf149426687ee977b133429287b319f914de29284cd0a6d14ae29284cd0a55131629284cd0989151e29284cd0a8e33624dbc00b136d26be00589ae932b22fc4ca46dd917e1b724cdc8bf1335215e45f8856901322fc40449e796e6279a4efcb7313bd155617a85548aaf0bd4711855697772dcc72d4bb996e63972249c5610aca12aa13cc47b08a20e6413c849309612ede2b0856509d5)) (q (ReplayFast.packedGroup 6 0x32cc4d7435399ba227a111ca71147a23ec490421f8446087c2564351994e06ec654426394ce333c66d8ba884270df41b1421186fa144a0fec25509f2357a0ebc94315520f1a060c781118102ce4d48433074202cc5358d790d72109c2158d55037610841458a6d0ed6209428b88770eb2216c40f8549050e027c53184a10a2a1a5c6bf8815184e2e0c27d80c11abe0d9415c8a68816729a421386b91af229b43b589a9086629c41d0842b1aaa0dd4059883b10ee1d646bf8287013e0d9440a82b9042502ce35c8375084e35e4536828b05061dac0488a3312a2126c4d4843314e20e842158d5503760014059849f0a2502ce537829906ea17ac64689a914da195447382b9072a209441b8369024e0a1c1c889790c5a327c04f8cab124e02cc233846d16fa098c108820281670d0404983c1095a02cc0fe81d708fe0d441a98480842713ec6af42118422084c256451390ea0d8c5408287058e1b6224dca710842109c35c8d7914da1dac289842b0ff620ec43b88e7050e126c38d47fb89321ae42ae8a688a270b1c6ad89b50a260e84255865313091956438878f0caa1fea6c0c04306022b126bcc42b1af135fe24f88e6951338245444d7d97f639f23d0c7a10f4e12aa6bdc04b05d930361c48c0c8d731ae45384a5182ba29426b8c73f1ae11ae651d86b89af329b43b5831c9aef23843d946b99aee239a28bc7590d72145a025c4ed009629926bbc83314d935d614c89269ae7159c3d38c049ae31e04256808b03e1109e213845f012135be14c83c09adb2f644688a65035230d429b4d6b89322a9a10acce3042a33926b4c26b14bd35960918d64885710ac23080909acf12646694d6584ae2dea6b1c39706c935865ec8c0116c214aa372c4ab0dca26126afc78f0ff1145e28b87588b4720ec41988250b460da208ac11b0229355e3c08202889b2f646ab4421884211340484d5d8aaa368a6adc2cf136a0b1c27c87f8951331a454449ad94de10bc4d6431d863a0b9c3ac421b8ab6086c5be4d59824207aa6abcc010989355653385e9135210ca6a9c979163625da57dca6b103e2bec3c34d51935223a44bb431386261b62589c2730dde1c1a375c25b0dd608d249ac935162624da6a7c12502461e0a6a6c03700c20bc26a5c03300560bc25ddca6f052a218c554894296e70dc45dd403994ca00e45b9429794de12b414b85fc9a9336ac3e48dac9a8f147c6768d009a8b36ac4cf8dac8be3091c2f84d399a72245a6a1c5e9127535061358d3f836208f269eca65048e29bc09187d9008e062403c80b70f162f0c2564a1f82320f0a049c33b01260d0228fca1f0a3d1ece50f87b28a5b287c29649c3943e270a27aca1f09e913fe50f84fe8a3b287c28e4d3b941e323269ccb0511cd34de23b88e6993f327c5344d3594de292c3c5862e9a6726c4093897c9a630e245354d2f91f634b64d3897a9a5701544a54c2193623082527c247149d34a653889f5104a248a564c05b1591349e091824715d202140f448f594e2290441989168b8f23d42e34d2594de04841f983c8963f33c444f86d5163d348e23981e8921711dc4f881e8888b111448589010785312e27b8c4a90df29b450d854310dd2c665338b1915e22c5a346cc910d1a324a690ca6d0ece21f43a54d1f9b56205c6d64d1d8f4e346e27c87f4886f10dc5344b25925e2c944984d1989ee205c3fb4d1787aa39d24ddce891d161df473189ba9a2b3a14743895319a92f5e4f78bd69a2717943144d1189ee19b432f4bf997f229aa687c66b0cde16c2686c4dd0955342e00284ae9a13021c0694c8594da16b464285410a45322610481ee9817023c2ca40b5816a250a5fccbf90b5d2cc6535887d191123de6058a330bbe2cc449c463f8cd218fa399c25504ba180c2e285e311ed07fe533809b04d61ccc04a81fe8d0723e434140ad813602b2681c20d040e29ea039c09b00e50b96172859499ff18843048cfd846a091c5324cfb94ce08240968a9e99ef027c1964cf58d321a6c2554cf384e608e2675c5c90d9e19a43004a77957e29da674ca630492034653180ef01a1339e03c88bd095933862f385ba96c71a545b14cdf94e220ec48b4cd988ee248264fc445089229bc4c38a64958329c44788a3b158116862d085a50e5d287e687825b1a19136650f84d91572321a26cc4d9193d2ae66488c93157231fa66ace85148e3a1a47bc8f71595334e123815911c92ed623b89ef06790ee624c871a836706cc1dc8bb499a32aec0f34cc991e229ba65fca63049206b265eca7111d6277a152c2a512c132ee47886ab13c12c76294852090df29b44368b1d10dd32de45582c706c52b9e1438360817312b43c0808b00df01dc573806f017132be4bd8aff12e132b624c8165047d32ae534837505320172652cc6d0b3a299464d8c9d034e31fc29c4735849a1cd411b4ca390ba0dfe1bf8a6899430e5c168871a9933091c574823494ab299c507869514aa2a0c3634a4f8362293a64bc9b10cad32561248234991f299433485cb0c8132362f489a9125d322e04681e8907720ec5364c898eaa207a642ca6d0b5a12bc3b5887698931e3c6024be586ea29a21c6c38d0b252eee1bd8a7a9773092411a4a9d83de2a740f84ac1905626e2557cce3043e33924f3ca6b067e2a741a047af8f5a1ebc33c49c19352195a4dcc9ef13bd) (ReplayFast.packedGroup 6 0x10242088413082e1054026814303ae24d45068a650c1220940d180b3170204943cc85ad14d21dcc3b483630eb236bc25740b3935229c447d84090822104c20b8415009a050c0eb8935141a29943048825189e02cc4738a3d12b62ee42cc8bf9095e0dbc5f28c5c83af075c53741a394e2209454b4143941a23ec5328609104a23dc3138531147a2ea41c0832709e21c1a003c04d14ca099c3048a7114da20942088409082a104c4d4844b08a22a5c6d88a6f000e1e642cc866d189613dc092895712b6197c2f58b8107860f1c0ed89df04e611bc1e888590285001e1338a7114da209454b8413082a10240268db1000e10440d1837108ee2e044a183d106c604cc12f836086e329b41338413082a01345388db1104a2a5c00381a30b5a0d8c534837517f20e7c573844084bf0a1c55041a394e2209454b8411081210542098a1104be0d8c06f813394ce29bc228844b0822102420a8aa9128629a41f783d306f61ed454f40df94ce29bc228844b07860f1c0ed846f07a62a7c3da400794de1b847318e1108a6365c228844b009a31ac26d84d9072232cc63f8c8714ca234464d8cb1198e25fc3048ebf14da22d453888251bce10442048415082e104c25d8669000e299433486091422097c533836301be29943348a6f0c1226a409283a307860f1c0ed866308de0f4c139885f0285037e3218a6909da0dec1b88d0306c22a7c196813307ce027406f89611b65001e0d1847713ea27944f58b81128632e4092817f1a2e0fbc1f88cc109c6190c1788d6d101e0d4c5348d8305da255c4ad800713860dd41be89c50f8a37445f58c010a8e1d846778d07099a14b428f85551b16368c4028d9f139636143898ddf13ae37cc17a8e0913da31a45fd8e7d1d1a228c42b8e891cf239a461c8e051bde376c6c38db51b5a204c58984c88347299433484510c1210442048415082e104c4d48dbd14de04941d183c3078e198c23783d107a609cc1b0870707261ca442c81a29b7b138c4ab895b11cd36ce4a584a89b6329b44128a9714ca18244c38c8f15ee27bc33b836306ea29a2133ca7114da20940268a650822102420a8417082626a447d8a0b08b2283454b86590ee617ac49c83a9155a0d8c51e88d51976239c5338a6f08ee250c534840306f60dc4133809f01361d644408a469b5f0c9c3a94d6786ea2f8a47bca0d15ee23da65dca3d1ace27bc3d187a919752a5e51d87a5152d36a646f8c4991ae1bb22cfc25318910abe532860910ba16bc43d887f09ca16642cf8983131616941578a7d04e61cb41194da794ca19a42e48642971f29b44408b8e9b431a7c6ca49358bbe254c49a4ba99752092411a4d6791d222622ccca650cda139431e404d94e201344128a6c856b0ad42cc404d809a29bc5388d670826105c6ce89ef0f0a29b26cec1bb0d42091c11a4d9b87260dc41b24d679ace299a55fcabf14e9171e30c85e30b8d36663b98b6e9b2b150c58e4267889e099c68182028f0f16b429887869b2713e42674d9190422a826c7c38b116e0d9250bc74f142d1b4e36e88cb0da51476410851c9b131d3c3b789848cef2cc45fc43bf8cee19fc25743a7877e0e9a6bdc74f14412ea65d48a68843f338c10f8ce49adb29a45b98d7a92bf045c4af49f99436143a157c2af05be197a026c9f9081210445388d1b0a1a0132691c4b9095d04b609684be809b06ec0d8804d14cd346e0918b8093f327e420b8413048e08d25d4c43100962ea42cc4ccb904a29b265ac695141e313a026c78514d900d601a804c929f0abc2c949499292253c53e4ca9995212aa573c8d915cd2f664a884ae95d7204425749bb8ee626ea121c24315d526ee536886f143632344b48d1b0ead203e6078c351a9a12b2366c6d10d9e1b3440784ae8da71b2c38786d2933339d473c89ba86d72664387414394d2050c5b98926828707145b98a7b02860daa5c0c47713de0f0a4fcca711a462094536435186a235b229bc35117b214da210c42113f126361a88bd917010e561ca898c93ab0e544ea4713872a1c4a265cbd9099522865ec835111411d865ec83510ec115465ec85508fdf2f641a887ee977b2f641a88bbc8a572f6429544c597b213123a8c3510ea1151e1a88bd90a8d26de1a889b680170d440058cb519951b2e21086ca8e1f10843874d87872a372a659c351196532c61a88cb09b0b0e546e64d239a4629b26bcc92700ba04fc3c047b5840e29a45b9805d0f69357e02586370305356e10582071aab29a4228878b16e60172691ca71147a048c208840911f62834473862708ee0f0a28ec7a50a3932a63ab85e7125d329e17087f6984f1dcc49c404d809a252a5f7c39706c12a0e3678a82805f00f40174ba987160bb25b7ca1b191926be01e802e921b00f4695451d916e29142b48a9683470f1c0d181db8786076c1e344ff86a20e545ec84ff131a109c28e48a38842266c5b744cd86a22f6465c87611146133444fc74d199920a60928929164e24323fdc6b912151b665348c9f130e2fbc53246b993de023453546559146147a28bca65008a145a316c8fb11a91526353890919bd145e53281190a2b110c0c144a18236348a24dc0a100c2307a240c0b703e111fe534844305d511b60918d22884f268c6cb442194da3b4450e8ed2872b37041ca8dc114da20a46e1439594d60c646e1439186a2)))) (q (q (q (ReplayFast.packedGroup 6 0x324c0d484b9077d151e5328247178114c65df8a64830700f40c1451f9bde30ea278c9ef13c113b6680851e80fb01f44aa44cd94e223ec51d8a0f0f5e1f12080c10114f5130e2618a68841b06c4234820d0fb1130e4938a9305e513063f787b288a72cdc62a444b92220e7a220c405080e12b221dc72916a1105e51e88f1113110562a98e6a8827204454d441188c20e7a083c0551445040e0818106881327d45b143e78076252a1e9c24911c90e8e47d8a3d141a2fc21c8c98907290e2e50d8c4719190e063158938852f29a41be82ec84cf346c53741c58dda160a0d1c37d06c9001e0038a7081bf1cb448c404d83761a546418232800f001c0d18bb7147a14340268b9314d901360268a650346037c3048007176e104c20a856914d2366c2b0845108961044204841714ce28f44d486f7036223941258c671a0611e454f85eb07a6075c44c86830f1d068e20b8413000e1c1c132850d009a299406f81a30362299c55e81bb14da28443c2847713de071451d8d730ac6099a0e2ca6f081210444a183ef08a2112c20a8413038a29ec0a38a6884cf13ac3e241a3882e104c383804d01be11542298411081210544d4823504b6092c133850d14ca18241398b5114da284414b8a6d14222bdc55082871356363c0d1429794de075c57a81c50f4a236455f8aa084cf105c209870704d6299a0e2cd9b14d1068e4f78af70ced037e47d841301be068c0dd81b114ce283c3e28a3d16b1068e06f8459089e23ec00384110812105420989a90a1a2d641368a3d0ad21bdc6568a691b36319c5368a0d0ee62f5c1d140df9352104c20b840908220134003850d14ca23ec30481a314da037c0e28707147a1bdc3df41c594da283447d827304d6299c69d8a8b09aa32143b882a310d619e434941a384b62bcc3258237046a299c13981bb0bd2135450785050d262e242198b14800f29c447d81c5000e22dc1c58a71009a299420a8417082626a413384550c121e74536850d0e0e0a1c139826b14ce28446908b51034609fc5504267800e0714133825b116e0e2c20a8417082626a43ce87b71a8229b4143829684cf099c00388b7071610544d4879d070229b414382979376299a133c007116e10541c584130f6d071653888fb14e2001c45b838b082a104c0e2883b06c507161c88a71147a0134532845518de299c0d8870d000e102420a838b124e071445b8a6918ba2334461826714da299c0d8845508a229943098415082e104c4d4879d1b362394143824b18ce340c2608479065a2a7c04f85eb18961bf42d68297141221ca1d1c93914de100c0eb4391809a29943868a71147a31bc5338381000e22dc20a838b08261eda1c0c007116e102420a838b124e01345328c5d14e2104420b841313521e741358a6d0a1a0a1c51a80df141a1dcc4698d1914e60c9c21842e5813612b2157ca0111cd0a5e53286ed1675081e0d88b7f14cd068e1398b4b095e13dc32f419d84d608ca0a1c9e5189d04ce6d588131b5902ce3b28b40800f29c40268a650822102420b8413135229b44128007037602cc12d870d0362299c508878512d611dc4f78b81128629bc0928143026629a20a1c8fb0f7e17a44ad843309c62d2c3838541028502ce5388007037601345328a6d104a104420481b1157a299c6ca878508ee27bc5c0894314de049453480b3026623ec24687bf1a76256c3b88d0d0c71050e13986928267105420b8413152e051c6cd8af5046d02ce51e8c6e800f013453284170826001c12d870d0469001e4d4840908220134536800714e223ec06f8a0d14ca18244128415082e104c0a181d7016611dc5c081250f321dcc3b481a281bf24d40ed81d6800f06740268a650c12001c5388a6d104a104420484150896114413382e5040e037c23b89e513d62e04092879902662a8446b8b1111be1bb40d1829713921a8c352859f0f1e2d0a14bc4e312ae256c66f4133881210440eb83d307a210545338a9f026635e206fc20714da01345388a650c12209406f859912ae256c47340df809a29c40ce800714da099c20484110896114417281d7040e29bc1f98825082a104c06f8aa9189e0abc6558297097226ac53942af8b5a102420881d707a229c44128453152e013420a8417082626a41578bf9073e14a43b3843b0ae61d240fe867902661e721b8c6a306df178c2dd40df809a26a4209841708121044538845304ce112c22882e514d216b40eb83d1104a105406f8867055e2fe41cf8c4f0a5210ec3a486a303fa12aa103ca6d000e112c228804d14e2067413382e514de102420881d707a60fbc1e884151422299c54f820704163552172ca71009a299430488250812105420b8413130e2bdc47889ef0cee2b54194832b18ba2f1c31d863d024a1714335866f03d207ac2cf82e513de261c2618a110c92299c25e820d18cd0b9662788e7147a25b45dc8a1705c9099e53286090822102420a8417082626a40ed8a6f03ae099c60b82730e521c1a133c3d107a60fbc2258a671ab62a7a0edca650c12261c647419d809a29945388a6d104a10442048415082e104c4d488fb1416113c22c819d141a2a5c32c87730bd224e45338cad1ad632ec53781d70806319c6cd8a68834729a453685ad095e1d6425c83270ea61e7a003c007009a299420b841304b61c3411a4007935229b40038a7111f6) (ReplayFast.packedGroup 6 0x2d605a83c2815f02f4057819e99c316e46704d1f941a29b268dca6f14da3434604447188e2051a2bac57503f1345e355852e91db1c4c4eb421985f60c0410e82188ccf2d2c333474f91da1d3a686ca3d14e1341e0ed867680df1e0403784ac9a0b28343e24115895206d408a4c7794e21a8463b4d0182ca1264212459184ea1642676c5f50c851e0e5378109930e23c43c14105820a04242564c7994e21a5c63c4c0994e220946044c6598ca29c251bc21d03cd16ee4c1897c82d319c40cf416182d20582110c5bb146e04941e4421d8442087425646858d0a219216fc4e508620b7c5d24c3d948a30f2669ca4518fa22ba037c08700dd30f63d28c3c983b330460e84ec8ef7167446888f6818b29bc090877b018a0f22039c0ef00e5176e1048cd28b7b176c2de416182c212a2669c1210ef52fce4788bf2999320945364cbb947a29c2596c5ef165a14ba65ac0ef04552d0e676852c81fb304460780fd168532ce4808970968730d45a180fe99632ba46564ca594e21a8450782229943298c5f68d60993b36e44ea4c9b980214aa185cd770daa0c2a64acc9f0f05323e18588a10daa35da40ec26d10393036532842f14ca091c60647ef8fde2992222c44512e1315647d8b88984f299c2f484d507c71afc1f186c69713299c50785e90d262e2426a83e3868e0f8a606c1230311203657e8b9d10b11b3640686cc96fb0df41b14b6d84e6297a50cca0f16d924de2af8c548cfb16b433e886491b709cc383443391b62864398891884cf27bc13343e3926e10cc1f184ae96232ba464a4a75848e2ba411a435198020d4229fcbfd0006087a270c53f09c10b8e53a84f705c52b2e432867f90e62c443ac465d8cfe197207fc0ff182111f6702847c942f09a458944df89be201a33aca670bba1b3c33a495f8c2e2b2a0aac15512bd0d466668a67197231fc6368beb089a14e41a88a62902f30443bb8c0e86a30d444438a1685c70b8c33047f989ee205c3fc474f8e9e2f82578c5e90865153e5068c268a6714cc2a74a5d8bd22df2364c5df12610c266c18a69100a2a846d58dad0612262233ac6c915e22972339c6730cea29f25c7cb11171d285e6bb84df173a30346088c0f100e03f4002821e91e723cc50b4c83898a14e2631cdb917ad31561ba8362988f35dc4294b7d94361dcc592489f9bea38220d5cc910356324a080ce8902010c2e65c87611aee227c48643059a060c2c182421b88ee207a10cc21b04322df260fc28504fe2fe260ac5611b41220e4418342981b31b45328d77121a2bf442cc85919210efe64883bf19252fc612c825318c52fa600a800d1a4d1cce13e86a30e6517461d781b70ba1270e008800f1829152e4e1854a89eb13d42a549c593862712365c4f5138914fe365853e8a671b2c29949d59b0a27525f2cd851bc12f5e6c28dde8a37146c65944d989b232ca296cd070a592f4e64e8cb08e231c4453845bf99ea16fa55fcabf14e1013634b804c978f23b46c44bc1996a29c250bc823142d167e12a859e977f360453445498a9229c2470cc0d14d122fe2248d5e83fb094c0fe48298932334a348c27b117d11d60d884748b8f1a442e346eb83761baa301c82914dd175e30185d682ff04940bf42a7875a0a9a017c157005d1ece47087b2951337cc544469f94ce1a7c2a187290d112ef61268516975302040f4494992923a1a59bcb371941014e02980fd01cd2d8e3fc8a8709f60a1c072414d858a05323c8c0850f21025e2f389f880fb025c03e4a4f8296293a486cbbd0f6505360a6890c968710041ff84ac8ea71d4c74240df942a037a32acced0ca92cee6a58d4d0e3d2cde04e8802860b0c143c04b279bce37ba58ec4fb01c92c5651989389627091c69f4af3836235a2430c5e510c12bae3a8883c95ab0ae43db48e191421d344704abf945627ac473471199ea34a2369c8090e221b4a55ec55b05e5112e487844a8d872a0c3614abb91d229ba554ca1b0ee223f46464aa3994a32c2550cdb71b0d145e61288e283ef299412681530a2d07ce0fb81f314f52a7e1ba836895372e5c5aa48cb94ca29a4221824d126a145c5cb470f982203f460741018dba1c4436588cb0a7e1c3c27040e9813e160407440ff981e03fc0804a97963a12aa44cc2730cc51fb644c87b28e5f3a14743872f080e10143f64a93984a08d2523c27501c928d66cb8d9e94471e944664a0b8a9a39f2184c81106121ecc31388998cbe23821a8cbeb18da22643a8800506a128266d58dad1a3e2baa15ac2b50b2928064a98a469347361c4d18bd28be309ac2f849c995d208fa1f7ca6f08d20fbc1e2451594ca011428a49bb94ca110c29849b99a0a14b249aca69008a0a5a3dec4d10f7a25e2031c063183d23de64d8cb0919b25d4593897091871ef409389789147327c2218cc912f122665f58a6318da29943a8853715c6201a435c2fb17910f76135823c87a30f741e881d690bf29c447889b890b31cec6494813858e0a5a402cdb51b0d1fbe0228be88f6b29c450786790f890c161828d028ed3376c6f7476592ee2c0c4bd41fb957607ea3a9c4411d0d1d260f58aa303d91bf63a88cc2888b11144ba468383621f6232fc751110d18b63168a70872b26246a283948c9736d46c38dda88a71354229464994ca091c0a58c28888f111c53d463b843e00145fe46279922)) (q (ReplayFast.packedGroup 6 0x2a1211bc2730e5208da615ca6d0b5a1d9c4108d948d13299c3448541143617a458c84d5095e28cc3b5893a96eb1ccc2554b05813a13ba4e4c9f10a5d1bfe1618d008adb0b0c109456b848e27220c6ca7111f6126452786f70dfe29c45338a0f19be063446a8a6b170a29a20c6c6f70ad629c42b685b911ea29b208fc1a1023e063255dc7811b0d2ab623b89209493291452440c990b6207c04780c892e726a428247a7993e25cc4be842d157510de4d3854e860729b4506886c817720cc46c87a701760c0c51d88ae860728ec47d80bb14d21e9c30f889d058622e43b988d9134e25f421b84f90605227647d8801934e25c229dc2b91855133e01b82ee83f707ec0fc430394d21fd440084cf0606375212cc25904a60aa647d89a716e90a8e0dd891681771e9c25985670ada0a8c15480bb1172227429d49ff941a31ec582891693fb0924574823c8c3709cc136861a8a77298c534877311b220cc47d89a71b0225c44be880105760c0c21b82ef112e01046e08a6f05320a541478a6b15d22e3c533840919d212b429d89fd083211dc062453b955a27fa05dc56d0ace298c15482a314d21e9c3b988d9106612cc29d82c306fa22b424c88fb134e36044be880118820c0c21b82ef112e042c5748aad13fe299c55b8b83017630fa4ffc61b04e62de24fec49d18f514ee3d388fb1476269c45782a909cd146628c89fd0a7627fa5c7cd1b156a16224a4ca6d0a8222045088825171e314a278ca1109e123ce3d188f289e3209447884f0856f182415b45a18b4225226c4ca69058632aa6afca690586357a025c04b14d1289e53482c9144d2c3e12b8b0e96f729c432987be931b06c41248b7a854b11cc1524537931a14dc5324a1d94de349456389b288a311441f646c1943a29b21aec39d06ba1b02651cca305360bb26b0ca65007a2f32682c74d15fa299a3f2c7e514e1338627d826b01c92ade04f8d8914d9183639f8dd88a37146c64884d909b631b46358ab719250886306822092bf09544af42df85be29925e4cbc914d1176612e85d8991f09546704b7182c22dc260fcc8f14c926ce6828a6e81bf26cc06f4b218516307a451c43511450e8e41283a28a5f29c44908b210a5d1b163628a668e3b1c745384c1584e63582413c82718292a165428dfa8ef71dec5514dff94d20dd45134c7b98f629c23adc25904fa29c4506875a9adf007400c81a896a7008c00f81a88f2f18243ea450188ee27d43cb8a6b15b235ba0c4c47713e21ae45ef410f87922d4c0c44029821e00a42804ce78246091c1038ce69bf328cc257876b012137de53781230886219a238c24b08e11e2614d828d0f1229aa6e4cdc914d537c64758c7a9ab7356c5384ded897623726f5c5cb09c5345e68b8a70965b2cb4538457f8afe21da6f4c25b0e1a08e23c6ca6f08e629bc148878c80af0e5c02b472d8e5a13226f2ca6b011a224c19d8de394de23c44ce4de18412068425f4ddf880a0f02095c20902553346091847319a211b2542cdfd152a2a12408c7670fee20444934dd9848e2efc05c4dd789322a425a9c04716a5375602582ee979329ac1498bc91b9f04f44f34dcd94d60a644494dcb81b6034a6e4c28d06752c0624c8b009b8f0fb43174dc5970a29a25b5c3ab09320b3c5b54b01859e2fba2ecc5d916010a9604581ea85130a241524bd594d611ac1a68bd4996309246584dc3934e23a46574daf91f636ba4b9c97312e936de6db8a709b83261c532804514d10d060498063068136fe532870d0c0a2bda6abcd5714cd36f65388a41106636de63b8b29172536d64f889229aeb29b446c8a0d0ee620cc5684c3194d210b46ba44219d7e15346048c31084136ce2ad82191b63022c3a44daf9476269c3d28cae933b11dc490473f8362091c39f48cf933a233a6d3c8f711a22a8a47fc0ed01ce29b404f8287142220cc436473d91fe26a439e42b791d20ada647c7191b4d137e64784df1aed2c964da8b249b4316b443b45fd94de12b414a85fc8197298c02080f10195365653688d90e95362646c86d698732fdc076479b9c0e30e2187c79b14d90c1e3f185ac860b08241058305060e0c3c2564c8b84ae322a6c3c13504ea08126c2c4fb0fe91d162dc84ab0c161d126a9ca6f085e287e50f8a6e9657024c3cf495f8bca257a3c6ca6f02461e324b9cb2b12e50ade4d48d5280b312a415b8bb100b13376660826319ba2c7a52ec9b514b9360646c87a50ee61fd202bc4a900ae107a6b6c78b025b12b43c0812c86c301ac1b04a3788d228da6b5c98712e52b261cb8ac890e7027c439490d999e24324a4c9491d09291e04e8a4688b7020422d4b7189520b5c695411584ee04521c1c38316e106a60d488d114c9358604f80e497a329c43508bd09abf29a41ba8bce9ab71a8448b4d5594e228ec41987be91eb29c450688f49a9b06e45c64b6594ca095c5b24d4b888629a269fc491092e29ea69dc26b15da297a693c82514d9346e12481b117052dae2178b6a9a1b2eb41e9405b859e016a682c12107e60f125eeca8f0f1e269c4be43ff8bb601ba02dca711a3634341ff890111aa299c02d839704ea29b40728825141a1dcc04f809d122e239c436875904ee1a9c3548845096612ac3f38be0815f048405783c088b7048c5ee43ff88b6340468d842d14d10fee53885b91a0902f61fd83ff01e5) (ReplayFast.packedGroup 6 0x1134551439f937a27141318c6d09b61364663844d154507ce67c8a65049a08c428a8a6f19761a3c53889c914d9063608f8c6d09b613647488aa31802131208fc11f09b21134292411f8016047c0f989bd0d96271467c8e97198e29c451e844d0e11047e662897f0d96271467c8cdd023e33e451e8a70823f3a5c53884cb0d421c341be8c01098a14943bd8a5d18d618141cf8045049a052c0c685650ac222242758a6f159e231c66d8b4d023e23226d3c03b02c62fb61628d2a899711346d38bed089a14942654e93898a1492741ca6b0abe3732384ca670a4a29743bd8c6b1d2618144d888a3111229bc022814b0492047c5a6837d19b62324163889c86a7331c1a941f383e61b2c67c870914e10d4e66183528e1328f465c868f0e1229b2444ca3d11e22222384ccb91c4e29bc47d8cb91422313466f8dcc83e7092465c8e911d0606c43848a711d2607cc2268bed11a223dc29284ca8e131c241da8c6b089a1dea384ca5d089a14920f9ca3d0e121a3c1cf8613176e15840f988709d273a4c4148c6a9d2f299c667874d19e13a4e226877a8dab299c66686d519e10226077808901a5225e14a8896937b333c533800b0e9a26f2748c00b198e25fa745c443023d2d8651e88fb17a1132e6008b6109953a0e6668a67001626f44bf86d519723312740ca6d0ee615fa73ec4770e3939ee47d8ba69cef31f44be4761904a29b2185c761061534c618b8790864f2204193867e97bf0eac5ef82bc989726d46254c3987ea2d6a5efc3a90a9d17962f28bda96931e8c5f0494f855a253a592c78b088210da2acc5e50ab105060a0833895430df4161836493f30acc5a449a3936a344428284ae911f29bc534883b104a223c595490d8d72062469884a881cf039c1438c3886170c2c48648c194d20a64470403f9916095c08e84ad0b0200fa0dfc08d17bd026609d83c280ff01fc04c8317037e255239bc021003209243c080870362230238bc7170e6d26266008d69098a31ac3bd4667850609fc39485e90ccd0ace15987f48323268c4024131837606c43c28a66825f17ac098812f13f2299a0c7c191031e0392019c03300c21c7a285c83b14e1004e009800d0abe142a4c0c5e916490e3e4028aa1084e2622130c38f04c226026e6ca6b0712373262ac9a918a934c66988dc89ce70a3c1e147d591d21f525fbcbf712a9194653580850ca115ae136856a8ebb1d74536440994761022738c499177139be5088e6d8cf2245a60ccc190f89170e6888af918950cfe299849d09c103de6088c0f186a03dc6a241f38bc6170a0c9c33b067e064c0f946df8dbe083c5334e6b859e1eda733ca65130e138a0fcc3e503f1399614a84ac9a5b1e946964e5f82962d5a01fc03f01a532c61368cb08d83126457245758d8228442ba4e5d86fa0ae46b14a0594d61f3442e829b04cd0ed60a583b4828728140a14e5b91e21f725acc49916b1342647d82068f130a3c3c48a6e99b703bc6844a5d98fe234452e4b1f99ba26e2356c263163e336c1e98ccc863f11dc55686ad063d39661e683a90cc12a4e1238a929a27344c3a24e5793de1454537480b941e1a5447d85f3101502e600c8021017137b648086c10e390ca6195832903d110361638c9f081a1f0a372c7710dc92a166f68a849b47299426e8ba49a3b1dcc4da8d1c97eb29b43b98bf4939f110c3098a649397272c4e784271b4539562268538985b20846164a5d990e23da4b0ca5d14d91ade5cb837d06c51ace35986b70cb50b0616089609a6f023469b81ec94a720ec4198b00873f1ca452940c9873e0dfc0644e53857229a2728c1591b3a20a45334e4f835e19c45324e4d8362092411c4e4b97761e02724ca71147a356a723c9b10f4a25d25b4c2bb16d1288e4d88a2299e3336c6784e458e1e18ea675c5dd19d51a066488c930cf61a0453e46678c0a199a721c91d06dd390651e8e409a471a346914e4189a2388a71fca3d0dea1aa43538e229c7b1a844904e3b88ee1ae419d4d439352350a71cc9870e0938de16382bb119938d64688a6493ff27fc53840ad815a299a3ffca3d14e10ace15987fe97e728f45f94e3386ea21ac3064e318046007c532811d144a19220d2c649034a2992717cc9f1b820bb2524c7a5149138b653886a711e938ae53886a91aa919162e786449c530a4c2614e27939229c22fbc2090bed389617d83010171388e3c7889c808f048c0234c8982423222710c7a51139145653281230a29387e36485df164a250a70ec61d1c3726a44b84e1989d625c270bc12509c52da62168b689c2b327c21689788f7311dc297446794d20e2402287b8869b29ac233834d06713586216800708491a162fa86849817302c0f44c1b8086306a363ca7111f631ea01eca6514d200f46b088c91259060e532843504ee048c0c146bf82ba0b245aa43478d8e0d1c35f4e13824a048c31c4e0f95d22ee2706c55f06ea3102704c47708e629ac4158b2c9c0f166453187ba8d93254c3644e0384e609b45664e018a82220443c4dd9885a26a438a4d238d0e348c0d440f3873203ca6eac6091b0f23ec4d489788bff18242ff4d01934e1e3c4bb47158886327c38a8a64878f12ac3b686e4875f055c39a411994de04641d783c6939323c44e447ef94ca052c3f7467f8cfe29b2674c9b11a212a36532860916962a3261fc8dd0006))) (q (q (ReplayFast.packedGroup 6 0x38141cd454d8a9a27ca6fac54d1cfd2fee5fd89f29be72fec73f4cc39bea382a4edcdf313b525fe6f98e0a8017002c4bf49959d7e26524cdcebf13350dae75f836a921b2904538471f88ee27bc486407380e61c7a372c6e509552c0e6618a6e863f127c18f46239606188a54dc00d153519ce43d867297cb2f945384bd797ae29c25b0cb6114e130ae6158a709017202c5384cb79c52299a5b4c14b1d152c7e1d58b688a0327c428041fb83f6299a2cecb1f14dd14de2ce85368dab0a0c36a468f84ba1a3a570c49f196d1676226859c80ff29ac049807f15c136165368ea114e223ec34b8a3d0746283466f8a6f1b9a29a238fccb50e3e0a1c6c24ea7862e01ea22ac4550d191e9e4d38acf0f4e1ea43ab4ea5935218744bc4ea38e26276217bc44305ed3a862838a6c9c53027403685768e57150c43644c98e56132254fc2b9153d272e53483751c511ece2d88cd2842b365c60082151be11bfe47d85ba8d1b10b437f468781ee1eca10ac39119ca08545d141cd8d0e1a340e644279396109c4fe45a79822169c6074e9f8c3a26c44664297857e0114221828f052d3a76163846697ff184c5db890909d61e3c5ff4e9b9b1a367c0c84e8b849a01147454e999d260e42672cce50dbe338a011c02300423522749c27f05022822748c28b053e2822685c01900363522617cd830c79141e5388697185d073668581a8838f07340e385069cb728f472d4e6f835a156a736c2991cc120d650d85431069336e5328c6b0d0e336a728ca331a8534a65388a0d1a51392e1a384ae9c772bac50a4c71871e376a617ca3d1c4d24e66678c2f14cd246646f891887531dcc4d389390752143a180ca6905720c04638426994e223ec04b8b7a847f09a411f46238c462dea71cc8d7150d36266e98c629b03005c00a8b97126d2ac66c48ab1195524c61618ab08b77184c2dd48a19142195231ecd8b13410ac64d38930855b0ac4156863c985f1bf46c04b1595a22c52527c8f714e126864e48a4e92eb26844c18974944f269c617489794de29a414c8a27112d1c1631b870495630b1c4d389708e3f026c07780ec866f0cdc222418b9202188420e89708063299401580310316060438f8ab114de188464f88e90fb91c7e5328036806300c402f871e806f110c534402b805600dc38f4a5194ca12a45288b6493c329bc3c58bd88ec31d844f047ed94ce333c3a687ec983b1d3460e4d8199ae28563a68d4685ef0a6417b49138e3a244c04848f5920223d2308c71f0c2203aa4dec76f056516462c88a66934b269c6c048ef9b1626f2411c25d04aa23bc4114919934a285448c4893912629aa21dc60508751b4e5a386d29c1b096c2c94df19caa197c6bb8d97072203dc27f4dbb8bc2254c49d4db99b1a214a643cc8714d91ad650786b49303283c4c04db1910e197c61a885880fb06e403e4ab5847a2ad411c42e594ce0b946ab4da585862df221aca65029e10d45174d499a9229a26acca71106e2e4a4eacc9d084e275252ec44d14ba31b2638c37d18e1354e14c82c511c134e653784a91496046c4334cef91a2336e641865e998f08246ac4cc5841636c24dbcc7f136d293e6318a4f084f109c6cf43039aae027c181404794ca091c0234897895209dc6a942fb94d20bec44b42f194d20bec14a82f09987082c3c58e4a97b329bc1d581d697a729bc217812303ae0f04480847718f524c63c78cae91ef28f431646c992621b245ec444d889a23dc5e98ab91ca91de63bc85fc991f18243ea4041808200ce01982ea990f23644fc4c71808228fa615c83b18f629b25f2ca0f1cd910061e0840118cd2f7e5758d4709da2d263a68b4891270de44494bd78ca631ea5b0c65313fd22560a58a168cfb13ec326467390fe19cc33e483d912a2d2a131c83d04c52a0e72a865e8d9b1b34541483594da20d45fa4b49999a197a58fc3c9158e0f12551ca67199e1d3466b8b42898b131447b8bd31572320a4dbce93190e2f4c52e8c6d190507ce4db81f286a7002c41e897f04c60d4a527cdbb17ad27f66dd8be493ab36ec4ea49cb9b722f92390c721139527263908da48aab15544e549bd8aaa3692296ccef0a5913b667784ec8a37146c66244d989b2331241ec4d9198d002e26c800a8a6f14dc41e48878a6e221a2cec53719851136226859c8a4b113429244c5898a16722b5c14b0ad5202e51d880a92bf0ae470648fd92022f7a435ce6f14e10f1e3d083c68a031404537482384fa257a16fc2df14c51e765208c70864f0c9c53645e5920a17923bdc8fd1691102641584088287050c5384751893239423a7cdf114e102e600f80b88bef17dc533471593de38ea384c86b14d11b5e4788e388dab0a7c61546ad885a1c522ecc27d0bb11a3e3518c8e8acb2d8453845619a7229c2164c2c902da00d2151c901054514e6411874e89eb1b5c53641f392fe07ca265c31517590e7e13689fc86a726e427a41f3963e13d20c6c2c30f39047e08f8c6d09b613641cf811f18da136c26c818d138a132c08f818d0d9627141a981f31546300426241f394ca05640f98c6d09b6136466386ac86a7047c0c686cb138a07cc67c8a71147a0d4c30e8e2086a70df4532824d18da136c26c8045089a2a8c66383530daa293c63f85390ea21ab466d885902ae054c2b089dd1a622e5a2b0c94914d5132e65c8cc519ba) (ReplayFast.packedGroup 6 0x32e415e87ed1d36376c0018a6c852300945328a6714d236bc15e40a99b3229b2001c1b114de29ac14c8375013618244d8847307a239d432c88fb0bd6177c2a78003058e2e5c356811b078602a40ce40038ee6283470883751cc629bc1b189ab107616d4148862b013e3a140018d11080a09cc6ab43d194de29ac14c8375013626c473186e111f60e5416382c5057e1ab469c439594d638443b98a0d1ba6365c1b189ab1076379c56889db1bde0bd46618c6917f62654299836b10123a346f98e6918761e6c54a8395131d0af6536818314de29ac14c8375013618244d882bd058e0b1415f86f1119e34e215eca11136218242e18a6b06c626ac41d878511f617a43b98e810f7e2d6c3958483090a118431585190fc617643bd8b0a830723ec6cc409b94d60c5c328402594d229ac53780251bee1e344da809b030629ac1e88a6c830737dc0c188f514d9060e5378df7076610b42a3856e813711cc34f8159048e2fa45338c99030608dc2f4867d0d7d00965348a63057a102453686c114da29943868605058629bc5358299085a0dd41d58bd908e600942b48a410f3a1c045f18d79036209cc04d4025804a29aa360ca650bca1b045208d7316f51b06535855d107607fa204ca69057a29b453581b11aaa0b0c2ae8013062a2eb40ce43d1858629bc6fb8473145a23d450687731356157441d8e8115a2181447d891708561bcc4d1409b813615da0ffca3d0f7d00962ae883b14de10b41d58867023615bc161829906ea31743868e1308e606c40b68425147a255c3bf8be307a22e4c01281fe82df0b0c5378a6b053210b41ba847102dd0af65328a6f14d210b4535829908e6298c53382bd0f3a181421d87290aba0b0c1ba883b14da26c44d58a110b862b7c2578767102221dc27c875d08120ce41d5808b0f3d0af65348a6714de10b45358299058611c41ba8a6d14de26c44938a6b08e628444d5816f0ee617a468c82bd12861e7c25c86c882df249c5358a6f195611cc1d58bd910362cac0458317062a0ce45d6816f15ea1c1a34fc47303622fa4549465d8b560dca314ce111c51102653385e9136a102220dc4f70cb9102634f8628873f32e46bb8e4506150ba65338a0f11f608dc48b8693184e0ba4093432f9ba625fa17bc60b172229b2148cde713b637bc6618e2883f3333466b8a671a8e20345ef40838a4a297203dca71142220942f740399b0a00e403d814b142d00e6533803914d229c447d81f913ea10240418bc1093e20ec10941f980f601144d38a71141e23ec34a8a6b071207e449087eb19be11dc49985cd14de0cbc6a58b691d3a0bdc1a087ef195e1dfc4058dd683f301ec6c2849f15c900e603d8a7103f2299c47d8a0f0fd629bc6a586950106337c01c8d8514e207e447d89a7058e01ec3608cae80733614535824d0296048c449803905220e7a0fccd8500f6127c572408393ea1a54507876080f729c404189f500f624046c28a6d141a34a441281bb1afe2e32055c3e103f1020e5358a6d06f229c4506841b00f6240453287a30f5229a467a8109154e106c5348a6d14d63aec6c282c700f6127c0098ab304da2ec411980ab010601544ee4aa799be379220dcd5314d601ec4808a651b0a269c6578419083635ac5338aa7037629b45388ebb141a337c6eb4d6b883610644808a710d2a283c66f8a911d7629b26a9cd8514e228ec535849f14d22acc1368da716f135365d88b569903354c5344c2d8a4e1f72609c499093e32ba405ca711476202c2f989a704a6185473b4a898ac630b22b3c567185925fe6cb8de712fe29b2041cc13095101ee53888fb14da29c45448c8114d20df40418a6713fe209441d807b14d5020e5388695189a28442978cdf14d6020c2e64c819512361424f8d4c951329b45328a711d7628345448561104a20ec41c883714d6149c1bc8a6b190212dc34c8a6902122e5c5c287b89903388c6e24a89893e2a246404c3f93ee382c4ca8e851d0e14cc2038c3f06d532066c28b569567004400b82bf13b9042614d829914de173c4f88108951329c447d8d85151229b45388825141a27d46bf8ab3189a39345334a8994da059c0b28a6514e23ab451d8a8914de23c47138c811ad53aee5388833147623ec4ff4a8982c6057c75d497f9b1630bc6cf89db12fe0bd46ed89ed100a26546858e9309c22a145444ebb9d0629a2756cd8502be058c535855f14d22acc0b3816514ca29c4756815f02c63a0c5344ead94de23c44c387dd093e084c15f8b788e5729b4508872a8f731f743dc8eac98bf317c53849f3932a27ca75cc36b09c104066be8e8d1012276461d82f51cd2153473c8100856f261c15b4c13972e304a546ce95101120063d2880085a70b4c5464c8794da20846434ad395a6109a1a4c9d515a50d161a2834914f53ab64c388cf16553a6674c898e8737263c1cd46bd8d761af4436477994de110c3bc4c3f987e3ab275bc90117253a2e4ec889f0a7a3a2a73fc9951cfd27ce4f984e09c1727dc7054e059cd215346f98b47132a381275acddb12fd3ace2a1870295132a241b54eb186d614ca757c9f717f61b8473a4ead987620247348b469d5730ec7468ea99cd237ca750cd830aa925fe4ed8def05ea25fc745c9ed18d226546be8e7f89c23a344f94e2985ea31a44f68d7d1c1726547468e058a6627ce404836a8737)) (q (ReplayFast.packedGroup 6 0x17640b78a69000629b43058a670c86290c24c83a68c8706c46b4460b9066182c521839c8c17284441987a5136223c451d860b12e2188430c861f1b3a0bda1ceca1111e20e74305c751122d17660b7800309a629922dace9b100a35dc7498e9117f9134e4d888f10f4a28ec4c38656888b37d42a68e7e82df000c534844502dd132e1ba801306c60c54549429183f20a4471d8b670a6d1116535832f0702127c1d38a67073a29b21d3c9b111e2091c5358375036234c46a0862102ae054c61287dd118e228c2af828d17920bb451c81791ae10e7624f88f114220e7430c861f0ca635fc48b886b0d4a1e8c510891b186d0e7647889b1119a1f743d487a310d619e43298e430a5d0e564c3860912f10e061c08b3f057e297c54988c5062e038443a438186ea0d940098363062a2a4c5748c25036e2a6c0718706865f0dd4161849902b206345c28707062a038c5aa8a7482df365c65c8beb0106330467c8c7f18d6395453288d117be05bc6c18d8b1b3e26c400189870c1223c44bc849f0f2e0b1c74a8dd30a4a136466e89b9185e29a4535837503e63a843898a6306c629b441d89ab062606c41358de90472076c2cc832f1bb620140c880f718020c2a197ca6b14da0dd44d58363107623c44d88cb90efa28343b984f51d0218ac58a809f0eba350c19687ed03a607441ca8e6d06710c4e53687a30f5218244d88a670e66170c33c8a110f1e150c39585fb0cfe1b143f0839d057b0e9c257416f94d629a41ba82c302de0a960d88499033a34c4265836282df299c5348a6b09320b0c1ba800314c606341b18a6d050e004c41d8315175a1c1c13988f1001225b43d487a310d500265338a6d142229944d888f1130e182464b8ce900122a945a88a2b095e27e42a08adf0eda19fc33c86eb111a22143768da2815335cc5ba404389f219e2012c807110d000e5388a6b000629a402180251bee24045248a6f14d60a641ba809b0151009601280030d521a9c02187a114c629a453280471ae61aac305816f0f42298c53286050e1a29ac53783ab178a04943cc842d053211cc1ba82c318ba190c33489270f3e12e453684af1362104a0b7ca6f085a298c535829908e60dd4161892714da1dbc6b985b9136a23642698a0d0ff218ac2a7404394de29ac5348299004a000c35386a916120dd404d80431bee2404054861d10e1010e5358a69004a000c5318a65008e05bc5378025000629943028a630e1a29ac534829906ea11cc21682c30756219c62e8a1d024a046c70986430cd20b0c21683750532126438d856f14da0a1c25986ab12ba1db4021416f936a0b0c30283750dde12645c285051a220d9441d8a6d050e28343b988fb070102a6537847306ea1e3444b40478c0a1a9c3548b090dee21c42cf84ea80870c4c493400394d229ac5378473000637dc4808123004a06ec123807908860a641e088bd17d20dd4054849f0282010c02386091561011e023818100522322054ca6914d629bc2398003145a37dc4808025037602a46b48a6682832c94536400382de26c45378a6b14d20a64012847314c6299430480030f4a28ec6b986f109ce11146598c9f139a274c27581210236250c25a82e706ea2e5c655879f0116050433f40039ba6149465c84d90106337467c89b9198229944688c7f18d639545ef816f1b0618244d88e9514de29ac534829903e63a843898025037611cc7318e1106ea000c24f8491092e0a94001816f093e29ac6e98525197213640418cdd19f226e46608a6511a231fc6358e5517be30bc6c186091d2a29bc0f98ea10e2600947318d970dc20cbc2a387ed1d360af46ed88fb156216d4536432f8c12299c35286a31c450a9673a88fb113a385449887a91562249c176840914ce0c1419787530e5e0a9405c866d04b605fa2dace111ba6379c4ed8def05ea330c6348bfb132a13841b588091d1a37cc7348c3b0f363a64542454793621a9435186b3161a21c2001ca6f14d629a414c83750136374c2928cb909b2020c66e8cf91372330453288d118fe31ac72a8bdf02de360c74a81f31d421c4c01284850fda374c6cb8e9b1bb6299c617800314d914664c782f51876154c4fb8e6913321b4a242c60913621a94351878f0de2327c28c86a50d461e3c30489b114da1a8c583848509660b1433c865313561db4436848d13f1146647d8d9914d912363588b50890b360469c416f893229bc534842d14d60a640b78485091a29b2269ca0d0ee626d447e8e1e891b28343b9883311b226d43d288fb075227e2204c6a5081219e2242c9b50aba0dd4161883b14da26ac3b98a0d15a221dc47d8927085624bc68c873888131dbc2044483848e134a204c5b9136a1ad2148ca1503f100965388a69004a0a442048a6b14ca37dc4808a6f08e628b424f8a6d07a21d6c12987a91845102601282910c12127c2048025052229a424f8a6d14d60dd45378609053211cc15e889d11f624c450687bf0f52337c3dc865315b2123409283c0881322743d48a6d07a317945bd42bd993e3752148c499004b00945358a69052228f430e837514da1efc44e883b0f550a465378a6b14d211cc1488df7145a24040548a67036209ac52f42919ba6149465c84d9010633e40f98cdd13723a84389802514d2330463f8a6518d6234472a8bdf052236bc6e98c2f1b2e360c4688cf91d2a) (ReplayFast.packedGroup 6 0x380442284af091a21e210ac6091362170c3d28a3b1ae620ac53686d512922844219834f095e13ac5a8897d0e4e262c4c188651b2a19fc3b686b10bae12aa0a3ce751cc629bc5368de7116a276c28c40078012374463f8beb0932051c53381b1090631ac72a8cf91972299446887ed0e9a020c6608ccf19ae351c6c68d971b3e06446ed852509b233744dc8c2f000e39d47088e6314de07cc7508713000629a46c18a6d1bce22d44ed8def1586085417a847d1876263c6be8e690aa627dc5a3820d9332215c36e836b067d051e00388fb1b3229b2003ca6f075612641068a6f075612640018a63000e051c536400794ca05641238483085e048c0dc81b705ae10940038a69051e26ec53a420d94ce06c413c826b0f26067411c816d0846103c120824b14d2366c1f68bd9051e12a404e832d03a6073c1e44147800608344128a6f075612640ac8247090610bc0918243037206dc09882d708ee10941e48a691b36051c228420d9422000c4128a6f0dc226c47318c6b14d2360c21688fb0ee617a45ad83f517b20a3c34888fb136217a45088b5b1c2200246e88beb0a4a32e426c808319ba33e44dc8cc111a231fc72a8bdf185e000c45a8c011b2e362c6cf81791bb6227c63488251bce25246f78eab1c22000c45a8beb18fe32e467c88d11802020c6608e5517be365c6c58d9f02f2376c6f38def187639a43b9852509b207cc66e89b91d421c4c61789d905ea227c6348bfb0c1226c424c899b067e0dac42b8e891426154c4c782a5036209ac0ce8bad013a08340fe8b6312da21aa106c5c308be12bc4d18e590fb61af20bccd97069100260018a63001208340bc8a6d14761e9446c88f314462a24093417980120834478800313620c4c24f839514ca29b41238a6906ea125c248849f11e227bc4d88825073a04c45338d311a82188461288c711460a3449382ed060a05e454e4313866e002410688f1000627bc4d88a630f2e29a430482c70702143438d8a6d050e04c4189826b1bd22bdc0ed85ad1d010cde532838114d10cbe534847305321a0c18284c2852319e43c2420d80060cbc004820d14de06be47d849f13620a4444e8c130c3e29940d78a6708122862148c7a30f5229b441287730bca283436383d10956212c18e420d80120cbc0018a6f08e60a4447d84970922127c4d885ff0c1232bc5348c9f12621e8c3d4829906ea249c53687b5104a28343638a671a12212c182820c852329945168a68841b33dc33f41af8246091c2398d4119a2188419b40ff99f232e45ef81f905223244649820d035e03fa1a4ce9b100a03dc185432f80120cbc1a48daf14da12145324349869229941978a6d090b23ec321839f9b32299a1a4c009065e3a540018beb0a4a32e426c808319ba33e44dc8d971b06357453488d11c2223ec73a8e6303e63a846608c7f070231ac5368de71caa22d450683a91b322f7c5338ccf0cfa1fb41a48ad313ae2b0c17a8c691afa0e7c10a8ddc873f29bc7088e631bde30fa197c0090006298c19788b7105629bc239839f0f4a28ec4d88d73195e13ac2b188af11b229b21cfca65145a29a2197ca6f08e60cbc5328a2d14d10d0e7318a6f14da379c45a89d7158637bc17a8c6918763812197ca6f08e629a45168c6b0dc20d0c5f58525197213640418cdd19f226e46cb80091b0635740f98ea11982234463f8e5517be0d245348e111cc63a540018a6d1bce22d44eb82f5073e29a45368a0d0ee6209469889b10bd21214627884b0e9619fc143809f0d760cba1cfcccf0cfa1fb45698ac318d22fec4ca853306d620247468df31cd230ec6f782151bb90d0e6cb80091b0632e40418cc111a233e463f8a6f08e629a45168c6b1caa2f7c6c58d9f0a4a136466e89b91aba07cc75083491c221b847318e950006299c666865f180216d41528ad314da379c6ee88b513ae2b0c6f782f518d230ec5fd8e691bea2d1c40486dd06d614ca197cce10c990a965f58e55199a32e432f8a671b2e298c6f88ce515fa28241c880a989be0a0c1cf400994da00243b98a0d136a000c4128a69015223641878d1d17ea212c4238d1305ce313a054c2c306ea0a9453388fb0d690026534847109320b0c1ba834314d229b40018a63044a02a4531800314d20894536882509320b0c4d58375170a0a941978013062a2eb4383827314ca0c4c004434394ce34c40d8826b105209e43c9819d054a2ad4532816d175a09042af83b7051a0db41c984d314de11cc2168b3881530d3c3058a650e6602a43d08d7a844b0dd4161849914de11cc21683ab053235845f1816d02d60894045855f068505be1398de8800729c4001865102de28f474f87a30f521aac30e8e5b11e229b4297891d10462dea34fc6ab14ad194634f8a670ca2000c41484d314c91a7e0b786510d3e000a1dfcb43173a0efa34fcdbd14d90efe5a1852d15fa216432f43099b2e360c0418cc119ae351c6c58d9f18fe201418480f70aa10e9e6cb8cb918761e6c6fd8dfd152a263c448888b1a8a0efc1d3467d9b2e360c6c58d9f14ce1d346678cb91d360c2471a87ec8caf299c3a68ccf19722fac53187ed1aee2b8c4438db10516201a20ac98f082a37d2328c16f000628f453688f114d629a45c2883b1726299c4d8882914ca261c32b87a90f461aac3df45d98b96399a0b7c16f14e10e9e3f6839082df))))) (q (q (q (ReplayFast.packedGroup 6 0x145a1afcb171c950cfe5a18b490a5904062e184ae81bf237c06f403794ca31ac4688a8280131da408040079d36376a001c007000600241af8a630012001c0018037067d0d7e51e86a109e229b201bc61d147a29bc4d88bb718de299401b81230d421ca43808909120229b44a4882714221f94275878f078613e46c981fd14d20a6c2c785850f9e115c6fb87cc86b311dc69e433f8012001c0018a3d14da20945c9400991f600240038a3d00062e1c3d187a90d5629b441287be861329bc2168a6707562c0c2bb400994c6001c533882914ca00241848a630006001c5368a671052299430e80090a1a28f419f86a90d4e1bdc3c7859f0d561db44c28b41028d0cfe2868a3d0f7d0c2651e890712d22edc602869e828f31ec50689a3109a2144193859a8013000c0038a6d147a1bbc28687be800f0cfc004804314ca051c24f8003048e001c4f783090c42186430f8235105a04c4536430993de0c243d187a90a1a0a445364309808629944d88a6d104a04c46228a76808726c430485c280130c240a3849f14c6000c5798247067e26c400389ef001229b44128b3111e604c411a8a5f0c4209cc4a484af1632010c1d24309867e0c2400388f11362298c00189ef0012299439986090f2e1e3c4178a6d14222cc42a1867f129216b45a585d8867f0cfc5338147093e2bca19fc33f14c6299c0d88147093e001c532866d09ca18241358de917490cfe5338147093e2bcc0048a6714c6000c0038a65061226c44788797058e06c40a3849f04d614346f481db13de298c53685ad0cee363c1438e808613000c0038309067e27bc3a8850d0f0a29b219fc147093a0c240ac8a6703620672184c14714ca0c2419f835904e618246748a6486b3127453287070c42258c2e1433f801229940018a6d14c6001c4f78a690586143459883091422051c24e833f1b1e25241438a731696172c1ac82730c122d421acc7070c42399a19bc4f70bd2312c19b862111b50cfe4f78a650a1a2cc45088b210cee2d2c3048a650b9617745a884e30e621c9c4cb899310ca19fc22586af0c010cde4da85e90c990c260018a63000e29940048147093a299c0d8826b033a37a43108af714da29a4161850d13de0c246c7828703b616b4740430983b619da17bcda30955082610484be82f323c41ca4147800e000c47589ef0a1a31ec536400782f2000c0a38007093e0bdc18483370c42182430c861f105a0cfa19bc003000e051c19b82f6867f29bc47d8d4b1a12277c23b8d3d14d10cde24f833e8613127c50c86a508121a8c30f8e2285ef051c17b8e1102f2000c003849f1d2a2fac67c80091ba229bc2928cb909b2020c66e89b914ce1d346608ccf19ae351c6178c011cc607cc750871314d20c246ed8a6d116a276444f82f518d2108461d8de71bdd0bde53781790246091c5318003028e001c24f835906be0cdc1ab839f074e188430c861f05ee29a21d3c003000e051c24f8a630f4a26c4273839d14d90bde4158a6f08860bdc1ce8a6c85ef277c17b8477037634f21cec7a507390e7e3d28a63116e26c43048d73195e0e7c5348e4709d622fc31a85630ee90d5e3d289b114ce17c431084e714da23645448356873f1e944d8862109ce2ecc6b9817b14d213ac17684b5051e309219bce2111f6188453685f1073d05e65f58a6519f2001c0048dd10c12000c0a3849f02f22994003860914c6000c0a3849f136220ac45b87a51ae6139c2758563115e236453641799c220f4453288d114d231ac6c18609093e3a540bc8547143105e63a68a6f18fe32e40418cc11caa2f7c6008d971b16367c0bc8ddb0a4a136466e89b9185e398c0f98ea10e26333c6f88991198631a45368de7074e276c19b43d1867e299a1a4ce6908890cfe44e8a190f461ea433c433785ea10820a3c14719f232e45f58083198231fc5318c0115e6299c6668cd7067e051c19b83d1000e2fac0048dd10006149465c84d90106337467c89b9185e365c5798ccd14ce3a540f98ea10e2629a46c18d8b1b3e0d246ed840e867f0cfc0fc440f94de1b84708834287a3051c2428a6c828f001c0048dd117d631fc65c8cf91b2e29946c18083198223446358e5517be362c6cf8a69180205e46ed8337028e149426c8cdd137230bc74a81f31d421c4c53786e11c220d0c00143c7839e16720a3c00711f6299467c8c6b1b0629a419b8e95001237445f58003078e31fc65c80831982234472a8bdf0a4a136466e89b903e63a8438981471b3229b20a3c74d1972365c6c58d9f180205e46ed8e75185e38447318ccf1be226446618c691afa051a1e3ca671b3229b219bc007000620ac19b439d91b20d3c1abc56709d50cde51d8e211b5e0a943108cfc854b28ec6844007800e0a944da800314da28343b987a511f60ea464342a5854a056419b85f114cd0d266008cb9100a0c246858e930c750cfe2a88d470b4e391219bc2a514de0eac0018a63000e29b45348123085e091c0ac8499058608d41218d61037206dc29887c0862729bc2168c350e1e39944f042a58006001c5348499054a000c0038a65042a298a152ca67036209ac11c824b14ce09ac13c81b1058629bc21683ab105629b44d28ab7141a1dcc27d8ce1065a039c1ab8b03060a133a121c6091362170c3d28a3b1ae620ac46c8a11069e13ac3e2886b13be1a8c3b68b41078e) (q (ReplayFast.packedGroup 6 0x8ec53181f9135228ec533826b0362209453785e50cb210dc3d288d91ae62adc1cb819d0bd62a2437284ef1aae107414d840503ad07e650688251476239c0b98abf0c12355453188b70e1a15a41cb8e2d1c561bbc6698c7d06a2343c2c184fb0c2216a42cd843110a2137437241c591f6071453685e917b507160568a67038a39d47318e110006379c5358a6d116a37445f58525197213640418cdd19f226e40f98cc10476234463f84bf1c761c8438989d705ea1fb46c689a1158631a46be89f703f231ac3a68ccf14de22ec6008a0d104a360c42988051bb637bc61d8e691cf22d1c106899b0aa614cc4c7836b09fe215c6088c351d120c9c68a41c591f6000c11d8a6d14d62834412871d13d6279451e87bf0dde18144b98a0d086e1cb43b98ce90c56235c3f981c486a329044d48c7d0dfe1eca199c5e90cda13543308273163908ee0568a6f14ca000c5b5823a8617209453642af91f619642a785eb080e280400c82e4847729b45068a6b104a2994056823b11ee056412381f9046a06ec4b5823718a908ee53280ad14ce056412388e483f306c4135823a82e7279415740ad815a29c2060ccb90106330466b84ed11a2149426c8cdd137231fc4d08d8d180202a2056c0ad14da03040b98a3b11f626a46aa87af195d05ce05680c102e629a45368a6f14ca048c4198443000600bc194830a8183000c1cb80c114d61c6c15c8a688183000c53488bb14c602b456a83751ba232e40608ccd066600dc0418cc119ae29b450881f9104a0e7c67c84ed0a4a136466e852d1b06362c4e48c630016152c39089d518d623447088a6f02e61b8474a8c7f180202a442981911bb60d0a199c17306a207e40018a6d015a298c0b98a11104a0e7c199435194d610845344333904a091c537812314d2110c0178329047218244d888fb0bd2111430d87e912ed0ca60988477089507e665c852509b2020c66e8a65198203046668cd7015a31fc6368e55077e002c2a58003074e33e40fc87211c2229bc0b986e11d2a29a46c188bb0702362c5358dd11392275431e83431bb620141a8885282e702b453688fb1b310306531800314da02b40608173065229943ce8833036228441ce8a6314da02b40608173065223ec199439d94d623ec5348a6f053228ec48b87af0f86327c15c819d06ea34c415382ed004f009c69c4333815a29b45328a3b14221f143d789a9195d0ca65348833147628442108a6b073a3924579430b94ca10845358a3b11f639ec2124173906628ec55488fb1cf621aa060c00314d20ae42138003015a29b45088a6f01821b845f58525197213640418cdd1d2a0ca43048a6314d20ae41cb871b1ba2002c6c189c50e9a23446608c7f02e631ac72a8aeb1686155438988fb135217a4412856519f2351c31e8333146230046c58abf117638443b98b5b068625246ed880510a60c2c6088c0f0b5216ac1b9880713461f8c3f986bc884f29ac1ba87b6873f28f46378bb71c910cce2a387c4865329bc5348a65084229ac0b9c8250886091c09182b9036228445f78af3147a1a8463b8eb70fca099c0f4828f00ce0e7a060c0ad14da23ec6cc40ad9972333c533874d0106330466b83330caa00dc6a381b1000633e45368a6f084e299c65c80831982333c66b874d0666351c67c8a6d08ae29b44128a671972020c6608ccf19ae1d341998d470362000c67c865514de31fc53482b9015a234432f8e5518d61edc12383830246298c3868a3d11f628344d487bf0e0a39f437b8c0a815b000c53482b9104a299c0d88ccf197231fc5328c6d0246091c2218e550652197c6488d6f16462b8c2d687b711ca0e0c0b982f10352030403c80ad011e11dc6f68a04884f29ac2398be9073e005c22b8b36806f31fc01b440f986a1c3c6b64333866629a42078a6b1b5e109a1a4c9d918760bd41a4442780060ae41ba87b6881f0ccc2078a63099a29b2207c0031972020c660852509b233745518d831b16272453488bb091a33e419988d114ce31fc25f87ed10a62014213800314d2360c6c5848d0666234465c8c7f090a020c660852509b23374551800b0a961c844e4840f1d2a1272266ca3b0c1226c43d288d91ae62a2470c44bf9caa2bcc635449d8572384453786e11b1622ec5338cf915e60e5c635871b1caa37443f68853100a376c1a14485866636bc5368a0d11f60ea4708800314d20ae473a88b51972020c660852509b23374551800b0a961c846c18d8b1392103c45d848d19f20ccc4688e951cc629bc63f8485072e31ac38d8e551ba21fb431e885313b2201417a8ddb113e31a46be8c3f1bce37ba246ca3d14da000c47d84571c3a29a4163848d14c629b41998a3d11f6283402387c4891b29ac1ba87b68907299c13581b1003e00840568aab05c9115e51d88fb1c5638747168c7c86672994533845715e50ca60918cd106520ccc5404457947a18745378a6514ce29b40018e531b0e327c2288a6b141a23ec51e8e3f0f8911460d88a6908e638ca225ca6f03722ba45258e72888b18c444c8a5e88671c3c3c044259352299453784430ffa133423b89710c4234f2210ca6f08e628b20fcccb90106330463f8a6518da39540fc440f993a275445d8b76815332e45f58e550cbe02a453143d180f21de21d3ca3d11f6394c5e8883b17dd000e0018a70874b1e1c257439f848e) (ReplayFast.packedGroup 6 0x26c465787a30f5221ac53381b101f1014e2218c9f0bfe2992018c243141a23ec0188cbb0c3a014c3e286a70d52388a047cd6714d1014e4d488fb006218740298003004e29bc5358473197608bc24b849101f1014e53386a114ce1ca45c44031848623ec4d48a0d1d2a30040018a691176360c2928cb909b2020c66e8cc1004e31fc5378cf9093e26e415c849709220e5c2d188e7040e11dc13c8a67199e1d341358cd71a8e362c4e480f9116a014c0188003048626a447d8027093e125c248839714d20ae42d18207141a239c23b827914ce03e4135874d199e33e445d8a6f197218242ff8e15011e090c4d48a69004e127c47d8a6f0006125c24883970572168c1038a0d11ce11dc13c8a67035e03e2047cdd1016a091c3ec8123162618d431b81e9191208640bd808f05de0bc41bf80ac816b234445a8d8317d639d474a80fd1b5e3842018ca6518da091c091844308a22c4c641865700f237440c5885318c620146ed80310f4a3842018cd830a4a002c26c808319ba27144dc85551982335c6a38d8b1392275473a8e6314de3a2c018875280a7000c4d488fb004e127c24b8491072e29a415c85a3040e2834473847704f2299c07c826b14de04ec00189a911f6009c24f849709220e5c53482b90b46081c50688e708ee09e453380f904d629bc3048e1500a6099c3ec8b13051e0a541538c2480a7000c1cb8a690572168c506824311f6009c24f88e7040e09e4533826b1352125c248847701f229bc3048e1505d211dc001839714d20ae45378299109e21541ba80b5124e31743848e2500a63832174cdd111a222d43a68ccf19f239d474a88bb1b0632e45f580fd1b5e384209dca650fb2048c221802f16260f245c0815302760a3c25482a7960a1e0207cc39714d20ae45378a6b05320dd41978a650c12385449382ff05fa0a9c535808b069a03e2153c55b02421004644427991f63662005c4d9001508ee6088c0f100e16a432e40fd9cc6149426c808319ba002c4e289b90aaa330466b8d471b1627244ea8c6313b20bd46008a6f18fe31ac01b8d7710a620146ed8e8b04763a141fe80fd09fd097603b84ac84871264013420d9bde2b0c106423b9cc629bc44f8991045731a461d8d7d1cd227dc5a389f2844b362c5618d9f18d220143b48348842b188430e85f0841b11f41a440ad80a6164a054ce751cc629bc6fd8dfd152a22d44488d151ba63ad202bc25d0d461a72013c003015a02a402b8a6314de29a414c8225004e07161ba809a82370b3c0a340b98c0a056c383405794e2298c00180ad015202e453780570762071453382150f3a24042f48a0f14da20cc08d80ad083a015a08dc9a90e0e1ad457882730ee2046c4188235041a096c5c484530cf215041ae84dd0a46226c190421594de02b402b89010172299c2f48a0f14ca05641238d9d1352303411b841b07c50716167814680af071405c8a67000602b4054821500ad046e53385e91062283c0dd8ae9068e12cc5a585b90cc61ad43b88a7e80af0b3c537847314d210b41ba8bc50c122f8c620811b14da12e418a831700ae23ec1398973071508565338a0f14ca056412389a911f6367451d8c8d122e0fe417441c5800602b416780a9028f0e5c38d40b9800602b405480b9028e29bc1d883b314d229b4506829915b60b3c1ba8927120211cc698826b01f609dc02b88f50966156c35581210ee20f0420380908323331c2ad414794de02b405c83b30362000c59b80a88173000c05680a9017103ee0d88d31175a0672029c0fb00a612b205cc14714ca06c41678a6f08e629a46af8299085a0dd45e281d70c122f8c25c80b904b629b40bf8a0d16961dac4a888fb0121051e1678a6f085e1142013ca6f054e29a46af8b1f085a009a054ca7114d223ec05440c1935217a45ad40a994d6298c0a3823b042a2fac65c8a63000629bc0568147038a2dac11d88d10106330463f8c6b1caa2bac29284d919ba0cfc6c18dd10016152c2aa87130456333401b8a6b0a1a300421683ab0dc2398c7088a6d1bce22d450889d7157e392417a8cf917be02a40608d8b10a606445618ddb18d237bc5fd8c3b1cd237d4746899b135217a4299836b10ae3a245098553131e0cdc5ad83f517b20a6c10d831309fe33945fe8c85128a235c46f86da843729ac25d8a1d0b5a086a115ca6b0a1a29b40d8826b1422392455a82410496090c5358a6f163e29b413c8397085a0b3c6cd83ed17b20a3c5d68361102a13ec30489a906662a2c3f186bb0b5a19fa0a3c8fb14ce000c0e280ad14d60c2c0a3826b03620e5c5348ab709de0c220a3cdd119722fac0418cc10a4a136466e8aa30016152c533874d199e335c5378003038a02b45b580370caa1c843898a6d141a29ac45a8c6b160238441858c010dc208ec4688e6318fe298c5348d83163e18f46c586091bce276456182f518d22fec11584c110a606446ed8def187639a46fa8e8d133614cc1b588571d12284c2a9898f09fe33e451e87bf0a921aa437786f70f1e167c355877b0166051a115ca6f085a299c13583ab186a1c3c58189e1196e0c9a07dc0fb045503e6135822b01f2319c03b41c5838a29a21a8c6a70f7d071647d81c4864f0a3c5d6420d94fe25943b886b4838b29b40e285e917b5071647d81c483f31c3c403800505c907160e280ad14de10b40018a6d14d6))) (q (q (ReplayFast.packedGroup 6 0x29b453282cd1a02138c2a1867f0d0a16b2057ca3b02c629b45068773104a056c0b28b2f093e09b45378ae7015e234c04f8a6d0ee60f641f483eb0b3a075c0fd8125193e21bc0d740af8baa2ec457480af173107e63db8365050e21bc0fc8125048634043c788cf13f236ec0eb41f9934e29bc1e183c5193e0fd40fc8d008413299c0d881351732090410481cf040211e423d83d7042d082653783ef07860f1421f83d507ae082210dc3d507ae08241f64217887e075a104c399096107e62f38b5a83a7085c1e2845d07ae12c20d7c2431a01067e5f585251972002c6c18cf90d961364635844d19ba26e42aa8a6f004e29a400f849f016a28ec0428dd10e2602a43708a6d104a059474a8e111802298c14d8295033e0ae416c8d971b56357463183431bb620146cf8d8b02ee30d438785a7043612b20cfc027147602d40b18a6f14d20a3c5748b99049609045d884b5053629b4506877317d6149465c800b1b0633e436584d918d6113466e89b90aaa007c24f80851ba21c4c05486e1104a059474a8e1114ca056c5978a2b146209b46008a63015e01ac5648d97035e11dc23481d31246207c19686a3110221fc6808983102e05dc6c5863d1b3e0d0c6ed8805061a35141cc819e835f009c51d80b514de29a41478bb1093e058c536801f104a02a43b98a0d15d22e64057806b1b36092c1208a6504da298c6f484b50d22056c0b28b2f146206bc537828f176201ac1368355033203920d7c365050e0e6474083ed10fe21ec2ce8125039e0cb412184ab1a0213746768a8e833f066420f40af9b36092c1208a6f10ea2b9c1cc8bf707da0892042ca6d02be058c23982991b02157c1ba8bb10412021444140a9803e28ec01380b502be29a40b18a6d116a20946f381651d2a38445978a2b1462127c5f585251972002c6c18cf90d961364635844d19ba26e42aa8c011cc629bc5318e75086e269c3b98a0d0cb20ea42f5823b02ee362c4e489d513ae0bd40548a6d0abe0dd43d58367150227e2054cdd10c7a2b0c6348d7d035e30fc7428def080e376c5b781f880ff04f419c405383ba09e200fc2a714d629a41ba8a6f038a009c5328b5904620a64239826d134e23ec65782c7003e17440d0807f15b2292c1f283df02c634ac02a819f0c12014c3388927015e0f040bf834104b620ec684823c80ff29bc2e889a7046223ec65782c714da1dcc5358375038a0a642398a1d00fe269c47d8caf0f461ea41638be50cf220ec167407f94ce0ba40b1815b1762157c03f8e150225007e1538a69134e009c5328b5914de08c447d8caf058e1e8c3d48a6d141a38446f38e950a4a32e40058d8319f21b2c26c8c6b089a33744dc85551ba61c4c1368e631cea19641d485eb003e19e4134401f94ce333c0d880fd0c7a02a40fc801b003e17dc3a9809f12fe0e5c3f385a309e90ba65338135036229bc5358473143a17445368a0d06ea0a641368d4105d207740e7833906760cb441d855f013e1d64027834b05c90ba6537805310cd0b3e41c85270f7107e667c8ccf01fa362c53381b10e9a009c1368c0114d232e45f58a63174607e44028887188d0a9e0138a6516b236ba13cc1c90479090e307868e846329ac24f80b51476058c0af8d810952071653582990389045604e811484571aa441c8916844b07740f0859c841b2b241cb8360841329b41ba855f118a34c41b3809f18a6299a0d0cb5702c624da012cc6b17d6298c66d8024815b048c0d080ac83d3157c54f41cd859e126438d41af893e28ec3144191985e08920c5ca6f085a27820bbccb918d611346608a650a6e14ac0bb40a99cc6276c17a8e7514de02a46ed8ac31bde08aa0bdc24b070d05de6a38b9d19722f7c6a38d05039904ee312862281fb32e460084c51982335c5f580fd1a8e13b4002821f0e1e221a07fc247076903f62628cc117d6298c66b8d4709da339401240f983761efa057c0af14dd02d624f8b56804f009c53840ad880e082204dc82518f500de5378a6b05320dd46fb809b04ed00c638481b10c19009e5368037006229a405a8a65084229ac4128027197602b423b86c6816b000c5318243006e0e5c53482b9008e168c65d87be815b29bc5328443045e08c469e403791f6000c1cb8a690572168c0138491092e360c5f585251972002c26c808319ba271467c89b90aaa090c24f8a6f00621b8474a8c011176330463f8e6314c602b445a80fd048626c40188cf9004e127c001839714d20ae42d180ad116a360c5f585251972002c26c808319ba27144dc855514de1b8474a8c011176330463f8e6314c6234430484cd195e385470887a30f5221ac5338ccf0e9a335c6a38d8b1392275407c8dd118c600dc09185f102f605dc1788de7158631a41a48def1bb6201442987ed081e154201bca670e9a32e40418cc1199e335c6a3852509b233744dc8d8b1392318c00589c50aaa275453786e11cc600dc6bb8853100a379c05a40fd94ca31b40918443084200bc6418dd1065203fc389863d1b1603f45378a65088626c424f87a506ae25c44ef862106b103f670880fd0cae214c4028ddb113e31a4593834881fb29bc53284431422277c3e284770d4a1a8c5d58d3c81f3299c0d8839714d20ae414c847306ea2a7c65589270656120c0c840b59bb60832056c0270922125c534800314de29ac210847314ca) (ReplayFast.packedGroup 6 0x22c2af8339014201d4621405d87ca0f7c0b4405180a229b450689011b5e236441980bb1aea2fd447a809f134e08ac71686ab1592153c47e87a1137a1d8a028c05914da28343b98901159e29ac1ba829908e6017411589a70752019c53684990aba046c4d5883b0a920142033ce3f0562337c04b809317920d8c53384ad045e089c6444059858e0b0c6978aff113901463c789f8806b00d416382c30c26227201aca6f14da28345358375053200d41ba8a6f053211cc136842d1862075c47d808f111e269c09f8b93040e12e415740359c7e184c47d8cdf0f71007e51e800994d2009c537826d0012091c0a58e5f029a225411e8ae914ce06ec0db828f1432053453781230886052c1238c1b14d611cc6fb855f06ea0f044808093164a29b2004ca6f01561b840138b591d2a002400f80670a4a32e40058d8319f21b2c26c8c6b089a33744dc855514ca09b45348e63134e23ec6d78c131c220b1c3d487a30f6a299c66781b1026a03f45368de71b16209445a8a0d0f7e1b1c4e489d508ee00d45368a0d0ee622d46f382e7063a234c42587e70fa637446cb8dad032100d63c78527074238545ad83f500a2299c09a81b104da29bc1f083ad0b22080467d8a4b1762350401a81cf17860b92028ca1d03ae2eec028829905ca0e5c6e88d0b015101466f38a67026a06c453785d10dc209b47318a1d03ae2eec14c828f05ca374468580510056064452380591b2d02ae0138b591d2a0024531801f00ce149465c800b1b0633e436584d918d6113466e89b90aaa299473189a711f636bc6098e110f521e8c3da8ccf01fa362c4e489d514da379c41288b50ee6283432c87bf0d8e2afc1d483a1056214a4173831d05f2234c440887b1096210c2cd88df0fce28246e885a10153365c0c84085837606c460c406b8abe0dd41b6400980ce007c532802704da33e45348a6f14c6269c47d8b5916ae36bc657815b02be0b1c3d487a31c2a06842868d9b1ba234240c38de90482092c5368009043601ac14388d3013e02145f280aa810b09b453781d7051e2ec425a82b100ae026c2bb8477078d01ae5378cf9003e019c531802714ca2d645ab816302be29a46d788fb134e32bc16381a11ba209b42868d091bd2061c120824b0012366c10d8a6d02b6385404d80c108ee2ec4525828f128500265368a0d0ee622d46f38beb0a4a32e40058d830d961364635844d19ba26e42aa871314d229946d788fb134e32bc1638d9b0a1a384474a8c011cc629bc5318e750cb20ea40358287072e0e642b98ad11b2e1d1c4038a091aba05dc6318d8b001101ae536877314c621d46c78cdf07420ac4294831d05f201aa004cac31b3e31a4402800880d70ad42d6406794de009c00f849f016a28ec0b180a914da20940ad89a70ee628340578ad9149606e45cc8067010a0b1c5d9806b050e0d6c5fb81e103ba0f02042c06714ca009c1368a63093e28ec53780a9016a058c0578a4b037237a45cc83e507c2164425a8ad914d229b45068773134e007c4128165165e366c10680c1050e0e644698e81013e021453688251d02234c3b989a714ca056c64f8bb31a021ea43d186a30b7a0a4454c884310920ab46534085810a11dc23481e11246319c5fb86a306aa1e3c072408587320a1c0dc84b5141a1dcc4d38825078204940ee81cf04862fdc245878f06aa0394633406b804e09b4534887500d60212072cb630622249a060c02704da0d84042c19901c9019e53780a9004e02d40b180af149606e41f08beb0a4a32e40058d8319f21b2c26c8c6b089a33744dc855514d2007c24f8a3b010a374438986e102ca3a547088c01052a019c15c82d91b2e36ac6ae8c630686376c4028d9f1b1603f40bb8ccd0e1e027455d4067815e29bc1de83bb14d20a545638027147602a405a8163149606e45cc824b04820f7c1f283e115b229b4506877317d6149465c800b1b0633e436584d918d6113466e89b90aaa007c24f80851ba21c4c370882502ca3a547088c01031e0a1c1cb839911a6365c04f8d5d00ce33e42928cb909b2113466e89b9072e365c6ae82870372002c36585550e26009c1368a6905b60d546d58bf718c607441a182051bb6333440280fd1679019e1b1806703d6030463183431bb620146cf8d8b01fa05dc2198ccc831f06e4136836510ea09bc1b082db00ce13bc0c781eb08ca08745b940c19a16087418640af804e02d40af8a6914da28344d38a6f0152056c597819f015e0b1c59f8b971766075c1fa83db07ae2d6c2f48590815f067c4d380a9003e28ec01380b514d229b4412815b093e09b45378d9b015e11dc234846f02622e64120821b03ae2ecc21f87a90f460e64148826f08f6299a057ca691476127c6cd819f0152009c1368a6f0412067c51d8027016a29b45068773134e02a400f882514ca056c0b28b2f093e07e40138a6914ca007c05a80a9033e02bc51d849f1b3629b450687730a4a32e40058d8319f21b2c26c8c6b089a33744dc855514de02146e887130dc2059474a8e1102b62cbc1368a6306f60d540d781b1199a03f46c5863d0686376c06081250486074c5368773134e327c5d982dd1a0236ac43788050fce28d20e9c1d707ea350a060ca6f078a0fd406041af94da28344128b2f145628c424f8a6514de2e646f4824103a6049412181af119e075c1eb8adc835f)) (q (ReplayFast.packedGroup 6 0x16b2153ca65130e0a5e5328b4b1bd612ba0eec487094a077200fc01f14e1015e538825500ad0a467478a8c84f33a34546426f9d2a2652134cc9d13b5092e64e89d684870e3c4fe405983620162023c757008d09064e787a684770a4453840b5947a02d2119c72916d908ae1158a708137026c53842318c3a33fa117c00f15350316062800882d305a45344227906a29b2112c29714d108860088d80843b127c55641f3937207cc750421b85d6103426140f797d6113472a86fd19ae29a46318c2f01ee228210cc2191b6604740f7421789e6300a107c7f10cb508361d28a6a841318242e58c170cd22db473342058b4a14420ffc57b09262a5a0fdca6514d6261c4fd81a483f3324464981ab0f9507ae53889e31406239a0f0c9871c2d07762d888b3115d0096533874d1aee298c41289ef1662333c600802483a703f4479871083a31e4c0b6856e839f29c450880fd0ca6061a0dac9371bfd06be53889f11362127c5338a110d2a31342e38c5f00ce29ac41d88371072194c1ba836715c2049c27c8a4d0fea2be43b3886905c61b0a08ac7190229069653585350a0616642d741a18032120a0cfcde915ed0646304898714d20ae45318ad5072e051c13680ff1b1e37a47038d06831f29bc538883b062e157c62f8a4b08ee287a0c3ca710d2a36d20bbc2b906ea022c14684c282e7328c42d4169858a37fa07eca650e3203f20b1ca711422158409589b114e21a5450885610a5e20dc41c812710e238541b78151824a14020a0c325098504fe4c38c2c825720ec4198b84825319ac337883c823726c430487330f1e1f5a08ac66d09ca191207ec61518b103960ff8a708183178450d8941134e23a45ad408594e228344f880850ca6313a059ca711476389a04bca71012e245a057ca71147623c448b40ad927e189a055c4990e350176094805c815329c450688eb13de209438e4097965217ba047c0231d22348a045c26b162634c461240858c32218203dc26d176208ca033ca670a821b44362405d823a378202dc6df1665016612388e280a31714121404f84b61c3411a4009801229c2023c4ab0f1e02ca01bc287072e27e2013c27d0561007e51e8e3f0f7d0026534802714de002400f8047120200dc21083ab075a29ac51e814d149612d40278037008e007c5348009084229ac51e89010d421f145088a6c809f299c13a8135036a29b42ba87c50d4e1e3c5c34037808e24045348a6f003e110c0918009004e013c5368773141a00dc4128e7d00a2299c51e8275054610dc28785eb015a016c115805902a2134449586911bbe0b9202dca6f14ce02b413a843505ca0a542028bd280a329b40138a690012007c023804f11ee00de506814d120229bc221812314d600dc2398299078228f421b850f00a2101c20285eb14ce09d402d8a2f02a22ac202dca6b06ea0a64239814105ca024c41d80f880a3283c04b8d5904563902027c04712020024534802714de013c5368a3d0c2624c402d404f94de28f4028404794da002400f8a691bee29ac0138a3d104a013c023405986a2388a027ca6f0886048c431814d048e052c1948c1b009e11dc63b8a67090604ac256404f94de048c1e84047803e29a46fb8a6b104a009c0048a6f147a110c0918a0d008e23ec73e83c30b3a0a5409181a519cd011e00f8a691bee29ac0138a63001228f402e4035850e3a0200fc04f14de01641d58a65003e24040048a63006a011c5368a0d0f89016600f8a6514d2016453780270012299400f8035009e29b402dca6300ce269c3098a6712021c344128773141a026c1d4850f0f7e05cc1158abf0bd638fc37b86a70dde12641d883b300b61e3c48c85bb13f20a1c46b8d8f17ba19ac042809f013a19fc5b8884900f5021653381b104da080c52c820f0eee1c5a03dc04b0b29019e48088d4809f298c0048035003e009c5328a6914de184c02e8455009e0b1c44e404f91f6360c5f585251972002c26c8c6b089a33744e28cc100ce2a8c2aa8ccf19ae009c5318a690012299400f803500ba299c09a81b10e9a29bc536851d1c2222d46f384551d2a1b841368c011cc62b3c0428a6914de007c004802714c6299401a805d00ce299c09a81b114da2094136828f052a022c0b1804f05ca347c03d408b804e298c534800914ca007c01a805d14ce04d40d88a6f14da11542e8826d095215d402387c4810b075c1f883f3101e0b944438d0b19562cec32a8dd1072e1c4c054407b9cfa2872033c03514c6009c534800914ca007c02e8a6d14de1154309870d0d42209c2648067176e24242758bff0e021e3c26e84fb0e4625d403d843080cf29bc0048a65003e009c5348a63006a017422a8a6d0d42284441387e5159e019a03dca6d1422209403d814313d629f43bb886511ae21cc3a140758bea2192033c9a70562179c61c822080bb23ec5368a0d00ba29bc4d38a6d0cb217ac41288fb141a39f42a780850a3a184c498826d02ca12643468cad1ac2366c2278459051e0a5463384030b3a04840e7862d14ce0b9410182c90229017671f87c4806b007c013826d001229bc5318a650e1a29a453584730532071401a8901159e014456c83ad1496184c1e08bb100aa2fb402e817e806b29ac534837514de071414c8473003e00245328027006a17445cb806714d229bc004801f11f62b3a033c08f1656) (ReplayFast.packedGroup 6 0x57c6f78c3b01ee153404e826f1cea14cc09a836b011636b40118d0b0fa60c0a045c27907221052018c03114da29c451e804d001223a4506822b1c3a03f402680310c3a002447489a914e21b5c5348003011628f471b8ea5193e0dd43848a65177e299c0d0873f0959022e0268009006229ac0548a6c806329b45388a0d02c6013453389a9001223a409f879714ca000c534808b106628ec5ae87c308ee327c018408b94ce01344d4800911d204fc3cb8a6502c629a4045800280630ae41ba803082c729b44d4804d001223a409f879714ca299c5358c09093e2bca09fc04d027e002415b89870bfe0b1c001814714e20134533813f00120adc4c385ff000629b430482c70362298c535882513de2cc40b1804d0012261c2ff81b11ad1058e13587b7070637a45908af703b612ba0a8c62b127504fe533804d14ca054439f813f163629b40d88003001223a453488a715e6125c2488c7b02ee11dc6d94151809a04fc5358a6d00122c6c604413f94ca299c09f849f15e504fe532804d14ce29a4001808b14da01340048c0914d5022e017808b072e005c0f4404d809a29c451e8a6d0d2e04ec47d8a0d045629a41d18a6b06ea141c5378cd919be0a64498852f0b9a024c1208cab164a07941e04119860a272a07ec7730e7a1e3a026c04d1d7629b2041c8e914362e9c61187c30dca1dc44888d42809b020c5368a7111f6046453285f3009a127c4ff883905610136026808314da0464053ca6906ea2b543b98a6314e223ec53285f3039e29bc50d8d991a86065c1fa80a706ce26ac18c8317058e0b145e08dd914960f2a053ca7111f636645318a650be6073c5378a1b0ee6350c1fa89a70e3229a41ba813f06320c5c5e0872b0f1e37644fc85010796029c5cb80fc827f29c447d8d9914d20dd41b18ae10a76376427c8653178217340f28500823329b40418a7111f60134534817f0232127c0cb411994d201340418a6d02fe110c14c8a7111f6286c1ba877302320d9c4d58319058a061c0c78b6e823329b40268a6906ea2b543b989a7010605fc221829914e21a5447d8a1b02a217a46cc8d4300ce058c1fa813f023206d45cb82c7058a14ec25a8a87056613e422f84af14aa16fc119883700ca0b2c5e0419782c636620bfca7111f6286c534837514de1fac0c3849f063208840cb8d3b027f29a41ba849f15aa397c0d7411585ea0b22041ca6d1d76020a07ec6090cd2140c0bf877e8107013453480fd053229b45388a0d11f60dd44d38115093e27fc4128319106e20e40418c130a4e04fc15887a91c2a2ac434c831f0676024c59281e50781020e5338083112a299208aca6d14e223ec0268a690106088408a8319062e27fc5d880b4822b29a40418a67009a08841ba819715da1e4403d40fd94da29c407e8a6f11f601344d481d5022a1e5a07eca6701062254532408f844234ea013c8e9004e04fa042c1a51d5239d475786e105b5020e5368ebb14e201345348a67037a29b40ef81e30532127c1ba89a911f6021407e8083058e2d1416286ad033a074c18b855f005202944334083809a299c4d48a6d14d20dd40ef81bd03c6283424f8ad50ee6021407e8e63010633e44688c7f18d6395449c8de7180223ec14c852506a6098c4dc8d830aaa38443048a6306c60d944d5831915a207ec6cb8d5d18d6298c38c8609199e299c4ac87a30f521664281871111ba28246e9824b011d07ee356803718ba307a0e9ca6714d22d141638ad50ee609ac506870b11f6298c38c86091352144c1b385b709f613e4329870315a227e4073809f0cd217241d484e9065a02544cf408f85ea023a07ec8fb1352298c3cb80fd0f46074a0f1c04d135229bc474879714e204561638a6314de261c30481150b9e127c5348375141a24941b1836506320a1c56b41df83be23ec53841df837a29b430489a912e229c438587a916c107564d488e9072906f60de8ebb14d906f65328a6714da054653888fb135201345348085093e27fc41b8839024e21c44518150810b29a41108d691a7606ec0de8b45096602140da8a6e82a3179434c852f02a2129a0e9ccf50109069650589f704de13841b5827918660a420cbc2c506c5057e6dc8c70811f365c6178b3d158631a41578c3b1bde192c04781a481ef29bc730877d059d02761578a0b1cc627dc3be82cc809b29b475d8a6b14da22d417288d11802374467c8a6914c638445388c4d11f627d44128a0d14ce34a415a8abf1afe09ac0dd804d0472297c4c48c6b1b0604a41bf8ad50ee6074c5378e630e9a07546f380f718fe057c0cc819701ce080c04e80d7172e363a07bc52506a6098c4dc855511da0bd46cb8d5d199e299c72a80f712722b0c59e8c6905b206965348beb000e1a1c325412994d620944fa8a630e32182429a885d053a2c842b881fb034a21ec43f8129193e2a3c10284af05d2177c373860103c6077c4a983c0840b298c272894f05c20812174ca630e321724319838d095d0b961728a70800f365c00342e594ca29ac4fa88fb05ca127c04d8a6c85cb27d447d8ccb1782299c6b481bb1a5229b216ec6e9129a180216dc26f04f23ae216ccdef18760abe7548eaf04de14cc157836a85932b0c4f68c6904de35f416442cf97f63aa4166c26f059309e475842b594e223ec5188a0711cd0abe13c82910dc239d459a42ad8a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c3788a6f1462327c6408aed00650106538803914ca1c2c00f8a6d189a29ac0158609136217a40538a0d11f61dcc6a186950d6a170c75d8a6914da283447d877313621824084817f113a1f7c0c88a310067019c257845f1c720dca015ca6d058e1ea43c789ab1d65007e00f81b114cd007e5338a6d14e201cc5338a6d14e2283447d8a650e161dcc4d88a69003e10dc020802b014a0b1c3d489ab02822dec740862b12b210ac01940a594e223ec5328a6714d2007c0208b871a3501ce53583a31a3500ce27b81630fed00ae5388a6d1d7629a40848379141a23ec38587731362182434b869b0f1e0ac468087d713a2327c1358ea7033a088453789f9006e320403989ab095200a4052862f088200ac019404194da29c450688fb1d761dcc4d88177025605fc4fc869b01f9007e5338a6d14e2283447d8ebb0ee626c4084801f14e20424506870b1d761dcc4d886090d2e1a6c3c7819d0442074444e87d70de2274464f80370081007e0bf8191058e050400f8d1a8323182447d89b10fae1bc45c38a6f193e0914753819d04422e0c640804104a2292c2548399072602946e3417f94da15b40bb812b19be25b44fc4141906605020bbc28711b22a820b1c27f05a505465388a1111e227c403a811a808329bc6408a6906fa09ac7538cb5095202940208d34829729c449185c1028320ec548413f942223644198767027e1cac3d0413f8ece2d7a09dca6518d633ba09ac9b114ee2be4171412d8c12305c1248cf2825323646c840ff8b86321207bc9831595030653285c90c7d02d63f9820e814f1c9c37d409d8bd2284446c80bb136a1dcc1138c4b0b720542049c5e914da089c5ed80bb0b71020e5388a11030d01ee53688250afd01765368ebb00ba17a45368a1b001629a424c807b14e223ec053812b18a2061c210407b94d601746268a6c80bb01ec02e40598016056402c407b9d7629b202eca6714da002c534849900ba29c411080fb02561a5c072405d94e229b453583a300b901d6538869b1072248a02eca6b14e227d4536882500ea00bc534800b0586298c02e87190ee628346268c4f0d8e0ad44d38a67037625bc4ad896d145609ac55a81290a0600dc6c740758932002a02eca6514d629c44fa802f94da29c4506800b0ea200ba026ca7114760132029c117153901461238159046901365388733141e23ac4c386091352270473b87af107e02ba018c78f082d00be538850d11f6248a013c2311599002e00582c7009a002453482b90006269c5368a71004a2cfc07f8a651b861f540ad80b48017002c026800914e2009c51d8a6d1aaa1ebc35286a30105009e0178a6d14d201445388031009a00247188987004e17fc0a3402f80a229c402680090006051c017849f03aa2992028ca71006212ec005804d001229a45318a6b149e27bc5368c09169e2094598805d093e28ac51881bb0d4a1a8c4c3807b072e2b546c78bf900a613941368e5f103a37a416f8ba50d1601d457d82ab13521f52018c03114da01440058773009a00244748a1b1a8634b44008ba7121e18645eb4051947629c2018ca71012629b4005804d001200c40288987141e23a45348a63104a27bc5f98d7f169e1a9403d8397028e2b546c78053103a3402049ca6b14da01340048031130e009c2ff8146804f29a4005804d001201444c38003134e2224045849f0cca009c3d486a516f5022e11080131a99014e5318b21009a00245988131130e002c4d486090bd22d2c104866317f209cc119805280f7013400488e90006207468040539bd2381a018ca6d00ba29ac532804d00f600bc026800911d2002c5328247093e022c41b883914d60c645078a69134e014c3508ca502763904018859680a729940a5826d029a091c5358375076a06ec574821d051a37244f380930986014c0318648811736dc5bf83b4805f013403d8491092e127c534824706ea00244748003072e2a7c01781e9062a30ac574811708ee08640a0890a80f729a40a38221000605342b5405d94ca002c507804d001223a45348a63104a27bc5f982471afe04c472f82350996297c00186211c060e5c6c780c10ced008e0118d0b043d00c648e868e8017002c018804d056e0022018ca6514ce01340058a6d006200243d280251129002e0058a67009a34c4538800900ba261c5348031111206c42ff822100f50176018804d14ce299444a8a71147a29a40a6800b1a6209d41ba800911d2269c53680a9141a08ac01282c70f521e8c3c787bd0d5612dc2a48c9f0a5e26742548bc9121e372414684370f8e017404981c9144a04b41e783d9145101765338781026a3314256820107ae0172012ca71147a23a4506822b134e289c3b282590552194c5eb891b17c1002e535800b004a298c28e8a6c804b01340058009004a0adc532402594ce2254018400b809a29ac004800b093e3024536400b9b0629ac0268009001602a4536400b94ce00c413a804d001229ac53889ef1c2233e444a81b114ca29b441281911ba214940268cb909b23a5c4dc8a670e9a333c635844d14f2351c31e8de714d629b445a8ac3001627142aa8ea318d2155c538882514ca298c6f4803100121df46cb89a70ee6323c0458a63009a002453589ef14da20945988c6b14ce1d346678cb917d600946bb8ab903b6197c4038c9a804b29b40128a6a8117) (ReplayFast.packedGroup 6 0x1b1c468804114de11dc5328123048e29a44dd812b044a2ba2020c17f012e01041bf8145058e29c44688a6516a63244534804500de00f442f8a6711a20854532406f832e23445328a69008a00f442f8a6700820dfc0a282c714e223c40d089ef0066091c5a98d6f192200840438cbf131a3594313806f01a616340be8755015a24d4230833502e5065e46484491b0d01060a28a7111e200f44f788d114ca32443d187a902fe217c68b8a67008205d42c44041807a05fc42f8a6711a229945388a69008a05143dd82c711e206840198b53192204dc02088c882ff29c401e882514d901066b2803d10be299c0a282c714e223c40d089ef00662344532824716a635bc64881a90c4e01bc4c6812502fa010419a8934828b00f404b8a7111a229944d888cd0c3e1864416885f042a299a056c09500ee07c423b8602812f00f404b81a111f629c204bc8d114ca025c0ac84991ce202b41e98a66815b29c447d8114812f00f46648a70808329bc3aa8411125100f6538803d11a229940208751001501060048a6d141a01740bf80030016294c04b403d94da01040d88a670bd229c405981bb007a29ac04688d114ca0514475892106f204e44da80ad16b505165378dcd14d101065388a6d141a2344532803314d62c3c53788eb007a091c5918c93135206ac01084b90c4e28cc3b580411276299c323820b1a6e05145344139976a04e438a403d807a29aa084c19714e100f618c808d00662344532824714da06bc64888d114ca091c046831914da23a41038379006629a40228317062a30ac0698a710212309423b87fb0abe2e5c03b803c835f29bc23681bb0f7d00f60be803c835729ac4788379035229ac4688a6516a6324453480450526279c031821a832f06ec0d88197012d064e535846b03da07d419e414594d620cc1bc8319011a234453282470356324c6488e4f008a231c06982130b46125c2488145032607e41498bd5035106b64f18a70834b342453841a194e206ec0d887c5032f02dc5334187849229ac0c38e8280af29c447d87bf00ae1a941584191906629c20c7c8330e9d062621685fc830f0234041417f834e2344532416394da28343b98d7515a20a1c055415182b6181411a4015801a0054588414b80ba000a0a3c62114450506112803308b6309209dc033011a0de41248ac501a6018412e41358b0e162c5d2412d94da37346d289b10b8604a2095ca690066092453281f70a2a116c0ab82250951049e12f8364809f29940278af680e709fc039411594e202dc6ad40fd81fa29c2084ca7103121d3a07ec0b71c7903d653889ef105a31ca058c0b1090103a6019805c818311cc6f1408f8162023a05bca1114d902ce5088a6c814b09245328c250a29026e01981b7037d023e05b81e6811303d41c280d2810706dc250407584e61ca455a400980ba0022033ca6d00ba002451980910ee2185c5318a650e1a019a039ca6b14da208453188b700ba0024034c28505160832033ca6514da298c03380910cd21dc417b40679bf229b2032c499028d012663f813a808323a472840338082007c53888fb093e00cc4fa809b14d900ce0198dcd14d100ce00f849f093229c44d48a6f02f22994126803314d9010600f8a7111f620ec24f89ff14d900e64128a6c806729c428388f11c4e06ec34a86990d36299c5d583dc803f007c5348e5d1d7629b200fc0390066007c5368a71147a1874534804506fa3134283804114d629bc74e889c807329b45388a69003e01141be80330d2a26c41268c4d142229ac0248a6f044a110c74e816905320bac3fc8d3b0112019c4cf8039136200cc00f824d04e608cc11b8c2500d22d8a01cc0390cea18243108a5b095e232c5e6800500ca1e5201cc03314e2284401c869500ce3134535801f049a01141be8a6f08860a64044899f13623a743fc8b1918aa12bc0c784130ece0842024c033189a29ac5388a1106fa1a5401c89b1003e171c47889f10166389c0418075029628ac518883b106e194c093878f058a0d9c0fe84f9026a1b343fa8869011e1b12020cc4d14d629c45088a6905862f3c0958a6f11e2061a019ca67036229b4019801f14ce09345c1804114e2299c75383a314d501065de8224806700cc536402b9cea00aa019ca7114de23c4533801f049a141c1d78a691d762e0c04781bb1a5229aa015c8ed0229007e5388a69003e01040248073057200cc0158c9f05f6029453640738092010434a8a6906fa299400f803919d617742e48669097618244d88b511cb209cc39884fb09f201cc53782dd0d1e23ec4a38a0f0542027c60a80ed050e03bc2c08a6d052a1dcc32985430e961e3c6ec8b630f92118c2e984e8814b1a5436784bb0cea284413986c5072e03a2019ca6f13e200ca039c01f008200e4532843b13620df414f8285050218244c382a7025a071c0604049803e00e4532804104d610ec726404194e200e4532801f14ce18244d487e314da23ec38584f916c228f468d403394d20ae41be8a650b9212ec14f8285050218245378783130e0a9c124829b018201240d68abc805729a415c837d14ca172433484bb0c12030428184e30092096c7378a3e803f29b400f8ebb1cba29a200fca65003e01045348a7100721c2c5368c4d14d600ac30489b10bd2029c50688fb0ee6350c34a85c31d7605fc1108151113a)) (q (ReplayFast.packedGroup 6 0x29bc53688b5016e379c0f68c01098a337453c89b903e635740618e6314de33945ce8aaf0046091c6318cd50055030e4768d4705ea30bc59e8ac318d20abc3b9886f01ca1e3c654864b0b7a26cc5d140b58406075c05b8a6d021a142c62b8d550ee60d946dd8036805f001c001800914da142c017850b016e1514627402f82622e32003c003001229bc0038a650449001e0178003001202dc18a8a6b14da042c08681110002142c0218a6906fa030c63f8a6b14da313465c851b0c1226c40c18d970012398c53788b5016e37446f384bb19ca177421d8b510cd2029c3308cf91a3609cc3988c0109f613e41248ccd136e07e411d8cf114f2050c0f4821f137207cc6a38133009223b46178d771586001c29e8def08fa02d4537821f03d211dc0048a6d085a032c10a80f1024a03b4271809f01ed02d605a82ae818704a409340b59b0605d2017c02f0a161592017c02f000600241248a6f14da042c0888183136229a41be8e5d01a206243d2818b0f16063c0eb8c9f040100be001800914de0894532860914ca000c00485e9062a29ac0868397016e142c017817f016a09241398239053a3974534402f935217a412486610cc613ec13987250472030c14e8d6280070c545358a6d021a00042858c7504b2298c005805d012e05145a78b59037607e4017800314ca17a41cb860709ba363c5908b4b174a05bc2844259862a29ac63a80b714da0434000850b04b231940378c4f047606ec124823914d20df472e82b5049e1ea45f8424799c62e7429f81c1003a2eba10fc443043d014e1238052856b0a1c452836485672eb4738403380660172158c03300b9013e0278a70806b00d4538407980f229c2156c04f14e1069e0d38a7082c7058c53840b3816629c204bc09714e101060208a708183030453840ad815a29c205bc0b714e100e601c8a7085531be45384183830629c203dc07b14e1024e0498a708237046c53842a5881229c2150c4d314e10a761528a7085231cac5384285947a29c2140ce5b14e109e62ac8a7084eb2224538426f8e3e29c2133ce8114e1098e2f28a7084c3344c538425f8ea229c212eca5314e1096e72b8a7084b32fcc53842519c4229c2127c94914e1093644e8a70848b2f6c53840bb817629c2120c37114e108fe47f8a708467349c53842318e8a29c2113c78314e1087e1338a708437228c53842199b3a29c210acb8114e1084635c8a70841f1fec538420d8e6629c2104c34f14e1081e1988a70840b20b45384203976629c2100c6f114e107f63498a7083f717e453841f98cf229c20fbc83714e107d62f68a7083df240c53841ed965e29c20f4c9eb14e107963518a7083c71a9453841df8d5229c20edc8eb14e1074e4788a7083a327a453841cf91f229c20e4c9d114e1071e5158a70837f28c453841bd961229c20dac90514e106a63538a7082eb0e440ba40ff936a29b450d80fe81cb06a45364035909600d44584079949e299c51e88fb028a283441280f91cfa176a027c04f147a23ec71f87c5141a29b2027ca69037e10b40e38605028a00cc0728737009e06f403c8a3d06fa29b46ba8a0d015202ec187887d13461bbc7048b2d11ea06d442188490f121e7a0e3c0e508ea0512072ca4f14cd013e03c804f01ca29b2027c49900f2051437a86a10dde299c23a8a6d14d22a84143804f136a0ab474041bf94de02a453641bd858629a20dac4991a1a12d41fd8a6c828b29b40548008809f26d468884f702ca199c53384750362298c0048145009d06be005897b12e2188436c41ab853632520d4cde7116a147a078c0ef01e217f20d3c8fb1c35063e00586210c121452033c00911d6298c6df86a900cd032e06880ca82e304a4536409d82e21bdc0b881bb1ce2063c5338a7104922ad4139815b09322e34454812b14ca29b45a8809c832f2e541a58876831f05c437b8b8e82e305c45388a0d14d906260788be682ff19b43348c8482eb29ac6e888b5073505ce6308a7082e329c445488ad11f6245a065ca6f019628740c4414f94e229040c78a70828b053c1238499047d04ae5368a710ea2355204cca6f085e048c04c89ac819329c447881148167209453640ad816619e44904079904a29b201eca69007a29b2020c49f147a2ee201ec041007a127c5388a3d00f206dc5c58e3480f300f45388a3d00820df41248033093e324c6488079007a02b45388a3d00820df424f80c9167e27741b2812b0e0e038c1f340c9807a02b45388a3d0082092424f8bb90472234453284cb02ae2e5c2af88c501c2298203cca6b028a01e459f8b9701022344532804502e2034c0f8809515e61cec4a48a6680f329ac0a280ad14e2209401e8a3d146228ac020837d049200cc24f8c931922084c1b2807902562094648813115d20444085817311a2299203cc239049e234433d867314ca01140b88175019223445328c931922393c24f8477138e26fc4f2826100f207bc340873b097a340c37140c981920a6c49a417382ea099a0a2ca71104a00f451e80410492127c11a813111a2395a095c1571c6902b601e8a3b14e1010602088d114c9025e53589ef16610106005803d12ce00f424f8059008101be51d8a70808300f424f81a7001626a40ac8247001229b45338a7112de367411b8688807b00f4037804114d901be5368c0900110106538803d104a) (ReplayFast.packedGroup 6 0x2992012c00f14ca182453581d3130e002c0168a67016e083401f82c705560c6c019808d049200bc012857d0af21664536871b0c720a1c09287a30f1e07e411d85430d8a11dc2fd805b03cd00960058a6714ca083418d80c90492023416380ed130e009418a80cd0e3603745348ba116f100fe0078a650c12261c6a8402f80de1eb408c402d801e299413a8d1b001500ae68d800a804b002c54882c70551003e0058a6b01ae023c0078025005e0ac453580d7001e002c047802514de00ac0ec81c1022e095c0468a6907120c5c5cb855f02760f9c03b802d095a0a4c03f89ca805f29bc285800b056202345348389005e1ffc74f8133058e38bc19181090e9100be0058a69008a02341c4825701a6142c53781d3062a0c5c0298b97180e00bc084849f00de036c38d402f94d20c5c0298b9700160ac412b808d0712011454e8749047a135c092847708d60c8c0638229015a0bb40ca80b4805726c40e9850b00160ac412b808d14d20e2402286d9026600ac23b81c3064601040d780f713be0b1c3d487a3102630a453388c30e6a017c078402b8016095c36c81330a1602341c480450136322c0368109093e0c5459f80f10e0e036460340258562095c535808d14d20e24022812305322d3423f847303ce2e540518062801f002c06b800f0b12002c5358a69004a035c6e68a6f011e0114005808d14d20e2407882750082074c30e8e9f0266231c08887d1193e040c0178184804b06c4007c00b14d229ac0468389008a03c4007800b011e29a45358389167e00942c0400f94ce02dc158800b14d2373453781d3011e035c12b8a6b011a0e240228041032600fc006800f02762e5c1178025005a041408184ad012a01dc0508a9d1a6e11dc060802b024a353c10c80ad044e327c69f81cb125900fe005825714d602345348389008a034c533813901ae002c158804114ce29a46e68a6f03a6095c535808d0712200c038803f14d60354401403f847a03f423b810d007d04ee0058257008a034a09cc00b14d2035c02080b71b9a29bc0e9826f13be24840f181e50f1e29b40fb8c20816b10f4223408f8562047406b800b04ae29ac0468a69008a02d453380b7011e0ac4534800b14d604e40058a69008a29ac046838904ae034c08e80d703a61b6413a86090fba127c020806f04421c1c53a8b3f01b2252a09cca6f1bee119c0b48b0f038a131a047c515179a30a45378c9f0162023c0e981bb08ee087462785c10266005428581b70d6d04ce30e82808223002c5348389052638bc14040d794d604cc06b81390016119c0888a6e827304cc31082c7034d035e0a98157026618840058a6b14d20e24085855f14de074c463821306d208b409c800b011a29a4022838901ae03c209cc7b109520a3471787dc8267002c535808d14d20e24022849f00de03c40ab815313ba157c5cb8b3f14c2035c3d8402594d229ac1498dcf1395006e3208da3123e1b9200cca6d0266291400d8a690562009453780191aaa151453381bb032209241ff84770d8d04ce3d28a45003629a40128a6f0266299446c8191115e22e414a804f0ee616cc0cb41338f4a2914095861d049900963d282a114ca04ac01241318416079a00cc3010031006e0058009025630f45324019826604e41be801d003600640988795011a29aa09cc2490267002c004814b187a10d2098c51d0e8102ae53281590a2901ee2ef894111d22d6a028c0090ee62d3c0558133015604c4005807b02ca26d4028815b18b616cc3b984f90fc63682099c13305ce07d2099c1310012002c03d8165136a052c028815b18b616cc0998131001226d45a78c5b0b66076c3b983a112762504315413389562f1c3f4830707ed02ae0988a690016002403d816502960aec4da805102b6316c63a8a63050e23643f9818d01561f8c1bf867682630024005807b02ca0144531815b02b22bdc60489b51a22127c5a781bb04e637a203dc0510012302424f8b4f037602a403d8b57033a0cdc533407b8012316c63a800b14d2298c098807b050e23640c6837f06ea19da03dc1310b5a1dcc03d41318012076c4a085b30ee6177c4d3893a80a30024604849f001602a45a781bb00a22992097c8e9025d017624484a303b9014e0db803300a5007e00f805c82530a2c141829f050e29ca093ca1914e1046605b8818822305640a3406984fe01a2086c211027229c2085c033030d03de0bc8a7081e30924069402b863200aa076c379001503263ff80c8810700cc04140e9836a38b2068c1ef0eb5032e0dc8954818700cc39b40b580661cfa056cac503560bca02fc05f0492023401980b104f6094c248849714ca14540be8a6f041e07c4056809514ce0464256402f8492023401980b106f2034c5628137032a072c09d846b1a7d00ae14d884113cd001e0198cb90a4a1362001c31514d6000c24f8007016e142c632800914de299411240078006127c536850b00ae1264001c50b00060024003802b005e142c2b2402f971a0024534829d1cb900ae4d380238046142c2b24023800e000c0048a6f021604445ab8b8d02ce06ec534837d016a000c004800701d22d645728a6516ae059c534837d197231ac68d8ccd171a06ec67c802f14da0c545358dd10216043408880010a161efc3d28365050e34845348e110f52360c26d84d9037611dc1278d971cc6))) (q (q (ReplayFast.packedGroup 6 0x26005800914da298c00d8b59029600b412e8a65003e009c011801f0036002c5ac814b005a29940048035009a299a011ca6b012e01cc6048b4f004622ac456802f130e0a5a013c01b00162d640a5802d0c122992011c00914da30244558538803f006c0058b59029629b453482c3001201945358c0912de002c53482c300362d640a58065005a29b4531825d0012025c24c8e6b070601a400f800b14d20b0c00d8b5902960194535802d14da298c12e8009012e2d3c0dd84991cd60e0c0348a651bd209cc1358a67004e0a9a00fcaf7054d006e0058a69058605145358375003e006c24f890d06c5006e00481db14da16cc0058a630456037c0118191025615a40a780e901761e840f58a6503a208c402e870d0c0a246c376801a80470514535801f14d20dd400582c309320d8a00fc9b5003e052c0168a65001209e400481db14da16cc3ff822b0045007e0a28a6b003e29a40048a6d00520534015812f0abd00ae005814514d60c5418b850b0012076c5348285029a04541db814914cd00a6005814514d60c5c18a8161003e26d453687730012076c2d9850b0e3a298c5328dbf0e1a1814014893b0bd2193c5338ba500962dc40f081b28053299453685b3001226d403d877303a206b448789150c5636a4320401f8012076c536800b14d201443b98245003e29ac2f58a671a6200f418a8039005200ac0a68419029100ae536800903b61dcc0288a6b003e299c01a8031007a00a401c81bb048a17ac005814b0056157c20c8154807b29b40288a6b001629a4161803d06ea12641b1403d94da014453587730012007c53380350062077c4da81db0b66064405d891304c100e60048a6d0b66076c3b9809100a229ac00f8a67006a00c40de8c2b122a243c0e8850b01be24f44da807b14c629946df86050c563124271402994da0144535850b0ee6002400f8a67006a00c40058a69058616cc02c8163005100d6534837500160b0c5ac8499029603ec18a8c40806329b42d9800903b61dcc04882630ffe088c5bd822b01a2243c3d48d328057002c0158a68805f06ec532800b09320024531821703f2299c13580b9033d00b61cb8009001629b412f812b169e0734535402b82ba26ba014c1a900ce29c2012ca6d027e29c2011c03114e1007e4c08a70800f02a4537800514ca10bc62d85b318f2048c0a28257000e02640ac810e800f021c0984005800a299c00f81b1000d007e124800a800f29a4005837d003e003c00380a914d9007e537800f000e013c534800b14ca01143ff861d1352086c15881230302315c70e82c7000a299c6b288c900f229b2003c00514ce001c24f8b82800f001c0078c0914d9001e0028a67001629bc061803318ae003c5368c5b1706127c63d8477191235242d988b51bce360c534811f19f2001c74b89b90aaa008c0d382c7135238542c48c011cc632e41be814118d6131400f88ef004a00b46358a6704d600cc600874d197200f467c8ccf0fda35dc650804900561dcc07380290b0100b66dc8243158614f41288e1118ae003c5368c5b18f622d46f38d83001636e41218ac318d20214072815f1ba2023446084a1006900a605f813680470014533800b0c421622002c00f001609240118a69005e001430486210c3e063c020825b040a32f45374005800a078c0178c57005221c2015c19b033208f2014c00503c600bc005800f149e008c12480b718ae17a44d4849f0056072411c82730cc62b3454584f9008e07e43b7893b079a093c2574005805e002c534837d001e293c01680230066092405b8c570bd226a43e2812700de01040158a5b047221d41b282730a160b1c5668a8b189e2bbc4bb84fb08ee327c27c8b8303fa0d7c04f8005008e03ac25a858100520312017c00b14d20df4007802d004600cc12480b718ae095413e84b703ca186412087b5024e049403780b306ca313c5cb8477175100b60178a69016e003c62b802d093e1f140f281e30016092442f8a6f031e21c2017c039001d00b6011800f149e002c5c682870046002c0078a4f049202dc62b85e91352296c11c827314da198c5668c5b190a0f345ad4023801e002c12480b718ae17a44d481bb034206e424f806f038e06fc016802f050e29a459f8a6d0426316c5a78b5b0046050c1338a6f15d2029443d818f1b4e03fc053875e805f002c0078c57034201bc24f8a69167e068a016c00b001e315c0d0806f093e06dc0dc82d1072e0d941be8a68804b092c13488b51b11007e5338ccf1839003e007802514de002c5358a6905620e2414c8b95011a11cc12481b1005a07145e5802e801f299c007801f004a29bc532800b14d23734285805714d900be5cb8a6914d6002c1bc802514de042c5cf803b093603c2016c2490105007e24f802514de002c535806f003e09241bc808d08e6020c5348299021605ec0e28b9700760ce44708b9f005e034c21c8061027a126c0908a3701e500ae005849f171900960e9800f14ca261c5358609004a00b401f82750fba127c01581d30c12261c3ee849f001609d453682a9058e2a4428587a90f4629a44d880b7023607e42a182910a42022c68d867f0bf61b143f0837700860af2015c02b14cd00fe0078287007e0754532403f94d6003c5328987005a182401782c71aa100be24f871a805b003c15b8a64804b009424f800f03aa) (ReplayFast.packedGroup 5 0x277c70a81e503c60a9423b887107563492005c00b16b20012005ca67003e1592000c0010009000e0048a6700060afc109400194d2002c0048a6905860df424c8001001a008400e8011085a299c05b89b1004606e45748277051e000c3048113058204b407784fd0bba19a45a8866104e613ec11f4023801212641248a67016e01d40a88d11182e05c200ec00b00390086000801f14ce02dc5378c75189e002453480210016299c124800d058612645be800315d201d400080b7003e2a84094824f0a8a097c7078a6502b62d4402184ae804329bc5338ac100010076008860900120044161837d093209245338363000626c400d8ae900ea305a008c009049202aa005c00914ce12640058b59000600642b6400d801200342c08a69001205b44e180db01b2004400c849915410046004824900421c1c55a8023093e123c53780bd085a0a54012400d94da00440068a67004e000400e8009093205b45338249046e07ec2f18a69001212640b684b3003e299c05b89c3007605dc1be886d019e1db40ff84ab0e0e08240718aa0803b00245338543005605b400884b3001a000424c8027003a12cc533800d0022009c00f80b700de05ca00ec02d14de2d9453489c3003a2a840718706805b007c53380b718ea03d40e78922805701541368773003e299c05b80e6802700240078a6b0932005c1248a67037615140138ab5001a004a014c009049206dc0b58234804f00240dd854505650056004849f0ffe108c00a82d6804b007c53380b702120a8c0eb4013801e12645358017001202342af84a914c203840654001801229ac046800f049229a41c484990586000438d80250012003c535849904420b0c0098bad0216383c5378a67003e0322012c9c30076372a005c009020e32c2000c00914d2003c5358389011a007c1248a67016e00640008009001e006453482c314d611c424c838914ce0a4c0058429004a05b40b5855f00d6279c5e4839912c20d14205828904ca2de2012c00914d60a4c0078471071202341248e710042008c0db8265068a279c19c855f08d600ec0448a7a800316043ca8b9b01e200ec0858a6f004e0024007812b14ca299c0858a6f041a12e45358a6d0932056c0b5895f0abe009403e8d7316962eb409a8001040e12aa013ce71037602ba011c009003e092411e8707093e0422010c49504e21c1a005ca69001e299c0058092803f007c0598a6a803f007c059800e803f1264285801f0aba29a200fc19114d900763028a670876006424c801b801208cc05b8aa11362093c0948100802f0024008801705aa277200cc00900320274002400b8042007453782950315)) (q (ReplayFast.packedGroup 3 0x2400c8b8e80030024019800314d6023400780010976007c1248a67016e002c23b8bcb036e069414e801512da258c1dc8a6d0ee600da005ca67003e159462b8003001e02dc62789df093e01bc01480128007002c0018a6f000a00445344003801200cc000800b14ca04744d8801f0492299c05b8c75158231940648c4f093e06ec0f281e304be08645c58a5b0f1e08040ab8a69193e3704001818109520204058400b94d200040058a67001a01bc24f84bb0c12006c002400d8c12000400f8a6710be29a40068a6914ce007c42f8a6f001626c425987a918ae068465780230039003662b8a6f1362007c53380b7122e) (ReplayFast.packedGroup 2 0xa6d0016000c0548a6d000a29bc000800b00060ab453240018016000400180330012003462d85b3009e315c07c8e7d000e116c1d883b314a1000e00180010012003c5358499002e34c4686400d8ffe002e0048001171e0012001c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000009000000080004000000000040000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000009000000080004000000000040000084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000009000000080004000000000040000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 114, 158, 175, 204, 207, 231, 235] 0x88000009000000080004000000000040000084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
