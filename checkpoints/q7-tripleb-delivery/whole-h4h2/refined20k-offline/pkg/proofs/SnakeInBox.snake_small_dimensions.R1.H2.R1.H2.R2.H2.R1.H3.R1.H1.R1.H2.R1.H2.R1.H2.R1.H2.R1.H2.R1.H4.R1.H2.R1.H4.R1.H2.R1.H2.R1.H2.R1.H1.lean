import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a2433482a486071ed43e182c9154d0bf62748b0509c10ab615682fc860329cc52887b915110bf63f58aae85f72a8c08f811b0d750bde1d38aac85eb13fc179c1bf09c90bc627f84e485df0d84588836285d3269c5c489a485c73b1422b8ec685b33bfc2878f0085af06fc27542d590722dd441b42d39e1e063478842d1905220b442e42cf8e5e1cb40bc42cd94e22a22165cb25074d038e07181788593074411c42c78d1e26b2162c6d916b21b6a160c3a515590af6433886915790ae61d48aac856f2a8c35e8b590d750ad6097817c8567216c5ba885885631f9c51c892e850f0a1c55542af831a14ea088c1110caa2aba03ac0750baa2aaa155caa30b061bac36242a583061c74323863e8543093c0e2823e853b2a9433486d8853706e41214299871e0e2c0bd42978ece0a3a14ac7a10f462af2149c85d16e22182148caa100e2093c069428f90d621940be428d94ae2ac2145c58310d620f2142c8d105090a261a7835102ed0a1e09488b7050b23540be42838cd2248c31f4281954a1b8c5aa86dc84ff148c270427d8fca25bc498427986960d240bb4129955622cc09488b684df0ce419a817684db3cc47a041a9835236a2135c1a91b4d097e0d48da484b706a46d140d981b232f212cc0d91975094606c8cb8848f036465b423581b232d20cfc19f195d08ce0cf8cac8463067c655422f833e32a2116c19f194d06860d08c9084570684647422983423232113c1a1191508960d08c888447077c618422183be30ba10ac1df185908260ef8c2a840f027460741cb83962ffa102c1cb17f9076e0ed8bf083c3076c5f741a797c207840d38bd2840707845e741ef91262ab41e983a483db2a943718b430dc1079e1a2817683c72a9425a81dd8cc61b820e4c6e70c9a1b0a01ec03d02ed06ce6dd8dbd0ff906a66ce80011b3d068e492892702f102160428aa6834332140c18c86833f328c65281218cde2a940908aa68337324c5778c94830f32fc6608141828205345518691154903666588187196502ce06c8c5a8017002c6358c5b0336002c0d781df18d602cc6108c311886002c6368c4b18a9066e61a8ae7186d02ce62d8c1715ba3062005c1e30166077c61981af184a077460a81cb180a06840cf81a3035206cc0cd800b1e7e3cf45ca400b80162e8a0cdc19b176106ce0d98bba835306a45e441a383462f620cfc19f17d106860e48bf68167077c0d7809d0396076c6238c49186e30c46108c23183230445ff8bf103ce069c0d08bd117a62f345e080b3177d079e5f0860d17b9078e6258c5883c307845de817f177d07860d08bc083bf309c0c28c28835f02740ee8c12813b077c0f081af034e06845f18be517ba2f445e98bcd178202745df41e183b62fca0efc1cb180107760ee81db03922fd20eec1cb1805076e5f5800317d9072e5fc818117f507260cf81af17cd067e0d1819f17ad068e0d481a3178d06a60d981a9177106ce0d981c91e7a3cec5c941c980162e820d9c19b175d06be0cf81a717a9067e0d1819f1789068e0d481a3176d06a60d481af1e763ce45c841af80162e7a0d4c19b1759069e0cf81a11785067e0d1819f1769068e0d181a71e723cdc5c741a780162e720d1c19b175506860cf8bb30342068c79a8f331715068e0058b988343066c5d3419f833e068479b8f35171906860058b9a833f2ea40cdca9d1749002e54c8b968013002459d800a8333002459c800a831b002459b800a8317002459a800a83130024595800a800f0024587800a800b00145668006830f00145658006830b0014564800680070014563800680030004562800283070004561800283030004560800282ff000455f800282fb2a7c54d8ab882f72a7454c8ab682f32a6c54f8ab482ef2a6454e8ab282e7002c54b800882df2a1c005416d94fe002a0b5ca6700150576532800a82b327c4005415593de002a0a7c9ed001505164f4800a826723fc005412f9022001a096c80f000d04ae40680068253202400341279006001a092c7d10005048e3428006823f1a0c003411b8cfe001a08bc679000d045633a8006822718f400141078c72000a07fc635000503f62fe800681f317ec00340f78bf2001a07ac5f7000d03ce2f9800681e317c400340ef8bde001a075c5ed000d03962f5800681c7171400140e18b82000a06fc5bf000503762db800681b716d400340d58b66001a066c5b1000d031e2d78006818716b400340c18b52001a05ec5a7000d02d62bb8002816715b4001409d8ad6000a04bc0070ad2001204ac0070ace0012049c0070aca0012048c0070ac60012047c0070ac20012046c0070abe0012045c0030aba0002044c0030ab60002043c0030ab2000203bc0030aae0002037c0030aaa0002036c0030aa60002030c0090aa2002a02dc54b0011016629c800880af14dc00440558a620022029c4cd001101461688004809f0b3c002404d859a0012025c29d0001012614d8000808f0a4c0004045851a0022021c129000901060928004807b03dc0004035812e0012019c093000900ae04880048053023c0024027811a0012012c0890009008e043800480430154002401f80a6001200ec02b0001006e0028023000d00660028021000d005e002801f000d0056002801d000d004e0028019000d004600080170005003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x80e0038d9483c3078412880a3193608c20f0c187198d060e0c18247045e089c64c4183830e33120a3c20907c20f8c10281e104060ffa08cc8d3119e0d4c14240fb8306051c08c80fa896f093408681f8875f394c72a8395075d12d609f820688370ee420d44b187722aac51c841a895b06042e685c887bb2a9437383dc87d70604031805c875723e41d5409b83060fac08180fa80fb060404d807d00b90c860c1832086eb0604040805c859b06041ba400980120b32197c32f154912ae47c83088603002418041c983922a8a1a6cab1069a09fa14dc24f05350a0e0c1828282cb08ec57c823e82c72a8c0b18aeb02c90a9649182a48133061404c44a98dba2a92253c4e7156112962708ab0894713a455844a18dc22a9224fc6c515450d761ae8aaa893700043eb448d92622aba0c6c18d14d106660cc854481a7034c550448987562ab223ec1850bfd11de45c8aaa88e322d4555429f80020a7a237c8b7155510962128aae88db060c07d435f86be2aaa1b0c36115550d961b28aaa88d3060402e40d781ae2a82067c0cf154103460688aa0805b05fc016442d885a2aba211c423155d10a62148aae885710ac557418b8316134a0b4c1691545118e0b18aa282bf057c551446182ca2a8a0b3c1671545117e0c1863e841f083c553421184222a9a106c20d154d084e1098aa688b324d455744578d822a8a22ac937155d114e0cc8a82889b289c558444b94562ac2224ca231561111e4968aae888b28b4558444394522ac2210ca25156108a62718ab0842b06042e441db95461a3c4de86c0807700ec2c28aa2814708a40518c7918f631c46378c4b1542039c62d8c5f189e076c057cc35186e02bc55640a3842a316c2108aa11896313c0ed8c35014630da220c1b9087f09cc122416182c22a8a21ec3bf057110ee67a86ef19ed0ac61588aae88730fc40bb4437954a1b9c0ee4435954a0a0408a86eb02f910ce46d88e3157910c64ea842f93522ddc4d043ff87fe2f7a10ac21518c50b6616c8f04884f0b647814421842a31921f1c3e318150f861f08c1a883f2aac3f388ed11650ce605c81c3067110760fb8af103f5106e55583bf0fce22ea1efcee713ae3ba218fce0f063e384219cc18106720f7a20cc6fd036a05f4002817a882f360c1108d808827383c4368e10875f237455e43a5955a0e9457183ae881f26dc1eb43db851e0f6c0be440d946e28cc55e440b865a0eaa204c3ab16320e92203c3731341100646988cf15790bf655080d715a2034a13bc6950d3605e2110c277154d081e129823a83bf07640eb8176835f0bf455841a1827e08ea0cfc0b303e9066e55180b304ba0582088c03102c1043e35486ab02f103660bf857a817f1a9434f81788167043c0888aa2813b20544da88408017066c20080d9033e072c65081a10442081c005809d035e077c6408c6f190630d462580b3186a31bc60380bf154102ce6078c23016630dc6388609183102ce6188c1f185e311462a80b318cd081e1038c3f1896314a110cc4b04423154634800b190510060c38cca8337337c66e8401199a066c66744018396327411982590457061c66441cb8456100410a8c690396088462b440198fe08546318c5b18fa31c45748c6e842b072c6258c5283b7069c61d41cb834e081c62041a7842a100420381cb03b60ffc0d3440787c63032200c3e118390ffe5ed859f17b9001e6c780071b210fee6e480051b950fce6eb88191bb10fa673f88f91d010f9e76f89bf1dc10b6616c8f0106f23bfa16ccaaf05b23c041c68efe85b30b6455843e59e42066479142239e5200247954221840e311411183e1035e3082103c22107ca0f8c10343e587c2307a1f1cc07154201cc604420b84162a9a1f0cc17010a30621efc06700b90f7633186de87b71f8442043d991d623a455e43d793522de44d143d59d8a117c76343cd936e269a1e1c815136a269a1e0c29d02f10ed655286dd022a03740be43ad95560e9c5bd88b881f303c407c861887530e743b482bc874f22c455543a3836e2aea08acaa506a2045436e439d8ed61db414743959ca6395418c88e515550e4e5588a2316f628aa0f3c34103cd0e464d18b5f13550e3627e838986f22aba1c2c4e515610e0e5588a571232288a026c37b009a0e021bfc90f122205e21bec6bf15450de651e850115610dde0dd81bd02ed0dd60de805c86e72084411817881530294054817686e31014201817686df12242488aba86d721ec442817c81d7186c075861686d322cc555436789f20fb42754363925e2aba1adc21b02f50d6603880ce86af3b144b98ec686ab2384473817c86a71bdc55e41f583ea2b5c0fc43518db22a92001caa1000600dc0be80d701a22b6409442d78a460b5a1a7cf070a563c2216cceff1e020b645208aaa867f1b8459f86de867b33ec68843359a8e087c6a4432f8d120a72017c02f15410cae5a08620865322ec55543278ff6278415943258a0607e2191c46315750c86324863e83c712cc0f1431d9dde062c778431b960e08ea164c27105910c6672983911ca90c5e0be87e111750c565138b6714590c4e55683a916420e92188c68f134d0c3e7168e3e861b1a3c4ee881505d1062674581891d190c2e4ee89ac860f3c2c1834309955a0d0c1d242d385a63c52183c2d31e250bbe1778aaa860b25b44b58abc854b) (ReplayFast.packedGroup 6 0xe8472a409d954605ec0c9803702d101ee2a18aad015a2a9c03d809d079e0b0405680ed154a0e24172824f0476275417489bd154604e426c85528587149c161837b16520e1a0e6c1a308bd057e552866312ca047c25040ed849e059204ecaad015a07340e7853080f72a9c55683b91556150c056807b14722abc12781b90422059411d823f154a09cc1c489dd0a3e136416b8919072629c404e80ad07722aac1278165154a166c2548a31146a0f1c47c8541024e0af407c86250dd2186455180e5096a11dc4158548813b0b04241801d0a920c344df8aa3027204342b5407b955a2a9c1de83b30a8602b403d81b9154d01ee125824f02ca08ec11f8aa504ea0e244ee859b022a0d442548121123201ec55289dd11f2148442c809d12aa2abc22685230ac501ee1608483003a0c3417483c3154604e44df8aaf154613640868177008e10a4212805509f62aec22681b708ba116c295815f00f603b22b5c177008e10922b4cea91d7114c61e785530581115e29884568acf282c50489a08a9315244d2451f93ee27e44d089ad096a147a2b2c10d03e5158e27d84ea8ac321ac29443559ca60d5472a455f90560da22aec10d0855156e4ec80088ab326f44d140f5865203d41b4409d87760f1c1dc809d096203d420f4557955e24343f389b50a3515563ed849a8aa70b9c17081768aa307340e78176838707040e181768a9f094c098823c861b26f4186454d9b560ab46d6454b9ce60f1c73a44519b561fa46d6444f88a2113a2a4c9fd134d11362218b890899151e47c85910525150e5588543094a148c55343db82fa0f6c3f08545967a20fa2a1c1c51561150647c859b10b914fe07c846e81db00dc0bd407580ea033a074cc7118de03a4076817a88bf05e4321845e8a7b392c72e405f80be11a229dc14b047114e60298aba8a6f0ee417b45358fc620f2299c9c50515076e0ed8531969a0df2227c44f1575077e17382e103bd14be556848916360bda296cd251a7514a62c185288a4321ac2904529937a149641d8b69107914862c989dd10b9147e4de8aa2864f166c193409d851e05f43f1809c8a3b2ab405683b90911146e1b1811b08a9145e11c8af7047d14464da87e7062f20e40668840850f2aac14382850ba60c5a24ec49d09090e2634786a7040e2a8a125c24b04ce08fa108c5110711029e05380ab02ed07561078af3042103660bc850101b1074e0ea81d309a9144e0e884de82d32a8c2318aed02d1143e0a8815303cd0bd6558852305e90e3651c8ab1071a06fc1c245018d421a740bc44fd827605da27acaa5139e1bb425443b584e20912093c85910ba049c1da44ef8b0203621acc03106b113661a280a709b101ee553821b00f6083a276c17d051e1fc443144df815a137a224c5230a5611221bbc24f015a06e412240fb82ee0ddc07d44e992de25c40be44ad8bae12b2273c699136e26b221cc3ef08710d66550825d06b10bd617a8ab08327063c0c9817a89cb2aac28884e380e20d72270c4f909d5137e13882530262091226cc08100c60b321bcc3790a1e2aba207c699081d135e5588a39121a108210ac60104290f1e1e388ed1555135617582ed02ed134e7538eba84633a6c73b823089a3395c73344cf9c6a3912266ce131c4d080e6f48dfe8353080c0d444199a9a35821f0cd4d1acd09b61368d3686a7348469b4235846a344218eccd319d9061e0c38ce685b3334c673426d84da0f84691426d846a0d4c6894235845a08d467e422d830e08b46744187844a061c66a405d8302029403281cf00b9069e37a81ad0831060e0d38c5f03060c7463b4225834e08941368c6084bf097c16c43e587ca0b62265cec11da513267618ed0898f3b0476844c59d423ac2261ce6f04a113067278e62897f393c73044bd9c5a390225dce0b1c3d12e67068e1e884f38347104417836637d2003cd6d000d0ffe6b7800687f7350c6ac43f39a8a356a12ccd191a59002e0058d088467002c68341a78466069c61e423398723142111cf17044508ae78b8f1c8147028c67841e1814633ba005c0a3001633ca0e5c1e119ad028e1f9822b04b208cc05181cb193d0fce0f08cda87d3078466c42239e36088a169cf0d05a50b6677e82d887cf3bec213425f9dba097a1f2cedb04bd096e76c825a87c73b5c12d42519cfa0942123ce7b048d062673c818907d23a120c4c1891d2106ce6dc81b2845f36dc11742279b6a089a0d4cdb10351001e6bf8006841335f410442059af60812101cd7704050f86687835399f208d6672822d830e3342112cc750305061e18e8187046a08b464b8c730449061e0c38cc2863b3174136cc391899051e5e6814684d72f2c0a3422384d6088c1f28f268447088c797426b84da09ac1f28f2484d7088c796425f84be3bb41f38ee484bf0c7477a425b84b63bac1f38ee284b70c74779425184a20fa4744425183123a52123c24707d23a1a123c1891d2508c611883e91d0508c60c48e8e836708c412381b31b8d091e1fd8dd484630fcc6f1422f845e08c40d98dc484630fec6e9422f87e63782113c227045e06cc6e1422f87f63742113c3f31bbd06a60d4822703663702113c3fb1b9d06a61f98ddc800f06a400384171b19001e0038d9a841309ac10484171b1508260038d98840b097c10284171b1108160038d968407096c10184171b0d))) (q (q (ReplayFast.packedGroup 6 0x2abc32987e7088e2dfc1b145a3849a02dc09f844087fb18a4317817c837706ec1fe85a28bab01c412e81f30ba32c040f84191844209140dc8aa681330ec41de83b3157500ae300860302f1009e0ca81911575008e013802b004602622e6c9ab16b626822e5c14b04891726056825304790c6e55282210b3612a211ec31b0479171e12681c304750ed60dc83b48b8b0d1c55645c3849e02b411d40898b0e0222262c605098a2a822a4c0ad0a9116962858198898b093c11d44a7956213ec25343f387e634fc699432f954a278419741a38c02180c0d14251955a0d042c5422784a21312102c205044d07860f08d0288a3028c682422f8b4a3aba0d9c22f08a206cc6fb45c1845e37ca05dc22f1be102e605c80ba86ff0c6455583550df61bdc1d7426384c62a82044c08906fd147e4ea89190a3d16fe12781c3047d16f612780ad02960ed2271caab0a1a138a004c9db00111556409855487131a8c1c445bb956228e44828a24859b0ccc1668081154d0b365538067059909f613e8aae85232a841dc829088df11bc55545b9839e02e41a283748b6f1c5c2eb85cb04290c761f2831c8b6b28fc22145b38e3210822d8ca391561091e73582468b5f166c1a845ad923e246411445a7954a275408a40bb817605da1f4c889156108d648c8ab0845b0fd41fb817683ab0fa42624025845a08d419e816919c1008e011802503ed062672c85a71cd2062201ac1d5154d00ae015803503ed009e013803303ed0de6375837886ff0dfc3ef849a89a3383c58e8e108463134411844a7956208a459384a68b57166c42e45a98d5224744d04597902a26fc4d5455b827204f40bb402983e600a40fc435b9a763542073caa11896039a004c7c100110d6610c835a81572a841dc8aa101560d622a6caaf0c9e0d8a1eac0ad0af90d9e198852306cd02c61208ae1047101fe058807e86473b1476383d50645152e551825308c514fe1cf82ae80ff01fc23443659cd63af4123835f8b4a3ab2154caab05522aac1b28ad906bd12362468aae80e701cc550448d891a2d3c22a44ef8ff2126a092c25d03e5038e4de89ac816b02d409280e286772ab41dc833b0a5d0c5e4208317025605f20a7caa50f5e053a24ec4870939130e55881d104fd06d619680ad079e14fa0d6ccf519ee06b40da817a808307cc02081f6844b166c30d41eb827a05820f4c1eb03d21092073c183044a039c62d426f955a09bc29b44178c061a5c2cb84ee80f32a944f0829d00f20aca1aec4ff06b90fa62a584c28463156c2a582308313152c0c443e58a9a0fa20d4c4510351089e2288226845f1144117426d88a2105a0f0c54d03c1072e2a681ca8147153405141478a9a051c1364187828e15340c342358a9a051c11a422d8a9a051c11642258a9a051c11241838a9a051c0c14259801609621efc3df07c9097e1ef825e84b70f7c12d43e387be0f8a262c55b0989091e2a5824684a3152c73882508b4f156c74e45a58ab63a7a156c7e9055a2aaa2d1c11d08d900860b0802102cd11ce23989bf05d1168655581790b0e1f6c1b4459d82a2054c0bb458d866a35522c5c3cf058116265518253027e05822aac7f70aa911be2388b6908dd161e447889102f1013e027817a85df2aac196829905dd16162cd89e110b115fe53b816485bf0b6c16f817688172ab41dc840a8afb093c0b242f39562148c179457b8272081a2bccaab07720bba204c409155902be0578aa08aef052c13882408aeb09cc04f823e8ae7051c2a6822d067a08d421d8ce283f701a410d81fa8a631434298431f863e380c6f28dec8ae3043c4d0456f9026205c0bc456d815a093c0b2456b902a269a2a4caad05ba0eec165c2cb057108ce4da89aa80171534119856b19c215942a4800a8ad70784005456582d233322adce97123e3a622a6cc93016632520a3c14715411146228854d1555152e2a58aa08a93072c05145478876333a2a2caa30062123c0868160807f2ab40568536805f00fc017802c8a870f241d8454190be045414740e798e2039c637453f87720ec20edc68f03b5030606080d50c3114de29b8aac8a770f3c47c828f0a8e13b229ac3cf13ba150228fc9bd058d141e55189c50ca60ada272c9dd0b362162270c13d154507360bc80bf0cb60732162c2c5154901e63fb817880bf01e402f449f8a4214fa23ecaad05ca11de1e783a4889b0a3c29a817c8087010c0bd43db851e0f6a1d0c5451081072655186e70c9a072459e849e81ef09c429d407b849e01ea077c0ef01ee18621bcc6e702f9053e37484a880f72ab4056807b05ee150c283816504762a94241838913ba0ba44de8aad015a01ec24488f90a0e150c29783a102ca2a941c482f713ba2a9c2cd812710ba2164551823b027208fc1398165154a166c29080f90712120c4ee82e9029e0d4400e89b9105a20ac433844d08ee147c1bc855b0a6228fc20683a90c4a11f4042805d02ee011c272444d86522554226852309c114c603885648a4303cc07286188a0f06e4553445f9d723b220d2ccf5034a33da22dc5070331060e62581828743093c1d08543155e243455680ad00f60bdc0b2823b154a120c35389dd07850e860dc8aa6872700ec067426b85be0b6c0e1414784d600ec0a343879bda380a00fc0d3003e033a0cbcaab00d60e3c177416999ea065c67b40ed9ca6) (ReplayFast.packedGroup 6 0x18cc355810f154a059c167817502e2112430e820b160207c41068073010a0852029c05515462a8455680ad00a6153c1388aa680a72ac440a80ad154609744e98aa50bca18cc09e8139095a11cc0f38aaf021a2a9c0dc84d90c3e092c11f855b0442016c2cd85a700a6012421285090466044a029c1e7074a0b2c2ff826f11f214ec1df83bd00a6127a2f2caa30b922a9a105c20b03e60214039821484670f241d984888303385c3234111956228fc38f842081f700e42a5405581f6015453b8465155e13ec556834305e62a9a02ac0fb08ca2abc27d8aa3021a0e7440a8aa104ba274c2f2810f0302015455188150bca18cc1198597022208b213ccaad068611da07dcaa11546274c0e2805501f618cc09e8139078615ac13c8aaf137e13bc1fa822d01520fac0408aa681f703ec556447788ee2ab22f7c03b007220e22ddc9a716c226aa253c9b51206155c5b089a688cb2054253440788ca3b1a19ec33d1a4d06ee55889190b761cbc39681bb080d179621785ef134908ce11989ab137e10920ddc6a90376043a211c7b50b5d0f060dc84b686a70cf41a941f99bde380a029c211147e07e42118053042d0d4655280bf0781083e1a8820e8b27385c3238e3689fb28e427e42059aca08122b9c33d1a4e34ea10ec1b90a06087425b4557920608ca233c51509e20e1202ac91f1232240c02a446588ca119c0bd44ad92060f0a253c903094e274c5b08232894f274c1e14479923e0f0c5574475956208b425342cb85962ab2235c7e7147203d2220c5e5154906be2c984a8808b01145534089923229dc0d74045955a11e4550804506860e94044846a873b246c2aa41af8d32038a044c5230686205423a89d3037e0b5c0d7860f0422246453b8557155e14ec3268643011218042564297873a0a5a04fc09f049e110229cc02b01d513be29c8aae897b0ef40cc447b877a2aea101c203097911ae550804508f603ec55644458fb613ba07dc1c50b85015631a8aae808b11d42358ab112321964551865d14ee196c0e38aad1562196432e872d0e5e246453b8aa715422a8c12e847508d611e423d89d30c22190c557842d0a8a15cc0868053088a059c02a84250a56142426c8045015a2a82022c04508ea1a8c0878aa5000203ea022c5ff154e137c3bf837700b6011232dc65b156117fe1e485fe8cbb2a8c550847b154e1724556465b884216ec2b98aae8cb319645588a770d322ac448c89d301c516ce5588a3f0b65196632c81b9154d1966550847b0b862ab20ddc37303750cbe552859b065d195e082846c8cab184428f40e3902a038a328c5c3155910b62168aae886b10dc552817d0b1e10d213fc34304fd022635580888aef06e42bb439b9ca60e6c72a464d936a20544d644fd8fce0da224dcaaf0fca13f20ddc7df0fee126a044c72d0e5e0dcc16787f70111040608081ba817b02f406a84a88ae704342b9463183ce0b022c5c5c50b15176e4ba897715790f9e42f8b4110c50c1e1f38306885310a45564573842228e421240af868611f2012c631015e0092266c631015e15ca25ec5db09990d3e2ed84bc861f176c1874147815e18c40a34187815e061a0c1c0af03050cf6318833c84b318c412c400b8c62002c68c8d2e85a70d3c1694307869e0c1a323c5db1c5119163188d16894318c468a42138bb638aa022caa7042e2aec02281b104260484250464394ee274c48689b5135a043c2aa461d842213ec210430b8d4626d453b890d102a0c2a1d4c10f13590cae195861c852f0ea414b82bc89472ac42518b090451040e081846c8a73043427d842488530f4c1844113885214e402ac42500aa10a2083c10702260d8a2fdcaa50b1e1bf42fd46418b3603ac0934431923210c231fcaa50b36277425443e187c208121a8c12106a118f655180391546040c24cc49902c118ee08285f08c7326d448689a28c6f04342f844d19bf213421a7c34f154d112e5588a771232112a31ac1c5094d18ce3538137154918c668581c71a1916365538d331a7e1632316caad015a0eec17b462b95620d0c291860d95621834252442d885a2bc4214460f8a46183a313c35f1d790c464de83108c4b1a8c21844fd955e25bc22a4143828613f202ec08106660172311c177015209e41ba448d955e25bc24646218fe2217a30fc273016e145a30bc273027e094c04f82448c2b0fb427d855c81cf02bc07346138176381a2aecaaf091e1572050c0a10911184640d881d02f10dee040837a8c1f0fb41a185628c1b2cbc1c2460b86862ab21dac14b07691826039807108e118164ea8903134d17fe1d982b883d72a8c01881ea88a300ec01c883e848308146a88d64823b06e4120409b823a026a102c451040906a622881a88413114410443ff88a20ffa003c451000d17f65558a3f06d117ee35187b5095117e648c89d3135517de0568aa085771ff415d85848beb09341da45f381ee2a9a2f8c50d03e517be4df8929123e10922f6caa50cc61bc425045eb8aee2b8407b45e9954a166c3da81148bcf0cd46a845e58b261bac25445e3833e085e10e821715750b260a682c88bc326c44e689ac8bbf1c7438f817888bf3aa422f436b9c1e0dac708408381060f4c1bd44519ae6098c6b840a388a2028c2ee8cea8147028c68145dd99ea33dc6718aff19c1176e71285c51c45176619b85368baf)) (q (ReplayFast.packedGroup 6 0x40e0eb81028a3f135413744dd899a181c3c0878f155a136c17284dd08162a8226ecaa511f2180c300859b00f10106038804085bb2ab416e862c89b7181c55682cb07722a82266c6070bea2a9a238caad05ca0c2214cc29906c111a62388073019d0a462fb829088372a944ea8436877f156c10340779232274c4d0406d80ee01b448c89d30ae1042e0dc810a86b72a942cd89e105390c064ef88f70601063e12e853082132a8c084818f077d07ee55885870b6505860dc824f03f5009626680251545025604a80930cb1046e27d81c5096d029e556840509ba100c26d80a7023613540b083ea82370d6c40a811a86b7101420180a709ba136c20d817f06e2018c1ad441b911e224450b84050806029c1f68aaf09ba161c1588aa302ce12d21adc375154d046e08d84050806029c1f68aaf09ba136c17b83c7077213f4039846902c30204553411b880a100c05384db02361014201817702fe029c1f68aaf09ba285c4488587111e0ac455181670969046e17b83bb078e0fb455787e70a3e0ee41f68aaf1472106c1dd8403123e0f1c3f380f50b3a046c4de835a82372a8c1e387e704a6046c01d81610166179a28fc9b5107103660bc859501b107860f08cf50146072c6678ccd15fa33da229c3bb0a3d11162af8ab088230fb448f89d50621015e2088056807300e455043158cca2ab2178c2f115610a0e443844483b30c5455840a58d3a0a0a02fc34b03b2029402f442b938e114a1d5c88f0aa901f60de807c803706941d540178036005c0ce40f78aa203da1d4c9d30c99059e4e983a8808710ac021816681370b84173855105c2154c2ad809a8a9b26f434782e8807b24341c8401d8092007401e444388862ac2249c9dd01c5124624885a488ab043428685d10c6d010e0108042871f0e3c1b040fb9546124c07d43d395620d0c1e942b58a9a0ad422a45458d3215621c8c9b5072101060e284ff00810a0e39682828533007c14c40f18fce271415882d50b02161a032c07300ca11ba072c0e501e211ba28fc8ed07720c5a050c32d014111862ed8ec4877f1184551412580c60492101cde5040506b653b851e834b0efc550406780ce11a20ceccf519ee06b4551843b154a06940ce449784ee26b222ecaa304ba151222dc49708b51036206845c8cf3093c0dc85748cef167404f45d78bae2aba33ac9c50cc119ce5568aa10b7a2a9a25ec48b04c212f2092c10d0249015e20a805703e9123655787e5091919c618784be88a71e7c2294287947e0a1a2ebca47155e27142eb464995621c6451f844280470d64011817a85632abc4e28649122e0ac2337c14b090906760ce817a88a723ac22945b595621c642da445394da28d4229445d831a2af20c5c45d0315008e034802286b7153418b42199a4a0d6c102410b8432042c0fa43b1879e0ec2336c05106b119ae2e28476875320544da89030751155649085548887110c5c38420841335441044643923e2682068c0bb0c8500e601c83bb01a1199e01d80d88ccb0ecc1e484888427287450b89a080a7386c1094045808a014a2c4caa3049a162207dc0fb154519863f38838846f08dc0ef42039bf2104c1014589821a059a23ccaa3091e04342c444018c1a11e4252422989f607141144285850a1bec20044bd8a1212f22a1c3b30a85197e26a80a706e90c9e47983268cbb1fec479858489db03e4290846e862f03d418b832885270a3c276859105250476138811c8cb704fc2e443638b82381a09dc13f069d046e4df8493091e11541b1811b062d040609d8100866313fc19882d685e30714178422b842228e411442238456088a02ac52300a90bc619882f0817b02f40be465998e20ff463746478de21bcc55e464583060b62321ce070a93386c31144a989fe01c40fb41b199ea06c467b405b80b633d2184caad079e0c221ffc58f0951077e0ef8aac869f07142e141b38a922ab2003c007036509b61ff826c85a7001c136422b85a608aa109c213069d18f61098e3c8c47084c71d41e183c21912051c0a30c8908266b5820889433404250452b8a562a9a30bc5510c4513ae2758aac839b177c0e644f189e22aaa050c0a1155913f627e8aaa88cf119c55845ff8bfe2ab2044c9d3011111ae2358aaa8c2b074430b460f837e183a2ecc5d91559131630184c4863709c418d45bd837216f220bc615155d06a640b8416828f051c0d440e981d60a3a03ec06300f900166388c6f000a03a22edc5db1d8d17d609885f4880f101c76243e19aa20f8231ac76902f9179e55789b50fce0d8a2f2c83f16ee20da2afc4fb045a08a208ec24d023910660dc861e82331bec08c427384e6074428b4147828e0cd420c454f905a157a230c167159e11821f3c83107cd14ee5518253027218f2279c0fd117913c62e988e708dd13ae2a9827884cb125c27983bd04ca066224fcab114ee16ca0efc3cf03be0c2224cc9b50c09001600283fc88e7156c11d442f92de1fc44b343d395620744306439f8bce2a9a050c3d3014108be1178ebc84930924122439d8fee16121cbc0ad040d0dee701818084d70e5c1cf8aba841b2a8c01c8498841735a410441bb84d60b2a0baccff094105c64d28b811341044e27884ea80b7069c67b405586960dea029caa313a62a8412e8055156224640298a770b6606ec5538aaf021a0e7421786250b2e) (ReplayFast.packedGroup 6 0x10cc1bc42a99576085c1924087810e05d425085dd0c89060e13c8ceb0942103c66786448147096415440078306028c1f9858d000d0e4670e862286e7387431e435b8b820e4a1a8c5c11c1102ee05d8e0883c30784694431d83c234aa005c1e10015028e0518d2a8307028c0054025804a349a073c0e70639022e07383e4810f060c18e406f954a01bc045808713aa0d42190c50f076103f609880fc81b300ac06c41b585ca06d216bc2e5072109fe13f8ab082070fdc081426192060ea207cc26101f10a0e40d8282817b03ac05e42a987e60aa2166c2530835001e105800685530f64003428b93ba0f0a0f2c1e5154909e60c183e483532a9c69983350515059e10884fb03b105160d48a1d142e22440b38587155a1aac0a283a9155e183c5534193954a1a7413c41678352059c448888f03262a9c08785f504f32a943da835a840f274c2ab41a9954e059c0d48aad0cb62a820d4ca1702ce2a840e88aad015a081c26f863308622a920b3caad02ce02b4550416782ce2a8c34a8a1714422874551816704f22ab41668a17143a2a8c0b381a904f2071415442cd86422abc3078aa6855319a42f98aa484f326f41eb41a981122a8a0b3c89106e6223c5518a1d142e109a089c5150225034e55083c701a5027655289e1088210dc0be406b82ce29dc4e9806b102a16a2035c16704f218045568aa114ee051434c8aa30c660dcc2fc89bf03520d0c23283ab155e2aac27c8109077201ac154825d0139059e5508607155a0d0c0b3802b07562aac2ec82ed059a0b5c55341678116059c556860f154d059e557860114ee059a1c5c82b016109e65508607154a09e41c5881307560e7455588f908150e2e5528b4b0c0200ac280835a84f32ab417d827885532aac1c582a886b30aac0214075877201d20bcc3ab02f10aae02884248033247c48c816a80270064009824f06b201a40dc841c83932a8c1bc868b0f3207240be858305560df405989bf08490c5e28d831685af0dc427f82d6888701c42f8442d95620d0c1c24427937a274c24b421f843e2a9a211ce5311ba39521c8c81907211086227842c842b1cbc10a441b827e08f2207caa519c210ec18243d98b1a082a1e2c24d08e50e9e2118aa487432ab40d2852e873f1a8c4ea89ac815f02bc5564393884e12e42688e06871f23e4305837a85b3039c16c4205873e08121bdcaad09aa0e92182cceb02e9083e555832911da11a201ac035041d0bee17282c994ee246431242c784ce09d455d41b7836e1bbc55142958372093c11f428b9a7e355213bcdf908260dea131caa1015a2ab2106ccf519ee1be437f8abc83c7078c0be41e593ba04ba0acc2e502b106a653b810f0289064e55080ad155905be2618aa682d709fc558416588762a8a0aeca771561056640c84a6828b0dcc03b413395460434106412f8b5e2a92096c21109f6110a091caa1015a2ab2014c0290085047e4e28446817b17a405e406b955601ac1c740fd82f6064c01b854a81b703ac30d80db02f903e61e2849081ef18a4317844c819f23e424440b181f214841d340a18b3603e203ac0a11559000655680010e321c7c38e8611038e2a9c0588aa1019e28ec03a80f701fa170c1108aa50fce106c302845309060b2a07ec075049e08fa067c71900ea1c7c38e8611154e071c2f58639049e15fa058caa10d1e0504552827101610006000881480eb02b455040018fce28ec329890d127203dc55081a902de04cc47688eb11d201d40998a3b01ee2a840d4816f0fce243414587e70ca624e40ac882f025a23a447588ed1542098c00086530ba61ce43d08304800305f44bf811f07b21e8439c82fb0d8e01cc2e7825d0d3218cc0678277006200042e340758a4a14a403a8a3b01ee2a840d4816f0fce194c486893902d6048c07e812303521f9c07b8a3b0ed205f4097824f0c120e4a07ecabd12fa05f42e980fd08de2a841278071072501d601d8aad0fce194c127807507261ce40f286090f321e842e1816502ba2af455281450622120c165426382b204b40b581230c6a0f62099ca3b01ee2a840d4816f0fce194c48689390a220e840968133024605f42e984f2826728ec3f38653121a24e407b81330ba61f9c51d8653121a13a449c416f921a29c4517842102de2a9c27389ad058e0b2455241a9815a2ab2099c159117a1ce40ae8133052903de07b888f112209dc48689b7102a269c0d48aad154202b44ee8aa5154e09c412781b9047d06a607b8a77121a103a07bcaa1138a241451d86530fce24e455680f7034a223c1dd83b90ada0e9c16a85810b06161c2ef84e9054a03f4552873904c61e642bb8aa681ef241455685c50ca628ec2aa89c50fce24e44b5896d03521e643d187a1154202b423e82cb0912206417682eb11f2157c2e2847d155a02b41ec857101ee2a9a2afc3a1057a15c407b8aa683532ab455085a502fe06a42c0855f154a141c32d8aa68b4b2a845568587054a2a942af8aa702a609c41bb457193be2a942cd85850f822524162456d8fce27142e988a109d2160c16a455f81122a840a58aad015a0b2c17585598386170a2aac1b3154115462c086748a632a942c786eb05010cee444833b15550a0e48d828284af07142b642438d1e050434c8aa504e2090a0ccc2570331115e09e85c885df2a8c347837908ad075e55583b905dd)))) (q (q (q (ReplayFast.packedGroup 6 0x240c48c82d9155d0296052826a847314f41238e310826189c2c982391c8e07f40c482230ad2099c0fa42e3843208e40fe822305c607d2128c21f043207f4177825085c70bbc13382e31d6a15a217ec3dd167e10da17bc9dd0bd1096e11087b50a2d04de209813681cf3b2412d408b8116039c0224181806a09e40c042679d9e099a12dcecf04b507ee76681fa85df3b3413342179d52134a0feced503f9014e029821685bf0c3c10b42cf80a612fa0e9c34303a5097e47a825e8147028c11242c799ea33dc0d883a285871ba437683248223224408842b99c860c6429e42b7867213520eccab114ae241451c888903b10abe55683cf0c6100960128d3a854b042c1c3429b93aa0a9414d410993a6042212ac827106a0ba2124c3b704aa116a103c815040d075e16382491575071e40a85f8837f26f40eb4105820a0704236417b90320b02052c0a502f5048e09185f4817b391c209859280a3071c0df838280532abc1f68aa3017a105c028848f021a13ec0e2813f049a00a214ec7b70f4e0eba14dc6110a990776552835501fa07720bcc4ab00cd02e655289e1053a05e2011c1510b3a02e40114299954a19020d0c24d034105360908656808b022c022411d863a163200ac015154e0534098811c850f14ec16f42719c6203420a6caad002a02b40a68aa704e20a6a142ca6b0819097e5298008829b205455189bd029a052c12f8ab105d2274a13bc8f90815078e03881e284bf005412b8aac81cf097c07342679daa0f8a04ccecd04b5018603083cb0131098e40a8560819b0334177425f8aca0c120d3ce47034e164a0e9c2eb03a6197a12cc8ed05ed09460fa82228473132c10f82e31d6908667548218844b37e420984ba832f37940cb421f86be132210cc35f1d7d085e72584c0842b392c72f420f84b20fea005c00b07e507f677b83de83f73bdc12f41f59dee0c1a033c0671549078e14c8aaa837b233c142418383062aaa05ec0bd155d04ae347849281af035c5554001936e0002052c4950149008e0de8022820704e408140178256005a012c0e70049075e4e9856a839320540be828f0a51067e274819f02f9065e6f682771c6d032e558833701950056556801502962a9c1388377154104d6131847081a337946fc841301a103f61ca842301f9005655380151562148c2328aaf07a62ab2084c28f0c4205f207ec64706fd005e6fc8363002d001669d8025000a0cf200ac01514ee1a6440a807680db205403b401595422ab453b891900da274c2cb8465155e2a8c40a813502122aac19683b9032e072400a80fc83932aac03881d680db2a9c5518aad15422054289806c8357352410f8d46834f0234047836a802f104c2a44005802e00120c1c5cf111611ba036cab1123229dc0c1806d03f5067e3f18938830333ac1e3410b9a66042c553413783020dca069caab1112034a095c363025500be6f6802e82170cf40854135826e04d403b41918aa611da0c5c9d30b7500be1a8802e8307274c2d44177923e18cc24089a082872a8c0bb814308b904ce3da82248257152418f8390823f0cd410c410b9a760cd412040d780e20d72069c287155500ee55082fd01ae034c01d8660817737b405d40cb89f2128a064c11f155d013e0278aaa817b123c27740a58356062a033c59b017a0892022c0e7081e333a01acce1030500be2a4839109a2380a010c021155900b609f824d0489008e040833300cd008617283cf04c60c4c13183cf05ca2a8421e802d15462a8412982d9006a098c1728aab0b16246409f80230372183c2c485f5021a117423c84d9026606445528021087200ec4ea84850d46127c2fd804500260ab401783290bca03d409581a703c500d60168aa30cb62a82017c211147212dc336855c805b2a8401682e5015a0f3c160850f049e08f2016c2e504c60b2c16c810b15560b94131858b0046032c0178aa50d160f3c3da8aa1077a0ecc01682e504c60f3c28782c0805b24644ea8485093a29dc0d684af06120b0440d881d093e0b3c30e84490372093c10b81f50bc6107408280a500e603240f38655005a08542cf80850069032e0cf83ef07e202e406585b90b3a08f41278aa081970b941f783f101720b2c17283ef07e202e41e78aa10196072428782c083930fbc1f880b9047a067e16c8088821706d4550402f85ca12cc3374023804602b455040238ce606e455082e50bfe0f3c160850f068a09442478aa30916121c2e18377005e099c13a82c70f32008a02bc2210f6a08e2017c2e50bfe0f3c160850f154a27541898aab068a0d1c15c81a504a20c242478aa30916121c4df8b2d05b2170c1bb824f0f6a1a2c1338275058e085c28c8503005e160401d8023147e015c03985d303fa10d420a87e10a7e083a02bc1a509fa2aac5518a3f0bfa0b0c09482ad0b6e0722017caab154610ac34582b706fa067c37486ed147e1924283873706d204a42378a73055a10cc0e440238a061464243848b042e093c08582a900ae04141578177073200bc01143818a460d0c1c042d99562148c1e942c3834a0ec41528aab147e1682017c153005d05d6161806481cf039c0ba84a10bba0b621e6c60d094a2abc48f83cc870b084451d8384809f0ee4271401f86c2007c02743c782ea159404343b187722a821d4c13102390e4e28685d4850b234c3238284864b) (ReplayFast.packedGroup 6 0xabc26c8552806b02b41e784770136073c040817506e90026002802f15590016556800506860022012caa506aa0dfc0d74009954e005455280350d4627742f480050a46074400a8aa5006a1a8c4ee806f000a148c0e88aad015a205401a8015154a27740008253027e1854122822100122aac03a8015155a02b40008253000a00d440a813f1556017455286a313ba18541d381210b36074412282210616009451f8145155e23e4255810306f6074c040805500ca0e043fe88e70a8101d60b5862b085a247c23f8aaf0422179c255864b052501be2008a770861017632e8aa4806b2a9c0028015154a27740008aad015a07441668457071215ec144805d155a02b4002800103a215ec22b8289102a0054552827304b6166c1c485c9059a2774174821300de280c50c807b006a01d400a865d154901d602b8007155e23e41fa822d00aa185c3fe80730a9e217a037caa513ba084c2e481771342287c03d405d8a46100201ac05d003a00fa002caa703720012003caa50b3616ac168838b024d0016558800514ee2ab40568815002a2a941c48aa70002094c0038ab1000a00545528aad015a0e2453b881500ee001455680ad002a2a941c4881513ba0e9c2f4800104b6166c5588a770e3200245558a3f123201bc1cf844b0756044406c895507cd00965558a3f074e2a942cd8719024e0a6427686030ef2161c07f826a801313740744007887e04fc03b4005955a02b404388151c860054552838900ea34cc5538ab113ba37e4000825319c23574166861f047e0ba462d822106361adc2cd8279006a333c08a8007023a1914105822501963794209800913723a940028015154a2ab4056800115622a9c1c480cb00123a946ae8ce10c3e316c01a811d041637e46f2861313ba021c40a82cd05d226e42098279000e0894129823f06361adc667822103ca166c0aa82750496390c03a8d33049209dc18c84e50b56049c1678867012a03bc050807714e2399420581d507922554191895b12923ad42068c4b098e05cc01281fd041a0814111814703ea04dc15240059c62034416f80ed013a089c5388e6506fe091c17181891c8e164c1c3820518960012065c001155a2a9c056857b08ae079c00a8aa507122ac44ee8815059a0ba44198535081102765588076810f00541938aa480eb2a9c5588001155a00545528aaf00af02b418580090d4e1722004c90d13ba0c2c16683c2800300545518307002a2a944ea800115461a3c5568aa704ce00244de8815015e269a004caad00022a9c0178aab002a2a944ea83cf15461a3c0568ab1147e00240008aad154600bc55580210bad002614d84310a9a22442e78a6b14e22064237843d025217f41618255001100be1e780ad0815002655189bd03b5000640a8aa703722ab45538267002a2a8c552868f037e0024551809d154e2ab40178aad0002183c557402f85b2175a004caad154e099c00a8aa3154a1a3c0df830900ae0274721800915462ac40008ea51c6200545528aad154e099c66681cb081e338408e8d3313ba37e40b8868f0876166c0a788f111ee39940d98de504c6104c0d68109025606ac1368355097635740c3809514d619c4105824108c207540178387048e164c10f8e47031208640fd822303ea039c10b8231099e080c6258086801300545528aad13ba2a9c2c287f1156202741338aa30d1e166c0a785ab001200545528aad13ba2a9c2c28aa30d1e02b44aa81e5074e088414a4009801206cc0d6812b10d229ac15e8297039229ac00a8aa513ba166c347814f147e2ab40568433031a25240fc81e480af2ac45568aa704ce00545518aa50d1e06fc00a8aa5155a02b413b85850b362774347821500ae049c162895500e902765568aa704ce00545528aa30d1e2aac04e80cb037d027600a8aa5155a02b45558aa704ee16143f88aa30d1e2ac404e8aab002a2a8c5528aad154e02b413b858513ba1a3c4aa81e5074e088414a409d819a085403a805701390336558801515462a9418640cb802a2ab45518aa5015a09dc2c280cd0a460cb455289dd0d1e02b44aa81e5060608540658a090799033629187f113ba16ac19682670d1e0d9c55789b70ca60e14066845902fa252403a81e502d612041814075955a01d40568277002a2a94004858513ba16ac2cd868f029e099c10a805701de0b1427a80a11292219c142812a8613005432e8aa4800306cc00040cd811a0332114c229156103a62cd827701d216aa172c81905950a4e2cd89e105260e7429c4179954a1ed40bc40d38742034a135c0ef0a421ce210ac15102a602b402e851e83f3088414a41ed85ca0c82076ce430a7a0854076839b1c8e06741354087999a35746708086822f2a941bc817d022e07b20d3caa50dd60ffa054cab10a460744306834901522ac40e88523077e0d2c30640bd9c8638c410a80bc810f021c0a341879a662a9c04381f8805f38c401783871c622aac29e8215034e0d52022caaf091e04341ac855c804b01146708aa5030e00942a38572860f2a9434789d505f907e601a8ce1154a2a8c666843b0c8a15ca043c67918b5001662d80870009026622f8098801707840054171863a002a065c1710c8601dc06541379bf207e409b40cb81962aba177c33f15490a9617782b906c904460888ab084d70a942c94251955e3a8c1ab825084cf)) (q (ReplayFast.packedGroup 6 0x2aac0c78aaf00ce00f40338aab00e200040188aa508762a8c12680f9155a02b41dc851d062a010402c406b802a2ab2033caab065a2ab202cc3d1058d00f65558031154a00f440c803e80832aac28281f700b20d8201acaad059617fc23d403180622ab400a8ab102d22a8c48c89d3102a1732019c1b9154d00c65568aa10b7a2a9a014c24f0afa08ec55286a7005100ae00a8aac803f26440d34015802a00ac557801f08c900ae00a802b1546007c01882c9154a048c55340319542000427d81c5002a0d0c2d6802b154604340928815003e11d4001818a80570d0c00f8015038a1a6401584fb0b5a06fa015c015003e1194557402993ba20544d3401f86862a8400080ad038a0a8400f8aaf005200ac2b18031023608045534031954600545508257154a275440a854c80572a8427d8015038a095c552834f07ea009c4ea8aa3102a1532014caa1155e13ec12b81c5154a0d3c11483f5004e2a8c40a8410804f0004092855a803f00544da8aa104ae02b40e28aa5071220543024017954a277414c4015954200040e2824f015a005c555833709fe0ee4254807100820a4400a8033003d005e00b860f154d005e55781c5068600ac1158017006a24140b74017954200c4551813b00f201bc0148aa50b36005c03e80ad02fa009c13b84dd01d5009e0378029154200c4551813b155e1f9c0e28343005608ac00b8079154a166c03e80ad02fa009c075801b01ea05141a68aa6806b0204557403180522a945578aa1038a0d0c015822b00f201bc2cd801700fa2a9c04384d9066209fc246814502fa00d45578aa1038a0d0c015822b00522a944f0806f00fa021c2468aa704fe05141988073015a01ac033817905ba006c0184035869e05441c784ec8063206401a402b80f20d0c557806f00522a942cd801700fa2a84056891f080610144f0802b1542029c550801700522abc1a1813b00f604fc552807900de166c03e80ad00fe14ac178803109b22a9a03fc3f900de064c55289e1080a247c1a1859b002e01f4550842f02fa02bc55384d905ea0e3c2768293016a03aa015caa300e60cbc55384d90a46167426a838f071a0d3c246817d02f200ac26d87df011900c655787e7080a247c1b884d5071e00c4046817d091a01fa046c259016101ee1088a3905e62a9a03cc029154a166c03e807915420714056838880f3277408a4039812e024c557813f02822a8c3278117019100a655085bd154d009e3c7879304c1005e03e8aa10002093c056806f011e024403c82570686005c04d8aa3005213343f3809d0b2200e404d8aa31542005c00080290fce0d0c12780ad038a01e42e5827b04d2052c046808f034a0ecc1de807b051e025440c836f004e11440b14039819e036c30d80c307fa00e4172883d1306217204ecaa1068611f204dc09b002f0d0c5508001049e02b455584ff0772005a04dcaa10122023404781b3039101e603c8aa1154a02b40e2838880f301f403c8531154501e603c80af154101e6550813b027e026c0378aa50b1e01f40e2809d01aa030409984c501c201e204ec07d0c7d026e55080ad0686006c04d813f11f22a942c7807d00020a0429880c70dfa037401480fb04ee05ec55587e7107d026e03e8531154501f655081c5049e02b4110807d0b962a9203dcaa1015a150c3f3824f038a172c13d8269029602541b7807b032a26d440a85ef08c5025623380a7022501ee550824f015a07142e5827b04d201ec55d4087920a05ba040c9b5093501fe24d827d137e066a03ec2210f6a0a82037caa100fa01fc552825700de2abc232407f80fa01bc55780b7038a0e2440a849880fb01f405b842880fb0d0c1758aa700fa19da03dc36f09ee01d61de819880e71a9c345834e80df2a9c27d8343038a093c05b809f0cf201f430785ad102a01bc55282c913aa111418884e080df04c40a48aa3088a15fc2a24003849e000a032c151038201942e18aac80cb093c55680ad00ca0ed4553406595620c2c552405f8372090a017c1a5077200bc555405d955a02b41dd81ba809f0004555804f031e0a9c0e14055815a00041278aab00e20ee4196840b0af20154165836d056d01560e0863a806b2abc51c89c5005f2abc3f3831680330bb417581c309aa079c031807e802f01040f1401595560ee406b4009802e13442a4400585720e1c05e4001955a00241a18000800726fc4de81ea8003005455280010012001455689d5046e04d423b82c902b22abc3158aa6800300240028aad015a077c553805d155a02b40008253047e08842bd84b5002a2a941c4800900de09941a18005102a0f3c054802f0a46092c13a8aab028a28fc23b83a10a5e13ac01a805f010216e402a89d500320e040268073018a019417f82f90ace057c2788003014901765538aad015a0004129823f044215ec25a8015154a0e2403780090686001440a80a9005e0cec555805d147e097c069858f09d616e44ea843105020194174816d023101be5568009000a02b40ef8aad155e205400080ad002a2a941c484b50931017651f8aad015a00240008253000a005455281d1059a00bc1c4823f0442097c4ea86630506169c21882ef0bda165453581bd03060732004caa71562001455680ad002a2a9402e800905f6162a004cab100ba00245558a770c91017655680010b9204e422b80ad000a) (ReplayFast.packedGroup 6 0x942033c2fd1549004e0008012808b20544de804480c3018411140638b3a170a000c0011541018600e81f480bb0224558405b81122ac2003c007156100d601a8ab080b30b245584053838e2ac2026c3011561012e2188ab0809311ac558404786162ac2022c2e9156101061868ab0807b12c4558403b875a2ac201cc905156100ce4868ab0806329ac558402d94e22ac2014caa709b2019426a401d802a2ab200dc9c50b060b5200cc10d0725005e557848f021a0aac2ae400795422ab400384d9154d001e00b8815111e224400c8aa5017e277417489bd000e06e455340079cca223c448801700322a9405f802d13ba17144448aa100522a8c01884ad1d4a000468e8ce103c23574667858d0146082c00d81d5155e379455680ad049e390c0a28b7b08860efc71880d1000e10645534007849e2ab4056823f0442170c55289dd095a3a94557802719c2072c182881500ee29c453582e9137e37e46ae8e6518b62a9c003863f0c8a092c13a810b11f203f41c38489058208e41de83b3003a011c2108eb480632ab4056862d00ba0b6c1df402d802e00645528aa10cd6206401689d50a9900b65508aad015a19ac1738017003200a417081c315460f1426c8aa6805329dc4478891154a02fc0364019802e2244447801914ee043c036401b882637e46f28e430c260b3c029831904e100665508aad07aa06e455340178032006c5508aad015a093c00b83b5154d006e55685c51542006405682cb11da0b74557801b00520c2c5508aad015a093c55283b5154d00a65518aad154202b41668aa6802f2a842e2847d155a02b40f78017074a23e416588ed0a6e2dec448888f0052088414a8aa680532a9440a80bf0b3602e40bf8aa50b3602b412789e10b0a1fc455387fd059a08f414a84d906362a8c110859d08720de414f82ad0161005e5508aad015a07bc2e283a511f214dc23e8b7b1122223c00b8aa1155a02b412783b5154d005e5528501154a1ed453b881513ba005c00381a31359006e0788aae80332a8455680ad049e00b40148aaf0616171455082dd155e1f9c55682ed05d6070c40c80ad049e2dec0d083d5047616fc55181510b3a088415889c50a66006403183eb0072161c01d80850b3216042a880f700361862016caa5076a2a9a014c483155a0bb41758aa10ab2224444780290a020bb417581c3049e02b4122822113c22a9c2de84d909aa10e40a6812e80532ab4550824f015a2a941da8aa6804f2a84000803d154a10ec551802700b633d4014815702c22a9a014c03d154a2a845568015156200c453b843b154617245534027955a00545588aa1007a2a9421d8aa3006229dc016803d154a2ab400a8ab10062009c0148aaf17121a9c145402d8b922a9a013caad00820cb401380410a0a00f4552843b154604fc0198cf719ea06dc5538aa1155a02b401682750a160c540eb4041807a2a9421d8aa3155a2a9c2d18031002a2ac409f8aa100660e5c5398a6d0f261e0c0148aaf004e08440568cf719ea1be437f8aab00ca1f9c219804115562ab42e284d909aa0dec2cd88f90119010623780e501e60caa019c1b9154d00a65568015156200c453b803d154a10ec5518aa100520e5c01980ad0af6093c11f80270a1204340d88cf719ea06dc00081e7154e09d411982a8805306e45534027830a01040138aaf007a2a9421d8aa31542093c000813f08ba01141f7843903860492013c03d154a0104557843b15460434556801515622a8405681b119ee33d40db8001049e00c453b8029007a2a945568015156200c453b843b154601045578185033a2a84151802708ae2a9a014c029009200f45528aad002a2ac40188a7708762a8c5508457154d01260138aa7037208f414a8275078208740f9815b03d20c9c03a804b009201841544029830a01040148aad002a2ac40188a77007a2a9421d8aa3155e04340ce8aa1137e000c03a8027068201345534029955a00545588031171229dc55080ad005206e4553402795422ab4056803d154a10ec55185c70386009a026c03d154a10ec551810d15422ab405681b119ee33d40db824f000206e414a827507820aa40ff820107920132020c04100622a8455680ad007a2a9421d8aa3002a2ac453b82cd154d01065568015156200f4552803117120104353828a80832ab400a8ab1006229dc550803d154a10ec55185c9154d00f601e8aa1006229dc55683d503722a9a01ecab1002a2ab201aca770ca100ce0a4813d02ca2a92018caa100622a9401a8aad015a00f45588033071210c201ec015155900d60158ab100b200c4552843b154604fc01e8035155a166c2e187890e5a1cbc553856f09b2010426a8065155e0eac3338478808300c4552843b154604fc02c8aad015a2a9c1268245036233dc67a81b700ce17fc0208aae80cf01640188aa508762a8c09f8ab1155a0c2c2e14035955a00c4552843b154601ac557806700b204fc000824d036233dc67a81b7015a091401a8aa7155e0fc4551813f00020934009812d008900d6553821d04ea136426a8034808300041268275008101ae03384d70079019e558805900622a9421d8aa3027e000412681b119ee33d40db85c5155a02b41228315154e09d40208057155d01660dc8aa68083043425e82a8807b2a8401e81b9154d00f60358ab100622a9421d8aa30002))) (q (q (ReplayFast.packedGroup 5 0xc0da8aaa800f2a9c5508aad015a06e41278021155e018c55287e7005a00c44da80650166001c1e784d90712102c0208057006a08fc0368221154601a4476803d005e010c00f82b480d32a8455680ad00c62a940f6800480832a8455683cf0816008455789b5006200b43f38063154a010416b81070596107c01780df0c2100860108063954e2ab45508063154e2ab42de8aa080c700740dc80ad0af900865538aa50042001200ccaa100322a9a025caa7154206e426c8062806f2a8421c8037074a2a8428781e700960414557403785d613542ce810480232a84551803708f1003e550800f002207040314065955e00c42f3401595422ab4006801105d609ba004c0150011011600a804480bb0054146405b802a017202cc01500b5015e00a815c80a7005411a404d802a014a023c015008d00a600a8028800f0054003404b802a019201ac0150069012600a804c808700540244041802a135a01ec015007900ee00a803a807300541f44033802a00e2018c015006500b600a85b0805700540184025805a005600a8aac802f06e402b400987d20a342da8aa103b22abc5518005091e043412e8009002e04fc021401d803a0014552805d00e900260348072800b00ac553800903720012004c24f1541001602c8077000a27542564005800a2a9c5508aaf046a275455680ad07761364165881906220a1a002caaf000208d44ea8aa1000a063c5518815062100165538aa100ee012c55680ad052a08842ba8c5b00ae00d46f28d5d000a01dc0258aad15422a9c26c803513aa0c9c0368aa300890016000804b155a2a8455384d91a3a33840f081a90416060402080bb1c6200246998335041e0b4c1ad8e65005a00c475289d50006390c16f81d500f201b46fc8413004a0e1c002859300d501e64ea8aa3008901ae1238e47031201aa036caad027a04e40f3806c80ef2a8434786a715460e5c55640759546048c553406f954a0a74012c1dd011e0092030cce10115014e263822f008e0184752809880832a9c699811e804f14b40134003808201bc0018aa3137a014a037c015155901060208015155901060018aa30082057402b81b9154d0106552804080af2a841ea8aac80072ab400a8002809f2a9440a806f0f6a064c149400395422aac03a8aad009e000c0ae8aad00ae2a941d48aa6809f2abc055804e80af2a84553801500ae2ac2001c2071542000c03a8aaf009e2ab2001caa100ee2abc086800300a501de4da805280eb2ab41968aaa804f0f84013835280e7086c0f8406b803a01aa037caa50d460bda030c061003a07ea017c3bb005d01b60c88aac80ab0154556406b85c6) (ReplayFast.packedGroup 4 0x46010802f154e2ab401386450b46316a006caa7000e00145568aa1155e016c551800909b2007455286a313ba149c0808143001a0d0415f8083009e0e9c47c8121006d003e0098011080d0026002801d15422a9c5568aaf001e16f40048aa4801f2a8c02c800480130014553800300022a84007803900ba016c029805102ce002409283ef07e2050a001caa1155a2aac196800300aa00fc0148aae802b06cc550400f80ae0016553800f002a2ab45508001154e003c0028071015a093c22a8aa300be274c0224015955e00c400b803d1549003e5568aa7154200140dc80ad0b8600540114005955a2a9c5508007037202b412784d9006a2a94002865b001e19e42e1823f02822a8c26a850f04420b2c2cd83a511f200945508aab11da06cc552859b005a27143f3801b05aa02c4019402580822ab45538aa10cf2196c0d980ad049e06e411f82210b86143c26c800f09aa2a8c025815302822abc21c8aa1074a23e4552859b09ea2aac16588ed13ba2054131802b004a04540a783db057610cc290829f055a00ea020c9e1025e0acc4a780e2800b00d40028aa480672714552859b13c2019c14080330d66067a01ecaa715422ab405681b907120a2a01acaa715422ab40dc80ad0af900be19a8aa68043000468e401f9bf2001e5508aad000e)) (q (ReplayFast.packedGroup 2 0xc02b8aa513ba1a8c0298815135a17844dc8001009201ba000c01f005e00840008e65000e00140068eb50012390c00e8aa5002a2abc02d8aa3003238c46708ccf1a66018400881971c8e07840d4852d04120344209800b1bca09b425d8ea50ce2075429e824703120134002805b155e0074553800f1541) (ReplayFast.packedGroup 1 0x1003a0012000c003000a00040238aa480072a8455385bd15590006002801d155a2a9c55085bd000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8800400a000004000009000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8800400a000004000009000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8800400a000004000009000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 156, 159, 182, 205, 207, 218, 231, 235] 0x8800400a000004000009000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
