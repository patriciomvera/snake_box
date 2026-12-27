import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe7dc838e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x122894)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc157b2f4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d88b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19226444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b3364)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10e615266)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b826)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x124898)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb215c2a853)) (.fork (leaf 0x1c22844e891) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10960b414)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63b47586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xee15c1b817)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfe5f525e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2744680d) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x113e2043e)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb4561234)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a824)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123896)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x106e06262)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe05b9370)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12c8a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1338b6)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x121812)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x130830)) (leaf 0x1151d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1368bc)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb255d2b8)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe9dcc252)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd1d9c336)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x105603262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc357f23c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10fe18268)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 3 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437851) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf15db256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043c861) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd95ab248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd219c32863)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1da394668c5)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x114e22442)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10617b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf21dc39837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12789e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126645274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722844c889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10d613266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde19c17827)) (.fork (leaf 0x17e2844f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc638a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622b44682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x117e2826c)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb155b2b4)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1298a2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d439855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11e88c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc53827) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134838)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043f879) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd85a9248)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x109e0c416)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac5586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf63ea)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc024e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f02602))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x114621440)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f460881)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xecdd2254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239464869)) (.fork (leaf 0x105175) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe0dba372)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d22e454889) (leaf 0x154878))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11161b434)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10ce12266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x101dfc260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5388)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11762726c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc35867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb355f2bc)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeadce252)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x105e04406)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc3d802fe)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdfdb836e)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x72064)) (.fork (leaf 0x117197) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf25dd256)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c4768d1)) (.fork (leaf 0x12622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12581a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcb58f240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x128820)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x115623444)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239462865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x87)) (.fork (leaf 0x16a2744a815) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee5d53a8)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5348)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422744c821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1161e9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf23e2)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc05792f0)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb2362)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10de14266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1a224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11862926c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x129822)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11e80c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4e89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf7de825a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1922a444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12681c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10e615428)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5a034)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12b8a6)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd7da8248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbe16c2b853)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x109e0c264)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf625e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe35bf37c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11462126a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4d62234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12a8a4)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x106e0640a)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c54869)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe0dba24c)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b268)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 24 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc29833) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf3de0258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x106a0b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121892)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1308b0)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x116e2626c)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xea5cd252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f2fc)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdfdb824c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x110619268)) (leaf 0x1151d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbbd702de)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x6a054)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023c4768e9)) (.fork (leaf 0x20220438841) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd9dac248)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c1380)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11562326a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d5254)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4346)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1101e9)) (.fork (leaf 0xf21dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfcdf225c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1358ba)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb224a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10d613424)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1da2b45288d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x117e2844e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd1d9c244)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x131832)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf8dea25a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b724c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1348b8)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x108a0f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043e879) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd8daa248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10a60d264)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e2444788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x114e2226a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xed5d3254)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1161ed)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd55a3246)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc658523e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12781e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61d439833) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d88a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf4de2258)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x1766e55c8))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10ce12422)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4d897) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc6250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11762744c)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 56 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11a804)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xeb5cf252)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x123816)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe05b924c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622a452889) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x73066)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c828)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x14622c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12589a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x133836)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e27c4788b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1288a0)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13683c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4f01e)) (.fork (leaf 0x13e2644b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x124818)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12f82e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2744680d) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15226444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b324a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10de14426)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x122814)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc758db)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe7dc8250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efe15a82b11e253ef63b987d89f770a4c14c8f169f7337ec7054f6b9ed630a27dbcf6b184d3ed67b58c249f673dac6114fb19ed6308279dcf3b16753ebe79d8b389f5b3cec59b4fab9e762cd27d4cf3b16653cde79b8b2c9f4f3cdc5954fa59e6e2ca27d1cf37164d3e8679b8b249e7b3cf45874f9f9e7a2c327cecf3d16153e6e79e8b089f333cf45834f979eba2bfa7cacf4515513e4e7a28aa69f233d145524f8f9e8a2a8a7c6cf51150d3d2e7a58a769f173d2c53a4f4d9e9a29a27a0cf4d14cd3d5e52c8f571e82292a7c4cf57148d3e1e48e86ea9f0b24643664f83923a14aa7c0c2290d9624b27bfc7d513f21f627bec92f11ca1b9c41b4f7b923e02147bcc34701bd3dde3c388030fa53dd615f8f129ee716f430f4f718c4616bc3034f6f81c6247a7b6cc3d0dd230fa7b5cc1d1e42307a7b4cb110b6e2c4a714c91f01be38a40724f6791fe21b2718c92904e638c413d4f659242181c4db86049ec729fc5408f618a3a248a7afc5290112249279ecb031e3e2c1279bcb2116463ce62e285c7124a048c4974f47962225d45894f43967a2cfc79fc1450bbe248279dcb2f1e4e2cc27a4c5510172249a7adcaef15da25bc5614f5595ae036456c4f5d9eba2ba456b8ad91e9e3d747a98f4515d23d5454c8aa915763d747a28f5115d23d545758acf15a22b0c55b8aa71eb62a5a7a7caad12d62aba7aacad915ae2a3c4af8a909ebb3d747aa8f4515563d4c54e8f4f151a3d2c53e8f491e763cfc7a18f471e723cdc7048e0714193cde79b8a1a9e733ce45144f479e8e28ca7a1cf4314813cfe79f8a509e773cec5304f499e9229ba7aacf451ea63d447a58f4d157e2b045568aaf15522a6454d8a8f15222a2453b8a691eaa3d0479e8a491496291451c8eb7146d3d5652c8a5314aa036c7aa4f5d9e8a3d4c7a88ad315aa2b0c7ac8abb15522a6c7adca8714fe25645404f5995862ab44b38aae9eaf3d5c51a8f1b146d3d5e79e8a389eab15ec48f4f45953e3c945504f539ea23d3c5454f519ea23d4c7a28f411e7a296c52e8a551492292c5228a391d6a28da7a9cf4d14d53d467a58a789e9f3d3c7a68f4914d93d3e7a58a7a9e9b298c7918a649e9729c478e8a729e933cec7a28a5e9e773cfc79d8a4e9e7f3d0c79f8a3e9e873d1c7a18a309e8f3d1c7a48e071c0a282a7a4cf3714313d1e79c8a269e8b3cec7a08a4c9e773cfc79d8a3c9e7f3d0c79f8a2e9e873d0c7a28e051c0628227a2cf37142d3d0e79c8a249e833cec79e8a3a9e773cfc79d8a2c9e7f3cfc7a08e031c02281a7a0cf3714293cfe79c8a229e7b3cec5158f3d1e7e37fc6fe8a029e7f3cdc5084f3d9e72287a79dcf3b1e7a38046ff8a049e7b3cdc5094f3b94423ce648d8a1c9e6f245c5074f35801226d40054f33801226cc0054f31801226c40054f2f801226bc0054f2d8012269c0054f2b801226340054f29800a252c0034f27800a25240034f25800a251c0034f23800a25140034f218002250c0014f1f800225040014f1d800224fc0014f1b800224f40014f19923a246449b4f179236245c49a4f15923224744994f13922e246c4984f11801624540044f0f921e002a786c8ad00153c2e455800a9e131c040034f078dfe001a782c6fd000d3c0e37d80069e031be40034eff8dee001a77ec6f5000d3bee37980069df31bc40034ef78d5e000a77ac6ad00053bce35580029de31aa40014eef8d4a002a776c5d5000d3bae2e980069dd317440034ee78b9e001a772c5cd000d3b8e2e580069dc317240034edf8b52000a76ec53d000d3b6e29d80069db314e40034ed78a6e001a76ac535000d3b4e29980069da314c40034ecf8a5e001a766c50d00053b2e28480069d93141c0034ec78a0a001a762c503000d3b0e28080069d8313fc0034ebf89fa001a75ec4fb000d3aee27c80069d7313240014eb7898e000a75ac4c500053ace00384c300093ac600384c100093abe00384bf00093ab600384bd00093aae00384bb00093aa600384b900093a9e00184b700013a9600184b500013a8e00184b300013a8600184b100013a7e00184af00013a7600184ad00013a6e00484ab00153a6600484a900153a5e00484a700153a5600484a500153a4e25080089d2312740044e8f89360022746c47900113a2e23b80089d1311d40044e8788520022742c35100113a0e1a780089d030d340044e7f849a001273ec24b000939ee12480049cf3091c0024e77848a001273ac243000939ce12080049ce308fc0024e6f847a0012736c215000139ae10980009cd308440004e67841a0022732c20b0011398e10480089cc3081c0044e5f826a001272ec1330009396e09880049cb304bc0024e57825a001272ac12b0009394e09480049ca3049c0024e4f824a0012726c1030001392e08080009c93026c0024e4781320012722c0970009390e04a80049c83024c0024e3f8122001271ec08f000938ee04680049c73022c0024e3780c6001271ac061000938ce02f80049c6301740024e2f80b60012716c059000938ae02b80049c5301540024e2780a60012712c0250001388e0028023000d38860028021000d387e002801f000d3876002801d000d386e002801b000d38660028019000d385e00080170005385600080150005384e00080130005384600080110005383e000800f00053836000800d0005) (ReplayFast.packedGroup 6 0x3d1c79d8f371f3e2c7c79e8f951f263d747a88f531e8a2bfc5768b01155a3d647aa8aaf15de15845404f55950e2a6c7aa8aaf155a2bbc5768a8f1522035c2bb891e9eab2aa454b8aa7157a2b3c7aa8ae49f273e4c55b8f971eb62b2a7cacf971eb63e545678ae71eba2c027a3cf43169144e65ae8b5b22722d2c7a38b4ca2733e7c58d8fa71f5e3d367a18b469f3f3e7c7a68f4b15ce44e47ca8ad09e9b2bf47a58ae115ae2b6457d8aef12e22bb27a5d139159a2b2c7ac913b9f222aca89ccf911f262ae27c8cf91227244ec7a58f4d226e3d5a89dcf63150944e68928a94a26f294c27b8a54a26b303c7958c10a267312c7948c4ca26331643928c5aa25b44b448f8d1d0696346a896cd1b10223472897d12f225a24b46ca88911b2544be494912f225a24b46c988931b2944be4908d9308163652896cd93217a3652820d0411b86439c6e05041a08224b27c6cdeb1e6637b2895cdf31e6a37d27cacf93157a3e548928f5315313e4e7c9912b1ec63e32895d125152d3d0e59e8f43124e17cc59f4f6d987e3db4497823b187944a60d58924a24f3fec78a87170fa544965478f5f1521448e5768aef0b46167478c502d91721e3c81651219e323c9478b511f8466099410b511d89ae182288dc5bd0c39446635f8744a22b3c8412c9114a22f1d7c88851158436085a889cd71077a35ca888c7651e31443e4428872a21b150426884caa2173ce47af865d0355442629f85411e29441e384888310e54416151875d1251440e30d8ee11d963c62880c65b12453b8630b8ee10c3543fe152829d1e2d43f649281b3035601f478b81bf037224e287dc929006e0a9413a50f980fa3c5a87bcbc5178e19bc4914f0f8d0a3c3c80c4f7585763dd287ac1b5124943ce43789db10ed43c61728e7305d543be11c8394a1db24840a183fd02cd43ae3018920a1d33cfc2f18926a1cf235449150e5923e161476790e38b223c62870c92904f638c4496838306f639f472d8f16a1bf39c478b50dd87de0fe449c50db924e06540a9849103ea073286cc11f0355435e38c871f1e2943561d383a91e2d434e05280a71e2543461b983711e25433e1f883fb1271433649586c50fce1dec46090c6a19724ac3cc89eb0f353b3e48f85851d9e1602864cfbb04e9431e3ca892aa18b112c1ae8440a187208449650c19ae2212c6b950bf8f821f1c78c50bd880e223449450bb821a403285cc92d075204341bf4fe5924e07ec09c8fe4a16f10cc2179000a16b247c04080b101c942ce4978231074e0e7c4bc8398a16308c417f82e6a15f24143c8855f0fa542b65e281c7178d42ae2d285a712753fee3c88ffaa1531c3478a50a58f1e4292853cdcb08e23732852c70d0fa9428e2a287dea14315243c887d4a08337046e19041118e24aa84fcdcb08de373284ec61f137a187284dcb77171542662c9859520b5425e491851b12554256073891ea1271e7449550078dce229c8035091839e249a847c3c31271423641c89ef1079422e48f81fb01d142266d48f2f1b5541963f79064a10f261c0e75085923e07d40745083924e07cc812508199c20bec671507f9ae235cc42888531e3141f6074891ea0f73c6435f879ca0f31cac3ab5077923e256c071506d805624a40148921111641b283ac5dd10e53d7e0438f5f123d41ce65a8cc8a0e31774452870910e541be6948f2d1a5541b601589290052248438385dd11fe41ae4528878a0bf374482f5069925e1b8c82a50678dba3c62832c5450e0e1f6c831ca012039418681e8ddca0bf40f46ed5049a09224aa82ec845108624ea82dc8df11b224ea82cc7110e7d415e34b86910d3a40944925055907624ba829c587137a1622828c22b0d9224b2773c9210c063b9c300504f907624ba826c92f0dba3c0c41d504b8b623c62824c2dd13260b7a823c6250c5224ea821cf2f208541166b883ab1ae5410e1f683a3081a10aa820cdc108a2370a81fc75513821d4a81ecdd51e62375a81dc5c3106d40be817891ea0731fbc80e50378922124c3f78707203940d632a86531e2940ce47f87110fad40863c69020a06323e4489502f8b0227242c1502d8ca2193c78a502b925e20dc4738085124940a62a4856ca04f1c1c7fe5025924e066480050238bba21e2810c78b1e29407e49289e50cbd40762a2901b90161f5a80cc56d139215aa80bc6e9125d405676d8f18a027248449490110b5616bc78a8f190e1a1acc39f5011924218044eb85fea01f1b843a5500d86fe264c1c0500b978a06f45e35009824210640bb50078e9a27cc3a550058d8a2304410500383a2249a7e8cfd1125540060e689269fff0e6c4cc839c9ffb1e1c40187dc9ff71e3c78a4ff9892212547fbc88b0bba229438488709feb3cc423d4ff3924e07ec0eb4ff183ae249a7f7c6b70e7d3fb612b82511e253fae78c8fdb0db61d4a7f4c92d06f60e0c72d83a71e2d3f2e1308fca9fcf170430b4fe583ae26240e84fe385f20bd478b4fe185ee11741744fdf8e9e27bc3a94fdd93c222e27edc75b0eb23c627ecc9270916067c0a981cc9faf0d5c2204fd58ffa201449d4fcf8f6e3f3a7e9c2c5058e3c4a7e8cf010f323f3e3dd8f189f9b217c30d4fcb84b63c4a7e4c62113aa186a7e3c0eb01da3c5a7e2c92508ca020c0d54fc385860b047894fc1924a06d44bd81b09e0324ac3ca8f010f31)) (q (ReplayFast.packedGroup 6 0x44e6932913916dd3eae7d58b54a4cb49947a68faf1f4e3e747cf8b1ca4cb3eac5ac52639f562d5a930cde31f7141866e99060a2df36fc8b7525f9b7a45ba8b6cdbb22d949766dc916ca46b364491a525b9b1e48d289bcd8d226d49666c591369f1336247c452579a9244b692a8d389e8334647a04f8b9a2e3e2a837cd1520de44b4691506fa0de34c292ad25324aa343c8968d1ea4ab41bc696525399f24946672924f999e493665d924b9956492664a924798fe49168988c6a9f3730ec7cd4fa398723e8a7d2cc371f493db661a8fa4a26730c47d651319f6244c48998c2f1eda3102899d133189d44c68988c5c9ed72ffc7b54fb797fa3eda7dacbfb1f69455e5fc8fb4a26b2fd47d94fb1a4863ec489a8bf322ae301289ad1351825490e5ee9241979248fe5d9923d973a48ee5c4923996ea3e665b08fa19e862d3a7d4caf322493d0e91b8f431f523e8458a8af11f313d0e7a18b40a46f2b6c7c6cab115893e3e5228f8ea257290c7c74fb99f7244ac7c68df0a25744ac6fc4fb99f7248dc7c68deea46f44ac6fb5235a46a369c8978d9ca46b42246d95137a26e36948978d9aa26f42246d84f899f12368c8978d989f1342246d74f419e8244b46934f41a0de34d27c5cf8b225a34927c5d06f1a653d8e7b1912d1a413d8e8378d2e9f373e6c7b18f6d18913d8e8998c569f3744c46324fa39f463e6c7b68c469f3744cc62a4fa3a262318a7d2cfa51f463db46224fa3a266314a7d2d13118c13eb67d68fa51eda310a7d2d13318a13eb68988c5e9ed73dac7d6915718193eb689a8c1a9f6f3edc7d6915718153eb689a8c189f6b3ed47d6915718113eb689a8c169f673ecc7d69157180d3eb689a8c149f573eac7d68f9d16323e927d5cf43168944968928fab1f463e6c58b51259e862d0a7c7cf8f224a3d8c7c58f411f1244da919c5b9124548c6408834b123d437e790892904f638c486f8216a45f3c8438b86e30d6148b649381431eb1446e311911aa29b230c49688c9118a45341c1511f9e42447a915cf1f06b6042c082511d9242189c88e510d9e364432914cf1d0106019285dc92d075242ea818cf2104360d6410b4f359e6a40c27b8cf711241489e492838f072206aa912cf550d3d488e577859715d938ae175899905d938ce48f8e331c5603a271cce431c720ba2910c2ef12ba0ba290fc7d5139a1f7283bd07721294036806892ca43b3c9404e521b872a24ba90ccf2b0d4d485e3048920a42b0b6449552139e421ac2908c8231259483e41f892ea41b20e4497520b9e6223c2904cf290e05481e41b892ea40b20f44974f339e66127a901c79b125548063cb892aa3ff3c8410b4f839ebe3e0a8fec799125547ee791850aa3f31d1449451f78e8624a28fac37b125947ce78f8104a3e30b5c49551ef85b624aa8f6c2dd125547ae170892a9e5b3cb41a951e985be24aa8f3cf1d00c947961398928a3c73c6c01351e184e224a28efcf29049d47761c1892ca3b70de449651d986fe24b28ebc37d125947561c0892ca3a70e5c49751d1873e24ba8e7c39d125d47361cd892e9e5f3cbc21551cb82da24828e4c1671241471e0b18920a38b05a449051c382d624828e0c1af124946fe0d88924a37b06b449251bb9e56083a8dcc1b3124946de13d8928a36b09e449451b384ea24a28d8c825125946be413892ca35b181449051ab8c0e24828d4c6011241469e414892ca34b1cfc49451a39e6624428d0cf351225467e070891ea33b037c48f519b83a6249a8ccc1d5124d465e2c5891ea32b160448f51938b12247a8c8c585123d463e33b8926a31b3cd42514f4f875a0ec449c501f924a198480f513b924217744458604a2d700f401d892909c624827cecf9d22d62bdc7ad8aed15de2be42cb891f15b22b74563913b155a3d245574f4b955a1574557516ba2d63d2c56c8ad71e9e3d2c56b916b231a44ec5648ab11f1e44947b18f8b1e8244dc7c48a43129e29127a7cac3158e3d3c89d518d955a028c557518b82ca24828c4c26504d63c4a8c3c92f08da24bc09090eea30b02d40578f12a3071f4c4fa87d8a303247c101804b01bd45fe5b8862b16e54016802892ca2fb0d84789517b9e6a121c25150099c6e38b4804517981ca247a7b9c6231ee545de7e48ee10c4e3c628bac7bf0f8624ea8b9c89f22e321d44fb886ca26f44dc52b4f4b9e962b828b7d0411b9145b68208dc6a2d73d2c5714f639ec62a0a892d125152545a649480371c6e09d28b3c925010a080c89451658e8224a28b1cc910536324a8b0cbc50cc62f1a8afcce10f7a338a8aec7ef214a1f543898f149cef24a41398e7704e9456e319818f1e3245667948f16a2af300c7aa8c00a2ab2f4c5ea8bc5178e2ee44c58bb0a2a732443ae8c92a2a309dc494514f925209ec4a68276a29b0894495514b924a06cc894839d1c7a43528a4c92b1fc6451e49582a706360b8288ccfdb22323c628a2c8a521ae21b28a1c7b90f6a24ea8a0c92d044a112c1bd513f924a021489ec46d22513d5e20f813b07d53e5e2f085e51e293d5634a892703f208044928699123d3d6649381df21213d160d0819f1e253d4e2e186169ea324b41ae83f506f53d761cc892ea1df10848774f939e36132a7cac5ef0bce3c5279ec77d0ef23c5279bc91f1ede25740744f3b85ee0bcc49c4f478fae27f43e95139a272) (ReplayFast.packedGroup 6 0x33aa7cfcf9f1eb644929cdc06d25954e666388c84a72f2dc431a8b72a72b24ac03682f920914e4e5b8818116e54e46670830319c54e3e4908f17259600cc98553418eb64d029c6c46d04720b944d282f0a71724bc7ae8997239d4e266a78d64a70f4d347ae5385923e46b6042919ca6a34d448d6538396e218cc5b9538197362e8a80fd01f12493b5637482eea17f338485f8ce29dbb3b7476a91fc9e6b228479a4ed7a1263b5c863501f8b76407a9bfc6b724254df649791bd239e0e9486a83a3037624e29bdc1e503be24844458f70a6f309a41318f12a6ef06540cb8f12a6eb1d3c4f68750a0e3222c838537396e218c45b9534f925e3574822928b1ad235f49a7537198564144616536f98563e04616534d874a4d329b6cbc50cd62f1a802c92d110616cc802536b83c6077449c51199e32446435f89bb23ed4da6918833d0e9e4d9e27a891ea6cb247c0fd919ca6c73364677536180ce479a9afcc2b263230b29aec92703f64d6e0a69000a6b307d481253578db61d529aad1a91d8646aa9a9cf9710dd44ee89d9351939e43aa9a7d25b24b2418492e8faf20be3e727f2cfe5124d468645191a0a69b0e8c49c4fe583be3f9299ed33d125d4d2e0fa891ea693175c2ed8f14a68f2e8c5dc5341a68227b49a1534592521d6c9a0534389da22943a8534189da22943a7533f89ea401a99ec3a30826473a99dd0c31dd2469a99cc927200225fc8cd4ecb89b6459476590eaa66f24a444186c5266b469476291f8a0f724ac7e88fcf0a3241ea999c4d90b2215ca998c92d11064ba2997c92b0d8a234c863532d9252137444791a4a657103c1f553298fea1374993c51b0d0215b2992c92703ba07ac8cd5323924a11b40909166a643247c05b931f83ea4672873c8d721ce24aa98ec58f0a2a15c2974c92d25c24ba298dc92d07fa24842da8893235d4bd67ef92f4a6333e04113892aa62f1f943f9905ca2234444335866d262d4446334866d0cde19ac888893aa62f1da478c53158d7a48ba989c92907fa00e48f25311a38225dc8df530f84761ebc172530d90fa21da985c921239225cc8e55309924239dc96591c8a60f054c0aa8f74a60b134c7c95303827e3c4a980cf5f010a465297fc33d01420c62846d08d125d4bf63a5874f1df6440a97dc4d51f254be61ad83591e254bde2f588a510d94bd6497812108da461c3a9874f0476108c90d52f3a36626448da52f19e4e3f8a977c92b0a26234c49586c525694bb628b858f0ae14bae78c8fdb0dba1d52974c92d234e46bc36085b31e314b9e8d78f0321854b9635c9212a233446449452e38d6e48ba970c84725bf212478c52dd924a46e44b090f4a5b71aec917517d86be45f296cc8e712494a664958929044e22547c29299112d4b5e10c91fea5ab04348e152d3925200c496352d1843a47fa967c17902fa3f8a966c11b23e5471e8e3897d23154b2e0bc817d1e2d4b2605b833d06314b1e4948225080a4792962c36508961102961c7370e76430a873d0e708a224b2960c36b22694afe136826f1e254af63709212a5771c8c3e952b9a5721fb4196892aa5731fc44944f819f021b1c49452b799de33c48408cd5196e330295ac92b0fce431a959c92f074a116c8e85135925e11b408f921a9f6b3ecc9378bd124863dac5f18fb5226649d45de913518e648ec93d8bd31f4a3274952907317ce32c46618fb71f4631d46448c9f196633149408cdb250a33bc9438d0325163e2c92d8d4120c2354c7d38d6924c235f482f925924b94ac66ba8f88a55f352c6b352ad9a9635827b1cd3b1a223d8a955cce719f54aa665e8cd6a54f32f466852a5992e32b2898d131190148ee6368c809f4b31b46435135a26a3e92899d1352265490e5e58bde9f632f2c5f24fada4722ed27d9cb9f1769492e5cf8bba9f333e645c54f439e862da2926cb5116d1494e7a18b62a4ab2d445b15257a4a235dc92b8d5ea4a344b492b8d62a25b44b492892551a7944b68968d4ca4a349447b192531a254946927925119f9493e924924f19d14926924924d19a54926924924b197d49269239249195d491e9229247193149168989245190544c68988fb31f5a3ec46195131a26231ba7d9d2411f66490c5fb5241a47e49045f0523fa47a48fc5e6523da47248f45db5239a47248ec5d052399f3248e45c652a39e421b8c3aa872b0d613e667d08f9916f13e867a18fa116c93d0e7d48f4316a54a867078e0d1e3601347f68026a53f3c74052806b032e0192890c2a50ec61dac14e9120a2b718c40c3915aa53b1a8c296529b90261f2a94cc8130da94a5e4098770a52b243442d5293921a1a82948c90b0da145be485876e9f1b109c0c9523788e611527c8c47300e13e7e7cf8f90a24b3e7c56e9125246e2bd27d4cf9f1f523e3456f5235a46a45ba92fd23524bd496e92d925ea51f35b46c1528d9ade3602945cd6d1b014a266a18d58a50f350c6ab52859a0e3d02941ccdd19e94a0666f8cf2a4ff3374679527d996a332a93dcc8d194549e66478ca2a4ef323c65252759f3631e27b5cbeb1ed549ce5f68f6aa4e32f0c5eb526f97822f5a936cbc317b149ae5ca8baaa4d32e5c5d65139a2722e12933d13917053e4656e8fa89f3f3e7c7c88ab49f3f2ac456452619bc249827cecddf24c13e9e6f08de69f5f377c6f35265a4ca2db27a6d26516d5))) (q (q (ReplayFast.packedGroup 6 0x53660428f80a9af263c8f654d58a2e3c62a69c92f0832486a8e7c92f0832473aa68c3b5109624baa67d19d12c6467aa66d01724413e06175899505d14c6698c8f811251532e1168f16a99324ac8f5895723dd531e1118f16a98b046c8944ed58dca3b52a5fd4bf12594836497920f13aa4832a61c08505d553060239076a97724841fe94baa97f48444e891a6a97b3c8c17f8f16a97700e48c550c99252095486454b9925e044c8f98e5b1eb952de494892d044a4382a5ac6e5242542be8579126a38324948dc895b238152ce2a794b18fde1f52a57c92906564c4aa56c70d25c952ae1959490a953227ca53c711279d52964458878a9433d5434794a112494f8649693e11e29528e3869212a9430214894549f822604fc8f94e3b821a0ea41c24f6f9ede38ec8ce5233821e48cc496549da93a38a4782d0f11e2d4cd663e8c9b193a454c634923aa3f347e499a8f04a66f24a4362888323f24cdc782cf051e315036a06819b1249527648f80eb00f645e2a4dc927092202a49d95499854e02a419c93e4a92f2dc45b98187031e3c5aa4ac3472927021417250e38b1e438aa48c929044a0fd48f2548fa316395c8e4548d923e46444e39192a9171c1ca44c7ef0fad521e494821f236d521627a9190a90703bc0788938a903044c8f95407855208dc96b51a9924216d444291a8a69f3574945925b20c24d3c6b48d7d24b2497482f8903280d51fe49491e1133a46d2a3ed2b924620c1c3ee547b9e4e3c62a3cc92b118a4f52a3bd319125151d67c0940f242551ce6e684711b954d3e7c7934ea4a3502469b935f26de44ac9285285a8124a127b1cd3728123d8a958cf8f256144b68958d3728124d7c9b7912d1acd41bea04906ea4c744ac9315133a6de44ca7b6d36f1ed948fe895935f247e2f927d1d36f1f4549d69b792749e9b44ac7a64faba2563eaa7a1d35f22563d0a932d12b24c94916895936f26be4912898d35f22564dbc8984fada2564d7c7d6523da2564d7c91e5249a6be4dbc8959248a48f4d7c895936f248e32b2929d35f2256494a920d12b26be4902a38d35f225648fc5ef4f99a2564d7c7cc4fa1a2564d7c7d04fa9a2564d7c7d44f9fa2564d7c7cf4fb59a6e4dbc7c794091f6948e6895935f24722eea935d26724d549a69339268a4b73e3c92d52359f1e48d292fcf8f24bd44de7c79136a4b33e3c92c52899a6e4a22943cd37250d3e2ea048f8a9e8350246848f40a8df34dc69f546d9a6e3502828c7f923453e067c09051125551ae234841506860814242918ca8d3047c8f954678aaa1e443e954659e263dd4a31c23705c951860a4814b1e25517e493919912da3fc2a2ec5410bde3e4aa2dc92b1e2a510c35b90c6a8b315042f79304a8af054c0aa8f12a8ab17c48a25453a2aa2e645d1545190f6220449d544f8cda19ac78c544d923e0d1c8bc8f6f01020134789544ba83e3cb449c54499242077c0a1918aa02f08ec80b54478dc64dfaa22d20113ce47f2a21c7810f063c52a20c921242e2744875543f92560a9c7f19048a87b32448908c92a7a71fac9e9543b925200bc979543989ea229c3a554379eaa1a5c8df543585fa0c0449c52f792024bdaa19caef0b2e2bb2892c92b197242048925431a5c246baa17c927029a50b60f99198a8571a048d45429924e07d404f919aa84f4d7c8958fa122fe426aa12c8ff1171508e49381df02863fc2a10d1b3283f0a5414b8938a83b200c3ef541b8e2650663f387d4a82f13942678f92a82b18fc32389250336504e0f98ff0a823418492e905f280d503e382870b1e2950363208922a817222c9a9513990960edc497540586720a9c1724f69910621da933d12b24ce3da45af9371280a44e27b4cf4d22714dc69c98b4aa2572c448958b1116264dc47b48922a6e3043c490512b925a48cc5894f8f914a367a9afd35f1f1e137c895535f92424d7c7c784e122554d7e494912b007e3e3a9b7d36f12564d7c9b88928a81334349df8d0aa80f37a493054059f564992a01c1432803105c1f553ff8aae13bc97d53fda2fe2d329fdc92f04724fe620b921aa7ef23fc90f53f5808641b48f150efa1de24ba9f9c85710aa3c6296ac17925a94fc619983189fcb249c04f8fe4a7df3d7c29382e8a7db3c547ca93eb8aae13bc7c953e984620bd491053e78d661b6490953e5863e0c629f1c92d0b664f8635c90c2a7bf02ac05487d4a7bb15542ab8f14a34323f48d0513b9242189c2ee913aa7b73d8428d91e8a667164426c933327b3270c2b753d78b26165449d53d592563e049e9c51b218d4f4620c83ea9e6b238c79a5369867222949b453cf9116408a9e6c6e710814f2e44893c8a023248444785b520214f2685e892ca78f19fc2ba53c5843a4f029e1c8a509ea1d2a77fd1651dfe46929e0c23523fd4efe9df87fb065a24a29dfc7f712554ef601891e29d8b3b24762856aa777247c293902ea773188c2de8618a76f43547ff536180ee4d829dac44308814ece49381df0286400a9d8c1fb123d44664948fdb2231427e6e6909f11ce24ba9d7c46308814eb649086230b5e3dc44dd9216a6b7249c0f9935aa70f24bc2369386a757188c78c53a984be09649bb53a78d6a484a9d2c2a523c14e1e11d9386a74711b449753a19aca35e29cec40327394e7e9a68ff5889a3fd29cec44f1e6544966608f5b99aa) (ReplayFast.packedGroup 6 0x587e48f892500f207d4842961d9c8a46faa69c92f0242534ab0dc0792ab1583e47f87232c1d586638887e727ed585e325864d1e29585647f87112831584e9a59338ac2323fc38d8ffcac1f155cae7560da17a102c49688851241582e042833d05c958262cc859f20fd49965f895bb17dd4a2694492652c0e2d9a932d26516fd581e5b88b73130a2d7ab02cca9194e0abc3bf892a9dbf152c9824ecd9d9a3b7c78a56039fc60bb2b00c9fb0fb157fe388889f110621e2afec92d242227a48d755fb8c92248aafcc17f02f624e2afbc87713b221b2afac63f124557ce48f833d1c5143be49790ef084208e44d491d2abe324a418d82251c6157be3258922abdb2d34926892116f62df49c98b5f24a957ae49380a903be421aaf4cf5503ea4d9c30d5087924e421c80155e792561fb48fe54ed9e7a53b29acd359124d579635b8f3d2425578e79093770c7e2492af0d5bd1ff61f4aaefcf950c2d3d4e27a8f52abbb229481155dbabaa48c44d188ff2a19576649086230b6246aaaebc92f0b86227c90355cd9f264c14ae655d5855e1dec495510d9d424432ae9d0d729e53bfe76d856aa65b24a435c932c9ea71a5c7a94ed39da63bfaae8c36906d655f29ddc91f101e4eeaae7c787100e1f4a886cf972219573601f8928a4db249c848896923314d4e4429352a417232c9055271a4e249b45e28bc7177a2ec44c58baeab9752c480055c9925a230c86155c7855e0a9c8c155c58fce1dec3ef55c38e4621ba769c56f1da615b2a14c19928513db64f288b8a827249c0a69412a8db3b2475f9192a6fb4df4492542192524374a10514ba29624ba7a0cf4128d94a1e7a09286a2af455c7b64f4d9e9a2dfa944d265170151b6a3692889f3751b46aa506fa0de339c6804fa39f464dbc7cd8c7aab833e8c63b546f9f4631d2837d06f28dd3e2e6828f8aaafb02ecabe55bf9e92151c48f55bd9e92157448f55bb8d0e248aadccf490ab6247aabcceab2af151de7508e9d0e46548aa3acea721ae51d4a3b9212a79f227c9e754f7a3123c4c8be94f6ab6f2494236807d1f82392417455b5867248c41a3959b123d4f1613182b12789527e083949ea7ff176c9ff52d5a5aa2482a23c705288d56ce387937ea61f11bc987531b87ea4c6aad8c78b25794b8e3bc92e2ab5f0d6411b92d0ab5b439c22954598e2a5162a82c36d2a0956ae12d8369280d53ae27794eaab531d8c87f876b28f5569e3c794aca23f0d7c154821d223d53eea7d8926a88b511449555a5832e02ec15f9228a73b0ca49ce55a386b20aec11b91149cfb24bc7388e7d072d4bce9798928a5b71de496d4f3fa81a3cfc33990009f0b4c647c255a19ec2245c037559fa6322464367524da4c64932acec2a7067208e4176559b8fd615143ec5599923e01e48bc559783ea46faab9d573124956560fa8924ab271c8c3908f14ab23239445c558f923e42544b4919eaa6f247c0fd9536ab1b135c9704e879d0e24e2ac5c36906d63c4aac4c1e1127147de26c91f6ab0f1b14469879eab0b340c7c5558389ea185aabcd5791259560602791e29f7b02dc7de557f8c763c527decf491f7955f605e8f12aaf7137426f91e49dff3bfc78c5579a5c216cc908545989de516287ac92503e6046c87a545d89de5172abbc1db03c2507aabac6270c3955ce0fa8fc0aae323448d1556f9eaa4ce29d7c199275d55b61b183651e25546ea8d8922aa3f547c496508b923e012c845556b86820c62ab4c0bb23cd3ef63f58fbcaacf02b40598f12aacb247c8bc895321294a169429286aac743044975561aa7e550449c555f9f423e6484d939316bd55761fe941f29c5556e3f587d8aab3247c8bc895520f9555e6759555a8de33fc837555381ee165c48f5311a6222492aa8c571136e15ca9d5c6272755553e7758f18aa9b2bbc57680f72866247aaa5c71b10161f4aaa4c9e3231d551e38d950caa8b411483f892eaa870a2c63e554199224414649553f9926324414f953da2a624a2a9dcc91133e324a955d2ab1ec554e6493918f1eaa278c8df50a98e2642a2a9bc051233d54d687f9533901654c627a874ea6af200c9ab552f891e24244935195923e202c8ca552d901654ae3f587dea38724848e589512385439e8738922aa5324bc1d481192715549e48f81f522f1549609e81411e25548e44f95219f2a21b2a8fc5b5110a430aa8ec909124d546e4ee9100aa3339ec78b551797722f3aa15c92109ba50aaa8ac0bb257d544e55680b9155d5446405891ea963154ca58550f9eee272c7fe550d8fba272c3e953d3918a4f4aa85d3d31255542649688c3234d402e3909212a15b42b48058938aa0f1e143c48f14aa0b0adc10c8251278150c649688c3286153d60aa8e0d04c200bca7a5503805e47927a7c0ef01e23d3c7e355018192033473b8fc6a2ab2f548aa8baf177153fe49188c50a324402a7ec2ab08ca4312a7dd19912ca4002a7cc787100e460a829d053123d53de11982a925a150663bd9418a9eb3c4c86991e2a9e713cc2ed84d11f2553c6918880b1c5153be3bd94ed8fd61f52a75c5db221953a6492846d21b1427e84f90a71249423e6b88d732226423aa73cbc5289e2f1aa72c92103be4722a71c92922a2263c8d954e192520fd486454df8312063449c5233a46616dc49054dd8102479a8b4ce7722d23c5aa6dd46d1aa5)) (q (ReplayFast.packedGroup 6 0x599c1d4891f016e1e3c79081f52d16200cb39903f09ee0d049908f6f01024de486a56678c7e2492b43d1db021a5a1c0fa968b100659cc81f84f71ef538fe80586e112460a9c48f90172cea582c31f8924a61f047c91556878c7e24928abd26522ad44ce93291329f6f49947db5273a4ca49ca7b5d2651ed549169329244a26349948985247a4ca491a7dad2651f695a2e48f833d054e02147158e291fc54de6789937927e94b6645c89e1124540ae496844b06ae4772951c91f124e1e3c45288ff125e4a8c91786e3288e48c440187d10e5624acb1f9079124a021499084f70ea20a2ca4a847108ca3f744915079925e239caeb52a3923e1e3c452892f0dc64a8c83c834109ee183c815920726424b62b36c63f12495a260409664aceb2784b3a5685ad0a24aa9b4c8ff0f1e202cb3f880b0f1e23fc9b492b92d114da69b4966d11fe2294afb8921125200fc879968b125e13d44058ea51d4e515497b878f1d425a1c37085450fbe158c9878f5f232616340428e3ea61f202c47f85450fbe1fcca96892b054e405c49484f52796248449388a5261e599c73b91b3258e54d4496948f03c2076c49188c32cea501481691050e9d5a1646290c69c7f1a5c492502d854e0b94174833b1e754da647f880b0f1e5432b45c4f510164f2c3c788a5245e1b8ca1c907926321d5c494829b007e45448f082532cc159b647f90f3114a57dc97b8ea51d4e5154436966d2d155676186831305c959b67af84f510162484493878f1d4223fca96950d0a8a59fc49587df12524ae43f99687202e1b8c36b86e1125e0a9c987966d006e567447f846f08c222e44f08922ab3b23fca8682a70a8a249c17482e51fc60cf4187830d1e4e43947aa8f3eacdb4f2c49088a52cce24a42a289211cee46cca9a948f03c2076c491966d2a665674a02829726d14c3e80b830b05ca4c3c49184611e6b278445c536988ce3ceab33c2a70a8a13d440588ff05f2599c17682e9124a0c2c19e936908de118434b8f35258e5234786902d125a22ec9eb568b91fe1e3ca96880b0f1e23fcb4592b92d115a2e40588ff25ee43cc3c7968b1c7e5a14495880b27961e3c47f8e191c3e15143ef96690fde24a4b3b86e1054e452417c90e723d2405c3718e392cea24bab42d6870dc213d440588a52bee248480b86e30dae24bcb4286e3125e3bc436b892b09ea202c87993cb114a57dc4908ea51d4e51547908f6101a61514b3f8929006200dcb4090e31e4e3c5c7f1821f228e439c7b0892b124e24a401c80370a8a59ac2a29017054e0b54491967d125259bc149967aacdf151449491b723be59bc1d383b50b1a24b4b3c9210acfb3c5c79390e323261634a6686972cf959ae8a48f2721c616342ba8f552b765034a2f5681924e16342ba8f550d2e56ecb40945ead0b24ac15385452cfe24a401b96831e4e438c8c9858d0d2e5a144924e3f90161e3c47f950cad17202c47f878f2a1a13d440588ff21e64f2c7528ea728aa229443695f725ee1e3c2a287df0fde24a4b458929125613d4405878f114a23fc70c8e1f2cd24794129831106161d2c80b86e30dc224bc71f914908de1184b35568bad161fbc494854509ea202c36b960d0fde24a42a284f51016249c18a8317124659bc2c6919521c6407c0fa8f3eac1b39dc8d995351e4e386c871858d1eaa1a5c306892512525834490892703be5394af5948f062a45a2b06d60d2b7615d449185152b5247eca3d568ba7861d5ca3a829b23c154b62a2952cad1315143ef568789ea4f2c75288a50eae51d4909872b2ced5a16236960aad0724ac78b8fe3043e47a2b40d377124959fe2a287ef0fbd59f62368924acf70a743a756798b66438ab3bc92909ea22949e1875704a60a6c8db567588de118445c56738eae1cac9095671a9d206544925665925a3c4c0859664aa6b3c5c14c9534acdf0c5c7aa869727522492b36c92121fe56a4a4785150b1e56ec0ef8574acd7439c45c566989ea1e3c752931928ea48bc80b86e1125e0be41539667124a1a5c8ca833d00f60bb2b33c46d00fa0ba2a3dd47b1e2d4ea6493831527524002b06c9291242249c8e4948f28be4ea48b453cba79658344945079a45e1b8c83c5665925a4be486a900cacc722947ca8878acc34ae438d88ff2039597e44e8876acbb45f41fa83eaa737249c0f99000a3db47ac8f6821f2735596e40592fcacb311247995657924e122ca175655a02e08dc1199439125d594e48f9651810a549aa90c8a52a41593e157877f1255593609083a09c7f0bbc71f82e4ac970c6c1538318ac933fec78f94f6ac8f3f7c27692eaac8b1f5cb21ca010fb541964059064ac831fd426e856cac7f0a9c1578f7ea6cb247c0289364a273248401c9448abbf3a9c75184f52bbd4e065e9915522c24e02a68d4d122723c5ab1ed2b906460cac3ea877b125555d62769574ac77513c49156398b7a18b430f542f924e50bc4b2935aac6f2dc431b8b72a6db4db44914ee189ea1a4477051ab99221dac649554f97a22e647d95355a6aa553c8d556358e3a13cc3a5563387fe4f2c4945631a42e26ec8d5562f9eaa1882919d233124558b63268922a9ab5354495562ba75616d47b25629924a07d48df8e532251589e72a91d0ac4b24b47a883f51cb64772b11d5510ad656f4add919aa9ab53547e8562183ea44a29fcd3f9125d) (ReplayFast.packedGroup 6 0x58827c2d46f191151ce349893aa9471e14a5152998e1e1c5478a4f0b9e26020c172504f8c86191478a4fa99f523e7ca198ad89efb48cca5d53a992561f9c84953ff8e264ffab44d57d0672592a8a6c87513f621ca9a7d5bb0ce249b284fd05513e24812b36d319044a4f4a717ce2f1c6a4542713ce2d1c4e45428efc4f326093fa64968f1704463fa2a49c46d29254c162a69304a98f531c7f191df1e2d525611c846d2929477e86a91deac0748cca8d50278c8e249ab08cc9121fe324a83cc0852ce95016ade87ef29621f7c05b9510a547455c5e78be2ab533244ad48c92a4d310fc21d9090aa270aa478952f7a5ee23fc452886d0bde585c4915369a7ba552ab3ad67505c94bde45288ff1d4e3a943c790f325ee57dca2a8ca9124e2f6c4908b4d1f564a249e59369123e2b64a898f9f2bda2e4c93492a319ee50148a9888320f25844813960303ea021423687ef0fba429491895bd1c5246744918b99174e49c47b5940d170e59b45c78c67174649d45df915517ce3edca379279213e56cc35b88c50a36405c9e9879f05f60b9a84fc46d213e333449690451a8e36144958cb9210241cc93f92852a86322464f8cb3198a3364677958529b64d3c6da83572299580e491863f124945361558ef1a1763bc2aa1c08518fa550ca4a967593420b9a813c6e1204e1cd4909561191064f2c3c78f21114a23fc91786e3288e1cd4395892b0fba4294b0892312b7a248cb3a914d123e07d4042919d09ee580c3a889a105160b9ab01c91f09ee1d4411c804d008e580c03d9688ac070b94b01838b2175580e7149602a29b18fc4925079923e249c3c78f21114a23fc4979079245e1b8ca2389250e6a1cac49581f50fba4294b0892312b7a0214714919d09ee59cc3a893770516248c8a696291fc60b9aa02d369123e501404293a9125e1b8c3c7922f20f223fc87992f7114a57dc9b4891f25465014491892703ea4f2c7908f7d2b7a559c7bf81950fd61fcc8278f39225211c42328fdca09f41348278f0b102a4a627bec78f25ee3a9447f8ea728aa4da4a0293a920f2247c49381f512464534a06962926d2247c97b8927280a07d4951878f11fe5434918919d09ee549ca7887ff275224bc75290f3114a57dc75394551246248483c914d1efa3f7446c88df11ca36d4917931917621b8c6ad8b4d1f564a24a898ad91f3e57b45c98b99174e51cc67b926927962f6c6548d85170e3fc489491bf171e3ce40b98e45174641348278b5f1e2e2ee4785881524aa24b41e28f850fd6146c78890f1059a43c416482cf05ce476c738815b23c13c4665b8f11125a0f146b88d4709ee31a417f936d25364a5c17f87c905ce3aa4738822d1e7d4db667082e710ba39c4aa1885919224dcc9b6909b1f693c4646291fc9f0b205478592991f0a3c443699293252a489478288589e7f1db43a84f059dd618627bec91f124e07d447f9025033210ecb149129237e3ce47be950d246253c478295269f83391478b514d88e23f7421c9024a75323fc9b4940512461e3c9d48085123d4ea69d4846f08c63cd29d4c8ff21e64bdc493936925465014494940d2cdb249c48f966d124607d49e5878f11fe5434a87923129e2549c9d48119229a3f0431f89229f833f047228f17046243c485882e7134224ac3f58f3ea753249c0fa93a9227d3cfe28d91fca29b23144958fe305ce0e341c3914ca75318fc491566d924607d47909567032a047c31f913ea80b249431f8922a24b4494aaa4ef19fc64fa4175807b1e2d41e649786e320f14de62e18840a5474da447f90f3114a57dc97b8ea51d4e515443692a326f24bdc9b48ea511fe3a9ca2a891f124e02dc2469359124a18fc4915379a6f23bc44908f2112465014b36891f124e02dc0fa93a906123cfa9d4c929123e249c05b81f52752200c98c93cb114a47948db80312b3a4ddc99c830d010a4c82acec4f7050e1d2aa02c91f124e02dc3c788ff067a5014462940d0c7e22e4492847103ea0214a9396291c523cfc8df83131e09501648f833d1de24c6449493cb1242249c3c78f2111fe24ac18d94052b3a59d4b458f6d21ce207c8a382e31cee452401b953523c15a2e494831b123e0cf449380b7124a07d404293a92d164c848f296291c4a4ddaacec92906360a9c48f833d124e02dc3c788ff20f23f74492847103ea02149d493211c520bac8f28fe31c4a578cb145405854e247c3c788ff280a247c3c796752b39501683c8fdd124a11c4b054f059c8a3c12a9ace2d2b1f38d4ac74e77925a04341d491daa6f3247c493878f11fe402c91790170dc224bc49196752b3b02dc31f892503ea0214ace8f3ea7a74f4c4955667821647d2951d36925ee23fc7528ea728aa4a8c48f8927016e12349ac89250c7e248a951c7ef0f1e4a8c49586b71c7e248ab39c4f7009a1d42b43d2151c8647aa96cc6310c3138fe495851b2d094a8e47f90f325ee22949b4886d0fde4a8c3c78e3f11fe43cc97b88a510da4da43f792a3123e249c3c793191de21cac96c846f2d0e439c7b6940d124a59cc49280852c5159ce48f81f5016e1e3cb4588032ce640fc27b8f7aad0f4bdc47f88a52bee249c9b4891f124243cc9e5888310da1fbc9518923125a02dc3c7968725ee23fc45295f7124e4da449090f32796220c4368ea51d4e51543f792a3124624b44d491f50216)))) (q (q (q (ReplayFast.packedGroup 6 0x46dc4a891b4a4834904899571f878a0f1c78b571d9ae24fcc6b953578ec64d5ab8dc19d2599533e04294ceae332344466893aae2f1a444ef918eae2b48ec95257138d6e52d2b88c0a9013e56f4aa5891ea8871eeca2255d38d8620aa8afc71110f1493e06180c123c95a365e2968d178d5c3eb87854f249d5656493940d0c7e5654800524f92465c3cadf83d907a6493c8af4ec79d8e15aa927c9270c7e24940fa940d2001457eb878545123d492638d88789ec73d8c9248ccd22be4aaab86c8d911715c3eaf7892307b20f4ca0686470c9a18fc49389252e1e5c3492789212bde574ca2196deae1f23fcac994eeae1b247cb85c1f5016e4002b10d62112495c2647f94eea74f1b649d354a58e125292773c92109ba222c77355d99242177444295d8a2ef3dcc78c84e922ed574e74e95d2ae0f249c05b935cae0b19a449d52179242188c2d79216ae0724bc2de8853213d5c062da951aadff02dc9ac56fd9242189c26b90eaa413214490456fbaafe248ab7cc54f0a8a4d6448f56ed96be5bb2b7bc80b0fb53b067608570adeb18fc4914e7b9ce239eab79d3c31df64392b76d2532dd95bc62798f92a57b1aec95e5411a26e5042997c51b265d5bbeb468f16addb426c9fe955ea48f1dcc92354bd99c2338c9c894bd217d39ee73d82e6add71b148635677925a1b0cb3b56e98c6218cc78c56e788e2118c45c56e5ab26201c3ef56d9978a2f3a927c3d3249e5b643f596e52db223fcadf94ef0e421c8cb0b8922adcb23fc3bd8927281a4ce4491864b0c9a18fcac98925243e4d2a8d6c33d235940567809014adb35034b6c56e39e4a3c62b70c8c512455b7e47f871b2a595b66b6c924f124e0f4c99c89232dbe247c0fa863f12495b7e3bd89230c9a192c47f90d72a595b663bd96d8adbb1a14b6dc67f12753b767808edd1e315b6647f924f124e248c05b891f0c96193486b952cadaf1fd4a2d51e38c961934a2d56cbad96249ab6ad6d5124d4ed622c93b4a0db41b48f156d583b607ac8cc5131a2624a92b69c10b2891477e38885ef23bd3af675e856aada32134427893aad9f1534269856cac8f3f6cb2356cd8ea226fc3aa56cb83b607b48cc550b8d76542ab64c7631e315b1e0f690029d0f1dcc40187daad8b13ccae6525da4ba417ab5fd6bf13f65b12741d1e522a23a0c74356c58fd61dccb6056c38886111c49c56c18a8a201c3ed56bf8ee6201cacd524f8c8e248aaafd01f1e96557a7b1d6051e96407c9328f6326de4d7c895924f19f5509e80f8f4b284d494680f8f4b2c0a49949284f89ac0a407c7a592651f1e44ac69b940926de4d7c92b8f88a25b581480f8f4b24ca44b2952d605254948fe7a5901f247d49f6b02927ca0e758148394f439e963d0a898cf4b203e44c27d6cf4b203e3eb291ecf4b203e48f2924d605203e3d2c9329248a4a73d2c92952419e96407c92054719e96407ca384f999e96407c7cc4fa19e963e827cfcf4b1f3d426e80f909aa473407c7a59238a4d7407c9355267a03e499c5ca8baca0c3429c830505fa14e417ab5ed60519615aee80f8b90ad73407c5c756b7ac0a32cab5ac5eb11062404384906aa65f1fd499752478e36491ab59cfdb26e95ac640784f10e95478e02091e2a6873b149a14eed925e16f4776909ead5f24bc2de8849213d4a8601892a0ad5b01e48cf51f3821647cab55c1f101e65662774c80f2785415608891f29dc724bc2de8ee320aa3ba488052478fd6241c2a7941c9dc73b8c77690549d1347d474491d8a48b407cb028f4b248a4a94b489246a823429c92f9410a7e7534479293f2ad5348cc90856a79fc624aaa69c46d29a55a962d695c8a5fb13d476792fcad47202c38d87d6ad433924b4e4fb19f62455ab4dc92100725a6ab4fc99b23c15a76918880705cd5a6e490810b080a462ab4cd64f0ef647a272cce5925b95a5e11b82e8a397247c40594849cb70d148c64e5d9cba396c8e556959d9e596ab49c929080a4782b48d53b18f9429e8539691125e372c4778dcca14f429c49256919b9611bc6e65155977e4552b47c571137215d2b46c663038a2492966c10b259951ee49587730fd647f280fd40d170d514e4928bb1177a514ab3dd1910ac63e4aa50c927231e5284b3d560d88d64632b3cd185123d59ee348891eacdf00dc14c94e2acfb00dc864566ba9b635a2b40c7170e3a3c5271cce2523c95286a509621231d540e1959502acef24b442391a6acd3249c0fa956723353d4649682251ea14c0e0a39302a05b490c89954e192523c5c01a94e0a29324b411291489c4b137c01f8920a53f020c156929ea73b07849ce5535924e07d4ab39338a293112c8ee52299e26434c7e192289cef395472f92dca28f08948db54f38a9a1c74a79568ba54e4aaaacec2ed12c20bba783cefb1e0e483294dc92709224a6a89fcbc503822f1a782c647124e02a409c81df2829545e0e28b99178e2e8ca8b5225924e07d405b93389e1307d40a181df013e122c0ec4efd9dfa3c24906529583ea027ca115293924e1244a174fb5821a471279fd0dd07d5468640691a09e231c6c78855079e2a541c909529788ca459a94dc927016e4d6a7a4cf4b123e2b5ca198fa09f533ea47a5caad155e3d2c7a4891eabf72e945dc954e9df33be4781920ca81b5034afd8926a6db13d440787569e23202c3ab5621810a) (ReplayFast.packedGroup 6 0x505c78a5801924a118c09091289eaf0ff47ab57ffa49a45fcba8561b923e03acb0d57fd923e0d1ca6757fb86720c62be1cb9917465f0c4915599923e03acacc57f9979e3edabd6caef15da03e4aa697ad2f095ed6a3797b4afef03e478b57eb9f525faabfad23328915fce70d8e191c3a4e3ab5bcc9f2d6d5fc6816916112455fbeb879724afdb454c63457eba49a5d42a72d4e512415fa6add81df0a365b3abf3c2632e454ece04f93b2afcb249c0d080ad26715f8e63e91532e2942fe75490beafc31b84774502b875640aabefd70f2e495f767f19220a6cf4d9c8ca57db8fea38fa7d3cfa724c14d5e9ab8f18afb31adc95a57d788ca3f0c22057d58fd65bdabe4cfdb2f915f4e0ce930ea9870af4a615785af0a2bba99fc80f267d5f46373880f28715e0e7d89783247d5e6601c97989dbf13cc76f5093a02e1b9cb0551f9a02e1e9c17754c3867a530aa21c51928853b5e76b91f921254afe13694dd257d5f3e7ed92eb09d63f7a7c5cceb1f155f36493957d21055a5648f869110165a52af5c927028657aabe5d5c119115f262768750a95b52b478a50ab95de42ac57657c78a2e1eec3cf54c388ca530abe2c5ad21855bde2a296f6aa2356f4ab395110fb55cf64928465033a5cf2be1d24b2f355f06276876b26e95efea478f16af7b0b3416982ea9f5f3ebc7ce56d98c8e249abb6d76d2db15eee316862f12755ee627b861caf6f3e7c92a57b599125ece64f96baaf6301fc8f3579daf3a3302a16c927027250b28d5d7472d7a46ac91d94e720594eee48f84f50d2e4eeabd7cd45255939fe73f822d05cd3e8e1558f3b05d5553e37095b2aa2f336c6775565810a5592901cb7103162dca9d4c7e727522714901576d97622494bb695172a9d513ea279100a9ab3abc75494d4ae935d245b856e996e25ba45b951ed92560cac8f655e58e1a3a9caf254f59c22383ca7a5273a4e63e8a7b5cf6b1f4549d69399274a4fb3dac93a4fa7a0c23e9a7d7d0611f5d5adeb5b927ca2175adc66356bbad6e33127a6cf4d2d754a2694496ba9f6f2fa47db56b996fa5ae2907c46f125e23bc2388924a9435284492568984a65a22914d3772451478e4f091e2a80b1c1ca0253edab264fb2b75d6eb12555c5eb8b8926adbf1decb6f55958c8e565295ec77525795be6ade96f8acdf59bc4945297a52e2492a81d50312513c260cc8f08a9a7534c4975429a852249a886ce9d221955e67579578a2670be423682a7067201f411c82f0abd307ccaf454759d4a51d2766d5bb03cd5c6e1b2971aa65f4cbc49551a18d3646829a7d40d269d4c163899304a78b0d649e24fff9ffe24baa4fc36b293d56ce3c095b2ab5f0aa4ad74eb99d723b32b01d60323b54a860a092a0af4f5e9c89951dba3b624b2a60c91f01da5302b1cc68b2c715b46b688d72a74b00dc9d2509f925e427c90788ed221551c6a389132af5b0f041df8f16ae3f5c7c6b856ad923e554cb56515785365c82717d1291c7a46e2afdcbcf1f615aaeb55891eaf375e6cafd4e279c4e38bc83b523fa47e455ab82c5490a9a3c52aa3c8032a8d43de5e28bc721ee5c1284dd09b24955eae7d9973121355ea649381f503324ce2bd3cb9928e15e963f387110fb9428e47f8711100e428abd1c927091a5e8ab72c7eb0a8a5b92bcfc71b2f3d5e8e0cc9224af431e94a3d55d7925e23ac37295d6ac0358043ed579f8dce3ba27adcf5b1f1557b6af696b8ad7b3274b5e569b9242077c09e969aaf3b31c4bb3579baf062f3abccc32304f95e5e8f189229f0f405c7c3505191e6221c3429050af2b046478b579390164f0abc8cfdb2a65577e34b95dea7df488417793ef246240baa8bd09b1e52545ca4b578f95de03e4576578d868e5cfaabfc7230e4255fabc5c33312715e2649691dd12e6475a950c0b325415e1e3f087ff0fb94b3609b92ccaf0b2bb4b93c0fb2e4d5d16ba2891eaf0745845d854cfa99e247a888cbc522222f1ab77cbc5178e0704b775781925e211c36e920eae3704dcb8d576d97622f3caa7976d29cd5dfe1e291dca48744cc921977d978a2f1ca7381c503824562bbdc71b10d95de67cd8d68aeef32443b38c92aeeb15242a696faa3b747644d691daaee74dcca1e56c99922324c8d596c8aee33e54bb7c6e328715db69c1909aaed7438c8294ec19d8215b2bb4d0172ce94cd649390d31eb154eeb5e953b26695d9e6429746aecb57e498557638fce1c443ea55df8b7e577abb0c2a71e760bbabafcf271e2d5d767ca9170aeb707bc7f8575997ce3edababcd7129a235cabaac141027a3c2aba9d48f1f75518e2308f131f86518a97bc71b25ed546671b9518aea32decb5c574fa79621d2ba6c13d261d3c2e7ba8f0aae970a4ca43573f85865cfaba4d15b16e55d1e64d96bca9cb00e4a72574584063deaba1d5bd2c295d0692a909aa34b45ac01c91a4ae7f0204172573d8236459ab8fd71f1ae553768c294dcae77426c5d257398d22560ab9bd09b1f65417e15390f99fc643e28b6d16d20bd4a9691d95a925495cd664d96bd19815bae46096eaae6708ccab3573196e22dcca4b8f252dd15cbe66a9556a1f30bbc175822d21f15cb65f19156ae57426c5d28bb8ae530214b144fad9586247c56b94331f595c9e07e8938a30302148c050fd924a119487e5721ae4224a2b92c71b25ed5c8e11991feae43)) (q (ReplayFast.packedGroup 6 0x22649865181a302247aab2d565123d60ce493937726b56286497846d2165436e235845d2bf14cfe7f1959cb14b62943238922b14b5c94137826d314a4ddc12e892904ce0c2c18a8311062e1c9499f892f21b65c9413387252f261514b9284f5267e24bc2368317062a09bc13698a526ee4d6c12e892906160c4480b98a107aa0f7c0a981570286515c90d8f0b1242569479c87870f4e1b6c7b098330fde1374aa890190b1e626c9d5962eb143405c40584f526ee621c8008f553142465286dc91f21b602140fa92bf310e4894b3495272be63d841ea83df02ae2484add80c71c821fbc26e856b0ada16743e89889124224bc3ac8fdb27563c9ca208f17125a08c4b115889a07e459480b888f31124732b11d0d523994ea69d4892aa67f6294b92825d1252099c137826d06160c5418883170e4a4cfcb1184f5101650e480b86e3200e3d54975937726b6229c27a880b28721b8c8038f5503ea3f9c907846d1d723b3cb2385bd0c323bac8464fe79016596c7f393dd1d9d4bae78582e51e3e4f749805623ae4a099c4538317062a09bc13698a526ee4d6c12e892906160c44392891f21b602140fa92bf310e4894b3493212a4e3d840ab89212b7613dc063911b0fde1374b11856d0b3a168c3e892eaa00f4ddc800933928ae248478e986312454cfe401933f200e247c27b8085263d629e16a82eab14b5b6449158a3846204647e352198cca4862c50d3010f620b92998d31d266160cead2929f306624ac4628922abe7247c04295f2a38f471c490589f925a230c9744e3187ea38c2b06d60d1e755d06b0b8922addb5bb4ba054c5924a07cca625677910a59dac4ec68923454326490892907fa00e419590c904aa523ca5782192605626eadd867d2335626645294a49edf0d047b754119af236d4a085103923e40bc2909102a39b24bc8e8897b239957ae49384912bd5625e32c86572d1d62364908f9711166232c4ac91f21c63c642909192b12714542ba58919c4a46cac47c14d092257449e851a992421a048d4588d8b5650aac45c92d06aa4d34806582186aa12441339820ad672294b595889a1aa24b2c43c1f5310b4ddc80056b18e3e5ac2c41c3fd29c5620610e8e6921bd61fe4058f469f23277c8c751eb910a220c4908039125140c611b9030aa3324841fe94e4ad0f5a1ca8c91ea9d9b3b347c881e8b0fb249c7a2956726b961ee48f8347233d61e6495832b006a5a0ac3bc5b5118646baa30cf1328c2013c0bb514792520fd48a35875846a40c2c39c7892a8d61c649582a9043247a2c37c8ff113a1c6cafb4e179c2e38447e1846505c94f2644993c89ce748c419e87d6a8b7248c49588c52652146caf7854d0a92516aa61c91f016e0cf415e892503ea582ca6180851c5239ccc36d6291e2d61ae0228176b0d3220c8795867828617b449357918e0e5e4299ac37106e610f499a574196be24845a5917f2e81589eb13921ab0cb1a0490b5863a7fe192c78a58618fde4ccac2fc8a726d9521e80b86e705d139c67389486b0bb247c078833722f1616e44f94a6b03f24bcc0f8f16b0b324bc4539206a5634ab4958585791165772c2ad23110060baac01c92f1e2e4354c01500f9006403ac29cced2aa9589649682252c4960ae3bd892b044660aac23d847124561463bd959aacfb24a41fe8e191c3659f2c27c9290526202c7a387d712564ae4a43584d8242080c0db584b8b6a57228f6cf151ff648ba967d2cf23d9612608a980ea5ab04ec96a53d392561dec9e9584789165b62c22c92d07ee599eb33892cb087405c3709674a1c35a1c87055c58e0e571282cc9290d8a24a44419058ada724841fb96d2a3df45ac26a94aaa29b17c444f914cab035184ac054d79256535c8f753819746514c5df9380a9131c44a4458419e72170c894583f9c3e386403d8fe305d55c0649186812e0160f628d87eb0ae160ee401871b0dce1d2ac1cc92b0fd61dcca3d87a12c014bee78a93dd25f5487617c807b01d6487296ac3f725a9465627a9194af3711b417854939eea524a7b7c91f1e2646140268f6ea4733ea49318b672ea22e9491c979b124560de497823706d2534ac1ac237292560ce7b0806b28895f1e3fa97c6a3ef1d6c8fb5783a47a5e0aa38cbb128e15b46b688d70afc7319cbf152ef92561df497752e58dc64b92a4bd49722fe2482c18c1a7034a467272ace5f1caa46f2c17c92906365242878c8e7241e249404290f0b05b593c153921e9eb350343238f58a1471fbc3c390a2b057575417a94c8b0533e5c43c582785d648c43a5565fab9e247aa55d4ab12513ed64908fe3259e3ed285ec40512521c2485e83f72cbd609649381f526ee4ce2b21d6432915608e1fe9402b0430fdca0157afa26e4e84bd78d7ab03f435411791d0b03b1fd426e856aa27b2494090913cac831444b20581b9caa393c8ed5819867e117c8bd5817a1c65542c0ac08122515f9e15d97e6b02741cc93f53d791ba4f5ac08c3ef052e453ac07c13b259605da765cecb1251412e9d590eaacef24b497091af2cee412ac06d41f21ba46dac05c45d283d5fde2358e5aad5b247cb5697f6a39f24bc09091ce9cdf053424883ea9cf339e47375809910a430a737ce6f23a5601e0dc941eb00b202cb408f46a74324bc6ae904527413cbe1dd8f2eaffb247c02882032ff9600e08b91cea82f) (ReplayFast.packedGroup 6 0x241caff59298dca541ac93c7872baa525293cc1e108fa1024b2c5277a4ee49e4b488c88a90b521448f585f8dce617ac92c80b0dc65a043a54f53914e3d4a70bc347010a08cc70b52559f524952c91c219295d648615e960ab1bf24b4360884723615db6bb6972ca3ef47dc3ad84d931bd3beebc988a51df654caa95c7732a555d7eaa6978f2ebe448ac8fcb672ea1647610f92caa36346c449654c992563ceca645729ae5224928ffc25b23fd4bfec5292feb23724a41309502b2330664a1653efaf8631c2910c2bd21254c0617782e9260248849f7891ea60348c498089249da33b4476c9052b22f050c05b9595124564560f581f71271644e7cf9911a0ca2b62924c89d2491560e8e791cd1eba3ce4ac15651923e0cf4b284e319c6224a2ac1c8a92b055bfeb7f89269dcf24a438889211252222c77358e984aa63a2c87c56327d93a1e3f58e86aef72294bbd590d977a2f4ac85c68d0d3624ea769c71130d13b2e3c28f94a3d7220c8f5576798fa454cbb34ee792521fbc26e8ee71d963b4a71ece3d1c920baac84d67512554816497889f2409641e4529582b20b0cd4179959ca72f58dc9cb533f854e4cfac81c92102fa00dc8765313925202948698fcb04324c4ac80c72504aa50e2c7fc07d2d4d556e3bd955ab1fb24942329620a6f3227c9bc58fb91ce58828d3c7e52c015a7e11992d6af9f1c24be751eba3d64f2cb4f8928a97f01240be8176ad535aa4a5f91a72796471ac7ccebf0ea95a7eb4f98f8b1e363c449751b5852646d2c7cd3cb23d6479294cd29930d146c68d389d3236163de3eb89ff0fa963d62da860ab1e73eec10f9720b1e3227cb57505f8672417ac5bc71b316d63be89f915929cd535e4958fe329ad5a5627a96949fdf1fd47f758ed8c7e24928cfc88f0b6a50aab56d6ad233d63ae2258fd6b1d30fd4a00548182125202a58c71129614f461fa93d0b13724a411291b7228e626ac73d3cb07ea21d272cc1151cb1520e494832b00724b1a8f8c92b089a0c148f84e25a36e4efc49491511c4a453c2b7523f843a5f9a80dc70720353ec61fa970f07d55f0ea138b991f663ea4bff97c312463ec491f968d29ce3ca4a4b5055821241527c9c7231f253d3e7a783af0766520ac72c75d053a24a2c71d68110061d2a8adcb7316e22f145e3968d0cda456ac70c92907fa0954b37577f925a088cbbf58df93d245928c8cecf23223b2478c52cfa59e472294bc92502364a5ac6ed319044a24b49709210b1b70c2495c93f6a3573214ba391ab19253c8eb468f22a36b087c8da58d9924224a40188eb922d24722c6bc92f081a0e8c8e658d5a7ba42a43eb58d385563f8c178556daada3c4c7e1972384365c8a7ebc4611fad4ef60a382612779634605480bf2651633e99486810a362724c0e5011924213748084f23a2c2539c4928f23227e3c5ac0cc1f708366062c66c5230f761ecac65c0a7005e5602b71c3f5113e41d29cbd3972dc6525aae1c8ff0f1e1e447fd8f972b85632639087232c2d3cce0f18f32a0eb10149e590751241631e78a86e12a0d3e0e496810b06b64762a72c92102725392bc0c92f113a5e029a8c9210bba4eac9a84e919cc23a2c7488938a91b52347c1567f90161c1cb3f58c592560c7ca1f58c383ea533a8f3c06900e6479ac60c0451e6d39be12e8e6eb17f223cc25586d869245eac1fc411083a24e2878d20f11ce43c4c1f986c9de311b41aa8ef0a3e73c4c8be91f2b17b05e4086816ea76f24bc1aa93b6b17724b42da888525cd54a6497846306ae54a2835c71b20d54dfe44f8f72a81f503c9bf58b9a88250f29e3c515278d62de44e886cb12324a43a587571f260a6cc48584bb09624b2ac8c9e12b2146aeba391ab0ec632428cec28f051a4672c5ad555210233aac59c92726ee50bab3cd5bd0cea3fc295ec7192579383eb0496d09c23384470784f709ea59e49de58b188da3c2ac57c92d07ee42eac56c92904ba57c2c55d0170dce5672c17c92904ba60bac54c5752d1e4c7e7128928a11b24a413092d2aabf24bc11c9134abcb405caf256ed9f525bb2a13d4272abe2482b23c23931115a9e70f8e192baa1decb538f80a8e710549a656398bb23dccb1c94729d732484018948e9c7324a412a8e38a69713dc27a934b2339397ec2390c4a47356ec33d90909e9b3d345b892891f562d345a5898316e55286490862b0321620647f8496b01b0954c064e6d9cda6202825c7270d7e1ca48255549aa92528297dd0a925f5615e3849856af075e0c49156ad8b2e5ab291fcf99247d5b963b996e49edf3dbc48f5887b10e249a7cccf99247156067089580a38324bc49281192382397c9c54ecb9d962482bf4c7e72fd15f2675597c8b11b3a9cc465877b0ee24b2878c8e521e16196c3289209fcf19ec49151f7a3ee24a28a6c1432299604612a98109dbf17a476f4f5784aa3d5aa21d44312555f6ebed892aa9ab3ac4a6a574f87fa5d3ab89c7752e254bae1b7819d28d13e467c88926b0eb0944c3a521d80da4872803c2c3034202949b052d5a5aa2482aa4d549124d588e3c09446a0a322fc82855e59d425792805c78f20155ffebff95ecaec3249c0cc96d4af175e2cbb04e1d9c3a3864a4b54419c46387ca4b588988da0b9a95fcf3902e218728cacc690e66319ac53c083314e479ab17c63f1245626e9e5886ea61b))) (q (q (ReplayFast.packedGroup 6 0x4a245d4524ba512499aa13d42724953ecea138fb2a49b509c5d24fa99f524932931cfa924c53e7e7cf924cb01b6034494595b9d5e656a736c491260e5fea735ce6b1cd9412e8258920aa4b549498757b19c1a5ec2c92cea7324948862329220a7a30d549e84e1184be384275fcebf1d523b24a46946cb18f5a04c63540f9d4e503aab6cfed2ad93e667cc9782aa2355f4a88593f8f0e64faaf6c925010a55cab27c7872c9d645e2489916a9030d840a99480b233646449352ff854e4bfa7f7cfef125163fe3c398feae975d2c494572384a25c8ac75c2ab31d561b60ff986cb17f62fc49658c3b186247ab3cd40d2cf1632e12b98caa0eb0fd483a53b3a766249ab53c7872d4d5f2675497c8a45704dc9155961816609840aa906ca0d70afca6e588d9eaa3d7c06e9196a4f30ca493c589d911223dc3f9989cae271c3cb894ea39d466232c08d81112513b7e3858edeb28b3aacca25695ad2a247abecc92b27fe3cf4bec8f14a83b1c1ca0e595ba75616bc305526f9ff659facafc8ff0e221fbc7fd921e9fe75b647f98ad71f3e657c931928924de2e645d3995b24e65d643238bdab2bf3fcc48f995f11fe41ac7f98ad71f3e498c94499612bda5fc45d4864717b63dacbac8b99270141ae83585eb0bba644acb0d961232a657c634871111fe3fcc56b8f9f2936191ca5393cf04aa5ffc454892f014e0294ac594072abe434acb0d19532be31a438888ff1fe62b5c7cf891f12561dec3f3921f27be658447f892b0fce1c443bd851b2d0a433439c892d21e66084af5992f125d6586490949b0c8e5ffa8cad95f18d21c4447f8ff3123e4654caf8c691fe665828cad0f3232a1ce4cb192b5293623fc769892d2d3624840ef80390e2243cc39d840b06560894ba988ff0e2243cc39e93eb29363b4c496873b0e7224842058315091a0c34bcc920f1e6a1e3c3c8952327455e66bcc8f21278a402c49785e722e5402e7fd93dd10161f7abccd799202e402cb0b5799ad3624840ef82252f320a6485189211e165d5475c905eaea74fdcaea877b0f1e1e44a91929f272a24bc7f695af2ea609f295ac92b118a1dec28d92b4aea75494ba95963914a54cab42c92b0a365a12835cc690e2241ac27a880b114a46543a74ee5a4e23b92cb0d037123d644e7f98ad71f3e498c94495ed17525fc45ed8f6b2eb22e649c057ffaffe64f60ef993cafff2f6c931928916965ffcbf88ba91ed65d645cc93809fe723fc7f9995f18d22294a534ee59dca3daaa4dc5dd231f222c47f871110dd3fce5a68fab2512191c5ed8ff3231e191ccaf8c692bda07d449097252936644a7f9d26f1ed65d64cad8b99174d441e4529106a31f191c5ed8b4d1f564a24bf88ba91ed65d645cc9380a8e30d1ca4e595fb2be2d347d5928928e249f45ed86471245657ecaf928924c63e7c56c918f32be4a249318f9f15ae027c7d58b4b03be3d345af89230c8e50347f9518f924e19f42ec86910a86241c8c7595fa4ce2e645d3927132be49f2886c71f2219657e5ed8647124565767cf9262a21b13c488650ef824243bacadc925175e4584c8658ef81d601b406a5637ad1a3874b1b98eea0ef08848a75471a4ce49c45cc8ba6afe3499c5d49270b17b1014c5e569f85525a7a937cbaf124a499c937927122c22e6c5d34e79ab2621e273ece7d1cf247827ffd9391ffd48ae08e922aa47b48f4bf857e3afc624a2b18d631124139ee49482211cf64542a81c9ab2a0645f275ec8a72ae93aee75d8ebcafe35fc4a38550392520894a815251925a220cae45159aa9a5e3c8ac91229c6b24b444e8e34a25b44b49288d7aa99b3f8ca664e359082481c8f9c3ab23b944662d1859d22314c0e98191f2a5ff0c7c97f5745923e0144ba251f59c7a3c5aa4ec925123e02140fa972929394ac6958916caad301a403a82b5032e55a2b0dc91f013e07d4b0d56338e4a09743ed54c1923e027ca6050eba1d648ccb1991f4af7f248410f83fd2f7d3b5e15e8fd6b13f24b4461989f1e3227a4abc58f9b1f21d2aa9dd53b2e8d53f6c2394fca6774cec76b52e58e0e1e3c9724e2d9c5a38d483b5959ab7a153c800523bb08e0d9c22056bdae8e5af4b48923ab2af0664b6c8922b2ab48d47d7595392561ddca3c52d1a5a224b29b3c91f0aaa14949b351a78ffa469aca8c25d09120faaca7d0170dc6534aa6ece151c265372ca6c26d2b5d3d76497811907523d72987d377261e3c4a9ecd3d90ae5652eadd8679233565267d784931f4d56a65778aed2a9a1674ad45947923e0cf48bc59459d6658eac2dc8ff30b55ec69bb97b0b2874efc18d96a2b283405cbc950d9924a118c86c5933ae1e24aa8c6c205231956068698f13231200b4ac057e1a1ae5f82c0ad20f11d26052b70c92b2dc247f27f9c1391fe54fae2f7872327d5593eb27877b32665672c9fd64f0ef60bb417c892ab27b050c8435063a0c65bdac9dcf45091648b2bc9c71b2f253bee38d8efab23f2d7c8bf991e9dcb4e04bac4eeb9dd63b9430e5939881a105449c50b9925a0d5485c59379016519a850c7ef214164d63238922addb5bb47d94e599cb22492c99c2f512555a86492807d2d4246fac98c465326138f6492807d1c7a46fac98c2ab21f164be2f5889f10f163ee90798faab1f563c148592d8e4a4f2c1e790f2a2bf179c47f915ead4b5a94496592b8bd6) (ReplayFast.packedGroup 6 0x118c0fa8199240e02148df8f2121b2559c7798367308244a41c9940f2ede1b8c453874b09ee4214733934b1d0240fcb14961f21fe210478198f92c76489c98c98471d423a9c35d892d2dc661b419e96c3088642bc82181c92f5238cc7c681caa05724ac815892d1036206419e82ab215e59a481295bb28ae52848804e359252588c35c892b31d624b2a50cf612f613e367c694a0a81f48c440182e52cea10d4a07892aa3e718fc49156e3925a5b8c8f9502ba6325b8c40e902aa81f3bd477993190dc63a94a0786bb125224b4b718e34a40f3a847528ea723d947168e292071c9d4fd603f934aa40f1b8c453903b124a0664c7e8f391166481a8e2d6d9124540ee473903a9c9f229c752891f09ea6492a89c2ad2a2539467288e4f238946d68da8928afcf3eccb9b954d2e913cbe0c28f2ead83249c7f8898123355ce6235986cacd3249cb34815324d9593620c964cab631ae4ad85867a1d2619c490553d8fea5baa911c91f15ae488ca87595187fa6542b08d6112a795a4649783a92d213e467d4991f16994f3e19193cead2304648e95079847211b41a390789dcb2d7c7725397a72e5cdab5dd7b32d765a44642555fb1963c4a9fdc91f010a38a27fac45d1fe938b648f804d1ef5563e3238922ab431c8cae6507792520a4c83b5797924624ac28d88c509a65e5a766c929283e4542731c07d08ba070c8df4ff5837e0f047fa4e419c82398c76654f5aa7e5c52a1dd43b050653d2766cecd2b41392678c93ab09ae3b142d191faa22b43c479a5091ab7619e484857f19eaa1a448004fef925242a47f78f14a31324bc11c841723120d54bf8911521aa3924ac78e2d092211b49fd8f3921de557c7c888a5320e5ce47aa96c107a20dd4bf3957d27ea6212b60d6c11c9224bc11c841706aa5fc488a90d52312563c716849107d6055419c955f223e57c485198b0ad8324ac4978239082e0d54bf8911521aa39248c496df2b1f247c1a38047010a563a716d189125e08e41aa911508da3d7483289291f765984b6f914712554fd60aa93f4a313392449783550472445420b97f121aa557c392825504ca46241338929010638b4b6092312c895b06497846d0472105c1aa955f2fe2445486a8e4904ca099c12a9189010638b404189290e4a15143f796c12c2a24aab22c5450fde5912b60d6750f0e5b02716c91f068e07d4ab38e289c93249c497823906aa5fc488a90d508da105caaf8e49123e0d1c02380851c5a247c392825504ce24a44829927296538b614882991c5a24a4adc9419230a3c8476f9034a833241438394191eee6422724c9270ab224142f597171245591e0cc94fc9f2317ac2ee89273042248288ad1151f22591c724892f08da445449385eb120e01f4b4e95bd1fce5034a9c569dad3a24bc48f946b2c8e391c721846d06726294899940700fa0d549fd84170472557cc6b96ab328e4254a1a81a9009a11fc3bd906b1eea3c4cbfd97e70fda4c6471f8922ac8f4454493969d0672501c03e892f248e591a88ad69d067201f44978239222a569415f8e432f354456b4e892f082e0d54aaf82392fe21244c52911507d60dd4bf398e912520ce403e8f6f2d3a24bc20b83552abe08e4bf88491314a44541f583752fce55f4a0398e912521f9cc10892122660bf4a2d892f08da105c11c83552566635c491917b0c8e421a7b7d6472146247c0fa8f6ea22b501cb4e892f0ef60ce4899807d082e0d54aaf8239260e0554bcd938d1c86569478991152fce24a498c93a912455a76b4e940730a223fcb5f891f068e44cc03e892f281a55cc48f807d1c8a248ca9388c50a365e847de5573aae618fc491569dadb2248ac28d40700fa24bcc28891f068e591c72388ff2d3a549cade94ef3192248ab4ed6d91245543eb9d93fd24996146a03807d125e11b41aa93fb1e7243bc47f877b30a239243f585450faa13d443588670c2e5034a1b5851a80e1dec47f807d125e56d4b234f91924e241c2f586910ab23e44491517b83c64dacc8a834522f544cea03807d1c3224bc1aa846d04723d747f1913330a224bc899871b11fe543ac28d64724620d1c48f88ff30a1501e03e892f08da08e44959133280e24bc495913306aa11b411c8f5d1c323f8c03e969d2d4e23fc38d950ca80f247c1a396750e3623fca87558b89160d741f557ff8fda0c8c9fb4f51a46616d4496844b1ea15d3e494974f29c5630648f80ed3181581e7b6940d26454c7e270931e9f533ea4ba896b92c0e49528b0cb9912464a8cb96916117625cdaae9cf1925c2574a9e7c03525e5465648f8ad72866494ac89d75126e23e7a7b5c8010fc61f7ac79c929065663ca9fcc369046a4fe2bf8c92f082e473272bd5191cae52eabc6c46104725e328bad17527555e0e9879452a0231a048085277a4aa5cda8c6c34923193de60288f78a3af0b14a2b96fea2cb24a426e87ef22c9603e20c980ea3ab47544c891d6a1df43bc49757a58ef65e92b6bd6d7125542be482854f215d5a5648f85592d293e7e7cf97512d72581cbdb4ee5b2ba2d9cb5c991f169a5edabf5c921169645fcbf5526ba4d63b92878c8e521e13d0ecae8f42ad773284b5d510b9942442aae0d5c124ed51b6ae08c8aa8df51bc93b548da8de322a7dbcbd11f6d5cb65e8972c9e9b3d345d34ec99e9a2ea2933cf4d24cd4a269448ba6a61f)) (q (ReplayFast.packedGroup 6 0x1b9c40198cc9fcb191c48f8927013e3f94245940d26b93d3620e986c9fcb191c48f8fe5124223fc2ee977aa4b74a1492d54b7925a112ca5b5009925200d4804947ea6e33e7c9b88f42a51b4a3c946525ba6c6496a92cd28f29b641146ad52719a9e49c2bf6cc7d24f65fb4a37525ba516561492d966b1f4e35f492c528da4b635f47d79259a4b24972837cceb20dd4ab69568d7a9f373e6c6b554dba9b64a32938d4db1ad54a0e66c9282a497492c9385267a4ce49c292dcdb524b5497e6da925ea4bb36d492e4f899f123d347d58b6724aa5ae45d191552eb23e14bd98cd919de5614a6d8d6917724a8c6388c852e8e330466a8ceb2aaa353c6b28d7f226e45b4933927124ea51bc839927f250a4a3c91a926120c237a2930d2611f3a429c6c284932a39429e85396051e96407c93294091a6e4d7c9b7912b1f1e495c6c390891b4244bc6cb5089a11236b2853d0a71b6e41046e250a7a14e373c7dc8de5207a3762b22cfed2c893a5674a939eaed34dd4bb458279f02609ac94d9291e2956862a695a0af2f26e4bcb4eb39d66656ac79c71731e562f609c98bca3ef47dc4944f3f9e7e248a733c41b1ccd62662ee9898aa7b54f4495570bae16249a720c0c71c8140ee81d892eaf6302b4bd859259d4a6492c74c35531d157c624095f0ab7318e44915717ae2e249ab9fc2b12e7d398e7318924a31b11ac8c64f2f88023cba8ead1d512594fe69fc892ea84f4934a13569f84a25a7ac65ce0d319549367d4924ca9670d54ba8c419310946ee07f91baa6db22949b64f439e865d42940d07325013bce2028ef2aecf24a46339766abfb1d6cafe58f390061b843ab4e239c4663cab04c29f229d481e0ca835b2599599eb33892c9f1b31f456c8f8d240d383e707859b2c11649e494822532355f0e95b97c2b0ab1c1c3f787d730aa53c47f155fd925a4b84afe8fdaac8b5a7caaf58b18e9a27e43a8532f92561dec99755c780964ef299dc11b2a25571640595c512564cecae39394aa5b1deca965739883a5ce2af8c3f3089e0cbc7994e4f9c9e24a2c07c045301d3d167a298eab10b0fd473753e5854e62949f2564d86aa11b411883a72c994cee95c831f20355ed6633892918fa454cbda5397a72e40b2bb3cc712ecd5f16494892d12561b1446987e711065f1499d4e4f9f96520a8d8d05d23615286888902c9de324b41fb8ef0a04b5e3cb34d2b72ef93e36b8a9945227e50f27bccf79123d601ec038fbaae2f17ac4839716a15f0ce4129964aa56f2bbc2d18aeca2172ec463e8ccd21b25cdc63891ab190a442c66c92b6af9731f4be58e80ad8701f417c8f80a74b4e944944e85891a3a12c13d487304d5da67ef875124625da2b71d37726455e1e38d9786a44f4c7ca71561f98e63214a9d58bd83be00e4c5e5131afda44c2967c92b124200e49675945978e65145e24e219c463884b0856c99d623accb644e1b9c32386cb084e81af665fb4a3654c9b07e1134a64568b925632e4840968aa10b0aac7f18f80a05724a401c832b044a520c4cd96929e0710641b38f02a81f11642204f0382766542aa9d5530ad53cfe33585af22013a161ab8e84a37706ec8dd509ba1364582b5ed6bd1981644e5b39912a1b32ec486c53cf9252094c14c93ceacef59dc4964e8da462202c9c25849b0923c5ac44d73b3111399e24197f69d0b0acc22593aea3bb11348ee573f84b24b5ac44cbb1177262247db521592560cac0359214ac6f4a8cb1b9160a8db31c4a3650d9ae764362b5dd73b213543be497846d21dd48fe1b1923ea8db51b4b5d588997325cdac90d231067a543279ec25d06364b22be2c92d11a65f1479e566786ca599aa45c853287957f62d995fcb0ab6154a4556d19f960faa90ac92b044a112c90a589f9d563abc759989eaf872b647cf8b9917462ee4491891f2f8657ecaa2d78f2ef94fbe56c8c6912525eccb5d95a927dd41f648f807901d641f2ad8c7052b61620ec418928a83b1e1ca0e550f96be3b94929950ead1b5c5489f968d2c215826b0495450b425b4286ccbb922c144ee26d913aa0f71dcc83d561d923e249403c961ca99f247c19e94ce9de7089413e5717924e1564b8b4ef59fc60a9c1784e35925e10649db583b913a60eaa46cc7129195876b0e9558a3e71514a7c56d7924a3eec731941e9cbf0aac72f51cda1aa3c5c11891cca12f167428a856aa35b46b448f4ea19d423a9475390e70896425cb6b52978342515a903d2552e6e40b463e97152b52491271ec9250332247ca6181f5067a38f2a0ec7ef28394a6e44793e0a38b31cc7d2562fac5e249431f8922ac5f58bc38b91c5281a4a6c3238922a5374a6c48f880b2edd4f6e7f193daac5f4714c238f211d423a9c7fd87172c5e481c493814d0332420cade88ff0fa6202c48f9567124618fc94b52078c8e248ab17d62f12494f46130815127a13f5e7e18fd6a38b4714b6c8922a38b229c75291c5123e13d4c9251c5a38a611c90391f3124a066471a91f3124a07d40cc91c508c6481c77a8ef306ce611c79090d9115e2394b1095ed010a53a41c983912ace6484c36950d2462202ca9398892e7e3a147338e8d28ae3f2c79f50d9a3e624940fa8199238a118c9038ef306ce229c37198471e423a847538085308244a48df90d910820e4cab38f03281e1d2cc7c934b2c7640ac8f991c5124a) (ReplayFast.packedGroup 6 0x429c0ef8139125638d403682f9217a38d447f8647124e586404f95bd2b8a247ab0cc647124e429c0ef8139282942f6494832b044a5a64b88d711282938d632389271c6a24ac85388ff217a1c6cb0c8929007262f4195822523c243fc9cd809f32c6247a9cdd6191252191c49390a71256520c8b6929f02724e6cb9256198c8e249c7949619013e419448f56198c8e249c85381df02725052727cd7d1a9e481e6b294109c6b23fc32389271c6a1decb888647124e429c0ef8139282938d64958e35214e191c493916d125e481c94f8e4f2e4938d671a892b05f2429c323892722da01f494f892f08da481c79488ff2c325a5c0539065123e03ac8454e358c8e249c8b6892f214e048447f81df02726264bf98e352e495a5e78995132d2d58663c39546ac8b5f2c92dd07324b5511e7ca91729e533c1485351bb82f646eaca4c36b2b01631670c8e1f125601b4c6287ef243d5046a6d9410a2db18fc492526fa3be49bac88d9112f6d496e666908124b547a6495806d05f247a2a17c3dd285d429e38d88ff214e45b44908647113a57dc1ee863f124a5034a1750a7a14e2484496888511fe1c6caee50a7924224bc47f916d06aa1c6c45295f6a2db24848b688ff125a221438d95dca2db45b44908647124e429cca48f290c7e503449281f329f6511cb228481090e0f941e68f890ef618fc49297fd2c3224a4a068647124e07cca7d98c931b623fc79a864b2e224da4ca7941525b651d40ee91b71cb25b5aa23c92122da429cca48f291f12503432389270c7e24940f994fb11fe1dec79a864b0c9a632444e986f2e22511c24383e5079a50544948f3731b64da4ca792db28ea5b3472c91b7053e43fc8828e6326d53cde3238927124a07cc907891f010a63ecb14950102e63cdab22c8ff3192248444f95f6a88f2274a238f9729493ca6ca488ff12423ca4b2291ef295224a2b22d94911fe2484b2294a912514bee3c787912c923a7c97d51ef8f221e3c7cb892b0c8e249cc65986f04aa18fc49297fd253e59248f784ef0aae3e4a9a9c64d26a559163238927125665247c490a711fe3cd44738925253e3ca4bfe81f3241e45b449098cb2d3e0cacb229377023641547178fbb11fe61bc12a9183228d3ca6495994911fe45b44908647124e227438d986f1e5257543c8878f1f2e21e4a528885279224a4c93832b30124e54c60880b0c7e249494f90df124a07cc72c819526ee3f2cb2a92d6a1bf437c9278929032a4ddc7e58e6b25ad493ea1783e52956493cc3c50df924e24ac94f81f312520cac9ca9927273652ac86f987926ee0344b6058c1925624a41959395324e191c493891f013e07ecc60863f124a4a7c9cd94ab2826503472c5413ad06437c06894129e5365248538f290e3623fc40592bb2ede585a794c647124e65247c488ff1e6a239c49281f32e221c6c495891f1e52566483e806d05f251f402590492a26046c0ca98fa9e53191c49390a71f1223fcb8899491e6a239c49281f331825c7c9678ccd1256420465c8b4b1f562e649448bdb15b23e7c93597832eb25fb4839927f17622e8c5dc891f010a237c907892130de1c6c44e8c7d19ee3ca479a920f281a5ca2794cf171e5259346ad85dd2c2221e4a528885111231a46a38f85250a5ecc94593632b0a59ac6be925f1f4e497489b8d791aca353caab8cd519825d1c6428c7125464444bb494e6a8274ddca094e599cb239dc8ec594f91fe202c95d88e7124a61bcca79616a7373f2c1f2939aa3071c6c90f880b113a529439b922f23055da62769768b29365248c3863f12496526ca498a1124224bc7c488ff0ef62314b038f9d123e4026ca094d2b1433e2447f99490ef623147b68924a5eb202c27892f4b293652438d88ff22da2484c4c8647124e07cc495892f12520cacc0498a100fa44f2c50c92f08da628445295f72012600a89ed40d0c7e44f2ca4c63f12494e866a78d7d2742497c89b925d32914a366c2928ca14f429c494892111fe6262b58c8e920c1570e2f095c2a04340843d496b0a98f08c4a6350a78c8e24847c488ff214e23143bd8f6d281a24949498f9ca14f1c6c47f83230c8e249c054916d124224acc0482a7214e6294ba8986f09226214af896c727e2104420e94c8aea324bcba888a52bed429e31f89249f3b19343258f9caad355a478b53979e464e5ab63d6c7124d3e7686b88a52bed5b1e0ee96c6a737249c0ca939aa0c323fc3c38f34a2db191c493814f029a19343259593114a3d9ac04d319044a24b42da88c330114b3e3c388ff2b21595e9ee95cea4b749fc92d4fe5a4ba3e9ac66c77331993e267c496df1fc94986b4d956c9f131c6c32389271f12122ca97892b0556498449081df0272595c4948431259e4f2c87956578c8e249c7c48fe5091a54bc40594889f13191c49392611242077cc8c863f12493cce2238f32aae323dcab855d38b6a2214ae958cd91d66332896d12d1f11396e2128e5aa4c3191c49392610332595cc37916ca4c318fc4925427a84e4a8a8b6d16d2dbe3f92caad1372562655272dc1fd1cb545b6495892f08c250348b6892d1cbe1c6cc75952f114a57da8b6c88511fe1c6caee5555a63209f2777ceef2201601e0df9806ad7335f489b54898a8a522295dc55725754bee30a92faa307178443493dd2305505e9ee9416aae31fa43419570b19b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c9744e1f924618fc4924ee78bba3b9a808d011124140a628790289fd3247c03f91e71c523fa2c69c91f047202149fd98d2a33f467c4905563aac63512c5ad2a93169545e8409516aa7b24ac3bd953ca25b35448964e7d924e559c9ac580f9e2a435c9d34e199c32603a99dc45d2e4d3efe7df831b0631505619b8fa2a31f55347d9516592521c444459164ab87222cae1918ea54b1514b0a4f9f9f3e2e8c5618bb925465cb4ca292a4ac9f08b4b27542d816638b2b18d28924953c1e49483f504aa088414991b69df3153cbb156a785325a9a8aec07f2a493a7e74f8e9d0a9a457277ecefd1df23c1a875d0eb2c6148262909052a3af0b1c8eb59559a9e4abc9568d7d32a959062a496409f4b31a47d24f07925e1b7c7839208ae1b22f4b86527796be49daab7cac32add4ff65af8ac312422d3492a93fcad4f00dc779519595864652bd5ce212f5549be47f926eb17362e4b8a53fdae6e4ff4bf3556f923e2b5ca1996ec9d0331f4bac8f851d025ecc9519945287949de4908b4b22fe49da8c2d61f198153a6492808529d24612c4ac91f1e32625429095bf2ade40ba9dcc8a7277157ce48f81f5016e57ca96cc5bd25b15d1e63e9746aab756fc4b6955b13f253baba3d61f2e8e56a491e4f05af1e48f2bd7cd512f5d4e864968d47208a4e82bf3cac32fce5cdaa08cd7d282146168c295f29c5758fc7398e2a9e7b0a9c2488f3ca3d7559cc2a57af9aba4a3c6b28d7f24be3e9cbd7925cafcf4dcc7d997e71d62448a9fccd511f3546ee8328c68a97f229438d88ff2ffb2214811513198fa44c492252fda5fa247a952d1231f654e462c7968eaac74114ab1503b925e1b8c49788a72075614eaab985327224a9495350a78f0e23fcaa3516d91fe615a794c8ff30ad5c7e042908f066e549c9fd80f52e3d5c463f7963f30a9481e6be92069f23498c7c85645997224acbf69644a98f531c78b4f899f121decb884f899f123ca447f8647124e45b40f990a703be24acbfe94bf00fa46ec9fc892f23d63c14b53846b08ba5034a16848107ca5424aaec92900725572782cf891e5224b4461916d0c8e249c0f988ff2ffa3c14a5f863f00fa24ac85381df027222e4a069415241e44a4053933b2d8547ae794892d11fe47ac7c48f29125a230c8b68647124e07cc47f97fd297e18fc73e892b00da387c70c82f9253e429c0ef98cb065661c4aaf9377023650b47178e63241e11ac45c95d529ae3a3cad69881246e12628f5c9290e2261a29fcc07d227952fe323892722da24ac94f97fd1e5223fc85381df1f1252fc9fc95091252432401c832b07fa0954c0491e4aa13227c49688832bfe457c2f78ffb0c9a585ca5686b9125a5424461882f11714fe69fc87230e42585a9fcd7fd27f224a47c4892b0656191c4938f29125a52fc47f90a723d624b49a995f7110a61dc3c7882d1fb947ae87993cb23d66474a7259499d92514a9fccf29125a23fc3889868a97f191c493916d12564a7cbfe90a7125e461c090846d297e4fe4ca454bf8c8e249c85381392ffa45b4497812103e61084a5f8f29125a11b411c91d329a224ac46188ff03be5aa4794892d11fe1c44c3456a9925200e419596a9263247ac8d79877246639748e38f17325a388a782c8ff0c8e249c8b681f3214e077c09c864d0c963c14a0a96792b26027cb2f57fd92563ca449688c311fe45b43238927214e077c09c97fd1e4a1c6cb8895d50f221e3c94f9903113a60a4b92942f2bfa24a401c832b297647a491998dd0ed6620c7e583e5032a50b2a17d7110f1e1c6c8b68647124e429c0ef8139281a5054b0b942f013e4bd448f5903affa45b403e8647124e07cc89e892e9cfb3c1485357fd92563ca449688ff22da191c49390a703be04e438d97110f221e3cbfe892900720cac73e889d2e4a0ff4c1499032f7e4c24c8d83e504b662cac14c885305139f649597fd12520cac85380392e221e3c3c8871b1e5224b447f8647124e45b409c892f024211b4b9283fd083239f49659519110a598abfed7110f1e1e4438d8f29125a23fc4419662ae2323fc3238927214e077c09c97109e533ca47c497fd0ef6231471a88ff0c8e249c8b681f3214e077c09c98c9281a22e47b694152cf2483c04f80a52e864f7c7a3891f12524ae401c98bd1fda38bcb50811b2b013fb649484051f765a4c97982211fda4b2c085816eab0308cc86957fd9c6a45b432389272ffa586c853892b205623fc0f981df02724a7c03e95811fe2029cc6295d52d4e502c9ca846b08ba0c9c19780c52ec963168b68e351256429c81597fd0c8e249cb0d871111fe6312ac0d16d2ffa24ac71a90a72056191c493961b253e43bc38888ff032a6314ac087910f1e548abfecf291c6a429c495902b0e2223fc323892722da077c09c97fd013e029c05295bd123e53e48778f970f221e3ca0597f325aa548abf9d7f32baa56f4815938f1fc608b4111982b2c9e6414226844f24620d1481995f925724c2c06096989f2f38d479497fd214e24ac81588ff2961502e3c787910e22222ca058f9725f621e2bfece35214e24ac815871111fe191c493916d03e6077c09c8ff1032a065c87795812ffa1e443c79522affb3ca471a90a7125640ac388916d11fe5ff43f7921eab03447cac04e3591fe191c49390a703be04e471a877b2e2138d647f8647124e) (ReplayFast.packedGroup 6 0x2b5c7a4924d32695a46495851b0fea478aa74c92f08da247c0fa961d125e4f14a7496911ef65ca414194c6ad23247c1a0823908da57cc04296911de942a64978d5d208a4a2c9d052998c964a62ca6d94d2a493b4e9e29524a3635f1c8d88929125a249c76990a9125224b4808910723621e1c3f796131d3e24a449691b1220e43a4851891e9d3f23fc74f90a52c2d42a63c3849111fe3a7c79a864b0c9a585c85495a70f565432769c8ff1da5441e31f8924a36346c4be3910711fe24a4496932f124e3b4c24896cf123e18fc8f5892911fe1c1c042892d265e153432596171ff6569c79a9921241e610a8f5d1eb2a1224ba8f5c7070fde39ccb1f808503ea11b4b3898352e5247aa87cc3472e5243e2b67c927125223fc49690371da546c631f8924a20f24b44948883220e247c4938929125a40448d881f525ee5b3c38387ef244a590c918814324da56ec04291f7265e4ba4497846d2cea08dca9a863f2ce1441e496892911065acc49451b18c7e2492b67c927028656fc2a29595123d4ba649688c325d21fbc49685152d9e15c485286b90b36166447a88fb23615ace452915f24dd584e49395bf0a8a584a9d8c54527626562b67c7ef0a2a5b3cb0b53e3925a404448f93e32d6556c6ad89106a7c724b4461888328b24f8cb0b519f924e57449ad51d3925e08e421091d2ad671c24b5950e9a44a5c2c49090e9233d4f6e15393daa28724ac8a19718a20f3e5488357c791fe5f1a9c8c515272161c6816915b2f4d48ae91596ebadd6249aa13d09b22fe456c5a69426af8f248c32397c7125261c438390a11246516c497935912424594b17864b29e63c529acc92912465f1cb929065123e249c0a198470e0e18fc49281f5116e572aa2dd7c712521fbc491846128b65f1c49487070fde3ff44939065123e248cb929847028618fc493892531fa02140fa93592df2047cbf280b31ce6518aa2dc92122ca40444968e5f28b54596494870722ca57dcae187472a195f1ebe3864712455f1e4918929124e1234be398d1124240443408ff7125a633c48f96ff30ce4eb4494987131a2248449197c730d224bc7fb9011125a633c48f8927091a5bfcc3391d72c8e4044496835d1242137434088a71256146c3fa877b118a6074a228f0128f2431c76d93ab20963c6487597c9085a424ac67d8cf29fa24aac68d87130d224bcbe3892312525e8c48f97252c5e5164b0b5869af8e249c2468923125261a449090110d023fdc4968e851256146c3fa877b118a633cc68981d288a431c48f93591db6619c9d6904b22325942c34c92930d20af449497c72f46247c76b8463124e1234491953d24764314873892d110651649f19616b0d31c2449497c72f46247c493848d30d224b4c75952d12553b5ec3897c72f4624a476b870931293b5e4948709057a61c4be397a3123e13d42318927091a248c4948ed7028648ec873953d218a24b4be985150b1e3a84adf80bd01765a3cadd945f1eaa62348cb8ecf0a3e48c4a328f1f25d648cc441945927c13a86be397a3124e12344948923123e163c28a814324725be4b474ed7b0d251644968ed71d42585ac4ac927091a5aca754cea931295ace48f880f09ea5acc9a098959d626252be9d7a3123e24a47ed88a5101654c2a9ec14306ce1234495953d0a361fd4496993307ee5f4c1f5951524725902be3c9230c7e2492a75d4eb1e293a8e222845724755906bcb9018aa7b24ac28d953cadd7559c0fd93389eb733348408f5ab0e3563c49498710fea248c28d96eb12421a04b2096cf1d455baec38892312521decb7597c71d3e561cb899616ab0f24a449198710a361fd43bd96eb2f8e3a7c49395872f4a478ca0191f3123e5d0cbd4843903ea48c4497952931a55f1eb75940312525e8c851891eab0f5bacc388923118a1dec49487f50a3624b436295872f8e24b449490050e224cdab75d8710ef6249ca01892312521194ada96eb125a5854493848d124661c449494030ef656d4b75892d2f46247ca6c82bd08ca6294bed923f258a55f4bfd91f905a63b54ad957db8ef65e8c48f97db0d6e47e2b0ad615254a5d0c2a4891f292a5ea4042892f0876611c17295e5288d47e6a2c9616a9b34624b9256eb8ef611943fa851b2dd6536472f88830e2243caa6cc77b2b6a1fd428d96eb0556561c17d959d047224bc23294d9123e47e4c4f86c5110656cc92896a531be44248719896a92b247c70b81f5292a5e34aea9525296238b270fd5bf0a8a5d12a01c9230c7e24927f7c14307ee5c3cac54ea39d4624a2b8cd71923f93a8e4908ea309ba222c7f7574995de2bb4aa6859d2e9161c6495972530e2500cb92984730e224a470f87ef1256248cb6c901102865be485298f72cb2406aa01d4fd1259596638895ff21423e5280dd6f90fde406ac7bc7ef0e2263dac9acbb92ed9406e49790792036247ac38c9250c7e248a70fd7251256248c49484891c3e61c448f9935244a4044a7e892cb0e3387cb92892b30e2387cb9289230c8e249cc0c892928b2099c49582b30912404444181432daa59643f794fd2df2500cc8290172b4e585aa01d403219e24bc1b98371266655f4c655871a9fa24b2b2cd0a31251433e0a1981904ce0acc244940f219e4cac49c831d03c25962a01c3672806503c86758cba4724c72a07c445281d4cce49687ef2666)) (q (ReplayFast.packedGroup 6 0x222c2ee8eb2a4472b0c7d48f492445490e81697152d153c165a68ad915862d7c9fe8f0524854d8e666908126c555162be9176a3eb2b0c48f8ad728663ecab45cccd2d1543a6491864721d157ce492833d03ea57ccb9491f49d4f35748c48ea69d5b106c8c64f9f97622b0c5a68fa917462ee4492892125465db47cf8fa11d5a5512bfccac31f522e8c5dc97f91f6e40947d957c395b22ec4561925517325cdc49297c31f3143a687489229d4f5de46a28e4ea1d324a48748ea711fe441c4938545123e07d449487ef2f8e248434084dd2b221c1c87487871ffa3fe4cac85f1275a151448f95bf100624a438387ef32420214b29934b212e4d147f54ea791fe5072be3d0e92b2224a488397c710061c1c3f789270a9a1524b0988ff1ffa1244a9090f31d4e1b8481f98c6af8f23fca0e503f8e5640faac8d5912f8e24843408ee712415f1ebe390e9259e564488390e90f0e24a43f791b1124e24bcba688ff0e22428c3ea891f244a0c4c18a932112525f1c49391b10fde43a4ac888ff0e22441c851891f0f0e1f5405b96b129d247aa990c7ef2146247c3c388ff0e221f541a08f1b09a617bc7c984f7264201fc7698f1325f2654c9e05591a36243a42a697c70f0e441c2a288ff2b2256fc49487112d6247ac83094e90f5a5432a74d4e9124d441ebe390e92d622492874c8ff21d2441c48f808512525b3c38387ef124e4f4cbf489210d02137481488a729e6192c7fd8f1523da6484a0286e32696594cbe48751212e1cac80957e9a1d2441c48f89290fde5c94bf49153214a477cb0b5153924e124491257e992525f1cb6790e9124e441c48f81f527a65c94bf4908115b2454c63e8ccd23622f6c6338ac324c656fc2a696132d82124424084871c56076c5cc8cf719724a24b18927d24f641cc93f971f20762d7c7c8938117465d64bda93632b0a3d04bb38bdb124e5c948749107123e07d4adf8b99207646c4b098481090e5b040ed971f12525f1cb6793d3092233dcbf48f9b0a9a24a497296169f37351c7cd57679ab65d9cb2c8928aecf351cb35941130b635945a68d4f24aa4494ba497669f3711b48408ccd125215347158cb91586498c9448f9127025d64bda936318fa454c633963124fa49ec839927f2b0a3d045d18b5f123e021456c870730b62d3492a97492ece44946a78f9b28224abc95592a72fc64fa478296ef205a4ff431f8bb09e0b2b6448f8e1d1e094fa611893e92bb659d2ba4cac32e9140ee49391b121d2441cadf97252c261204243891f03ea5b040ed971f12525f1cb6793d30a9a2f6c5cc849119ee5fa456c8ccd2076247c04281f5227940ee81d892925ca585a81dd081125238ac65c8c7d22a6319c56192632c6249f493d907324fe351c9428d5b27264a24c2d8b4d1f524e045d197592f6a4d8cac2966b282235946a791252ece426c7d0978f256e5df49518bb9176240ecb0b571f923e07d4b8f5659a5ca5962bf4c7ef124e24ac28d877b280a5b04bf491e29c57588cb0b53d3a7a624a4c2b8920a7a743a4497846d220e247c042892703ea24a438387ef23625d34b92835507ee4f4c71589292f8e43a4b679107125e5c948d883f727a631f48a98bdb18ce2b0c931984d1f224c3c925927d24f62d7c493891f03ea2b6438387ef2b7e15342a496132d821244240848703b62e649c08ba32eb25adcc889253169a2bbc576815d01fa622c9969740ad6f4204666892922a6319c63e8f852d6e49fc48f8ad9124e124467b8b99210224bc2368d5d010a24a43838ccd17b62b0cad98cb92f6a4d8cac28f412dd23abc7589123284e5d9c89297792152220cb31878f3086569ab74c929010a24bc23695b30e0e5ba4c90878f2c2d38ae739963f1c5660d417b82f32a6a559c24884812d8261540ed811907523ffac21d92130855ba6452892f08da35746668bdb124e24a4b3a934b202e62c43ac96e92c2e426cad39767326956ce383877b2c2e6484c2195b2a7a7249c236891f010a07d438387ef12564f4c997851b0ef64c64b709921280a42e4858965327f65b0478b95bb2f2e554ac26c92f06aa11b448f8085124e07d4090984d21663d34c1b8419239e4cf470c930324564edc1d284811c8a06ec49c83372ac9441e8838928ad9f24a48d890e92d9e2484c2d9189298d5b3e874892923625f1cb67905111fe59fcb929691124e23fca0d911f0fde42940a18085068e07d438890a10faa3e54b279385015a02ccab3917d2c924154269930527b213dcb565385924e23fc1a381f5270a13dc98294caa60702b40599302ad23249cbe390e920a223fcb3f89292b7e15348f594cb810a07d41a393fb0c7e532c9078f350f1e585aa65c3472e525874a659674acff5b3cb3f8928af675ecca368e212d925cc486c505191fe5b3c494891f2cff1fbc2a290a528b2585aa0dc7ef1256146c3bd941b23c55b3eb6790e9124e5f1c494833911fe59fc912808509220c4ca3b917320a2179caf98ffb222a5a42b3fc929123e59fca2c878f2c2d41462a298610fde51dc8b9871120a2179c9868ffb0fbe3cd47b5880d11b2416c84c867f0d1a4e44b0b93e71e325eec90c56cfa1d25b3c8d851eb92564f4c35b9616ad9f4624b9250e98c7e249274fc63f1249441e8ef926f1d4e585aa63d49b125164d6892977921515d26a139749213549365d88ac31f52) (ReplayFast.packedGroup 6 0x7d4b9493e922f1479e48f96df2ee723fc49196d92e4a191c874892b125e56acbb9863f124a02140fa96712ace11b4561926323ce2e64944892d06aa41146a38bdb1e7a33dc7379081197233346ae97eb2ee624ac497863f124a11b404290e91e7a39bc38d93e9114a2ec4561926323ce2e64944892d06aa0fd411290451a8e2f6c67b95ab18fa420465c8ccd1aba62bcbee8ad9314e43a479e892d044a0fd4492846d06aa62bcbee80850e364fa4ad581f52ce2559ca79916d1de264843c79616b14f2d347cf8fa9314e4e0493595db2eb25704a6697cb20e65b8c9b1927f1e0a5614943961f2cd64a2c81f57eb92422d2cbf5917f22da4e045d1926b18d25d64bf6907324fe4a14945909b21d23cf4a79871b10161514a33864b224d426e56c909b16be048420c96e32e724604cb093d1066e12049be4ef1925a0d54c578925010a07d4b38846d2cea4fec8bc8ef1237a544c1c3908d05965e22a66c92b125e24b41aa98af08da5dcc8749961299a4ef2c53cad9125624bc4968355315e5dcc0fa808508da43a41fa95ab2cea405cc5393bd9aba24bc49690451a8e43a4bb9892b1e7a33dc8408ccd19722b0c93192891f5249ac73793812eb25fb4839927f250a4a2c5d18355315e31f4cb08261016600c49de95c71e2e59cc5af8f252a9a4954a1397cb26c65614b3593a1224a587c91e937322423f6cc4157dd8e365984832880b2f26658ca869017274a5754bee509b9a8e43a4bb9892b1e7a33dc7378c7d197233346ae892f1586495484d97cb18e24d8c64295852e8e528ac53d3772a4a02b415698a71fd14c3e05995c6a3cf43a4bb9892b125e56ac73794bf1242050c31f892508da02140fa96712ace229438d93e9281a192c32695952c5246fc1f2917924626484aed878f1ff65c147ca8f1b23be13ccb62974f1e261d3c8f390fea2f31c6c45296752696405c3a5979329e23f048bc4e6f924624bc495977320f218fc4925773aee6191c49157739aba24bcbb9892d208a24ac8408ccd19722b0c9318e6f1f224c3c56b891f2866543c8aa924b17b65d64939925b2fda41cc93f8d472cfa33dc942928b20ca31a463e892316be465449388ff2bbe2ec470e91bb18e259149b18d852b0a59ac9d0912523562e64ab7567dae4a5dcc496891f24b659f44928923124e24ac874831b101624bc1aa83f5114a11b4bc98efb0e36405ca988f5d329a1514874825d07ea24ac18d82250bba1a04abd98ad11fe615ac56d8ad305e50fc9ed98a92e42485c871594d92425accc569721287d5ace87487332d655c8612e831b044a4234b90994d00d243fab3ec63f1245496e4979773125a41146a38ac324c639bc7c8930f15ae247ca19950f22aa492c5ed975924e62d7c8ca8cb91256357492d892b125e43a44939773125a59f4b92525b99ee23fc92d88ff2bbd496e4928e1d231257048dd8d8524b559f612995a307ea0d5420b849107d6054cb445773a5ee23fcbb9967d12455dce48f97730a8a33dc56b9433158639bca87936717622ee49318f91261e45549258bdb2eb249cc5af91951256420465c8ccd1aba31f449197ed2f263bec45290650e36552cb51880b297e41cc634993732c61e3c3f287f312422d3493f8f851f2a598c7c3976d2f664bf443d86ed0dde31c49b1869b22de4a74ac290f71d7e3d043b698e52e623eb48d591252ef25ebcb458b99226138765d88bb9124a436495189231c3a4e0cbbe567da6ce24948c48d4521d20954497891f2ee6151467b8ad728662b0c737950f17622ee423692631f224c3c8aa924b17b65d649398b5f232a24ac8408cb9199a419438d96612a9652fc63498ff12422d34a3783fd2eda59f4839984f28da31c4bab927f292e4d8c94297a72b0a3a9ca9d9124aee74bdc874892b124e4d9c49292c1114a247c27a849104ba24bcad582a7063611b42a297931df6202ca5f871b202e54c4490814307fa5dcc87d940d25e25fc418795d12afa52e499f52f1a1ca4bc4980577391065aca960c491125e56ac11c841725825a229b3c63f1245577e48f85450d2e229440595df26ce472cb5191270ac64faaa20d4412ee539be47f8e6ea37746eca364e6fae4a247c493892b125e43a4737854521de248480490ef12422b5c561891f28662d347d094b3176243a45cc97e7124624ac8408ccd19722f6c9319371261e488c8aa9759249649cc9c990d92b8241cc93f892507fa39bc2a28cf7124e357449788a510161c6c83296612a9664dc634878f18e251b49b195851e82461c63e97931df654cc8d590171f0e4494a6986ef2ef20d541f0929d1a8a43ec75f8d4f2e3a481a804c92d12460d5483296612a9618fc4929009230f24940f9892f024211b41fe95ab08320954b37918731fe474cba5836b25963c5ca3081971ced52ce31f8922a1df39bc48f892f297e24b4491835521de247c34b8545221a202c9b3864b224d43be49290ef201163d631384d731e939be49390e9125e10642488e6f125e43a449394b3297e24b2737c92107fa39bcb7a8925281a467ab22d2732c8954eea9d90651f49460649291812dc75b8c49254a3acd640fe89293a0aebb44fc95150e9a81a43a2a0ec8a50e12200c47f941d0a9221dcbae86e1207e528a782cad927fa2d7c5a6892115863c1495b9870b0c75dbcc31542da85a247a759c4dd0d02))) (q (q (ReplayFast.packedGroup 6 0x5fb2935d75924d65fb2752d1e71d4a4bdcaa3892528a624b4cab94fca8a7479c75290e925ee24bcaa3892528a63b2ca5f89212ef6191c491577bad1a5ea2765d6d91245551e31f8922ab971c6c47f91df1ff6572aa29d1e7308e5c928d1c7f31102468a93ad27d24ea2f6c31c9452aeb7076cbad5873aa5e122c24698732a8e3b2cbbd5323899a139c7c94ec786ce608aa85c92b11a61de4a85574997322b0c5a68fa917462484ba48922b1e71a0488e84ed1d8a3b042d598f32e093b0e7618ec69d4b3a9431f8922b2a3050cca84ea59d4a249c8f3932309165c92991d1e7124a3a94493819931fa3ce449793232bda24ac3bd89230a361fac46291fd1e0223fc4528e8712421a042ee8f3f2bde55d478c963b0c9a3b6ca7f95dd0bf615aa743c92703325e8cb098f7eab7f02dcadf871b1d0d60862cf91fa9d4b191c49158b998fa2ec449290e9158662e47c6554f924224ac44288d32df9479e8f38922ad6321ecb5855dda1ae5772b58c89b1cf144c6b438ef2a3cf191c8f3568d924a07d404295ab2ce2559abd3cc7d2f4e5a3489851e791fe479aa75c9230c96193486b94eab1eb1a04c7a56fd9256146c7b896fd1fa163a6a2b98e8a3cf479c85389232d62479c3bb864b2a9e3a94c10554faa9e24842ee864b228a479cb58864b2a9e643486b863f125e4af449294431e52249c4968355280243a41fa825d0922229449085dd016e23143bb87eb2cda608480794d51f623c84c329457060e4fd2a00cf3d21d153ae77486e129d53ca67948920a887479caa7990d1242192c48f864d221a435c78a86e11dd1643632691e72d6218fcaa7892f124e4af4492990d28862484a0081f5068202dc8748253125a43a48f387772cda177431f89250c9623144979145082e0fd41aa940d2dce389cb0e91c1303d5006b5891e70c961934b7254439242231428d87770fea222c26e9443124202dc1a0892d21d25004a4d5443a8863c049a8590dad62479c325891f0c9a5b92bc1c9251586498cbc1990d2f1e4dc29b6d7291e2d553e493954f016e4db48f3863f124a192c49792bd125a43a4326940d322e435c91288a52a42515479086e131c60c349a58e1122b9553eb5891e70c96247c32696e4b0431fac401871b2e0a1f7a9b6d0e9125e479c49396b1118a18fc9b6940d124a48943bb8f3511b62384b73864d254207d405b92bd125a608412984050c9645147ca8f212a9e1b849e2952528ea43cc03f961d2c523eec18491b6a6db5ac48f3864b123e1934b7250f38c9a43a412988c50a361ddc8a290d71f2a43cc370936d28ea0a6c786921322a24efcaf3931f0f6a406478796daa57b479cb5888030c96632495e97052a555ac68f396b1214d53ae32694eaa8030d54129849107ea50040aa8fbead635ac4874892b263624b44978923124e409c8f39669124242ec1aa83592e9643a449791e7124e24ac813931b125a42ec1aa966912425ac48b8941cae974f144528927016e0c6c38d974b124e02dc9698f43304a3c7403f830d26aa54829e2c1f50636094c95093c51e864ddc08c981520c142ee497931b21d259a449096b11246409c8f390bb21d224bc8f389271256409c98d892d2cd22484b589171283a50348a950bb924e645c495892d080a42ec9e288a5016e0c6c38d886d0be217bcb53892d016e24acaca9617061a3c8480793f51e855a9e12c974b84be0c54c1253c5880a0c6c12993c52e965a9cab48f42a2e31c2445293c530424a848b890f32a4a17bc2f387391e3a631ac32d57b236e6194be093569e874b4ca925669a1d2249c4959027114a1c6c79e95f6b21b2ec456192632f066434b348f429f7f094c24898e902a63efab58c92512465ac48f3531b92464c6c326864b27e6479c98d863f124a192c3268927204e02dcbca91e72636249c461863f124a409ca0690e904a61e1c49796e70c9a4a64325892b2b2643cc9e5966f1de95e5645290d72a420cf40429354a7e72484442959321e54d569a5900e9deb0d044928239010a5ca477a531ba04e43a44958f3d124d46d6129831b236a16d4442892f305e0f2c98d98bb26aa4fcc79297952715484e45288772a421b843c592131dd24db439c825322ad409e4919027124a247c8f3864d125643a418d892709ea229473791e70c9a24ac87492c1204139be73788a509ea0c6cad888c32042192cbb98253228a24843c394251f2a1ebca3a915731e539be49682251cde248420290a30e3662948f291b70c964c7c9f6900f053663ca737c8a50e3657da810c8a50c96435c8108ee90f5e3cd2bb9c8a5110a192c86b9022a04f4eec8f3549383ea50b4a4951e7a3ce5c92993c4d1264d45d6312862922e9524e19e8925010a07d4b389492a6e34dc47c851e7a3ce5b6449151e7a3ce409cbb9892f1cde479c8139773125e43a419e849104ba1dec3f59179124a11b404289230a3623148fe970f2162568ca5f99171241568e49683f506aa568c1f58155260e4ddcb6f95f29cdf1dec3f588ff1cde2494236808503ea5034af6972912465b7c38d8f7f0a362314a8699212b7e47f4a78965321623f02737c8ff0ef63db44628922a2f318fc49151e7923e5b7cbb9582384aa608a813d02723ce43a449797731e7a45e44915027a04e248a8bcc77b11fe6324a779921281a18fc79a95bf2bda24949079079010a) (ReplayFast.packedGroup 6 0x5c94874825512420ff438d880b09ea552c83290631ff659bcc278f1b0bde5b14b3d8f1721a23d547288fc4af475c944939647125a050cb7c976121d249e40cc8255055611941fe97a330320ce4857831b017602f4868932b281e192c79d978b1f46507ca2590171ebe165c32690530f9a1f3c9ec931f23665164a5653fd97622e6456c93fd15863e449a38b4d12422d7c49195fb22b65f0abb6c9230c8e5db273ed7a72b525c52bb6d26712562494b9289272c8e2484491848b23ce0aac0cc846502865be4453871b2eda0f841b883731cfa247c77d97932a66202c27a90172afa4dcabb6d2671972333449590811586498c5cc92891f224e045ed926b30262494b9289272c8e35145af8b4d24aa24844918bb1268e5db4bac97cb26c64a1c24591e7055624b40cc90c102865be4bb090e924f231f4a07864b246a0f5c12e8cf72b0a536c9b9891f1e0a5ea40fa918d2d1a4614ae595611ab6335463497152cd6555cb459954a46b499c49589252e4a249cb23892d1246479c24581990c9632e466690811586498c5cc92891f224e045ed926b302635145af8b4d24aa24845d893472eda5d64be59363250e43040a196f921d2415c67b958529b65dac48f8f052f5207d4b4691852b96356c66a8c692cd6555c9c48d792d7248d47d78f8d256155f648f892d11865c940a190e907fa0c6cabe92392fe2618487d92f0a6e723fc45b954a9f1b5a2c7c6937331715dae47f88b72a95415e38d89252e4a249c24581432df2479c45382ab08ca43a41fe97a31c7a0c6c77d97932a66202c27a926f202e43ec9789057061e0b9499f8f5f1e4e5daa933d2670c8e248a933c9210e362494b9289270916050cb7c92672e114586b92892709165be438d9708a4cf24944938465057a5b7c71e5563aac6351a764cec924cd6576cae8ec8a86316d48f388850bba63d4a1856018fd61dccb0056bbad764582be7d7cf2f39435e2f390d72ee154e623280852a713aae7558ebb1c914f365618f91176224949a392a32e5a44fc8ac96eca0eb41d478a4ec39d863aec30d56af9256234cb578fd0b0e7249c0d080ad200155fe31e957f0c76479c2e1889f259e23acc1d86e730e64f3427684f32a0e4b8440a8819103614548a6934f2a3550b60fa942ca64f15349935329a3ce4ca49719704b00f24947dd8115300e46e2b81d7031dfa3c628dbd1e721d2227414098e7236d4cc6c8c815f02c24792873c64b21cd61863f791e730c24cc2b99c925123e5d141a380852cea5314b994e17924a247cba28e172e7a559ac2fc6dd31560bd479154a1ae6a461464996c9294163c68f398f130be445c8f3889f290a438cbc0876127ad53be47f98c929dd482648f858f24115af68e296bcae470d8c1609722b02f1514c0b550baa165bea7bcc91f010a3de4bdc8f7aa0eb24b4aeb91e70dca23ac44f851b21d241d4a5a937926320eac46296029d8b05640ae926ca23b24ac3b995710fd61a042ee851b0c4e135c88e8ebb1d8a47ec2d09821205216ac8a1959311fa20143ee58cda3ce18ec31e87730fd61a042ee889f0a366334a7998f3301e3c642d788c52a35608626b8ebb1d8a608277fc6810b5e17ec77f8f18adbb210cb6e54419c2e54d28c2cc7d2309614e27a95e93082187285fccb71256555c85f8c7d30a5427e47c88df1171464e88d89bd1ee5521637384f5101e52148c98f550d361a3482e909eadcb193447f864b2dc9439e8738f14af4f31f48748ac32f4e5104b8a50e7a1ae5dba8f3c92323ce5c948738ea5123e122cb8b4e95924614547689100a1cf439c3238922a1cf439c85397251d2a24bc8f3836732262494493819908c643a472f892d275e608ca5f8920a75f3a548f3892f2e4a0d9cc898925124e0aac9d784490332118c72f892d1d46439c47f8ea5123e15148748efb2f26419445294bf0e36202cb51954b202e3bdc7c38921326e658c3f294d31f2a598c37686ef02865b5497e887b22de4a747aa8ebf2b6e1db487f829f3272589a873c9230c8e24bc8f3972506ce644c4928e9508c6248c15990e90636249c74293af125a439c9609823124240447a8984b0bba1a0488e91a9263e38e48da829928fd4b0649791e72e4a0d9cc8989251d2a248c752891f124e4b0432682b3275e112474281991d4643a412e93e329d65f8445284f5101624840a199511e065b5475499390e365e4c9ba965b202e0a7c7aa973f31064664774815b28d14b06c89892523ce249c4978e951d0a24b4b9290e91d4a247c9609941297e2482ca0c3670566249c9d7844903323a8c231814332a25b54206841532825e2a74ace951255612e98c888506ee612a86ccfa126e243643238bdaaa63405c7f04ee9924a247ca0688a5101e13d4abe871b1dd254c436d9339205e440c7af9800a6733d543489338b00307ccc0057e18bce5f847ca4ea99d5e3aa2b15c921110a1774b1551a3919e468ac89c63f12455bce452891f09ea5bcca984e959d4a5b7c48f579d98d25e7274bc2c120613a6674c8e971d296576772995d3225497e6bf925ea26f35fc89b52359afa48d2941cd511ac94abe6a792aea0e741cc941573bae76455287cd0f9124942a6854892c9e0f3c1ca7051a391ee468abadd75b124d3b1e2458ec6ac27153cb09555b91fe556aba6c1952e9955c644495709c2b3854bd85547a4e6)) (q (ReplayFast.packedGroup 6 0x4bc4a068f55200255f4187949f267d5d06a799740a27f3514a968cb9199a24ac8408ac324c62e649448ad7123e50cc9b8938124d6604c942975918fa2ec44928923308e479c874924d23ea5f2c9b195851c9e555c66a9185205a2f145e39945227e19b4a1e97ceacf3479c96d9740b067249c1b0835f2ace60caa96c8ff2a59645e3268922aa5b248ca968647124e479cc23863f124a021432688c50a365c9487483fd028607d4c8b94ef0fd61decb6f871b281a65642a695bd2cf2192c45c992107ba121c24083e51c56585c71495272b7647b490792db263258a48df892d1c8a3c5c73d931f02b615ac74491d907725c9ac8bd9172e4954b6491891f2a5a1c7438b96169c9f5de44968d452182393a7d7d28324be3ebcab1d25d226e35e4ab192acb21f479c325892d110a227c2ee88ff0c9a39e28e5c8ff123e151438d954b2d46472cc9b878f321d611ea0698470c7e248ac23d7251246611c323951f124e122cb83814d27621c6cc3997091255547eb9289230c8e249ca8f96332c8e18fc49256339246611c32389272a3e5c94245814d123e202c2a2892b0fd65c941ae90e90ef658cc7d8551f9246191c493951f033218fc492551faa3e55448418923125a3a5446198732e021454c5d962ab0e7611c4918647124e07ecb92814d091661cc9ae80b321a249b415590e9124a5cf423280852e72503cbeb931108923984c1f83ef282a43728d7d1e7125a248c2da9701317646bc28a92de9d2b24b449188c3210616d43408885235e3a54a18551fa81a248cc2386472a3e61f4b9289270916554487483fd24f207ecbf2814d2d964584c1fc2ab2e4a611c4918647124e053424590e9124a5cf423280852e72503cb68983f08225052a8fd51f0c7e248aa8fc923123e547c874972504aa202c12e9266aa3f24b449198470c8e2494461891f2106151449685b50d025c94493848b23ce2214c5d951f30c246bc98c88492662438c95c93d9263a5632aa8d083124624b42da91e70d025c94c238647124e0534245892b0fd6146c469940d22024ec4aa88ec11db259da841d08308ca5db4492587dae4a0dcc1b88927091643a4987987ca107420c8b0c63f1245420eb9298471246191c493814d0916249484191612e4a43a449083fd029a122cb8d835d2c8e1c6c49587eb0ef664cc12d9510a2c3248cc23864721d25c948b089270916248412d9919123e0974492814d2df24dcac8cc927124a0664b9e96eaa2c324b44919725308e191c493848b124a06648b082ab11862484c8c81e12b7607cc0a696f921d2415c7ab8e5b1c2e5b0cc30980731c2620c01890d11f8a020c08a9084a0af5c944908923308e191c493848b124a45840cc814d20ae0dc41b996eb2f9a247cb928923308e191c493848b029a5be49b9505792465c94c238647124e122c4928199029a5be487483fd07d605d4325916720ae5dac48f5267a4ce22d445b871d2a194586b928923308e191c493848b124a053484190e912561fac8b0872504ba096c3bd96f6a2c3458449256f7aa225bdcb9e891ea2c3248cc238647124e5c94245814d21d224841fe892b32660dc41b997cd22c164cec9983eab08f5c94c2395f52a5d5d76be5975d1d01499eb9291e72c5e585aa97c9232db243a4b92952f04aa479c44f92670bba249423289230d020664c7a892d2e460d7472f892b0fd6146c462877b23fa3c047d8815502a6515c7e1808311fe3e04ada87c7271a0b9480b8ee31e32605c7558ec31d823d5485a58f5924a06642ee846512461a04b9291e7110a16d4c7a92e71246177444298f5124a1a0428d88d325da247c04281f5237e3cfcbd152e79256591c46192e7235e4b8428a91012c763a5404295969d2b248c28a91010cce479c48f8545263a3a544069316a5db234c3f585dd110a63d48f3889f0d02464c2a292ed2ba554be49196d91246191c8f3889f24ce177449284652a5e02140cc81f5308255d48df972931fa31f45cc8ac31f222ec49a389230d0245fc5af8ccd2e4a43a45ed9277124a06648f3889f0bba119449186812e4a43a41fe961330a63b14bd4808503ea02b405991bf30824344aba94bf228224ac3f5851b307a1dec46291fd1e7e4052c29d1e7113e1774340891f23263bec871880b20a63d7cc2993ab0bf2624a93bcb4b24ee5cb4a5f892d1a8e0fd472f892b196e1fac28d88c50ef63cfc9ea8edd1e024564a1e94bd178e440478c9817205a48cc2d58f2515b2530c8c291db265233dc66a838918d242fc7b18d5b225954be0cc91e7113e177423289230d025c94874891f2326151477d90e31016414cc1e8f5f1256614c7a89647275624b44618e94af47248c2da91e70d02146c46991010cda574abb6c63f1245499e933863f1245499eb9290e912420ff449191e7124a499c495976d04aa5e8c245952f124e153c33d940d29fa24b4a06892708ca17acb8b992b2a92247cb3783472a72394cc9857a3af46191c49157a3a1d25c94bb6825524ce24ac492892107fa249c93c97a3124e050cbb0819908ca0d1ca208ead010a0dcc9958fa2af47247c933892b1242248c492892703325c94bb681432f4659ec1b99441309d59ee49090e92eda5c9449392671256249415581432ec249e40cc825507fa4caca0783eb083624e41449904b09f2494b7c892b05561194b61864b11fe) (ReplayFast.packedGroup 6 0x50b40428f3d03ea3ab41a3982526ee4664ade80ad2ace56ec8be965d1e3e4cac1478289050a572cc3d967526763892c17d52d125643a449196d92e4a050cc178f3d29121fbcb1a9126a913248c49296d92ade60bca4486472e4a43a498798332dd654b44959739273a08940a183fd2c2e13cc2f795a1281a5654b6592cd2a6a02b412d96d102ea3a0c22e9166a11b5c9488f91e7114e43a427a908d24de419478f9688a11b151447f90e932865c9488f958f04aa4e740a191e7211a451c9bb828504fe0a5c14d82812daa59747888083055a62acb3a8f3b1d265832b1ad5bd2b29449e8ef88ff214a585ab75cf212bc64b34b75548992465b64c17972502865224ade9594a913248c3238ac324c62e649448f9127022d7c63489232a5a24ac49298472db255bcc17948921d25c9479e8cf718fa2ec48408cb9199a2f6c935975930263e14893952d1972333449590811586498c5cc92891f224e045ed926b302658d4404923117624d1c6348923124a611cb6c956f305e522456c90e92e4a3cf467b81f5010a31f438d88ff23ce229c1fe8f210f1e48bc79a87d5241e1fcc95c9675211a44fcaf18d5b2a6a58a4c20836102163a04826906926c62074ac28d47201a3d04b358e7510a64964baf8f23279a50f4b76902d27325c54a50968b316a3eba893d1271e3653cc27985ef1f26133489f8b4d27fa3c146ad93ef230a4d8c66a8f5b2aae3d04bbc928f1f1a3eba893d617124558d649186472a5a24ac49196d92ade5c9447f871b21d260bc79e87d7257254343c787911f2a5754492808523ce229cb1a892b21d2248cb6c97251e7a23fc38d950d0f22192c893563589e65684b1a8fdf2a625a4aa44d0e92db25c9479e80850e3623fc8f388a70a8a202c27a86472f2654ccbb79943291264dcaa5901721ae57547f096932b9a585ab49d725211a43a49ce822502865244b49825b07ae0a7c8829377231a5b5449c582f8e3623fc8f388a712465b64ab7952d1256247c2a2880b2f2654ccbb7982f2a9664dc80e95d521ae472c38d91e711fe598c78687e50fe65c9487483fd123e1514ca182252d664e9432384f510165b649ce8143124a3d54c858f31281a192cb0b96d527da56842b1969320a60a7c8828f5f127211aca4394372252394c7f151cb8c96472ac17c91f0e36479c45395332d6654b4495880b2ede5c94491982f263e4facb0b556f9246191c6a290e92e4a54b44958923124a55bc8718f3d19ee32e4666908123ce611c47f950918d22b0c9318b99251224b4a5f8b4d1f5258c493a938117623ab41a3931515b25fe4a379813250a41e46ad92a103ea0214c70864b04aa229c5ed8f9f28da4d8cac28e4f2aae3354b5e8f051c3e107c02894c509e617bcad08f93099a5d3cbbe8293205a463cc2454c591fe3fecb0b8f21118622e4af1920f298a5baa98ad72531c2479c32594bf0e3623fc8748255114e050c1fe8545101613d4b30954b262a5754a2e85ef2b426244c558e392e9e0be417b95772f7d438eb9291e7308e23fca8498e1125a192ca5f871b21d20954453814311860ff448f8545101613d43239943262a3c6ca2e85ef2b421334c488e392e9e405c36e931904320a14140957926ee438c78c90e52daa414c7928f551ebe5efcbfb967503c2602a98ad0e92e4a09548f38ffb2c2e1b8c98a91571e2155be49186471a8a55bc67b952d1972333449590811586498c5cc9631251224b4c2394bf169a3ea49c0892512465ac45d8945117322ec4561892d308e52fc5a68fa9268e498c94493811246479c47f950918d2192c38d89252d620214ab78cf718fa5c940a18d452a5a24ac8408cb9199a151440586471df65e4caa594672ede2f6c80b95d51ff64fb493597591fc23c6c266981329ce4a1495197cb27324d8cac2913f1ab6393caab8cd52e6a5eaca9f954124aa2d7cb9c940d2daa5624936545195b25fe4aa39813250a479c47f950918d231f48748bdb1f3e5f2c9cc93632b0a5144b92814321d25a34aca54519ab6393caab8cd52e6a3884b6495a91e4641767d097aaa27f2494b9290e92b565a34c1257aba30a5cd4bd5902cad6355bc9b4c923125a247c8f388a709ea64943238bdb1016151467b89252a5a24ac47f871b321e192c9b496a328ce2d348e595d50fe61f9486b93ed2cc65ac489f8f550d1a1a6c82e856328a2416c6ad9053281a11b47af91bf304e19bc17d920aaadf55bc9c9952d1972333449590811586498c5cc928921d25c9479e8ad7123e50cc9b89381308e248c8f388a70c8e2f6c93598132eb2097418d8d45176224941fe88ff0e36643ca849533169a31a487d8f49249a47d4a46910b250e4d6c187988f1ab6479cc2388ff2a1231a487497251e7a247cbc990171df61c6c496864717b6151412e82a7101631f48408ccd2c96617c99f988f205a3c9c8c296f321c633547ad86110c261a3434d90531c9e49247af906f11020b94953920f2e2a4814bbb905ca6b75c94a06935aaadf54b465c8ccd125642045619263173258c494490e92e4a3cf456b891f28664dc49c08bb1268e55bc7db954730262d7c8ca84f50a8a0974153831b1016479c45381431246611c6a2892507fa23fc323871b321e3becbc9950917b654cc5a69749202e31a487d98712f965e9c8c29363254e33547ad928720de393c6ad95ab08da)))) (q (q (q (ReplayFast.packedGroup 6 0x5b647f18085068e43a4950937707ba121c24884812b3a4d9412a963f2e4a55bc491952d1256611c47f96d9092233dc6348cb9124a4da498a958f17b62b0c9318b9925122d347d493812eb23f8c24384812b3a2b647cf946d26c63334840963124fa51bcc0995851e822ec478296bd19aa555c83c8d5b2ef24a0cb458b5f21d21c6c88f92a126ee0d1c04298e104aa08941fe90f9222a11743c8878f2c9e3e54b7791c32d8a3b3474d92032a9a49129b2d365259a559ab1fd5d52c7e3cd495c920f228e09fcb3a51c38f1e585a7f1d52d125624949b493152e4a248cab788ff2db212442408487123e567687485452e4a050cc7082252b3a650c17982f71fc66034086818303b6470a88ad84723ce648488a5283a5064a3c92f95631f4d4c56491956f11fe5b64b929315206e247c2488925010a1c1c8f388a721d24294ade91df0f1e1b8c91799210e5a4d2cc5851dfa3be585a852c92323be1fbc8529616a62b248c98a864717b549d638b9274a62b4c54b4f97252ade248ca96892b11fe5b64248936907ca3e446ad871b124a021423693e92e4a5b64874968d03ea5d343c7950d32425034a7895272bda58a47e0574da3ce192cba6846d2e4a43a4ad5871b010a229cb0b97051e3613cc2f795252a265b1470a982705a252427c8d7252ade248ca96892b308e23fcb6c84910e360f7498a8ad9124a5a7c0fa8cf726d2420465c8ac324c62e64b189289199a43a47c89393261e5e0cbac9547302654fca96892b2d3e248c7c8984711fe5b64b9290e9261e55048f388a726d23a743c793469d3b5c94ab789232a5a24ac47f96d9092252fc8f3864b2d3e43a498795410e360f941e9892503ea0214240814326d20ff4b0b97051d3a17bcb3196c5102e524495c83251efe58fc739940d116248149068f39308262ac86d986b1f6954fe6a392852a7e192ca798ffb2a1a3cd4b0b920f1e42578cb1092cd1d1954fe98a8ad92d3e31a4b92956f124654b4495984711fe5b642488cf70902121c63e93691762420465c8b99199a479c8748ac3169a3e7cbe5939926c654fcac28cd52cd6555c947938924be50447d38d711ae6444c92e97ad10a20f1c42983c5226e3ecca1e8f2324864ab29a3d22f2bc63cd440e98fb1e7241a27c8d7252ade248ca96892b308e23fcb6c84910e36479c98a8ad918d233dc2408487114e31f49b48bb1124a420465c8ac324c62e649448ccd21d23e449c0934724d65d74c0993632b0a3d049fe952d125643a465c892517322ec45618f91268e31a4931928927025d749b18ccd210249acc0997252ade248cc2388ff2db2124467b95851e824c5456c969f0902121c8f390c1297e4a2c5a68f051f3e39f48e2953f2d1662d494193f91af2497cb5c8fe4a7fb351cb3593fd0c9653cc2ee90231ff621fc2fe88892a1a3cd43ff880911b2416c87b90ab1e564a8cb76939929423354aab9389282235cc707971f106256f475e93c720fd4ff6a96892b21d232e44928b9917622b0c7c8934718d2498c94493812eba4d8c666908124d6604cb92956f1246611c47f96d9092233dcac28f412cd64a3c98a8ad92d3e12042438b4d1e0a3e7c73e91c52a7e5a2cc5a928324be4ab47d3913724b94c56491952d125655bc9b491e7114e5c9447f96d9092213d4c92854521d20f9438d9943326e52447ca96c52c2d5a7e491952d125655bc9b497252db21244b4f5275a9e6585ab4fd1e7114e247c27a99250a8a23fcb9290e907ca1c6cca1993729223e54b629616aa835c94aa090e8a6d3479cc2388ff124654249b44e8d82e6559c746575daeb25d729b4cc691246611c49688c323ce3514ab788ff17622494a96892b210232e45619263173258c49448ccd2e4a43a41ee83e707a60f94b6c848709224da467b969f297e2d347d4938124ea4c5448f8ad920f25fe46ad946f30264a149fe8925123e50b49bb834703ea0214ba280512a6e5cccab3920f023643d4a1281771c8a593c96553fda7fa51b49b195851c9e555c66a96bd1e0a191c5ed536998fa5c94ab783e507ce31a46a2892d308e23fc5d889252a5a24ac8408cb91586498c5cc96312512248c66691e721d2121c248848119ee4da4a5f8085169a3ea49c0927521ce2b64bfc95c128de191c987981317b64a147cf97cb27324d8cac2953f19aa555cad48e4eab8324945cc8ac324c64a2449698472e4a55bc24894bf169a3ea49c0892326d22ec4a96892b11fe0f9c1f28487090202148738ad92ff231a4b18927519ee31f48f390c11a8a420465c8ccd16be4ff4be595c1273241cc9b18e1b250a561466a955724e25044957968b1cfa191c5ed53158e365b64325972521d20ff42a2954b326e4c543c793ed0502489aad4cd5b2a8356acb71553f976224948748ac32e6a54fcaa096c92b5242b482e4e7d96be2b645a68c7d176224945cc892321d23c1473e50e78e3624b4a5f91e7114e230cb9290e907fa151440584f52f26650ca99954b326e439c80b95d521ae3f84ae691e529c64c64882829f2af224e489081db291d5676874972504aa650caa591472baa09fc140959caa9b5534bc797851e2e0bdc7fa5731a696187270dcbb1124a2e6449190e915864614b9a8e211c365b24ad497312dde4902ab7c9232db254b449590e92ade4e741129725028624941fe982f04aa563c88f908d123e) (ReplayFast.packedGroup 6 0x1dcc2ee868123ce227c28d972528f63c04b7e87b910fe218c430911d0fba3f4477f8fd51dde3dcaaa7d6f912421774491868112561facb6487732a9e4c9cac98923308e5b24b7c89210d02177449599430fd602dcb92848b06821dccaa7892d2dca55c48f3889f0a3607d40cc8fb102aa054c7e988c528f63c04a6a96fd0f721ed443f8eab1f9e3bfc88096391dda466c8749943016e5c9412a956b06425b2449189210d021774aa7892d068261d4c7494dd00fe3904a935593924a18f431d959320e93aae49086810a363aacb294fb1ae4a0d7449590e904aa3ec2b7cc92b308e1fac874972504aa248c76396f9308e43a4b928ec7328624ac3f5825512465b243b98fef016e5c9424586472f513fbe4928fef2d92575c491863d1f2a542cb57977526453fbe7f7892cadf35be449290cb12465b24aeb9775234d432e7f7892cadf324ac87497251d8e050c3f5825509165be48d38fef1259469eb64892b2c0220143b991a70a36479c46990cb2d5e60e43dc87a31d825b7490656afa3ce227c495851b2d5e5b22c23d6c9214e611c490892312563cf4b6498cd12565b248f3983b09ee650cadf81f523596336c668924b08f611c492863f1245611eb92848b32865b2449595bf248e5ea279ed6c92f3e479aca1c923123e5b96b6496e512555166a2c888322be657a73cc89f0bba192c442864d1cf147f69f59616ad935b24874972523fa650c48f8f3d308e248ca9689212af6627438d88ff23ce227432585dd297e53cc7fd892d0c7e3cd4a86911f124a483c46f88d90ffe1d24a16808503ea411c9bb98412e661872ca1d57b21d247f447f85453286248ca9689210c7e2494886871b3012479cb9282550c961774c2d990f1ff646dcc4d911f1c62552c13f84912d124cfc0a98361032a41528fed1e7113a611c491892b118a146cabd952d1242177431f87eb0ef65b7c47f989d124a47f4780909f123e50347ee9175010a07d490798411ef256f405b94eeaaf755ecb64d6d9124538869bb9054aaf755ec31f8922a64f1fac9935735a30a5cd471096c9272d627645f989caaf75c94abd8481090e611c47f967919723334af790811586498c5cc9631251254b45a58fa92702249480c8ad912462ec448f97f92a8e604c8748f3d19ee479c490864b29e63fec8bf88a718fa1c6cc2d94bf2046490479a950d324231a44968d4710fe222432388df11b21ffc7c292852156416c5ed90f71f663e8486c8f2b205a442c8c2958519aa555c9389389123e5c9487495ab2d1a46029c4cd5b27124a0ca08968b29ea423aabdd57b2cf232e466695ef21022b0c9318b992c624a24a968b4b1f524e04492901915b2248c5d8891f2ff2551cc0990e92e4a3cf467b81f5010a479cc2389210c9653cc7fd917f114e31f447f871b30b652fc811950d1e6a31a46a3887f11121ffc404920f11b24a1485590f71f6643649cc97cb26c65614920864717b640b4a508cd52aae49c472a972521d256ac9e896e2a48343a4b9295ef2032247c79e8cf72cf232e44928b9915b2248c5d8952d16962b0c93192891f524e04bfc892122fe479cc23864b29e63fec38d88ff2a1a2024453902311123cd446c887f21564364be593632b0a1ffc82390f7199a4204b189547302652fc6a39285241e616c63499210bba07d40428c7d16be49048c28cd52aae49c472a8925010a479c453972521d25a3441a97309cab356c9c4928328225a2c6b88d732e2a3954a45557baa5a2484a5f892ca03354b449091e7114e13d4c92892329e6585ab3cc92323ce611ca9689210c9653cc7fd88a7124a57bcb9290e92cf224b41fa9019123e02140fa957b11fe556ca06864d2c2e5a047ee96233242483cc7d93fb2ca659d4bde9729237e61048788e4507263c5c83482cf1ce20f6cbbf557baa5a2484af789230d02146c3f590e92e4a53ccb3c892d07ea0894abd9019123e24940fa80851246611c46291e72a5a248432594f31ff6229c47f98c9281a6274a7785dd213e5e1c45c970d324256f4cac98fb208e4d2c95f5019a9e6248c8f388a709ea6494b0b557bae4a43a412e831b1e7a55ec80c891eabdf248c31f98472a5a248449589230a361fac462877b23fa3c04af794f3322e247c492808503ea53cc3bd87eb2bde248c462851b0d02479c47f98c9281a585c32688b92bba1b8c9079343237e3bfca275917a3ce229c27a9917324a3c52a96d52d0c7e248aa96d52d1256248cab79369262a3f8cb92911f11fe2494b6c8143090e1204ac79037123e50b40fa9377224e247c1a38085308e56f48ce8f7b2eb64fec14582872cea483c22e8f352baa593cc9f99051e2e3cbc49c5127adb25c943f78491224d3f8e98a97252a5a24acc709369223e43a412a98472ade23fc492892323ce5b642488fe30c9653cc93a8ffb2a1a48c4405891f285a02140fa93771e6a445490798fb2c7e59d48df95bd051660c27f1c9252a5a24ac98a8fe320f2356c49198472ade23fcb6c93692e4a447c87492a126ee0d1c0fa8085197233348408c691586498c5cc96312b1e2f6c93e9289169a3ea49c0975928de604c2488cf70902121c8b18bb107ba567456c8f9f28da4d8cac28f4126ca3c14b5e8cd52aae5de4941968b2e2a43e42a695bd1ef6550c90791c31e6943e64929369262a54b44959725223e248cc23956f11fe)) (q (ReplayFast.packedGroup 6 0xfd412a88ff253e4624a2b863f30b6192cc4d9811324e38e4a81829529ee4ddc9f590551ff63c1c79a806d23e201f49079915237e39340dd8487301960b631f8924a907248489c803929063bcc08687111f761fbcc169394a7ff4fac9ff8e38acc35c9447f880b2cc21decacd5661af8a598449598570c7e2492b30c92b044a0fd438d88a52a665984490969b227200e408692c704c23f2ca89806b20ca47a49d29682b0af5f141fa8f8911fe615cc9382252cc21c6c94f917d23ba24bc32591e726920fa412d8e211f954776be283f51f1223fcc2b9927253e45f41129793202e598438d91dd2b5611b4b0493771e2607ac78f9481023e53ec9a483d324355826be283f51f1223fcc2b9927253e45f4a5f95f1044a1c6c45295332f26405cb3095ab08da4ddc7898f1f2902047c9a4921b07ae5824a3951e7914e192c27a992523ce4f74a55916b2de21c74b0b585d810a61728eed29f2b56515aa39c92d28e64774c9c53b9901613d4bb794390dba4ee2c31c80b09ea58bc9dcd3dd277159c649281f5253e0214b388fcaa69364dc40584f52692618c7ef976f1d5e44849ee96f122d651faa33d4670e661cb4b525423914e050c1fe803903be1c94130825b1f964ddc78f92952846247c7aa84f510166404a9999250dba4f748c893b925b2472285cc3fd125a089485c83550656077c01c98ef02861c94130825b2a363c7c70998451f065a6c0859665089a3d3c0b78e3729be0354a7982d51ff66484796551b84c20cacc778fcb00d6035407695132d05418e83185690aca546cb8097f4a58f4b1c77987070eba54ca96dc64d0c964b6a9dccfdf27724642977c92d27fe4bba9a4c80b2d025dbc9a4565583320d74a7d94572caa47fa8fdc57923f5401e4979007239947fe160821b23fd5a0640584f50c96229c88d9681324a1d2ca0b9066a5df16d449588c525de4a6a992c48b123e50a40f1809f03324c940fa8fd9068e02142328e671f86434cb29985d237e110406680c91d16508283dc91f013e648406796529e670cc4201847d1e6544ee445913b20f53936a7d8e4d225163f6492819931fa15fc79c9906b0ff1c6cc3f572b976224945af892116965cacbdb9636a8e324942328199123e5ca404281f531fa027c496834728e25564a768fc706ca39347258e7f216e4752a76c91f124a11940cc942d1f8651c283dd07b12555c16a79970529d9434e492846503320dc41b990d30916247cc43942903ea5ca41e49501289964ee1fa99272906096cc9d577182860ff401c81df0656122c04f926d31de067c0d08fcb22d13a5e12d8e96af8b5f14bb8892b0ef623fc77c8928af8b23fcbb8892b2f8a1decbb157c5ae4a5dc4495877b2f8a24a43f388ff0e0e487c9ef87dd123e48c40fa80852ca653c4acc8eb7125e11b41aa90d531322484c9e83d3276e628c8e84eb7aee224a447f892b0fce1dec383921f2f8a247c9ef81f5281a508cc2d8920a8e3247c04f9471123d5f1631f8924aec724b4494892b0fce1c44bb197c51d6e4162bb8c6472ee24f848b9891f013e07d4b929663281a508ab31c92930b624828b9d3e111fe24a438891732cc6192c9f0892930b65dc494f95ff125a3c6ccaf5663af26658cc9b86e32cc61cc49f59616a2e745cca3b85e732bd3c6e78d96d327d557fe9f088ff12521c4444f88832bfe3da42ee85f10bce17bc49081df2b4e24a447f93e12bfe17744908711113e3da4bb88f0928b2247aad3d5092c2e230c7fd83f72b4e1ae4a12882f105648cc8c587ef23494f86b92863f2ee224bc23688ff12524f84c57892911fe1c4481c58af923e027c0fa808530ba5ad44968355315e4ecc2a79710a76724bc1aa95f1010a07d404f814308da4a7c9d99423090e0f941e995af2a4a41b49be81a3243a4732b5ad6b5281a508a9f0c929114a23fca538920a0f324bc8c4892d20f2247c32593e0abc3247c40588a52b7a57842f792fcaee318fc4924f53924a247c7a9880b0c7a5dc2b69d16b2da653da83dc7e720f5464e2ee889f23255f6646285190c9a5f6289dd13b12415cbe66690812e5d621e48f809f285a621ab95cee516be24845a5917f2f6e5caa96dd2db300961fe04f95bd30fe247aa33d4670e5e63543c7921eb24724a40ca93771f96648ab78d9371e2a4d24b7852c3925a230c39b92c3317e3df2c31c7071016618a9f0c8c30b6a4ffc447864d27c1479e383880b2ede1c1cc9b93ff1e2960169ee9804ad935b24b9291e7124643a424592cea1d3479c8748923259e5b22874c9230c7e5c9487496012c8e2492874d0e90c7e248a874d6c923ce1b9c874892503322394c2c8f3931fa5b248f3892d21d224940cc88e51246247c2a291a30e365b24401891f24124684c7850e9925a43a4bcf97251d8e52fc490579f925a5e7c49289232776479c44296c910061b9c38d889d31f2230c8d753bb92424eecb6489232f3e2494abf892ca7775e7c49293bb2d91468e34291a2af3f5e7cb9291e72c5e5d02bcfc9210332479cb6489232f3e247cb648647244a429ab00d6c92c02248c96791e6ac03580449299432df207ecb92814d091624acb6487eb0ee6200c38d95b9281a5c1ccac87daac030664ca196f903f65c940a6848b2d9224accac88032c0224acb6492472dfd5be649196f92a9e24ac3f588c51246248449595712d92) (ReplayFast.packedGroup 6 0x9541ae907721c223143bd863f124a51c40cc93f72ffe1f84b2393a70c9a249412a85dd27da3c548b58eb50bee4bcc7e6909d052e0a6414a8f551e72399c87e5647925a2494b238465033251c4b91958b1c1a384c05282c326c2020c9148f811e0e3d849da931924021f1c3e2990b22ed4ed6496835d124a066424582c3276a09547999811229e606c14a99151f89562e0cc835d04aa122cb91945729f6562c7aa91771e4a3c1c82a943b2ad94386496892b0656602422582ab21c15416a82863f12495416a8287230e42585aa82d7c52ffa3e247a8892130b6227c47f864b1d3e57dc12a95050c7e1934a1688e50f0e177444f88ff100e583cae7965727ee64a437293a70f261ecc2909544a85b247ca169324aa0b3a7c784892d1ea223fc4908f89113e57dc1ae97c52ffa095447285dd31ce616c4959505065660248a494b7313638e477e8f252c360a6c9d591772e06573c4de91faaffb5ff474f8f09125a3d4449085dd11fe62dcb17871b0c96591cb82892aaffb18fc4924f098e365c9478497fd1242050cbe283fd1d3e122c7a98255266a0fac47f993d2b7a58f4bf797c51d3e122cbfe8921327a02947a980a724c2050cbb0819907fa095499a83eb083600e4a24923324f20aaca07955d283e5552bf7d7ef12553c2631f8924affb3d4444f88ff0e365ff27a9cf891ea2192c74f88ff0e3652fc49081df2e4a122c0a18f532e4a52fc4908e9f1e1218fc4924f539ea60664c9e91991eaa57827a8d725125e3a7cbe28f511d8e24847ac94bf12593d667a8863f23122492a82c92b2a0a122cc7482b924293d4674f848b11fe3d44c3f8f5911fe3d44c3f892f1d3e0d9c24597c507ea5f540a1922d0342067cbef96d09eb324b4a5f892102863d62beac92f1ea23e2449088ff30fe3a7c24597c52faa3a5c94b85dd0ef623fcaa5863f31f94a5eaca815502a60f6494b94571fae18fc040892f08c261b41b3848b124a5ca4af681f5285261748038e911c660a8482157d5923e3d443bd871b2fa93d4674f848b125e5f14495832b1ea2077c01c83fd028638ec49694bf227243b472b9233326e027c936977124d206840cf843724a23f2c98c9686b26f5f144978f511f1238ec496803911860ff438d88ff123e64dc77d979332c6202c27a94671f0e23fc3c3950c9f0f3e1c83189249c773d440a197c507fa00e40ef892b06563a7c1b3844b044a38ec8ff809f24d2529404f892b044a0cacb4d90ed2a365a1a8ffc8a5123e47fc13092c6ad0f5a1c13e4f51af8a24ac74f89210bba3d44c93888b2855649ebe294bf125a0fd44958e9f0916649c74b8f44a3ff0d9c245891f2f26405c8ff8f449d3f4bdc47f8e9f125a3fcc73c8921118654243bd8f6d25b6247aa84c8ff1d3e24b47c48ff31cf25f1449083fd227248cc01c81df21da050c31f8925113e5424461892b252a0954c7094af31063c94b0d807d26326374a0690c309d218cc4328fc9213a3d5479c984129f6398c96e846b09023994a0f52959d3e24b47f9863f124a24ac94f97c5065623fc7c48e791242050c1fe803903be192ca8492952f261b8c8fe93dd0ace5a8a94ac91f013e4a54c77942331b2648a7f9d2f71fe63a7c49688c311fe429c3bd98c91eda247c3f593f6a14f3fcc4978e9f125a24ac85394bf2ce1429e4958ff31d3e429c48f95332d6a24bcbe2825504720cac0a183fd0072077c23690c90e224b0c83c93f72272395cc7f92331f765552864d29f2f8a09541fe81df295e4c64c049139219248ccb61807d2b9259d443195daad6b18fc4925533923e3fccbe28e9f125a230c85388ff1f123becbc988a50e36202c27a99372a66519c7c3863f124959c6be281df0286395c01c90ed0c7e5f1419581df0072027cc7783fd124a59c40fa96b522d1638612a803931c252bcc0497beaaab55549284f8787fa24b4a5f91392466077c0a18e570072405c452892b11fe4a7ca86878f1f0e3e5437692912b3e4844775912131060f841eb91351f95543638d950c9fe7248474f94bf12593a7eb9297c51d3e3fccb30891f11fe3bcc44f902b125623143bd8f6c9de7462431f8924a057050c12a803903be027c195902b1de663bca538e571f753a7eb9289212cc2247c7f9834711fe5f1412a83f51d3e1dec85c985b0c7e41dc79a8925281a483ca60961b26d93a7ebe28ff304aa5984490891f068e027c495832b1d3e616ca4880cb2ca663b285cd1890c7e249274fd1890c7e24927f9cff32e493db67b6940d252a24927f9cff32cc2247c74f940d25295296a5f85dd12560cac01c95f1114a23fca52892b0286077c04f88ff07ca42e40ff9002a94b5294a484ff3ae4a3fccb30877b118a1c6c48f809f11fe3db4a06892503ea41ecb604ff3af8a0fd47f98bdb1f122d7cb308ad916965edc772995d124245fcb9d97592fda52fc6a3871b123e027c8538ccd11fe33dc4958cb921022e64c0996bb250a5f2c9b195852152616c325992729e618fc7fd892532423cd4042907b03ea594c90796c1019659d49bb8e69295542a649094bf1a8e2d2cbdb8cf71aba59ac854972f173231f447f989918d24e64b9a863f17615986b9296610ef663243f593f6acc35f141fa966104aa23fc495832b29065f14495822506560fd4b3093ff305a1c84b0b582db05a1774b30892b223e57c4be282250656))) (q (q (ReplayFast.packedGroup 5 0x405cc448bdb173249ccbf6972b2e6e5f2c8169281230a545cc04937b20e24a7c8435809aa0a24aca4c871b114a31f484082a7063e32e4be88f27124217744948c69301247a4b08971525523e2c7a090452a0a5264964825d27c941168879044b1d35f447598920afa318fcbe898e930b62482be8d5052fa22494a4c892b31d2248444f85dd015224a419182532ff6191cc648f6705764c1cb6f9886b1d318fcbe8892f124a63a4a8294992276524c490864b25de4624a4d5499b14a526289dd8e9124a5f44a8298a5293244eac74d8e92e49524e49282392926247ac74d50501525f44494825306465fec15f82bb125e2484c7494bf125944ee490892b118a44eabe8c71b0c7e5034b9297d12a0a424c15e892508ca38f449093b92062515c4058925297e24b47c4864b2a0a2294a1c92210dba5dbc2ee986311fe457cb4a8f5510f224a4b2a99251e3a17ec9f65093ae4a5f449dc9505124a02a484992311016247cb8598c32939424e9dc90312a0a2494452943921264ee479a90311f12541445289252872405c49093b92fa21774054920f1066641c84e8f552fe24c1cb0588ff324a17d443c5093923e5c2c84998c3a41e3cd2b85d3070c8e5c2a79ac8ff0ef63cd2a1cd4390e96247c27b833d31854ee6818892b124a24849dc986f1241515e49090312773541497f891f0152202c7c4864b2872405c94f97f127714a7e94f82a707d20f8ca2b94bf25a15f468189505124a02a4be8891f067a02149a5983aa06318fc49090312a0a2494c5294a72a0a02a4aca8921294e24949f2891f2dbe24aa8afc88b125622948af97d92f214f96497846d1f1222942ee950501520c7c15392ff27ca4fc448f833b297e5e4cb4a892d202e421c1aa95f103ba635c9c3934d12723cecac18e9903465fc2822cd5d125e24b46a390452cd5529e49094a7206159aeb35928ca06322942ee871b1ecd529e49094a70c7e2492a53d2c91252229447f94a6a59324bc2369505260e0f641f483e302aa3e2445285dd01520c8c96493f10632247cb4a94bf06765e4c49690172062635c959921b26ee4dac79c919b1eaa641a964c32304ba4b22b4ac5d92d2a1c7438b904eb24b3e24325891f114e13d4c9293dd2a0a02a4ca5962d2d023b44a7f4e6d84ce39b2964c491260e4b22a82c6470e36541474f8f090c7e249447f972530fe122cc9e4f099e1224b4be29505080a00e40ef8f511d3e24ac195844b044a599cafb82ab242a5c947e5835d2c4a44c487655f7913e23fcc2d95f706564c4cc9d55058e365414bfe8f09125a3e247a8889f2f8a23fc49085dd31ce192cc2d8e9f1e66408cafb887f1112) (ReplayFast.packedGroup 3 0x188c45295e93296485c8b58f712796576449683232cda4792c74d8e912421a047d5892512424b24a82871b0bba2294887892d10e64f2c49498a50ef65f44191921722d659b48f252c9aa0a24a419189252fa2248405492c9231239b4793892d130e4244aec52c992425f4431185dd25922294af48647281a53ea793c92f082e54144948323124a3e2449097d10c463c9c2ee8f6510be2214a06846d125a4f3c1aa8f072296586c79c909c9ecb2484be885af0c4617747b24fab9f1224845a58fab323e2d7cca48bb1124a5f44ca28ec90bba45fca8280a9125632e4a4c908125fe247c56b88a50e36202c9e197b71dc2)) (q (ReplayFast.packedGroup 2 0x5b64a8296c92db15416a828f8909224bda7c4c63f2a0a02a47c489250c8e64f497b4f898c7e24947c489212fa21774a828eb3113e464c9bf911b1eaa13dca674eb392425f44759892f124a63a40cc89212fa2188c2ee950501522294af4994b2bb224b4742892b0ef66294be889210bba541405481991252) (ReplayFast.packedGroup 0 0x1246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080408008000000880002000000000000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080408008000000880002000000000000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080408008000000880002000000000000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 157, 175, 179, 207, 219, 226, 235, 243] 0x8080408008000000880002000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
