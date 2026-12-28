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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b253ec987039d29ce67082fb19c500ae3958756805300ac49480291242222c53940898112247a53dccb5199129e62ee88a50e1221ca53acd290cae34aa539c02b125200a449087070bba23fc538c8a510f1298e6e88a6294df1b7429c4a6d8a8a1c1c3ed8a6b9402292a533ca5d1bb9298e52e8dda908b298c4954843908a210c49d4a6591be236449d469d8d2e1a4434e8a5112491b2641d892e8b0f161c4de8588845708ac364892c94c70b744c982de94c335c41d58d7294bf37042288dc294bb37543548dd68b07160c48f4a5b8922124c3f787071495293647f87110fad1e363c68a4c8ca323e448945838b0227242c1464f8ca2193c2974a51924e066451e4a4f8bba21e2526c78b0a5d292e2a28a4990161f5a4ebc56d139215aa374c6e9125d17fe490860113ae17fa523c6e10e952906090841902ed27ce3a689f30e9528fe0e88926947b07344934a3b8f0e200c3ee4a398f1e14ba23dc6a908f528de0eb8926946b095c128851e944f098451345c18b82185a519c2f905ea14c2518c74f13de1d4a517c9e1117128b63ad87590a7128ae1ab84409453217c30d4a2784b6147a512c62113aa186a511c92508ca020c0d54a2185860b0428f4a1f924a06d44bd81b0943b0a4c14c8530943737ec7054941928230a250cc941184d285e4a08c24942b25046114a139282308237dc6fb1675284637d8b38941f1bec59b4a0d8df62cd2505c6fb166517162e28b2c941317145954a078b8a2ca2502c5c5164d280e2e28b248b8f171c58749eb8b8e2c324dac5c7161526ce2e38b089363171c58349af8af62bfa4d3c933155126364998aa692fb24cc552497592662a8a4b7c7a1150d259e4568a7692b322b453a4935916a29a248ec8b514cd1cc652c89350e62292a375c935148d1b2e48e86ea8a572474295422984521b2c496494b8f0e200c3e94949857e147a4a3c5bd0c3d251631185af0c0d250e61e86e9187d250660e85a9183d246e58885b7162520b647f886c80b324a4139805904f51e8e4908607136e1812294ca7f1502147628e8922811314a404489248b8f2c0c2c58b048b8b2c8459181238b8a171c4928123125d1cf6588897516251c0659e8b3f028b05142ef89208df72cbc2e98b308deb2bbc576896f158515ee2bd8ae915ad15ee49f857b0de724cc5558931153a246c54688ad14fa20b437d87010e7a1e8c37a86f31c12381c50646f38de6286a37ac6f514511e8e3d18a328e7b1cf452047018e02294237dc6fb14c120b64168a6e8af724cc49887a1115a22d455f8ac1155e2aa454c8a9b15222a2453b8a690af61bfe39886ff1492292c5228a39094e28da2bdca5914aa15ea49fc93312621e845698ad5158624dc55d8aa9153624f65438a7f12b22a0249bcac3155a259c5574935926a28d429f8a36926b1bfc51c457b8af6247a499ca9f0b9a2a82498c7a112362a2a3d0c93112661e8439886ff14b6297452a8a491496291451c84a5146d24ce45a8a6a926322b453c491b923622d44168a6c923722b453d48b594c6172453248ad94e2156c539482d8df61e8452f46fb8e021bec52747018e7a1c0451f473d8f461cf451847a38f4620b47038e05141520b63798a188f471bd451347a18df61cc452646fb8e021bec51e47018e7a1c04517473d8e7a1e847028e0314111e863798a168e7b1bd451247318df61bfc51d46fb8e021bec51647018e021cc47018e01140d1cc63798a148e031bd451146ff8df628ac37f87011bfe37f450147018de6284237fc6f5143d1bee37d86ff1c0237fc50246ff8de6284a37dca210deb246c50e46f3922e283a378c009136a002a357c0091366002a354c0091362002a32cc009135e002a32bc009134e002a2fcc009131a002a2f1c0051296001a2e9c0051292001a2e6c005128e001a2e4c005128a001a2d4c0011286000a2c5c0011282000a2adc001127e000a29fc001127a000a29cc91d123224da298c91b122e24d2297c919123a24ca28fc917123624c2289c8ad0015143638080068a131bfc00345078df6001a280c6f5000d13f6379800689cf1bc400344c98d5e000a263c6a9000513162e980068987173400344c18b92001a25fc5a9000512ee29c8006897314c400344b78a5e001a25ac50d000512ce28480068963141c00344af8a02001a256c4fd000d12a62648002894f131c00144a5898a000a250c0070986001224dc00709820012212c007097e00121fdc007097600121f8c007097200121e7c003096e00021b7c003096a000218ec00309660002125c00309620002124c003095e0002123c003095a0002122c0090952002a11fc009094e002a11ec009094a002a10ac4a10011084e24d80088423092c002420b849200120fec2470009058e122800482c308fc002415f847a001209ac215000104ce109800082630844000412f84160022096c135000904ae0988004825304bc0024127825a0012092c12b0009040e094800481bb049c00240a1824a001204dc1030001025604d800481230254002408f81220012045c08f0009018e045800480bb018c002405980ba0012024c0590009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x318c6d388911b39318e53f8db298c331846d288911b35318653f8db098bf315c6138d2698af29d469a4c5598a6309c6924c5394ea34ca628cc49184e3482624ca751a5d311e6238c5112863122628cc3d18ad311e6148c64988b31146288943188d314661e8c54988b30a46314c43988631444a18c4498a330f46294c439852318260ecc1d18a2250c6214c51987a314260ecc2918bd306e4a08c191a56303260ccc0f1835305e50c8c151a56302a60acc0f18312d1650b8b431a5630225a1cc0f182d2c6650a8b171a56301a58bcc0f182928365028a0f1822281e58c8a06940b17cc5a249b39686283450289b3162d2d0e2f98b42961725d460e88118a52256448e86eb14a916e62dc892284f7204448f42178b5224a413d80591616085a704c5a90e2e1b8c3584e07924e050c5a34b378c462cda59dc5a9167504162c5835b0216041259cc9210c4e2ce2598c53f166138162ad808300c91bc62d4821b06b2085a328c6f10ca125164a289209c072bbc2cb8aec80c7024403182e8939b1f544e687dc872b0e5449746098c12248216cc2d9125523c62d486b09047208c496483f907e24ba41cc839125d20f635488f08e07178c38146af907a24ba24fc6af093d1e6e3cd892a8f2f1e5c4954e018b52085a295c0890a5537fe3cc892a8a1717242854dfd86f624b232bc58b02090b5e16b892a85b70b6c49542dd85ba24aa170c2e112550d4e32b835285bf0b7c4954dfb8ab60192139c273125137d629f802684e309c4494424f8bc6093a6f9c38312590de61bc892c9bdb0dfc4964deb872e24ba1cfc39f125d37761ce892e9bb70e6c497416d82da24820b3c167124105a60b4892082d705ac49041b183622492107c5f9041d06ce0d98924922709ec494427984f224a213ac2751251209e413892c8c0f181c49049118c022482414c829125919de35789108b131bc448941d383a6249a0eac1d5124d16062c0891e8b0b162448f44e38b0a247a251c677124d00f637884a2807700f401d892909c62482608c9b518222bdc6ebcaed15de165c48f4dd5955a1574557416582ca2482135c26504d6147a6e8c92f08da24bc09089fc93eb1f4c4fa87d89b932dc43158b729b8f0d8428f4dc38de2121c2514a4180ba012452049478c46251a52bca250982189c29c4a5594aa295a6e0c8c71b912a0e4638dc68a5314a45414c1d983a2a4a6d5c929006e017413a4da9978a198c5e34163925209cc0b182749b2b18cc0c785391b27178c2984d2b980607e46004d2997a62f545e28bc71772262c5d84cc999221d74649427784ee24a24a6c92904f6253413b4c5b924a06cc610839d01162c1a62cc92b1466313649582a706360b82625c8a5161221b234cc46d184117962f085e50a5d07e634a892703f2249434c891e968f249c0ef81ce967f06840cf851e964b170c30b4a81925a0d741fa837a87330e6449749fd88422c92265c53f099526be2f785e70a5d1df63be87790a5d1c0617b82f3127115ee3eb89fd0fa515de5a38b490df617144b38b1f0b8e2cfc380857b0f4224c44998aff160224dc2bb8561955e2bbc2b08a808aef2a1c54d89af155e2bbc5488577123d26be5548a97154e2af45678ad715c91c063808ab7135e30fe37a8aca967f26bc37a8b3f159e2b9c2bd8b00969317cc5a44b4796ba2d6c5a3873d96961cf45a64b4792ce2c6e58d8a0914222a162f98b4692cf27ac61f8a8515ce259c59f8ad0987f2bf4608ca8515c22b5a542c967159a2b2c49b89351565259e49a8701157124d64be8c110e632a144b3893514aa1cc2542c5291509304660e8a9494ab294c27b8a54981f303c2fc8c10987b312c2f18c4c985331643928c5a984f247c68d88111a3922466148c27125a36544488d92985324a46148c27125a364c4498d94985324846c9840b1b29309e6c984071b29231e4638dc311aa3702463c8c7125930966f586af1bd9308e6f986f11be92cfe3808abd134e307459ec93115311c064c6870112df14a44b74701983a2a5a2f9cb3d0e02249c2f98b3e928730fc4a1892f047630f2610c1ab1249307e51c852f0e2e1f4a60eca8f01122a42327c8b90f1e193a5bbc5390b9a14c259dc23304ca085a59cc4d70c112cde2de861c966b16a412c8b348ebf1d7c3b24b358436085a3b2c7650a712cce44288729663150426884ca8cbb048c044865d03552cbe384888310e50a8e151875d12512cb630d84c1096614e232dc65b1245130630b84c10c352cae152829d0a6106e649281b3035601f429881bf037224e2594c929006e0a9413a4b27978a2f1c337892292930aec4a441b5836a24924edc86f13b621da592c23907292c8e490814307fa059a46ac8d512452c8648f8585096e2c3e2c88538961b24a413d8059125a0e0c1bd8211025614c2585c1610a610fe61f783f912712c2638c871f0a5d2c1e1d383a90a612c1605280a70a3d2c0e1b983710a3d12de48f8585096e160256aca1d04e92b4e3ca892a9557112c1ae8440954b20844964aa39ae2212c6b94407880e2a86446892892f324bc11883a7073e25e41cc4a398f2228e254fc70d0a5d2a766e584711b99297e2a287de918f37046e18a5f118e24aa546c61f137a1872545cb7717151e763ce892a93e71b9c45389f2839f073c49349ef907227bc41e4a7f9b5219646d54a6d8fde) (ReplayFast.packedGroup 6 0x2c445898d9f1236248a6cfc10f1241343649685b91625308e4528d9e9617343458584df184534364908d0d161613846114d0d9252308c01f8b0a985738bc4958e25185624a2685cd0d065a342a739cde9189d39c650689669cdf050c736c41707d539ae2ab84ef1b7939a66e48b4c9ccf24bc11c8417072927f647f89cc8087010c0148df490af27f4497485590ae215429c4d8382f2360a732c3330631398e29789af1cc3155c27784ca9cbf0c7c18c4e5d925a16cc72dc6b9154902ae05580a90fa939662aa85570a5d162647e85889c2b147428d82de8b23164426c8e151387270c2b74e578b26165449d4e558a362b4a471c41907d5194647186509c570ce44528e2a9ca7222c5274e519242223c2da85fe9c9f101c49647fb914a13d43a547f7846a3802196c7f70ff60cb449447f78fee24aa293c91f0a4e160a03bc6230b7a1862033c07700cd393622184409c97118c2204e49924e07cc7114e37925e11b471b4e478c4614e2722c25f04b238c235ac6b511e10a9615282709c6f08ec71b4e439aca35e271fc4031c7d390670f847b889a11ea71fc44f093d38f66608adb99aa33aa49ac9350dea2b6a71dc06d1ab138e6495806d05f221120c0cb7103022dca019c9210a6235640198dee9c371d6c70d49a588da08e417289a505e1265e4978399132e377271bce1f073138d65b8863316e522865cd8ba28ca322843284e338d6e23c20f2c1e503be248444589449c6306540cb851e93db1d3c4f6875094f3222c53c4c2d96e218c45b94c2b985608ac6164e2f985608a46164e1f874a387a716c1e303ba24e2715c27b0e9e38a627a891e9c4f3364677406780ce37ea712cc2b1c1630b2711c14d1479388648884af0c0d228e2f2886e8b13228c2c44e1f874624e22ebc5d70bb614ba70ecba31771386e70b89ed1c3313b445287509c2f13b4452874e93e713d44f9497f924e28f44bf81d29c2b13642c885729c2724b444186c0881f103c1f54e118fea137446bc51b0d0215b2228c8d708a224aa707c58f0a2a15c2360c92d1b361b02706c92d07fa24842da8893104d108e51884229c1708a4113892a9bf31f943f988428d7b1af47044df792520ff401c82729be308ec3d782e49bdf24840b3897302d9379e49081631ab2059a6f1c15302aa25226f0c4d30995377e09f851e9ba702242c049ef93de24ba6e3c74b0e9e13f45964dbd89aa132a6dcc5eb114a21b2211c92f024211b46e887530e9e08ec21183949b6709d44c882789b63174c5194da78a7228b436e87548d8324b441488270d8216cc29c4da5904e141c5524d9d8d7223c26cdc8471b2b212429c4d91924a06cc4b081b49b1f1aec7044d8d86be371a6c5c2191c01360e086816a9b0324a401888d49adf08747004d6d82f205f45194d618236195a6acc17902fa14c246ac929044a1014139473b8e6e1cec552445191aa11444964cf186d6325a66bc6e111e11fc639187d28d8f1b1c3f6832d12551b1e3f88928845308a4363892899a333bc6788a7319aa32dc6604cbd92561f9c569445b925e0e9422d839e992f24bc236811f0729321e6a58d6098a334ec6888c5098db339c67d4c29997a335a612ccbd19a12fde64b8cac96332c646404be198da32025eecc6d190d2e765ce8c0e976b2f2c5ef4b6596ca2ed25cfcb9f17692f365cf8bba96a72d4c5c54adf95be2da25a8cb5116d12ede56f8b6297432d445b14b8996f230a464c4b79963230946414b1996f22c6460e8b8918652de65ee8c6e96332de458c8b8d96c22fda5bccb77169f2d3c5f04b7796ee2d065a08bcc96ef2d9458acb15176d2d965b28af395e62e825b2cb5315e32bc45c64b5395ea282e5058b7895eb2b7c501ca0316c92b7e56285f38be62d4a032c55b014a01ac0cb806492170a943b1876b053a2dda351c631030e3652296c6a30a591b4648586d08edf242c3b7445588e6115249ac93518c92b6e49a89b395ba26cc56d8af4958b24d44d8c9b1158a2b7a623cc41188d30f661e8c469aaf35b46c14d439ade360269acd6d1b0134ce6a18d589a63350c6ab4cf39a0e30d266fccdf19e5328e66e8cf2991b32346514c8f991e328a652cc8f19492f265f58bc89a5f2fb45e44bc397862f5a5eccbc317b12eae5ca8baa8aef15dc5c24d2b8aee2e0a632cadd136124d663189351569318e5588ac8989f37846274c619bbe313a62fcde11bcd31766ef8de692cf259c5b64c1192ce2daa2bbc9670aee2dba506ca0d16a9259e62e8a85142228246088967163931765068b5898ab28345ab4c4f9bc6286a533cdd314cd311e6de8dc0988b36e45414c419b22318a61ecd8f18c530ee6c68c609873362c6304c359a32317a618cd1718a9309e68a8c2f184e348a617ca751a6130a663f8c2597ba31aa60dcc3b188d305e61c8c44982730d46214c0f986230725eecb8912872f746078c2f12863102607cc3d189d2f766148c5c97932ffc60d4bb397fa305a5a2cbf916892e765fa8b1897132d845098b7517e634ac6024b75981e304a5b0cbdd169f2f245a0cbb3162b2e74579cb8915e32dd4505cb61140717cc5a749b195e626ca2f9cadb0be6282c5018b1515e226c22f9c5f316812b6e56d8ac595622b12585ca451615308e5218b0a9437286c6118c251be1308e6118df89437286c6328c251bdd31966118df698c7))) (q (q (ReplayFast.packedGroup 6 0x2a40ef8a7c9e8f07e4714861a94fb249c53e8a3e9e8b1df476c4f438aba28e43e94f41935e185a592c4f516493cfe4528a4e9e7b3ce413d89a393463cee47f8eee8b63248431185b10c0d232e2658de111953ce61578f378ef624aa598c24b16612c9634b8b2497b30da41b58f188a4f247c407852697871e1c40387d29663179459848cb807e24a241ec8cb1079262e5e18bd9178a2f1c5de8bb113162eba79ac92d11862a92799c2af054e27d2798c7e70ef61f7a751c9e51171355625884ad0b09316e62d892e986b30d46734d33986a3a925a2cb4518252c2e5858b7e9a03259c5c04ce79d4634ca63dcea31aa9309e6138ce71a0130466088c2b183631ea63bcc1118ed3c766088c74984f309c69f4c319a0a30c278cc0bb1e39151e2a3891e8abb157448f46878d0e248a757c3fb1e313ab61e78b091d5a3abc4784ee184d6147c6c68ee09cd72494236807d143e0254174413f867209ec794891e820f041c09f45db8bb639aa6c1cd8312413a3e3828e8e9be311bc6f84e0d87ea383276bc78b19ad3a761ac82371add114e228845286db1c5474e42b786da0ada759c25b06d23aca277c4ef1dad3cbe3b18b2b0ed63ac259dc35f0552087459d4ee59dca249a4f3c9e7125538fe0cb80bb057e38126d9c3291c7d0e5e1ac82bb046e2cd2108c92f02c208441cb4d8f9b6624a2339c7791b1d05160cd81450ce628f2367c22b12321b3a796cc5516a13cae153833904720bb2794c7eb0a8a1f62793c7230e4214ba792c8e511713c8e6818c309e4313d430b4f199e3224b278fc04f1be93c7605e851e9e37137426f82729e33366c2d988229d3b13bc74e454189de150278bc1db03c238ba78ac1f912fd392e0cc8e4a9e270d8c1b2851e93bb27744914cf399e63a925a9caf516a63c46545818116bd3c3e1fe8e2f131d3c366758f0b9a7e33fc61349b78ae226dc2b94e478c4e391a784c4c50a713c1e38d880b0fa53c1638d8eee9e073324494499f9922267c6494c5198da314254fc713153d3c065958eff90163bf627a874e891f123c484c909124d160648f880b0b013bee405816d8fd61f7a0b5c92102da25440b5445188a2248a77cc13d0282147a77bc89f1deb26bc43649dd93ba196a779c20b0a613bc65dc8bce9cf3248426e8e788aa7154c76449cb9296272c51d4eef8fba272c3e94e89918a3a22776c92d118620a2775c7850f1214ba15bc2b7043209443fb4e7f925a230c73f4edd82aa0034130802f1db934a6017827297ab2f546948baf17713ba649188c50a32196a773c2ab08ca2aaa772c1d512ca28f2771c787100e27d22c3c587123d3b8611982a91add3b7e3bd84e49dbb147c5828df49db713cc2ed84d109953b663f587d49daf176c5984ed5978a3a4c5e34ed39242077c0b3498f925209dc4c782748b6f24a41fa8ad4821f043c2db89209b57058c6d585309da33a8c6a94ecf931e0b72705c92f08320e524eac92f08323772425c3b5109624ba4cac2eb132a0ba2115ce0b045624a24abc92b05c2255c16d4839925e20fc4ea88389d9b24841fe803902c92b56494825515a9044e49781130cae04ac1cc4ecb925224b41128b0c9d931fbc3ea4ec792520cac6fb4ec58e1a3672761c32b1d7d3b0644f8e538e22394a72dc88b10f116e64968e5b0a5d04fe089813f0cad043e08785b91259190663e8c9b193a33246348be0833719040cd8924831f0a9c05483391cbd061e5b88b73030e063c2984b0f8b1e2c3a75fc929044a0fd41394ebd82ca049c0b349c7923e138c4e385849d771fbc3eb4eb99252087c4894eb789ea138a75ac1130cad3ace15482371b15244649085b5110a24424cec92904e2267413c4eb18ba614e2757ce0b12513ab61158d0d11e133ce6858cf298a334dc6858c50984f342c6134c55923631525cecc2b1739304e6158c12982330ac60b4b0b92363042506c91b14192b7e585891b15bd259e48d896696f3246c6158b0b16f12c66585891b18562c625b2c91b16162d925c4cb0b123630ac5c48cac976f2c2c48d8bb696ef2c2c48d8b7717bd2d4e48d8b0b16a52bd648d8b0b15e92b1648d8b0b158924d648d8b0b12693aae2bb8baa9d53308c61e4c479846311a61dcc2318753a9e6118c389a6734dc6994ea59a6e34c2618cd0b186130d66858d09186934fe69b8d3e9d4734dc6a0422b845208ac4954ea1823e195a0a5c5550f221f4a0a4c1490296147a74fc92703aa25b451b45418a8217bc2654783925614bc3c186b715a53a762a085ef1bc13a6e0a981550a3d3a662f88c4a9d2f34a45cc8ba29d2b21ec440893a9d2719b433585389d2338bc1a989388dd324840ef814302c908ee11d86e89d1f1b8c71949e78f2e279c6ff47838f021e0c2974e8d92560a9c51988449d1732444858c929d131fac72a4e87925200bc6d94e8589ea229c3a54e8383f23a0634b81b09b7324046dc4e3d925632e45398e3c9cff366c4134e7d924e053473dc1f303a939e634089109cef2c2c48d8af51ceb37245454e7191fe22e2717c295052e24e2272c7e70fa9133e27284cf0995389631f8647124a066c6cfc1f3146d34ae5338c4514c639ca686c7050e1614ba320c6411245228e44588a2876f212c1db892e96270ce415382e48aef246c6958b1316be2c447388576962730442bb4b1183022d2a48dcb111a1a) (ReplayFast.packedGroup 6 0x2c145108e049f7304940968d909f6f08944894edb8a9a1c7476d4c51984a31424b0c2ed12c20bba284c4fd0a1220e27dacbc503822f1a7d9c647124e02a4778c13903be3892286c1c517322f1c5d18ef08a03140428688389f63249c24889648b1320342c44fab8e363eaa775c52f1dd623c27d7cdd5123e2b5c7018af4958b2b146eacdd5123d139e2738507107119260cd8649124d3eb627a880f0ead3eae40587569f533c7464446458a3e020c17246438c8619142974ac5958a24d47d3ce0315b13e960878ecc9f4724ac3f3879c8bb71c4c2ed4fa19e320ce47b449f18d9227c43574f9f845608947444f9d89e63e6e2a68de09f3332445958c929f232d147c6cbcf17c53e26154851e88cf119c7c2c8ff114a21b42f78f819eaa248a7bece591e0d3dee7a482e488cf119c48f4f4993420b9a785ce3d1e153a26744892a9e57042c6fe4df185b202441704d2f823e04125a2cbef16892e765f78b9c97672fbc5d94bc997de34ba5c4cbef17912de65f78b7896332fbc58c464f97de2e22233c8ff0f1e202c7c7880b0f1e23fc79d8eb108ce23fc45289d9124224a401f89db111a24bc27a880b06de0f3c74c8db90f1e092c7ca86e10a8a1f7c2b1864f01121612327c80b11fe15143ef87f31df624ac153823b125213d42058921124e229445d864f1627058c13a88d51e0224b475e81e103b6248c4618f87162637c4151874e9be30a9c17282e906761c02446c4f51016102c3c788a51c121b8c742802b04561d5c494829b007e09dc13882531eed119e47f89db114a27646dc836f079e3a64436888d011213d44058921124e1e3c12588ff1df63bbc2a28f8f12561f7c49486c70fe63e5411d86e30dae1b8449782a71176119c01b8df10ca323fc23786509c5722e44f089229be323fc77782a70a8a249c17482e514660c3c18685d3164207e40a2446788162484452864f12521514490816304ea3c0475e81e103b6248c7c08eff1e562c4c14b8466917708ec18582e51be219464918461145d119e23387008c9f0a9c2a284f5101623fc17c8f7b05da0ba4492830b1c5611bc23086970ca223544e385130c9e24b445d8e56911b23fc3c78efb10161e3c47f888d1e771b1c52f488d901623fc6dc89db0f1e22347588f3b1256202c205878f11fe006400f85450fbe3df4031c7ef12523e2437082a718b20be422882df04761b8c0318f87125d3cee7ca84f5101622944ec89210dae3d24371892f098e1b5c49584f51016276c20588a513b224841b783cf1d3216a428e80d30a8a3e3c4948031006e3e4458785d30a6228cc10f8c4d08a214744958927125200e401b85451f32151411d82d512463cec4948f851f170a4c7c64f858a8a24a4489824f1f0a0ed61d383b50b1a24b47c588229e7714c479d4f9998b2174c587858d0aea07e474fc68703363a7a7c8c9270b1a15d40fc8f7f8d2e1a1c7c88e9e9e9324ac15385451f1e24a401b8f931e77174c58785849d63202c3c78f3a911b202c47f878f1dde13d440588ff13b6102c1b783cf1d32229443689d91b721e3c2a287df0fde24a44468929125613d4405878f114a23fc00c801f1efa023e139825306220c2c3a5823b0dc61b84497808f18b211bc2308f7e911b3e5c3f789290a8a13d440586d7111a1fbc494854509ea3e142c0488d82c609d478085d300362c3c2c681f90c1b1a5c306892512522234490892703be3b4c7a48ebd062a36aa446c88d0d0e15d449185151e5e142c7584f978ff61d5c756829b04e13bee2a28efa9f2b13d4205836f114a1d5c75688f10e563e227c9c92b0a6228cc10f82de9f2338c44924f8f8a8a1fbc3ef4f8d853a1d3a7c5c5b3161d3e2649484f5114a1fec3ab82530536244a7c3c46f08c222e2780c53105323c027c2c31703f23e0e34b8e4512493e064908b2b1e5e3af428a858f0d0e077c2ba4f7f88a222e27bec4f50f1e0dbc1158ead1c1208ec370892f05f20a9c7bd89250d2e16027bdc46d00fa0ba2758ceb10a61391649383151c8a28f2446c9291242249c0b38ebd1d3e39146d5440b911a102c494402b9c121b8c0154f79914a26bc43c4f778d8e1c6c47f8a4a9eeb227443b4f739b1a0fd41f54e3b924e07cc51e42dd85c20b7410f8e3a9ee3202c6e34f6f8892127a7b6c927091625927b5c23b046e08cc742892e811f0bbc04782e49ed30c6c15383189ecf28e42c58ee09ecb28c42768da69ec71f5c500ca010fb529b64058a6c9e83248401c86e891430f3c18e84f51e81212e5e98bd51b5222821dbc84b076e14c279bc6c706460cac3ea8f369cfb3a4c4914965924e39f44b28e488c6f2dc431b8b72898313d434884c09ec332443b58c929e132f445cc8b9e9c43388478486069ebf07e4310410f821e248a7aec64d12453d6e092839e9eb324b454083f5025637ca705c92f0242382a5f8c8ff0e462fc27abc7110fce27f27aac64b0c9a14ba680c8ff0e223b7a5f8c5571785102e203840b125a22144904bef97e21a1c5f749679a02259c653c98516cd259e4b38b7e930b2dc45b9898516bd1dfe6548ca7097f0abc3bf892a896b12d425f852e9ea71c4444f888310f13d46496882313d2209a324c649124505fe0bf817b1271276643b89d910d93d3e31f892290af24bc42b8421047226a46f54f4d92520c6c11280589e97192c4914f49924e)) (q (ReplayFast.packedGroup 6 0x248c34090209b7b14bc72c8dbc9b070fdc6c1458189ea1602855c46d05e142a628e806b13cd061e0c38dc91241429e494831b1d7d429625f82a71399297e3f7878714bd428e79c82f512ad42862f28878a13f0bac13d874a9eeb2f0c48f4ec39d8624a2203c40512521c2420383f71ee939be1fe8e6ea13b0fdc73750559876390c82a8d7aa10f2494090869888bf0494050883e867f0cfc22f8dc285770aec8434e579ffe328a46ec8dd1cad426e1f782971299426671783f91225425e22e8e2e9fbf11ac7ef49d5925e04844ea41fd829a12441f5415f83fa057a84ac8851549057e0af8deaa127202c7e1857a9c8724bc6ae8a611c85045e08b89d4899f133c2975091924a118c0908c20a11f0ce418c508d821e1ba2845c01b003200740195089999231a2769ced31241421e1319034a10b1b845bc4e299c52160283bd077189d32f635b8cbc93e7203c4f944eb945a369c2758a30986333ac6184fdd923e1a444058fdca10731dc64450819d8a14ba80ec545203941fe75e8530a0eb41d463050138c8e249a286c50d202541f649a8ba0a0f7327c8185065a0ca330273dc927027239ea83cd04520ce3d845f08ed51f7d149e48f84f50d2e149a82acd45190d3e8e155870105d5271666d8cee8f371f9c7d189c50f3514365d8892520aa143478442dd92560cac16e4edd8022003c76e4bc9979230425c4cb89182141de7fd8c5ea0eb3fec62e4cc79fe6331a818cff319892c2e5858b9092cf259c5c84bb397d22eca808cb7d1fe923be237892f11de11c44924fa184a63e82702ce311c09398e7938e629f9340c44934f478ef64042757cfc9125134a669489289c17382c4974b31848e2cc274ec4251d5d2e7617c846d054e0ce403e823905e12dde0f98f46935b0dbc75645898d361622083c36b020d12d61548e9c895312a425a48ed96ee2e7241fc9ad12590a9601b82a48cbb24bc4f8883f11da1972839c29b12a141c6610808b036541be2a4854d0a5d409e4018f04964f2f145e38b27204d41b67fe8bcc96ef2e645bb4a5f91fe1c444038a5ea02b1fac2a29014a0d71c6c3738b78a0d32b6c6185067993a3fda0b2c92103be04f40b2506598e24142365c23b0d95418e08c8530a0c3202c3fd505f945a3bfa2dfc6970b7d14367fe85e30a1a061a199c3331271358609b8d60908f24bc42386dd107d41565d88bcf1e12415476a41c5978a2f1c76a81c50382364a82ecc7b1ad11d9e6488767192526b66f689ad06f1416e6168e8aa01732446498f61201541664d790578dc63a1282ace351ff9414e5878586933f249c5828b468c833fdc4cf8640a0a3321482248a182fe37ba2dfc5bf1141413e153870105dd41365f38bb2876f35c41db8d729de70174779504b96f63fd2824c40b10e919164a48644a08f0a4c75c504599363fda769c0391da5410e2ae8d00a0832e847fe503f9ffa2e9281ec6911e4140ee7fe8b9ea0732dc45b981870b9a18c25a2cbe3168940de7fe8ba517712d96561891f15ae380c5b241b9924a11940dc495192a224a2233c71b08cd40d61198e0092a3244c4a88278a06735c442a8d72a0631a444efc9df094540be5f09000905702a42ae8f07123d1b0e361882aa05b1c4443c40c381860304139502b978a198c5e350298e3621e235ac6d90d69396e3848e5a8b6324842ee88850b61295e4a3853909d2295a813c6691275409649086230b5e1822811c92f0b7a214c4f850218b6a2772381c8510e05407e2a2891ea02f2d7c80b501d90161f6a80dc7fb09fa2c8280bcbb7202d406627984ca9a5730ec69550179ffa39a45a946318c6218cc29c50159e4e201c3ef5013978a2f3a808c8ff0e363bea807c77b11fe248c48f864b0c9a2c2477d500da01a249a726c4591c9940360ed81eb03a92c6658c90009f3b1c442f78f9c9ecb28b47b249bf8ea226fc3aa500b8ec614e2804c1ed147d401e27988caa00b31147fc4dd59baa27ec3f587732007151440387da9bab1dcc4038f2896a73f3c6ea8b529cef3f3c6ea8e76a0031dfc5fb4fff8efe29ea56fcdd515bd2c666ea8fcf16312d966ea8fcf16c92ede6ea8bb696ef37547e78b7695eb375457a49359baa24d27fecfcf15153aae7e78eaa8aef3f3c2bb8b95972a2eb27fdcdcb14cd3fe66e58a629fef1dfc6584b919f9e2e427facfcf171d3fce3bf8cb29fe328b44f64fef901e13c43a54849925e16f442489f096f3203c3fd41118222195a327cfcf0efe37545bc8bf71fb2193a695cdcb188e34aa42ac3b70b9a21527f6ca331255382e2368e0a9fd716b479a4dc789ea12dc6e34fe990161c6c3eb4fe7812a3f920b2c921007205927f2c27b100e0b9a0b2c921021610140b24fe3897e1dec16f4129825236427f0c91f10163ada7efc34500793f7625b8f709fb724a420282709fb3267c63e4dcb9fae3f544978dcb11de37327ebca9d12493f566e5846f1b993f4e5df8bd49fa315c44dc85748cc7198c0e289249ac3042c6b04fcf8c922e1a74bc92517622ef474b4fcd89c6158c2654fcb88d600f27e4c0370532263a7e3c03715a93f167688d689f871c5c38e852e9f833ef41394d29865634a2540c92d044a2a026efc1471bbd3efe5da8b9c8b6f24a429880350b6d3eee49682251f753ef626f803f1241019604182ad00c936ce0f08db29f77112c6f94e058a3e) (ReplayFast.packedGroup 6 0x41fa320c641208938a67988ee69adf3cc41b384408aab35bc4964525923e15542928e28a273097424483eaa26f08ec3718e0aa26b09b425a4399925e04641d48398938738c4697851e8ae7270c2b951338d0e19e40e95131a0ea124c83b512f894239f2896c8ff1d8144ae196831b1fd144a611d91229d9f403c495402d960a147c135802d1d9d42165849084a24f17bc730c7231cc1446e25f877b2236258280ec14314f929ae535901ca24b2cfc2458e06a2471c6c83044fd8e3613f2889cb5f1b92444a890c84b2099130e26284c30c39447e206841512714476405814a9cef39dc5cf41298252249288dc2f512553f9e492807d1fce06c2816c5e711fe40b27f5cfeb12593dbe3728eea8813078423e84091edd32966528c8f1fb2322275bceb7123d42e637390b8a233202c3718fc30e952c964538b24a22f2b145d051158a1a2d1227ed061114a13f477f511396ce412a4abc92b0e02255a700c25b1c0140a649482611a51374e0cc8e7a89770bbc174827b1ba512e625c84bb0b0d07de0f581f712713c8644e9028915327544bd8399024622a202cc059125122a64548f209d6b095475a51118ac6398a887c68d0d3624ea357c92f113e1aba886c8a51e410cd619a82f312c11e6e153879a82fb24840be8037164537de49480a5160a289c10c8df6a21701f47f651098466362a275c70909d52126424892e84f30a4c13c51078b6a182a424c89f1091439e38d90e6a20b3ed46c98ed485b724ac51982da9fbb13d47ee5103889628aa75ac3f51cd904260848eb4a2031c442a949ef925208944898fb713dd43fe20583f510e904a608a8128860b24a4195803911a90b5e495844d060a0b5a524c70714910446084811089971c8c265429d8eba0a7449450fd96e62dc45e28bc7205619b435144e392520ff412a8eae896f12dc27184b10a710b7616e8166a1f708ac112892d1b36208a87cc3090d8e27f283ccc85208a41e464950f3a05643ca13cc21f04f143de497840d074625ea87ace59153e1f5a789cf130a3e288481ac21b206928ae2308a2a9ca3248426e8e50a1e736a476a89250b923ed4298433f83ee106c19f402f814e00bc76749c78e421c8c7aa449f83c6127a423c92f113a211a295c9c70a5543c640587071f1d43be495831f1d1907f612e81fca1db223c85850eb8822107449c417982f204340b750e9925a16d44428da4a1cf227443650c992521d2c3ab84cb05364322858d0b112593c964f08f24a0f3411483c90e58ec63242871c9271c622592870c55d0ceb19d451b50df88da191286ec92904ba3d3286dc23b0dce2582853c92904ba429a86cc5751fa2435e7de8928a1ab24a41308d80a02f24bc11c8c969cef2b1480b4b539cee2d4c49050d3847227ca7f6c01f00323ce43bd8fed1329430620a8e1e9f8324a412a8fc095573cc455550b58d0e19ec0e74b0b96162dc44b38a0d13072d345a5898316e5125e47f8496a133095484c4135826a43026deca9f1b79426e38490b4a02b1dcc80a4ecf80223b3a827c255213541261fe904893bf277c4934d839b0624827b2c92703324032199c333209d007600e8019030d3d7e011801f030d27ce23682e693df102c43747b1925e11b44bc479b94662582254c4a90b03191c49144a9923e119c133872520c2151423384f5095224bc2368317062a09bc13690cf1c62392412e892906160c4411d858107aa0f7c0a9815702863a6c1ca8645124238fc09187870f4e1b6c28e90a90fde13744db89d70b1e376c7238f5e8b0308ec40584f51c6228f40fc87b10b0117063cd892a8953433c233825d1252099c137826d06160c5418883170e4a27cc48f84f510163a1411d86e321a207e48698e311c92229c27a880b1d0a1b8c86881f90b8223bc23684a9096e3d942de8619098a27ba2e0c80b1ee2170472c84b6a1a71914172858b1cb2374a868ce31147a25fc74d89210ab642ec49149f393e6247a867d01312451ec66e987b105c9384e7078e12a15338fc03290a912564336462892280b30fd402c4fcb9f961c0280bd01720812b56490892907fa00e41958ad504aa3af476382191bbd376e343867d03a534ae6bc8db51a552cb648f85830a422cb24bdc92f073e25ec6ed50cb923e2c3c29c85210b0943267de8274a18f05342488bd911c524464908681122142761aa849104ce42727f8c8a51fe143167188a3c9fdf1c7c7f750c387fa263a860c21d0262085a779c80b0af53b4e11b86f09be324841fe8ed285c337c477982e0829324ac19580351f25013e28f8149009e05da7dbc92907ea3eda85fc92b0552086416f4e4f91fe227438d89d89127224c72750bd924624ac4628e110a363d2c2a685490f05417e44189da933f1c1c82f443d86e20dcc21e899ea0832d7c4908b4b1b9241027adcf5b072942ee2ed864b0a5d16463f78590a173229c7d650b784761b9c17450b591163cfa08bc92f0a622c1c08b4a479006291a7acc92d044a3d62851c77b1256088c8514f319e62248a794c77b1e513f1e49483fd0032006c7e350b392520a4c405857b0fae24ac3638eb8a16316d479a42dd9ada0b726c1c13b1b053cc624590129e573cac4964b0d9be22c3278fc7071e61135601d84d51d853b3e0a48f1e85b724ac76782da90972e8c74b8bbf109542be3888ebaa15b048c2e18c20a043)))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc297460b8a9a3b72250c4a10c1545ee38b917a82f304e40bc44838836120a6aac36f1aa946061aa8eb487e712041f945598ab2249a8b0c2b122c1070e0e1892496a73cb45a942a984a20aa2017c00d005d3cb65628f2ca2ff0d54107c41922e503fe07f820e95bf2b7c825517d9ffe337a7e4c4051f913b5e3ad8ed6a2f7200c3708756a2f30a7c4a65177832a0d6c6b04f519ea224b28bac929044a40a276bc92d1b363b5c5164f338552452278fc11b01b929264058f1f125629247998e3887e70fcc227832f093d45c68b88928967f2cfc870517387ea07f272fc2a70952397a524c6c7063e29228b8ca27060915662f589070ab145be19c82531ed133465d88c7d199a456c81d8c7120f232966428ca519b23342841cc7d210645a28b6c07d05f22652152c2a5125145962469164a13f42dc84f516ba1ae263a890cc73190a19020bcc1df007205e258cd08916310b76495892100720b72011cbc722422f12010c02300423e62805c49b0942402a8b4d07b2112322a4abd0eb089a255a628c92b197229cc628499b925200e41958225060a266c7ed516788320d9c8b3445988b211028b3c13b227145961ab9164841f06ec1074b45a0da2d128adcbb122b544264948253053244228a3d03f228d120e2418fdea2cb0acc2258e4aa2c711346f9516184b2362a8a3cbb11772451c5d942d992560cac03582d8a20b3e448828b44991731c4645515ba07e456a8afc92f08da215a645cc8b1941451e5cc903a9ea30d947954ed78b663d4216cc92b044a112c16c47058e0a3b5a861d0c312512ede5af8cc7176e451a8aed02f1f6a40ac7cc515b97722d127e4c22504f9156649385591f91446e638911aa2b3249450e81c31c5d2aae1558aaa9c2b28cc70a4f89914e0dbc48f84f51aa903761568f8881430374050816884f309e44945157a132375a4c0c927146e26040e94ed78d723b5a8a8c91f15ae380c8a3513987fa44e27cccf991e054536562914ba2262d32884c3232211331e5af8cc6994341ec6508fd919094526017851e9dbb1c8c4654d2992520a4c69441c380fa11740e181b09d0f3a1c1418edc8cf31a1c33c81cea1bf07e43488a3c827f24bc11c841722960d547ee813f160e452448f9151092211b4733812310ae405c59a88a5221a40f40fc90df07a30f441ba82bb1e32453486250dfa2aa45244978239082e0d547ee813f160e452c48f91511e9b12441f581550672405c59d8f4d14be437a8aac92b22a73d1c48f5151a29624bc11c8355027e453e236839914da24a450e8f771e8e3edc495514d82aa010a8a5c72504aa099c494891f229609ec7b1514b925e11b411c841706aa405c133825504d6247c801c08312521c942a287ef200634044954f638a8a1fbc7b150039ef61e1c8015149923e44fe4938559120a17ac7e489229fcb06647144b358bd61774493909d124104fe09f89df123d04fe09f892f06aa124459a8eb512520ce403e9149027e24bc20b8355202e08e47ee849109522cd41f5837505763c647f28eb512521f9c84e8921227e451617e90bd125e11b420b823906aa116c87b8923228a191c53e5149a1a6297c48f4b359fca04fc497877b067244fc2e0c07d082e0d5480b82391bc6055485589a5012238fc28f8b35057624a411585c1124504fe7f2813f1baa247a09fc13f123d451e81f8e691e5904fe7f2807d125e11b41aa8e670246215c47f877b027e02543f585450faa13d443588670c2e1924741413f9fca1dec47f807d125e04fc86949df924e241c2f586910ab2277c491514583c638b40fb83451b8544fe7f2807d003224bc1aa846d04720e645198b9d227e450e4978b9d22831c6c47f89caa27f434c13d891f11fe3ca27f2c91f125e24ac5ce835508da08e41cc8019146601f47f2840911fe3c1289ec48b06ba0faa88bc7ed064627f2540c10f0b6a24b42258a80a09324a4824898ea1af138486b4ac5958a412c8088985222d2d165cc89231f222d1489dcda9176240ea361c5391b361b0a884c0351b1d40c648f8ad71c062eda7eec92f082e25ea093cdf1024e3b32728c6811ca1215e42b892e9d57247c2ac8fdc926b24d48259011130a41f2663d10916ce40448898b4d20f92cc67558b3095bf442456f4ca1994240c2652cca1198d31de63b8ca4991731dc645512f9e3a329288dcf1d19152ece5e88bb2968b2f445a24b0b96162ea22bbcb0b0aed259e4b38ba6a233259c5d4510b92ce15da5a9cb53179942665a98b9e9e5b2d4c5d24ac5958a3cb262acac518a924d649a8f2c9df34264494460b884a182a09ac4911bc6423a099c1330269270e77c89c29aab0f3c88c452b895a0fc4258852b1aa93c4e51a8f12a2071e1c88d410986c2054c0844dd39ba6249a876c7872215411e8238928a06b094481a50e18556440a7f6d0ed1259095e32490e0805f095c01744098f0e3fb2194c3290811413e8278928a2430fec8974fdd9fba247a65ec92b0bb61df465e852e8c17391c2d7860aa1e328e4878501d914a3bfa598c98b16612e260ef901c966344845c44b2f914a2cba38fc71f1661442649a8c54966313c459848578242215a882d02b003a18dc8824d29844225320bcc40502f10aa6154910884233c9c43c415f8422057c13849ab9356363449482251a5141fe49688831e693b9e490821f07fa) (ReplayFast.packedGroup 6 0x438a062c88521410306495915912520cac099803900661e3c3c8871b005a24b447f8647124e461409c892f024211b423383fd0832057c6ac8df1110a3de2019c8ff0c8e249c8bb402d82f60b74016877b118a101c47f8647124e46140f9813303be04e44e3864911723a8c712825711de029482180ab0af6247c49486c7007205e406090711fce046c01940c19252101450e8fdb1b1e088451a8d59021605ba019c233160900b620391850c8e249c019891f026624ac4cd88ff03e6077c09c806500fa00b451b80a710563ce420486151c7211ac22e8327065e0314450402da30a00cc49584070266266c3238927123e01948af871111fe0654877802d149100ce0bd8407026624ac4cd871111fe191c493918503be04e477880a7014a157448f8ee322be20ac3c8878f0c2a00cc6c18ef68067422c79c855d133600cc519822d0446428c8818335089a113c13d8345149a05fc3638def01823f8a30ac78f0f221c4444588a30bca185443c4ef1880e04cc495899b0e2223fc3238927230a07cc0ef8139146e06540cb915f005a20ac524c7910f1e3bda415c17b080e04cc495899b0e2223fc48f90f0805b2cec016440791fe191c493813303be04e4203877b1055101e47f8647124e04cc0ef81391256101c03682f922e2101c47f8ef10aba292448f517192520cac1128fe3105720ac71244078c8e249c8b8892b026623fc203871b22b224a401c8179065608941388b2b203a247a8c3cd7d1a9e460e6b28d2aa2e323fc323892722e21dec8bbc82b1de3191c49381331de145c649591590266191c4939185125e45dc032917108cd45660bd8a6d123d44de8418adf9ffe2b7a0bdcfb3026503fe0bd80fea1df006400f892b00da43bc878c7ef139934ae6a18d2a9cc33e748784adf999a29cc56f42df925601b417c82de92cb0f744b241338e3623fc730813322632484323889d13b20f7431f89250c922592730ce61200b24842784e61924224bc47f81331b7b0d544abc71b200904ce490813309e323fc49688851b7904ce0a789210c8e249c4ab84f1026618fc324892503e63b947308d8b0902121c1f283cd05ba1dec31f8925123e3d5c49486490c8e249c0f98ee5138e43e447f8a2f0c9620ac760cf7d2262389433989ad03ba244c09491589cc324840a7895709e204cc16e86490c8e249c31f892503e63b9447f877b145e192c32689c7113a393c4158869090e0f941e68e251252247c4dfd0f91efa44c433989ad137e04a4489829f16560a8c0e18e2c9b1723fc4e38921113e2762434c89d1d1e179472d413389e223fc490813310d2362c720486989e223fc49088691c833b0449446158f1e1e447b382490c29362e3c8878f0bca24ac3238927005e393c12a863f124a247c26ac0651ece135473048698c8e249c49584f105ba255c47f8a2f11ce24940328133123e05260f988ef029e248401782a906563904718811b022241c450e88ff1c9e09544348fb6826724ac27888ff029e24843238927113a1c6c72791371e721e443c785e510f2396c4428893125245d419590951c72247c061c80b0c7e249403280c3124a07cc09481951c62289c7b58d8a8187460c0618929032a38c451381331b15030e4b283e51d86030c0a45183924e24ac03281f312520cac71c91751c763b0c10b81491c6203444c0513789e2255c48f85578e3623fc405855720ae3d52094c1291f7237b2898c8ff1016155c47389251c9e44dc7aa4e3b944e0f9471d48698e362734405889d1cb61cdc704886889e313c46e8918489e313c449088ff230e247c3d8d1291c1513c616e88ff006a1dec4628ea31249108e40584f1084500d68c2871b11fe053c490909b0c8e249c0f9892b125e24a41959095006a045e03e9086806b24bc23687b1114a276401a8116a10f192431f90869c87353c6be8e43188e30ec7999130a2e736148c1495792ae40264948fef92421ea647f909a8f1b1e343d48fee92af191c49082dd11fe255c7d8c8c50ef63a8c32489251f62461a4abc71b11fe0c8c32389270152053c490892b212a0a9c8c284a9041f083c727849122e60fcc8048e65082210744ab420f925e083c80251878c9a192c8c35009a012249a8c3cb09200940260ee90089c77249c0ca8e3a829f191c493814f029a19343258f27114a20b284ac22b044a24b42da88c321293db63c388ff1e49374e72c8bc295bf328c56f42dd85ba454a218c1651e250b7638d8647124e374c245848f12560aac7b6892103be04e48c3892908620b7420589daa30f191c4938dd3123e123424790af90161fc26e9c647124e3db449081df1ba6461224fc447093d1b0e2da88850d853db63238927230a06647b68e4f215d461631f892496a72d4c7c850afa2a624ac49784610c923b2c4968aab0e3643842479005914a2762765c88511fe36f638d8f3e93eb08ac13e47f18a8a42ba2abc5570fe1185630a8dbc90d317844348e5913e9133e72c84ce95bf33cc8024a41925a112c7654035925200d4520899c926b24d45888adea307355c8c150059c4e4012885cc7d191a422489750059a6a3c8c8028fc520ee35f48855183a00a35f483a910b9d4e3cca613cceb184d350e7688d42a13f442c4c545778aee262a802cdb51d51311e6da8c469e6736d48024e41946a3cca11ec23d1c813dbe4ca909e9dbb)) (q (ReplayFast.packedGroup 6 0x44c496891f02f63d3c4928923124e24ac451831b101624bc1aa83f5114a11b489184fd0e3608ec77e839908a61514451825d07ea24ac18d82250bba1a0478d87a921ba429c74686df21b20a748128b0e88a724841b590dd053a3a321b5c8a30e661c1214ec25d0636089486a8951105601a4595417b925e044c4968a611a8e2b0c62a804f0182446456b891f1c062edc7e9909f17b641345e48b5f084632e44958d5d053a24ac49788a3124e044c496817b08cd0a7667b88ff053a23fc0fe429d924a0edc09f8c77018a361456f417b84a60e5c1fa8355082e12441f581531f41044e23388ff02260dac4914113923e044c2a28cf715ae380c561804f176e3d3c5d88bb918aa030488c8fd3213e2f6c8268bc916be108c4958a73197233346ae8c7d1246442c89184fd114a29b438d8f071fd2202c7658fff18d2447480e878f0fca1fcc4908b4d19463ea44d78f790d96445445080ff10f61bb43778c71149a1a6c3b7852d1e462c9c2958c350eda0a7481c8b6520f23c2c82e817b138a2e6408b43b797622ee4492915b1f22248c00e8e3503890dae7a78925027e35144518255125e247c089854519ee2b5c7018ac3009e2edc5d88bb908da315406091191fa6427c5ed904d17922d7c211892b14e632e46668a6d0e363ddc7838ecb18d243b44908b4d225e0ff488a8fc71ffe42cc6458c71076e328c0c38a4d19e623b4791896508a63c2a089c467114624ac4938f4f124a0b6c452891f09ea124412e892f1d660a9c18d846d0a8a448c27e880b1d961c6c11d8efd1242050c1fe836b1652192421090df061e2f6478c81130f3510865908db109750dae441870485b712444978eb30472105c6788fa083fb247c2a28697114a202c2df85251fc23fa460f8563224d057e7af905a809f23fc02740c582be322a027c467123e249c495892f114607f42a2870312420dac381892115ae2b0c48f8e03169a2bd47a78bb111462e6416d8923125629cc6668cb917b6315449a911916323f4c826909f179206048ad8c771ffe328c49283fd03fa151467b89271aba24bc452880b0e3629b47bb8f07223a31a43c78c71191629347918c35009e31f489184fd1dfe41e411d86cb1e16382c377905d06aa0f842968d45165214ac6a7903301890dae496892306aa29b47bb8f070c7e24943d8804f924a07cc497812108da0ff4759841904aa3abc6e890ed0842411c1b58d590a62013c0cb8fb88e0707f448f892f1d9624b449183550e06247c34b85450e3e202c2928b458c96307a381c92522be1ec2320c62709ae441a0fec927114624bc20c849103fa24bc451892722fe13c20fec92107fa07f47a789250c921c0a019cbc90065114e3208a6d08a52cbe82b90ba89431374340888b0bba128258ccac3158a3ebc8a84a4d999a29cc713457d8afa295a524cac3123e2b5c7019098938b333462849659aba04fc4b248a39146248a4b2d05d1a8a461a451c82f123d15ee561857a905f20bc49448a1a0f6322c010900b2072456a417cf9d08120f3c7aa457b8af6375a284cbb115862b1456b8faf1e5a1422415d13513851c16452902d081113be4968501123e20ac277464f8e0a193a415c92d1186220c1b68e5d1ea91c0e4938bd91c9110864978239084237aa277c70909dd1b7e1538e148c9f26bc59746159f7e43f4476457b968a372487e8b4d16a50cbe1f8832e89df247c40784f51fe2386c197c49b065d115e277852e888b111422b8d6e8a8f333453990688a132ee488a4459888a1162280ce511241139e53989c48933259c84f449792520fd412a82210526244a227c50109ce113a22ac5210b0d114e6348bdc889f24bc36f85090e05101e561840688472b0c818440991fe3982203c91f15ae380c73b4345a2423302197c91f0a72432c29085471e2a160a03bc8a700ed05ee6a8817a85bb24b46a38a611c850b6e561915682f735746ab8d651afe311c83b90551e65057e5368c6882671c6c47f8885149d045e63e8b190c9d03fe6e3891e818b35f48c140c198aa4532019ccb91256442c89b402d805a1dec019402d85ba00b447f8647124e46140f9813303be24ac06280c100fa03fc08b892f02f6057c204846b08ba192473d848107ca0c9c109c92900723c3a0afc2dd005a24b446191850c8e249c0f988ff018a057c060863f00fa24ac09981df027222e43248e2511de30840538f1f22d905ee016892d11fe0cbc16e802d125a230c8c28647124e07cc47f80c5018218fc0bd892b00da007c00c82f900ca04cc0ef802f065642fc8a48e31023639ec83881c311de11ac45c8f3905b6084c229849708aa1262197c92902f10c9e44f892d11063d4c81685ef147219347aa90810d7224b477688c3105e22e213dc7211ea9095e5858e9682fb23fc0bcc71120bd057e47f8647124e46140f9813303be04e4326864b1f66095c7938f74818b24ac016892d118623fc8c28647124e04cc0ef81390182173438d80331e721e443c7806502be2274062846702f23b5c494803906563b3416f810f21f61dac8618a2707ca065473d417980661e3c38d91850c8e19247aa89650846247a0afc0c1230a01f4323892703e6421c49740c1925600b449688ff230a191c493813303be04e438d80330f221e3c8ac892900720cac060889d08ce0ff4062817d1dce379c81483e504b6) (ReplayFast.packedGroup 6 0xcc05088ff064e31a44518467123e448c11d84fd0e3624b43238bdb0a8a0974153880b18fa29cc6668f6906ee1e6c8638fbf0ba60cbc2bd8b0f19aa151c30886130d1a1a6c2c3833f1e420224613888105ca3094477902f0d5e1d9c421411788ce19247244107a01e32e4666892b14e62b0c62a8b990932259c451846715ae247c70180c110962ec470e84071766149c72b8b5f084613d42a2825d054e0c6c4058033114e050c49180a11a8a24941fe88ff0c8e1c6c19984fd22460c9c5ed8eff169a114c11d8c69165218548418117065e29346128cd50a8e34cc613833f1ab63acc23684210c9207e451e83cb061e041c3cd42459a8a403c65c8ccd125629cc5618c551732259c56b891f1c06030442585251cae33cc8268c7d1762249449180a10066228c2848a4921062934791833f1e1a33541978fbf178a2f1c0118fb50cda3a2c122433fa0ba24b46a28aa3230d0cce01982118c9624b4442889f0bba23fc089c64d042102f647f891f0a8a1c6c7838fe91fc244743c791108143119c4918647124e02847678fe5230902864968923118602842da8681110a209c05e84ea818b3d3c49240bd9246145432d86670066247c2a28e0f018a20346fc40a19e9e119c49181130b02247c8a9892b1242248c49289270332119c2968143017a028449088a30a5a119c49391531256249415581431eca0ca40cc825507fa103c22c83eb083624e414483348143249480f892b055611948b6864b11fe119c451825512420ff438d880b09ea3c1c5368a6b14723abc859853f0bde401c7e68531160607e40508a22817b119c4938fe5125a050c80f8f6511460ca40cc8255055611941fe833f067245bc18d80bb017a2c0c20784590c961c041998fa31c5e3a4411d80890b2e19342c387cd0f9e15cc86b827506da4202296c9230c8e119c80f88a30a5a09742bb452da2a624ac491864b1242407c29685778ab2247a1e5c91f125a230c233814311460ff418d8f19216a437c1e58b290841156647f88b71e0d14b638d892508ce249c2458143203e00cc45382ab08ca228c1fe891f063613f48918eff101613d4204823b1652108434e830f05ca1e6c04485d320a514ae585857689d716d401988850bba09e473f424589d60912277c5e716124162264d023089e14e222ac0331146111644e828121fe244a1e5c7ef0066164470943778dba436c17a90f2856700cc42490b90ebe00cc44f82b3161e211c3b088dc86c7247c2c78454868b0d8c1609034865f31f41a242db966e26f44a342b38dce13d44078eb70b0a07e434d868d108619720afc64d11fe192c80a411798fa228c5618117009f057c8174033924600cc233804f0227247c2458558818b248c28a84b90cb5013e2c080c52282119c8aa892f00660d9c7a78925124e066423188a3155624b4089804f0c81044e8aa8033125e119c1b38f4f124a249c1558e4b089206642318aab125a111406288ff123e151445184fd224629b44528ecb0e36202c7f48f07047613243658921223a40743f28e0b135e3de437686ef0286403407f887b0ede14b40fc852b1cd61db4595829f223e3d6a062c9230c8e24bc019846706ce3d3c492915508c6248c15988a30636249c8b28e4b125a1144062804f1242140454083770bba1a0459c891121ae3f04089829913390316497803308ce0d9c7a7892522aa248c48f892705b619341598e4b089245940cc84451146097427780c50b6e229427a880b1242050c1e59167201a0cbc88f871b224627b47b8823b053e07e48b090c303aa160c0ad8ea085b73d3c4928033124e24bc8aa9165125a119c451891f05b616fc320cecb124116fe1b382b3124e392c2248199088a118c0a183cb201a103420a912906650dde115888506ee42c22c1c925123e1924452880f09ea3c6438d8b791dfa1b6c3208583165a02242df464183f21a444bf45bf83e642422dbc5e7210a26ba197c425065d12ee46784ba8af7229448f84f520363bf2122cc6920c908fe1608ed2847b091411f823c892f125c2db44bb91ee12ea22bc48b08ad149e5e4910a8a4b4134598910a89771fcc440867688af0d9c027445397322b0c5a68ac5174624842bd89228797050c89c40338066248a1dbc87b1136084214ec2e11f9100ce3238032822f31f4476915d022d00ce47f8032818b248c325864d1612031213cc6810c8105ee74d91808067248c01940c596f21b840bd4033818a00cc325891f03fb193480a40c5806603148a0417b8c9a115a089c253063609e42da8885125e429c1e58e0d21d2388442a85cd20c6265a062c923018a249448f80330c9a24ac451831b124e13d445281130066193449588a305b605ea089c1fd114a13d418d864f118605ec325811304a6312c49087871ce226bc3d789ad20e645ea0fec92d044a255c490840514be1c6c25482731226192c86b8e63148e0a6c8bd417b914a192c584878d16f21ebc5174113914a22143258b09149d03162938032818324d40604033923e3d1c019404f84aa39ba019c5811aba24bc089892d14c224ac5398ccd19722b0c62a804f0182446456b891f1c062edc7e9909f17b641345e4817b22163ffc6518d47053a33dc6798d3514da31a463e892316be108c49388ff03fa2ec41db80c518e200cc5268d851e463f1416e8f0b20f22e64203429d88ce))) (q (q (ReplayFast.packedGroup 6 0x9ec8c285dd042a24ac59d83f30976089419583f504aa23fc032813f05af3a6c31f912d0c9627bc82791751f8226ac14a8ee11c62449c0888a39092e28bc03682d700fa23bc0fb81b10a4a06ec2438ef8860b24847a08039060a3f240868711143a1fbc8528e388a4f449c2ed8fc0842b119c47f880b1e5212ec199892b042a4612199c92b044a0fd438d88a51dfe3ddc49081651e8200e408684b704c2289c06e806b14da0b7c1528f92842b12ec1fa802d11fe426c8ba82251eee1c6c0328d8d0a4e057e497864b02be0ccc1f4825b042a289a293c4bb07ea00b447f909b22ea01946c68225224608ec7bb871b0a5a3acc2368527021338c428f81eb0b16042408f8ee506660f4c1ca452789760fd4016840791fe426c8ba80651b1a3b2c1f982250e36229477f912304763ddc759846d1c62147c2c58109023e0ccc1ca83d722f2149a0afc8a70c9613d46aa815f1cb23b0c01d84070e3a3d52296c0651d663a6a293c92d2182458c88f4077901613d482b8e850dba01da24fc80b09ea3e2403bce5900ed0cce88e880b09ea127c1998a3120ae10944858e59080e00ec4ce440988121ccc3968fea899f29ac2b4856513ba408484644b791aa3f24383875d1dfd0226326864b011101de5188077096d127e405840320ae175a23ec19906ba3b9474d8f6b04350b062bc850a84370b0410d8e008807202c27a864b114e2cdc7e18d550e96133c53743318662100c23e849e8a4b3b9404d8c2088431c6c2104423976224945af89211696108c83e91048a133b6c8378f4489d70fd48ba830504b6449211fc25b047d12ee48f8499925223fc8574245827e24b448f864b048903fe48f880b114a15747a185ef01fd1156492891f164a202c31e905885b7177444f82da88a7231428c864d1979108e6638b5f12422d2c6e4907d206d0226339808888431574779891e8813052c39790f50f1e2732203d11d0a5e175c80c4363925a230c39b873b1fda3e92199c70710162cba122c8c30b6a176c447864d0b71057e383880b20ae1c1c88e85db0a5d022672c9092806700cc0af89231eda02220afc9230c7e119c122815f05673f9449242459e9e0224019892d048a24940cc88e51246247c2a283330e360224401891f06c616241594245925a228c12284670797115c32043338d0a12ea122c033011241ac48f415f9246247c044811382be24aa050c89f0bba192c44281128113433c48f80a11146455447f85452256248c04489210c7e249438f871b212a00cc23382550c96177489683331472115402cc9ef16760164783827f09223e843cd815306c2065408842159c620442050c08912423d2c76d891f0066229c27a8f5d1aaa14ba044cf4f12460224050846720260f2a050c467011223fc4919013092202843258edb076e28e477781839016247a050d00f12562494050824508ce248c04488ff202612442408487123e228c2a284670286138c112821502d744ac17982f714663be4086818303b605aa122c9230112404c23382450797296c48f43b78e2e0eda122c923201e24ac04480a108ce404c2488244876f3b6c7aa42458066229c48f84f51aaa151447f84671146041e1f2871b2256447475f89af200e3d52050c033014223fc4918327124624b404488ff124a403c495846707ca404c2438491020e091448f410788ce02242488106848b1c6c809864b08ce228c1fe85451e0e447412282818f1e398c140916a842b228c23380c184aa44ac7838fb71e7209fc14089608113248c809900f125603044928089123e119c59d8033114e228c27a821506d71024536858b1f4108562a288ff114644ac2338b3b0b0209546d98143006602f686a8fb71c620a1413f829705360a048068f731f56020c15690db1ef61c0410a8fca81131c6c47f8033114e248c80980c1201e24ac48f85451016448c77f9057076e3c1c88e8a4b1e7213bc05e871b006623fc7bc85130fca1fcc23388a307fa247c2a2912b044a0dac152864709ea202c8098db3028624940fc910f0d5219243258f55201a398c30585631fb6161c14f82a3011224e423590b71d0630840818a32817b192c05e43b7923e1c6c01988a71dfe0dac807892b1016415c2338923214e435c187d1271ea90306807892b12462494060830e848b119c27180330c963b2c38d88ff11460954453814307fa151440584f51eee3c1c12283779e7215042f7860b2192436c7e0904905f20bdc78b8ee6861f119c01980a111fe0c9c271892d0c963b2c38d88a304aa229c0a188c307fa247c2a2880b09ea191c89582450a7e15042f7860b099a43247e0904904761b741158219050a0a0474e8e31161e14e4590900d0b0e17340fc80891dce3f7c7bd81e1212d0916451846704aa00cc08bca391eaa1b8c35e90731f5503060608107924624b448f8033114e13d46aa864717b6202c2a28cf7124a403c49588ff0e360ccc3258f7d1fd2052c5a680bd1e721fcc3f284ef1cc63de41db824503f21a3434d88430ac63a545328d5b0b0e1924236808903623dbc33782fb107903060838181201e32e4666892b14e62b0c62a8b9912ce228c2338ad7123e380c060884b0142248c01988a70c8e2f6c2928e57209a097418d8d45176224941fe88ff0e360ccc1938eff169a31a45948faf0a12292488d8cd11a66045c18790c71ab6) (ReplayFast.packedGroup 6 0x4fa053c13512421a0409989251242029c044871b0bba2294599892d10e6102c49484a90ef601dc1919025007604fe7cf8272814f02244948323124a01dc49080a9031e04fc0538183125a261c33c85b0831f248403b86230bba09144528b770c8e19247724183925e105c0448925005a248403b86230bba060c42f88850c9211b4496910906aa316c48f81231519060e49080770b5e188c2ee87a2826700b44908b4b141a444c5af82571762249403b80230a5617746e48089015224ac65c813314e6247c56b88a50e36202c3fd907d098208ec8a38bdb17322f2488584232076420c7df917d065e139c0c181e514f20f8453e4183811224ac099871b114a31f453982a7063e32e403b85d3124217744948c69212a0b7c7cc902f185230c461a8183011204cc122825d0479060e5998362826b01dc250892080ef18fc0448077124a4554099c4a9031d01de38d863f0c92119c0c18925123e248403b82d907c6202c4928ecb125a00b432588a507d21b7482b85dd093e23fc19d813503f221e4494847d0266156c2fd8e628307060c48f807708060b6401688a507d2248403b85dd1066443454681f911fe04cc2fa8878880723fc3bd8a2e87d33a1448f407785b224ac492892100ee393c49043e392420b6403bc089123e02a4405802d0c963a1411d83e121be01da1f0c065054e0fa41f18e9b1d96155216cc63f12420c3c04489250952248416c8925047a455219dc88b125622948168453133d08f6497846d005a22942ee808901520c7c1538e5f1cca247c19d8ecb224604d4496823b14fa0d541f981dd21ee38dc70f89390e0222a411e81a321bd0d8e6ae892f125a351c530836285b3248416c830e86c73f148b9430f914a177438d882c85b324848c28245053b24a43d44245925e11b40448de307b20fa41f18155005a22942ee80a90646399418c891f026a3b2c19d9123125a08ec76990f708b60e547188e2d0246074c0fc910c826b1764755871d0e2e190a099c02d0c96247c45384f51aaa396404480a922663d7420184b91dd1029e13381348113191c38d81330112029c31f892511fe119c210812f89162e22053c0a7125a12ec09984050072077c097808912560cac22582251ea2091415582d908ce289c1ae8f59053a2c8a122c89f11fe44b44ec832b1bee13aa099c71b048a04cc053892d005a04bc44f84bb11fe24842ee90ff0c9644b40448331149e276443f888904aa0d7469482b9118a1dec31f8925123e06644fe91170fc20c3c35a864d124a09542ee8e630a5e00ec25285f71b1e28a4546829705320a540fc81b98246120c0dc430f925a24947f284650332247c1a2830f03ef003400980a50586019c0418e05132a125c28e81f704561e5c3e387c5221e295a0fbc92d06ba24940cc848b0586393412a8331209e253422f829503ee288a187c19906ba095424583451d363b9489e81f90583295c2e6849702223a1c78942b9925a24ac195909508960aac5864245938e00b409789210c960914326891f056f23943c385dd113e23fc4038bf11786374c4fe8edd0dca1ad43c987b30a4215f2122c089014e24b409788ff124200b444f89d906ba12ec099825511ca177487f912d1256085419590951f7629044f78fc1089e173448f82138536391c52b84c9178626f41604133a30a0224053892d025e24842ee88ff21ce3e2407fc71b0c963f94284892a814f1c6c23391850266248425d8089091623fc5c4855d1e6e3b3c25d8089091604cc4908b89014a03fc053843102863d940cc83fd04aa10f41f5841b00721ba40878329055611641098e2f098504ce097889f026503fe016812f0c96022447f871b1d9624840ef84670916050c22a8199171207540fc80fe825f119c4978089097604bc22b892109e204bc31f813f1249085649582b7091605ec15c82d8825f403c25d892f042a00b4097892d0072230c1fe871b11fe247c88e84fd2246407440584f50812091447f87871e0909161f084cf124904be10a84bb007224ac1958089114a247c0978261096d085625d892b011224842ee8a81042a086e4458e78842b12ec765892d07ea24ac04481c3891645d411f8b3e825f0d9c245891f224608ec10d8b3e8113119c47f8215125a09140978089123d04be47f8215125a00b412280a1097624841fe8f41021e00e40ef8b23028618fc492889f064e230c495830f04aa159476390c30b9a247c03e822b21f6192455284e90c6621945128a8d03f2048c8568ee5038636442358481025e38ba187c24511fe192c48f91230dc60c3c72c85671fd1091623382450ef6271c48f8524848b24ac2a382152282247c2b49185125e12ec12a82390656050c1fe803903be11b42bb871106c609144fe8f41024e43b40878a1d098515de03284bb04aa0ff40ef8ec7045642547a08ad5021e45b403e8f351ef6218c79e4569923e151c25d8215125a230c8a088ff005a13f489188a50e36202c27a911d1dfe10241f091848acb095401c84e31d8e425477344c393ea41fa1f0c3fd125a3b2c7a0810f03be050c09380390476229449588ff00ca3c143c786cb135e1bb436886cf1046130c48590c307c20f5c64b8a268a8f24842788215923e119c10a85418ef6271c292c7eb13f9085625d83f5042a095447f892b06560c1425d892b044a0cac1fa82150a4e)) (q (ReplayFast.packedGroup 6 0x190c3278d0f0ad2347a327ca751a59190e67c864199ca18ce66786159976184e6558611992a181663f86038bfe31aa300cc37188517fe2b289428b8f2ffc2e345c597fa17122dfcbfb0b7d17d65fc85be8bb72fd42b0456596c2284c5ba8bf30aca3012219ca450865175e52184328bab17546d188911b31175653f8dae8ba3315c2b48d268b9f314c2b48d248b9731242b48d208b8f250460c85651819171650c8c150aca302a2dfca17168615946044561942a2c5c2b28c068abf281450780a3140d10ce4ba855f10210e0e461892d119223142b08382871f24b41d48432835724941c78391035516e606c869e80b70bac4cc82ec80ab016c02a80e885d30bbc4ae82e889f713ec07344a9895224b204ec5cd013916de2fc86a68b2720dc497457d8e8a24a22bdc74312510df61be892c87030e04496442b8cb210aa0d7c1af124906b60d689248a53209449644b98c0a24821d8c73f12510eb61d683b11271108649286610971028e4da80a315ee1bd45768aef15f2165c56c8add158e15ec05acaad01b62aba051c5930afa2b6405a8593014615ec5648ab112ea157c2948959123a29543758a43129e291205acac3158e10842bd40a3955a028c55740af816a02bc28f45b18406012c06f447588ea24b22d3c7bf0f8624ea2d2c89f0b2b21d44fb886c8afb15f457045938afa2b8a2afc55f152516264928085040630822c3c74112511616648829b1925160e67087bd19c5159e3f785250faa1c4c2974565980603646004561844a24aa2aaca2d0aaa14e222ac7b90f6a24ea1bdc92d044a112c1bd4201924a021434c40d98d2a249c10040d781c62574074400b8b062d2437d85c50af22c7c2e3856708aa002c3d0893112662bfc5768b01155a24dc2b08a87153603645568aed151e035a06ccaa9152e2a9c55e8acf01b22b9222ac565156e115461f456788aa1bd42b38acf15ce002c580458396ba2d6c39e8b1b0af327ac2c1857d15ce15e42b38ad08b072bf42be8ae115b22bec577897115d915f62bc8acd159624dc2bdc577156515e62bb8565157115de4be87310abe2a522b4cd1d0696346a2b3c565157a269c2af8b3c8acb26344b78a970abf2a3c0438a908abb2bb457785a30b3a14e22aac6bf0e890ef66b883bd1ae5154603e853088131a1420489d68a8f0b9405382ea8a7b180c49041cd924e06540a9849103ea073229dc11f035514de3e087c70a7110ce08684a886ff24b41d4810d06fd074649381fb02720742217c433085e28f2058c0810162039229ac23105fe0b9a299c9050f22157c3e941c7978a071c5e3452b8b4a169c49d45258f1e1c343ea45218a921e443ea45098b26165453243c3878624e2282c1f501d1140e49381f314a113fe6b88d7310a2214c29c44fb92b6038a27cc5dd10e513ae49786e30d9113a6388873e869b2484301834d0c01139e49786dd0a0e20ea206c6250c5224ea1f6c65907da0e8c206842a899f1d544e087528993170c41b44c38caa194c29744c1925e20dc4738085124912f62a4856c89771c1c51d44b9924a279432f44b785be14e2255c921125217fc2d585af0a5e14e438686b30e7d12a61bf8993070106f65e281bd178d11d636288c110410e7623a892a87370e6c4cc839c892b124424a84a191161774452870910e1075e49381fb03ad127e35b873e893b14e451686db0ea504ae496837b070604ac1d3853083a3075c4c481d0892f0bdc22e82e888fb249c245819f02a6073223cc7fd100a24ea233c7b708cd11de16282c70a3d11d61f4879908cf1eec29c445f81d603b429843e992561e541f4879888b70ad4158851e88af1dcc3ec445580162bfa229c9190d9910f63ea89f90fb110c649788e50dce20da214c08508470d1c06f405381be014c07240db8aa202e449340d981b22b62005c00b15d22b64210800b126224cc57480db15322aa455d800b12661e8457480db15d62b3c5688ac3156e2a9c49e8a9688432ab44b58aae81b72b64547895f1521002e49f86f3126624c43d088ad116a2afc5608aad155e2aa454c8a9b151e2a2453b8a690dfe296452980da8013002c48a80088813243c00544039156002a003c6fd000d0fa637c800687c71bdc00340038d5a000a1f0c6ab00050d8e352800a86a31754003434f8ba2001a1a6c5cf000d0cee2e58006863f14f400342df8a76001a16dc537000d0b6629a800684af14cc003424d8a0a001a122c503000d090e27f8006848313ec003423d89f2001a002c007097a0012106c0090956002a104c49d0011081e23c800883f311dc00441e588ea00220c7c4290011060e1a88008827f0d3c0044135869a0022099c24d000904061218004814f09040024099841a002204bc2090011024e103800880030404000408d81320012044c097000901de049800480c30234002405f80c2001202dc05f0009015e02d800480ab015c002405380aa0012019c053000900960128000802f000400b8002802b000400a8002805b248c809802d0066404a016c089005a1244233402d8c7e0224054802d124a191c5c48466805b18fc016892100ee029c16d891e814f248403b84a1125e24940538199124201dc31185dd011202a44528b77226616c4496916512561dec25480771242177404480a9033224a431188a516ee44cc812803b128a102c2d8892d0646) (ReplayFast.packedGroup 6 0x1f3635686411e211f2e3f587d88f8b03944aa80e88f8733ac2b4cd3f19fe15a236fc6df12491f065778aed01ed1efe4f184a28f7b298427f892e8f6f0a2c63e47b199220a8c64947af9926324414f8f028f4731b42e547a1924e128c06c89e303611e6e02880e08dfb200c37e4799925e0ea408c8996875b07d407240b9955a02e455741c78e4223c20dec1c7037a24e2077c0ef01e20eb422f4797819203340b1845e8f2b0d2c40580528f271dec76c46a7924a11b429d43c38d4e3f5a0c6cd711ae60ef41e141898312063449c478d810237ea3b8c08513291dbe28b85388ed3037c4b180e08ecf08ec1744765845a14c23b0c2230a611d7e08d8c208ebb02141754753808e13ea2e4c5c905fe14c2299c6e511e106ce2998c1e835f24940d9895b035d1a3e2a78ec8870b0364347838512491d1638688f0870b021461040e3821a0ea41c2406181c6018406f46ef8e8a014c2bec5470a61001e2be86ef000d1bce49486c5110615f43798007800e14e23a2c0eb00f603923a1c927092202a437a4741868e1cfe04282e48e7b1c1c75d473b81de03c449c45b39aba34d47548a670b6635a46be8ea7188a298c4818e728e6f1b1c1a583070fb91cce49588c5045116ce61185b28c27342c69b84331856246c309469f9a161a7a2e5cd371a16172a329cc230ca5184648d8d371a1610cc61586111acd15a668585688cbf246c32f464f9856193a367c91b08661b3c5f2469998561a622bcc91b0af1157e48d855e8be710cc48d85f28147246c0514565923630ac21985648ac310cc48d8c2b0ac11b3648d84330d99180e2198c2b1236180a2ffc433123630ac2ff8cac8c6710cc48d86328da3246c21986d08d9710cc48d86cf17bd190648d84330c811ab648d84330d591a9648d84330d4915de48d84330aed16fe69b8c2b1846342c2df4667923610cc3658bba8cbb002c5d545d18016199a2e7cc230cb9121668585ce88d3342c68485d0882b1fe433b434388d210541a18205090a00f2398c23705c91cbe1a380e501c60204026851e8e2f248430489d10a790c0606c8e8085fb0bf418089388db3249c0fa809f03a51986219891b0d5a39d22ebc92703be050c51b44e584ea38ba270c8030fbd137e38984e48017246c33084df16be2c4436c800a89bf15e4005443389c210cc26f85d689c3248438b843309c2175a38bc9290bae00fc21946d98abe028a0e8c927013e074217ac23105ea0ba2359c6b30db223c2114c92b04523952382c6e710810f8e33f8574843b08743fb43b18b0e0f8c1d844b1806237d2122c4b1048a15aa37dcb0707351bd649381df028628fa2aac929145a1552353cdcd1faa239c49746239242188c2d78945137618222bbc5770dea1a9a37ccc71190918d65b8863516e50c0e670830319c516ee6a78d648a6f021406f44b98df612e2210c42112490c7e670853719c50b6618f82d91bfd0b6e3ce82db15a510862dd8420874724bc0d68ddd074a2c1c1d181bb127109a613482630a3d16ce4978d5d14c234d46b48d7d0df111d649688830b6611d22aac5390aaa1afc4dd857a8e0707ec06f4701924e07ec71146ff83ea294237ec6db0ea91bee4e7853c8df330f461c8a67188a31745318c6083a3249c0ef81d08827104c49746f792521d6c70b44138746104c6ee44db954a0d3c41444b389b6161c259853c8de724a444186c50ddf0ec4122857c8ddb24ac36288d315a507ae49484dd111e0ec20eec92703ba07ac0e946eb924a11b409085888dd302dc337c1f501bd19a6334866b0cda1ba2334c6690cda19bc335876512751ba63b485388dbf06bc4bb81b08dbb21f443b46d586b60d6428f45558aaa24a235ec6b71c111aa64738924844f24ac4948227112a114c35488968cab02dc19e83188bb709b4137851e8b7f2e7c33c8bd1176a171c5f185bf0c9e1a645de85db18e62f846468bd317ba32745fb8a7b17ce32c466185c5182e31d46448c9f1966331466f8cdb0d3e33bc6988d031a6a173c61e8d4114ce354c62f8d69189e35f45318c391889194e6ba85d48c03352c6b345cb9a7634442e545618ac232022edc5db0c01193e2ed8c0e8c872f2c5f246418d7a2e2a2f9c5f316d118ce2f98b628c2b184c6bb86551abd184e30886551ac5184630986110c9e34f2309c6531a99184630885cb0c86344a308c6050c8233f2302c6030c6633a2301c6030c2a334a301c6030c2632fa301c5ff0c2232ba2ffc5650c0a32622b2c5610c06320a2b0c5ff0ac230742b28c328bff17fc63745618da215845c646d1969e1b3e5a086cd962a1b2e57986bd15e11ac62d486e30eaa1cac35846bd94161ab650185f38d4a17ca013c00f001a14fc0268a35004d1aae40987ca8d53204c36a46a190261dc2239c90d10b5109e48686a08327109c0c9407188e601c22bbc57718c91a9e2bb89b28d4b15dc4d8465d9882197234fcd070ba11a7666e8cf48d3732d46654699983631e22e3cbeb0b8d1a565f685c68cf32f045eb4667972e2eb2005c00b170919860058b828aef318c2bb8ab48147028c5b6457981462daa005c0a300162dba2afc55f16a9028e3308a85142228240518579163919862af8b588cbf157c5ab465d9b7e370232ccdbb150517566c485d48cab3524329c64f1a71174668c85d08b9f345c2e745699a2a30bc2b48d228c9f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c44bf830d010a1ba20b1c4f7050e1d2a012c927016e1e3c47f833d004a23140cd863f1172249423881f5010a0eb445a8053028a06c4189857c804b0cf4263822b1252102c49089270f1e16a447f892b0636058c3068087004a3a8c228881f189a0b8c2e28c59006e17fc138402592520c6c19e8927016e24940fa80851c8a09a43748273116a0094718460d92520c6c153833d124e02dc3c788ff01a628bc492847103ea021472286e900a60bac1398a33004a216c45a4163854e1e3c47f860d0f1e058a306c0d3145e249423888948afb02242be45ff809217d602f88208b8b24b408683a906f1071e493878f11fe071c704823b0dc224bc4918163810e02dc31f892503ea02140b18144805736e447f836f079e3a6401585bf924e02dc24686ff018900ae3f7878f005624ac35b80438086248a031c4f7009a1d42021c92b0a36018a015c8ff13b636e4452803f10da1fbc015878f0b7e23fc4ed8db9114a21b401f87ef0056249c3c7822b098e1cac715846f00861144751819b124a17142e3c925010a22d22e2c1f5016e1e3c2e240439b7223fc45289d9124e00fc49089db0816220c43687ef0056248c49680b70f1e171c6dc88ff114a2764493803f1242276c205888310da0dbc1e78e990fde00ac491892d135237f40859185075202dc3c785a903ea09a44018757099e13dc1a086e900c202040218b068b8f0de4086918503ea171613488030eae133c27b84288b7f071c3708923054e08ec0438895230916365f785f48aeb2fbc327456597de17122b1cbef0d2915865f785c689832fbc2b2442197de15821dacbef0bfd09d65f785be84d30cf4153808500b6014c51940438a3e09a4021421f925a112c1ab8df28057249c3c788a511fe24bc0158e090dc63a3c1a588030fa21cac49582af01a6249404286e909ee1d44145874108e2119471540d3925e239c424402b8f1e229449786e30d6200ac1a084f70c1e13042c986e90d51023e04088d4810f27847c34063843e24aa01fc8ff0f1e202c7c7880b0f1e23fc79d8eb100c623fc45289d9124224a401f89db111a24bc27a880b06de0f3c74c8db90f1e3e5437085450fbe158c04780870b1a0214069408f901623fc77d892b054e08ec49484f50816248449388a51176023c589421f918a2b4a069c6971249018e47f89db01a6018a0b1c30d06260b92069c08710161e3c47f8efb1dde151449587df0d8e3e5411d86e30dc224bc32888ff1dde0a9c440408f854e0be4176833c80c723fc3c78efb10161e3c47f8f3b101623fc6dc89db0f1e023c75880d31256202c205878f11fe006400f85450fbe237403140d39f2a1b8427a880b114a2764490823b0dc61b5c49781630dc624bc26386d7125613d440589db081622944ec892106de0f3c74c85a90a3a034c2a28f8f125200c401b8275161e174c2988a33043e3134228851d1256249c4948039006e1514210854504760a9c16a89230aea24a47c585451252244c12788ed076915d629885d3161e16343b386971219108662c85d3161e16342ba80d91d3d09d6493858d0aea03647bf416392560a9c2a28f8f125200dc7c985d3161e163434b890f1249023e40588ff0f1e3bbc27a880b11fe276c205836f079e3a64452886d13b236e43c785450fbe1fbc4948163125224ac27a880b0f1e229447f8019003e237404741639f2e1fbc494854509ea202c36b81630fde24a42a284f51016249c18a8317124623b42c68b0f084207d40a2416382c609d478085d300362c3c2c680d90c19243e2368894921b11b449247578eae1cac47849038d4e065449248d5925a147c08588d491db0c5c06c8f8291bb1e3c1b78ead04761b8417c82a7067a01ec17648d5925a1b5458384a8919f02141d648c9914a3bd21d0c1210741201e3fa84dd0ad90abe15382af08791c0e02887028e3b13b4403461f8b7a18b430f46098e3a13cc3a543ff87fe2a82303c6091376181a310c0d90c411dbe3b7892a916b24940fa81b102063082456c9b70ad6036c34381d28edf1dbc1ce48ab83ea3082454c92500f207d428288a3811206c2450c0790f89226e0fa897e912f23fc38d8a3a912b0214440c33d05c912162cc859f09fd028e2428ca701462dfa2a5c54b1bc121f651982ec8fb327ec3ec487b867a014a438cb4d105624845bd8b7d03022d7c5d0486592561fb46ff46ff8dfe249a42fc6b70efa23c242dc5a91c62461242acf390696268a424c92f0b86227c2c943b185be15aa0f5c9290d7207aa12bc2570761211e49381cf12d2075241ec553147920ee391886e84af15bc12b856c8db3066436c4837924e05346cf43a387462492272c92907f21392234c46919cd20ce2348ea48beb17d460945798af22dfa242c0a317010ac6682848484c7092c12387231ded087613182b104391de63878e328d7b1de435e482d8f1e3b12229c22b08a501be28e891700dd20ae32f8b50904b01e4072482383ea06c23fec7fd12492086073896901c11e6e0fd879a831f063c49c41e183c224e22bdc4d90af5204e36288d30f3d2046681848488af02dc22b480f8c7614ba22bc0db08ad0ec61d88538836b24940f9811b0369201e313861c8ffb07d450f47fb91a219da3fcc341063102ee05d8dfa88af1fac22b47e5815a02cc28f47d381ca254c073469f8d3e3a923e7caa3125d) (ReplayFast.packedGroup 6 0x1a4c2a789230d26036c1ec83d30b790936126856a8b7b249c31f892503ea192451e45838b9616f466685830f451a5646c88b88d273d2c49183d907a61924323864d0c7e249c492867111fe3c9c3c9467183ea02dc51e42ff85fe2492333c8ff0f250d3649084dd11160d32331c927016e1c02330c0b70dfd1976490862709ae14f232bc54f0dfd190e5af86428487090c2b8420b82c2082a321c5b90c85194635d8cd688e7146c239464f8cc614c2321cffd1cd21812229c77308a517266708ce30606172418f420b84160b9a320c6c515a511c62388463117118ce19e8536896f0fa425b46198b9a14e2309c67f12750b661f482d90a7107b6325864d0f0501060f68926805300a4020442188424002120c2410ad51846426884f1275183e2a684d30ad907b60ed81ed03a9063e3b988030fb504fe1398277027e063a223c443088e24e2302cfcf016a1f322e5c77f016a3f3c5f785cb185610cc48d860519f518367e780b50cc1180e7e780b50efe2fbc30945d58efe3f3c05a8bef1846246c69b8d0b185610cc30a85d48bff1dfc7e780b517de18422f9c0b51f9e1b3a2e8c77f0d35171605a85f2884302d47e784208b7f02d47e786cc8b7b1dfc7e780b517de180a2dcc0b50c6516ce05a8fcf0da115f605a8fcf0d9515de05a8fcf0c81154e05a86ac898f02d42bb44c59f9e02d433344c19f9e1972005cfcf00162e5225dc5eb110624043848a7088e71fd437644538e36114a020c0411be911be1228e1886a324bc2de835113e1009e0188026869f01e407041f18216195a079c1f101e6209219dc92f0b7a0cec364834f0cb5114e3f589070a9e138219dc33b06a21b220f2cdfd03ca37b21dacfcf0efe02d42608bf71fb20ed2228c6430b1910fe49587730fd637fa1c2c927070a0bfc2514431924e07d43f281d2884f2ed42ba4403924e07d43f2897e878730943d1438d924e07d405b897e83b307d40a181df013e122c0ec416983ea027c2eb410d821a05a21c5c3f907d50e0e232858884d309a405a4379974a2ee478442ff810a22aa164c693127509d63c2874484e31c3c38a852e84d31a942bb8fa6849f21d44fd8872844f1a1c338884680af015c02f8276806701240198276825724b429882230255073e236873e83371d84519819b0a61071e11c846d0e81066e583824e81a7043c4ee40b9810a3dea047c553016d021e2c68f8c807f32447978c92804b10fc21d81ce80133e1445288ff079e0dbc3c789db1b72276474c8ca9124e2f6c4908b4d0abe028c205803f15b202e42bb8871172617440128cf70012332444180d3010e023c06281f5010a11b43f787dd0a4a0d2c06d805301be248c5cc8ba7131615840cd8b87038e2e3c6338ba30d322efc5ea8be70aca3c7464782270ef21adc462851b04763a243cf82fb05cd089e23683c3199a24b45308d471b0a24ac65c8a7314f6328c34f82011912327c6598cc519b233bc4088ed10b6636d41ab82ab028b0e3c0a24201810a31f43db87411e91023e37084bb0e6a23c2043c88308161e3c2d488a511fe38243718e8f0e6a1cac49587dd0a4a225c1a580db1246021c8c281f5010a037c27b808f0ea2268414582e6811f13dc3a88239009a011c100807b011d0806172820107160e3a100c05310f9034e493878f0b52229447f892f01a638243718e8f124a1cd4395892b03ea1f7429288970696036c042805301be13dc03187511c620a2c4918269116a28cc1734009818a0214100892f0dc61e3c70480d311fe276c6dc88a513b200940628923124e07d420585a90012036c3f2843d032a1fac3f98227024630842388465145d089e27386c90806205411340098f1e36e41b788ff079e3a64062820101a6249c0fa892304d2066c45a803f1b72249c06281f5004a1e3c47f8eef0696037c27b83ad0f2a1ffc100892f06de276c45289d9079e3a64491892101a609a41c18a2f11b2237c4728db51c1208ac5d886e31ab62d342af80a301722b642bb887117262e645d38a9d19ee17442058bdb195236145c38a37184206c45c7812302e602245d184e70d922d7c2988bb9080620545d0892d078a00243f5851b04ea151c166854705920b3c173837902c2056c1384275996e0e3449683c51ae2351c27b8c6905fe09d435586a105fe1f2417383f102c208b4218427599c20b9c42e81610f6e21646488c2d00462a2c13a438d918a37fa004c8150806089c22980090da6109c23985b9071a2162218c76d0ea10e3626286188707249c0fa88ff14a2066421d88b5184206c409184311dde0d2c3ca857d07590b8e044853084d311c4517843914a1080647f80c512461e3c042820108de118c517420191fe276c6dc8927007e009406289290336071e49381c7124607d4205878f11fe3bbc4e5834b0f2a0eb4100811904d23d3c50f80890a6208c42a3853505ce268449587eb05c5080649381f51e9e0802171c51b1bfd09a6462892b14660b9c1c683870705071e49181f50b521f940ca811f0c7e08020b1ce3d0ad1051651982f505d601ec29840d3925e1b8c069402b8b862102012c03f11fe276c45289d91b720dbc1e78e9910da00ac0128db906de23fc1e78e990b7d00960e384c7124216a44918025230a249c05b81f502c60c240a241639252249c05b81f51c8a200c115840b114a09cc489803102c6)) (q (ReplayFast.packedGroup 6 0x1efc49343178f023a3a188c8bf08290c2e125870c84df21c43c14171824605c430e426d810621ec6fd41e991321b720e6c9271c6239220bfc46b08ba05fa0abc581001209bc13690cf1c620974494826706160c5418883170e4a22b449781cd0012099c39290610a8a002427a88ad125e11b418b831504de09b48678e311c920974494830b0476079c1ea83df02a6055c0a18e9b072a19144908e3f02461e1c3d386db0a3a42a43f784dd136e275c2c78ddb1c8e18820e6c1cd010a07d42ed81e7071a10c41d6875f0a3a0f541ef815712421a1c06380770fde13742b5856d0b3a1f440f48921125e1d645168e470ba61c5c298892d046224020f4c4cf0b0e08ec44781e912f52406583897a915b433c004825d1252099c137826d062a0c5c39288ad10163a1437190d103e922b60048267114e0c5c18a826f04da433c7188e4904ba24a418583110e4a073404281f50bb6079c1c684310dd20eb428e815712421a1c27b80c7166e1fbc26e88ad0ada16742d187d11b4d21ee16a82ea8ccb08c408c845e8b6f19942db475f810a21ea321c64320811a2649281f30ebd19de344867680c30d0403048f39242179444585ab1cf123b649683551c3e12a20f4cb071259079e0fa90c480e3079c03881e88de30d1c0704235846a1bc23c4c789204d005e00b801114421194172451986960cf43eb40a7816e0cf415e892503ea225428c808500a6029c46ec8b50a61234602281768bdb050c2f68926919b1a04812416182c23ae2078c0f1066e0392117c92f045e14c2460c92f114e164a329cc870ca522ee1a5880305d5080e6768568836f048410181b6915714bc51c8e08822b045409d48a192561dec7444897925a0fdc79544e984761b847bd424f92521b14494888309d101ee2f8889f049d007e00f801900f628cc175488d8a361fac2b844c590061c6c373874a813b0be403d80eb0139018628f80af009a018202bc2690cbe2d9c8258ba5098a015c4914369925e08dc1b48e0a839f08dc0e745178fea145a2bdc75b0af519a62df86688afb2ec42be46118c2235c23cecc670f39069e3718d9c834b069c0d280de824b04b409281ac8a8f239c4778925010a151a443c6490c8e2d1a440c2eb06961d2a086c921146635b4086487d924e07d4718897e90eb280439e422f960e08bc1cf48078fea13742b545118a22201a439cb0f136d21760408c20827704ec6ac8176896712cc494442b9c8e14f21a7c34f10b90eee1dd842a8d43014410186a090e320ac6e4904a90bf03ac45046a1868e1a82317cb99174618bc491482581d620921dfcbcf0ac903e65778aed01f21f041df86aa8fb33c743ec485d81f214c2427c269109d174664f85d090b3109c6d48922909f20ac825484d8d0e077c28d860e8deb027c37a479f924e0684056897e8f3b31f4664902e863f0fc418f421f8756087a3b5c5cb00110ba651982e88d4b1a9429c475d88ca288422046cf945a1d7228cc2bd0a311aae3558aee8cd31144334858c8a9713cc2a5469384761b9c44a4519867a1b3a16dc5190d25001e16d80070f39176e13686cd0bb51d7627687508a572bbc2958aec8a2f145c3dd879e8d9f11943ae45ad8b5a2a920cec92508ca0674367462f979a015a169c4ed0ed627b2166c2cd05a60baa316c62d0c5e24ea424c4f70c3920862638ba08fb3322483d47d380fe37ea173d04520ce3d845f08ed5084d04ce099822d05cd1de637081408edf02143e9418b96e2062c5b9476d9d26196a3a9c42507e21dba351c6a316e118c65b8863116e51c3638683cf10bd158e2b18c108ac3158460846998ac61a62389c5610d3117467f985d08af315e45c840a381462e422b2cbe90ac90e161c2892483db27840f6408f8e0e023a320c641125516f632385bc8ca31dd4328465781b6195a1c1c383124907660cc81d88db31b6449341e78d0e079a239c4731255089e32482268d531c4c7cd421d86b208721cdc39b125d05063c0877881a7034c41f40278282009a2bac7d90ae91a2e07687528c3f1a2c30f46118c2235ca2bec57d0ae90efe1e083bf0a6117ce3548d70869f03dc1a74379979e114202bc76d06f100ce019805709f516362f9858c903f2e7c81c8ffc901f249c0fa819912fd1f665cc857c8f9b1f9c38887dc8f93249c246819907191e963d2843e8f6f24bc47586e510911e363ec87da85632b6c158478390e23fd23b6c669179d1a160f68922882b23cc443868508291da657780f915d91c8e1a386d08e431c8c390880e8ec724b46f9897306f9009e05980268ec31f843ff87dc8d572bb407dc0fb0d5519a66d48bb08c9f2f143348bc683832f145e381c10c9d1d5e1e28df28e8b15d45da81c48e831c6c4364243848615b239fc23b1ef51cd63f387110fa91cc62e985308e2b26bc2ca41ef83de28da37ecbe70ac91bb6230851f14421cc209ec13d1a5d1b4616186d08d471a8c5b946d7840610a2369c0db1a011b4604082e48d9f046c2c446a98d5235ca366c0af0f190bbe51982ee8cb319647fc46cb97c200fc80046c999363fdc660464191821902358c2330fc9154666a87c285df0bbc175822d0aa11ab65f1858c8d5703f449c45b1810a16c2004c71b001116ce2d985748d530f141e385308d4b1d8c37e46a1810a1da234dc8d1119a24ea34bc6b70a651a4e3dd89e68b97) (ReplayFast.packedGroup 6 0x48c42b88ff0ef61c8c04a87eb0a8a1f5427a886b10ce185c32483008e4701f44978722873301f400c892f06aa11b411c83991466450c391d0d3068d1c5e03e892f08da08e44958b9d068e3dec8a0462b81da18aa387cea30c921baa134c269209640444c2858c8e172e6449180870d2244ea37ad04b1622131a36bc8010fc61f7a367c46104721c8a2d3c5a71c8d161e33c8e968693163481d403d869200f2211c05108450b161628e9b0cc10e0649484dd0fde161a09dc41902750df61c0899106f91afe3bd87cc836724142a781b2898f131c8259011130a2082356c6ef16ce40448898b4d104113064908b4b1b92213a1cdc4c10735007e472801e8b8b1bbc2e2456597a21592348cbd10d5910ae2158ba68cfb10ac5d4400b8856002a051c0a3174d19e60518ba88cef028c00545978b2e2f3232fc597173d190e2cb8ba484d309a4415453b84d2197a263c4c710550e561ca8920801b003429d43af86aa0eba007c25f001d187e7e186428aef0f3c30f405780ae15da176c78705d9181649280850ff9176624886ce87670ecc494454783fe151a2b6c6490c0913e61fa84f887e31bd4493413787e215b2082c137020916fe059826102aa00a22b0c2bf0d99152e44488f70fe619da11ac70f04690c7618e854a85b71c2c16d44e18e0e13820ebd01303ad0e6e4c5856083af23fc1cd81d718d2229472945618e2e15822a1c5dd0947222c47f871110dd0e6e5a6855f0146191c5ed839b0946191c0eb8c690f0607d449080090e861afa1cdc39b0ac21bf436b86788947191c5ed8b4d0abe028c2df8ba90ac21bf45cc884a81770d1c05d41d783ae2d342af80a30ea5075e3a980a30cbe131c56c84a30ea6028c04f855f1696077c2158b5f1246191c32481d68947249c33e85d90d22150c48384a28ea7002c5cc8ba713161c4c5ed85808ddf131c32f46d7924a2ebc6d484b28d1703ac03680d48cf32e645d345bf80162ea44c5439b975e24940058679131636a45cd8ba6823b447c1cd4105823a04122bec5bf0af9181e3ce89288443181c490420b9252088410582768483229c38e423d847a09022bec8590af9180e3e087691b2615722aac92d113a15522ffc5ff0c0635ea329ca330ecd155642085930a7b0eac6f944fb8b4616742aa41f19bbe07c215ac0510dad065e04585308177249404281f50b8e1bba03ac6530cb101a60348075056a065c05d44db813e07d442f44ad813e1a2a1ffc53d021e0ffc6fe41a7895a1d2a003c4db000d017e383878f034d0126024805f09f51d0606d854f14791cee82290671fb22f82398c199219d1ca649587770e651b3600a80130d9900fe5778aed0f82167401f4727867a039229dce310fa5081649284630a7500f6102803c8e3323bc474885c897f24ac8668dfe83af04e40eb42ed897e1dec17682f912551c5e42586fc86ff24b41aa837e8a431fbc29045d38ba62e7a386c4650e19022e492807d011606c2386c2ab05dd14a647785288beb17d414846fb8bd6241c7a942338f0e3ce40e34017868e021411980168b1b09a45d0421984323b1a286c2bd1129136628686ac87ab0f543ad84d90b1905b63b9816c8dbb1f043b487310ab9127e24f892c8db7061c63846cf828602dc2de89228d7f131c34bca6d15b119d619e88ce8cc31984493425792521c4449089291116095a0c7c7eb031d19be452874089672ef45e9434d8f0a26ba175cc7d1992414212bc9290fde13741a684b304ad022e045809505d518de7bd892a8c3318dc30c462f8ef61f2a2b7c92508ca0bfa015c89f005514a647382fe895b12b43aa427184e2417a24fc82913a614a2228c7d713fe1f521d9c7f5093d0d3e44785b51cf103861a780e0875f0fd4471426f92260cb449482771f7a25342b741e787ea172c1f541878b2e2e645cf826904de18bc491845103ce40ac76a85e3030d03be07783af07661cea334cfc310061d2a111c92d04461d5a2c6c9e90b0d0e0e492811b07050a366429045051a324a0b3c921125200c42c68dab02cd12c61558a3305e1051e0a38261096102fe05480bf1c21194670886810a36272440345238a461eec3d9463587ea227c27c46198c6a18640c3464591fe1e3c3c88a390bca20ea27cc405081613e449046438a5e1b84775435b925a042c1ad8dec897324842ee8e470971082604981f9041224e2039c06900e637ea315c04501ad151e1a48dc2803f23bc4738547003e23720a2c46d06aa05120f8c51f1b1a07c2310c92f06aa1bea1abc92f08c60d5c3cc461f9a1a38ca1f1cf5f1d150b9e28a83e2851b411417390e481bf0a3c14680de8c1b15a45398cea8c0b036c33a45e98e321942008c4850c21003e008800f09ee02bc25845db925a0fdc1c7430b84760c2a2e9c2690c85165e306860512410b262ec89470c3e0b222c6c92100623af22bcc4f709ea19ba215c57916e2028c2af8982832324843158190872b1c9c35f872908550e161ca83848aef19a4491434f8b2e0d3a0f3c0570b1906be0f3892680af15dc02b412d925e249408c81af025a265a259c4b3124115ee3f3884c8adb0fec367454b879e23ca2a3c8e50a8d1056466892087bf19ec49143d58af624a203dc14300f50b6e2f4854a85870b6c495425189361d4a11ac7750d2d02961288234813b01b404e4067858606840528066872b))) (q (q (ReplayFast.packedGroup 6 0x3b446b48bb9010e31c464290451982335467585691a9e35946bf8c3b0cb2002c4c58699225e3ffc651869f1aae173c05a8ffb1bd102d66278c61016a36142498908816b111c3bf80b51f9e2fbc6858d37086630ac48d8c230c2a361c22b8da11122365a22bca7f1b59111e2238db7118e3712223cdcb1b9e286c6f28a5d1bb10eee4f683ba878326541e0408d937202321eac3d512510e461c88922818f19c4493406f818e01ba135c26b125d0036056800c880318e4491403d88d600f20c2c40103090df61be892c8887165c134864287a322947d642db8b8a412a119c92918ce0b6a0c8cc7d15b20f440c840118022166c11941878786061a148c7070fde1f5c1488795146510d63a689f90ea10e9e495877b08e509960258146827710741324045808a04ea0dfc35508da08c41d381be85d7319c4948c7d19921f6204ac095084d0b6e63882ea800f24a4496892b0d8a234c3f3888305b6001a218c843093d10863278426828b24b41fb814487c31da41efc3c303890f4681780231f6a3a2a1e1caef0b462bb2146cbb118fa333410f903b18e20a3465243c1a16e22021ddca310ea20d2c39f43b39c621baa1d7c71b0ec10e8684484208037006400d8f98873324ac65c8a73078503de07b856a872319ac2d7865a871741b438543838e7633021bacb670de9087e5d8821e86870d2c4058536822b0454298421fa07e087a180d03f20d90bf61a5833d1ddd0bc612e831b0ca90b6e49688d30b5a1df215fc8531d150a4645d873c8497289c1f5418795b2131c5cc8ba31772248c0c3837901d71da40e240e995b231a4494907b194200fc36d407980f203ac07441838f0e060a119c4850f7a1684308421f97721c2a0e5c92500f2072a103ca33054e0bc2102c89d0989072e45187c48393151477141b3960e14c4118897a8357167428a856a8327068474d41918b1a40ec2138c7d205e00fc1da408b924a066405381f5067a022a0c1c7ef09c105466398bdc8007000c79885a9018a1604493814d0332140c3f289230c7e0e0a09ac26102a20eba04cca211455000e86782911e620afc7a7892503320c047a7892503ea06641488463057e000c1f083671e6216a409a88af11ca0bfc30280850d4e0e4c1c887e50a1a151c777834b10160eb44f986d1030602641038e9b144e0e2a09acf4f124a07d40cc829108c60afc1f08367114e1b8c79885a904960f3c04290ad184206c4102884107261f9428382db0e96069c2bc8e7d03263d3c148892508c607d40cc82bf010a06c42d482050fca0f841b390ad18420e4c16d90570dc6229c3a584f70a0a02642bc8135099e22d44548b2b1082141c0d38e7d035608ac798824b079e1aec49682fd0a8e0cf4223844303660fb40e4880f00aa06440e541939256087c496881b10320cf415581b3046629443438e9b0326196a180c929062e1ae449590e11259064e28e800c8323064c0c842db8696200c1728f7b086a0b6c49542fd925a18d429e421f845618d440e821e85b7000c1f0822b0dc60dbc2bb86bb125224b431a8554857f092c1b783cf11550a468678290857701fc2bc42918dc6229c1358925033215bc09188b30b2509ae47384c884cf197c81d87c10d4506160c283ba84cb11ac2a34233924e10c40a98846837f10641d041a98bbe17b449040e7925e0ea407340f384d2452a073c1191bd502e611c846d068e02e204bcb5f0d59025630c903a81230214029407788ba01da026c04d08510236491892b0a362314269868480fb24a4717827680ef06fc1e0847a80df01dc04b806e80e31ebc817406f80e201ba030c5391c8e135c12285a30a15012600f8a2e808f24a454f83b30a5d010e4978239082e01841aa8fdd00862c1c024804700fa12442368e670246215c80b8b35114a443481e80d907a20234024892f0472105c1aa8fdd00862c1c030804700fa3d32046c92b125e08e420b83551fba010c583804900c23d1c023c347008e02142fa407d80c224bc11c83550086453a030c049125e0d5411c8043082e3f7458390170e4a0954132826b04ce24a4041806100fa0d2c7b1407d925e11b411c841706aa405c7ee8043160e0124132826704aa09ac041900300c30d1c0fa87e500a50126493892f04720d547ee8043160e11b420b9017227e0d1c023808500921c9412a826712522414119868e80930a4414c80491252036c03080af0b520b6c2614061920a1c1c76f894b0c6d010e03089df057e0254497846d00c2249c2f5890700fa010c06d83df0c921e82021c301125e0d0c15f808d012211b419c815707321c5c03e83551cce105c11c901721ee03cc39380e705fa06a4026847f0ef615844a4851f211e0aec3f6822b00850afe030892706020ce438b807d125e114c869406186020ce403e892f0472018471f82bf012242aa030c301125e105c1aa901704723f74248815708ae0fac1ba82bb1d6a24a419c807d00c20c04497841706aa405c11c8fdd0922055c22b83eb06ea0aec78c87171d6a24a43f3909d12420e648a24061a1a6297c0fa806088af1c5c180892f0ef60ce41cc85c08603433c38b830111fe37541a3839900fa24bc324861700fa022449183ad118a146c3d284568c2f1ff47a743018e2e01f44978301068e434c04688ff219e0eb406d8793138e248a180c71700fa24bc23683551cce) (ReplayFast.packedGroup 6 0x18fc49281f5116e20f208fc04d12521fbc49184610352013449487070fde28ec493892300123cc40a1863f124e24942b7808503ea1bfc32b811f0f3e02cc28c86ec8353248405f8501125a2aac85e40bf92521c1c1c089d9041e1d1c777404d8b02248c4948927091a031402689210d02128433081a90c4624a4023804d1242248c06280bf125e1284280892d124e123433081a9058a3f94280892d06ba248426e8681114e24ac28d87f50ef6231440389e707d21ccc56982df1c8e0e5429c8221026e10b434940bf818a249c24689231252013449085010d02128449691651256146c3fa877b118a194405f880713ce2b4c37f82df0352188c1ca84fb0ce904e63f281fb12fd012e6668a730561011e2c0892908a21fd4491851b0096248434083490c1e011a025c451124624a43bd804b009a092409c82351ea904e6494892308a2146c3fa877b00960134124892702721afc0f680c503921b4c407843903ea0d2c4978357096104e60258451124623143bd89290fea146c49686c51026145c496892908ea1c44379404b88a2249c0628923125211941a381c7125a012c026c0c50f91012e68081390da61524026880f010a24bc21d8f3105ca0c2c02541c78ef61fd428d86410556204c17d84650ee1013600b81f5038e1b3c79c89c322020132261c0db0a8a0ad2023c04712510c7634d8dfe808f248418e84dd1116011a244caef15da1f042ce86a288a324ac00480c50986002479880c5125212243f7892b1246404c28081430cae149422884c5098f1c447a98521135d11463f7871108a1131649780b8891300244958923125212240628581071a1404261ce291259095e2ee8256897b143c25e412b80fe01cc029812a896308e4042809109610d3e1a7892081eb03d46a244a398521832005cd51001501162978b090d69006600c804488b7117407d431988b60c6c18c43ff866e3e8a1f1c7c10cbd0e06494871111160e02107c88b041e128a09cc5451a01008e2638ba315862ee40438691004604e2116c22d22050f36059804c8777028c05a43a18a9e1cd201bc299006d0b1e03f89c284930924123854d0acd08861ff8220858b0b1c16243498a921442181c8bd0d2909ae5af826a82af2d7c5618921169a16340ab4037806e3f2217cc021103d0bc61f1902e82af40ec7348156854f31f437e8fa922d241ec04380231d1509ae4908b4b1b920d22057c925010a1a9c057426783ea02dc3af420398fa080a10bc0db12da18bc4fc879284074484822803f0af907ce3b4857c82af2b0c0ab903a83a335f469540af815e1d7a02dc2af0a32016a0dfc2a709220bc20cdc7e50521055e616865f04ce126c2ae414f9aa2111a0a4cc7d07420ed209cc55d0cbd04a62c78fd081eb29843e740f3925e1b8c49788a704d5035e3e1820306061b2c61240d1810a063419b83ad012203d42f940c38fde0abc14840798a7603ca036c19b0a6100be3238927005e077c09c809f1c49012e4d785a4806b1a5c410402f8e3623fc01a802f226100d68028921125e23fc6de802f924213c40a789210c8e249c0ab8035005e18fc324892503e63b940258d8b0902121c1f283cd03a21dec31f89250d423d5c49486490c8e249c0f98ee5138e43e447f8a2f0c96027c760404b9242053c0ab8035005e07443248647124e18fc49281f31dca23fc3bd8a2f0c9619344e3889d1c9e027c434848707ca0f347128929137e191c493892503e623bc0428529116a1e5c0b980d6805f00d447f8921009601b40178e4080db00d447f892100da3902017c7910f1e17944958647124e00bc72782550c7e249435084d480db191c493892b006a07440ab88ff145e239c492806500961a840a4404b925600d447f814f1242191c493889d0e36393c0258f390f221e3c2f288791cb62214449892922ea0cac84a8e39018624ac494832b1c7245d43238927013e07ec315863f124a019471d8ec300da1924094406d9f26085c06884c2809700d40ab85570c8e249c01a81d111fe28bc473892503e6027c38d892b037e209403c806d05f21cdc025884501ba046c0ca8528837f191c493815703a223fc04f8035145e239c49281f30c5617cc7b68ccd125629cc65c8b4b0abe2e640518bdb15b2131c1cd85870dfa442c7ff8ca317622e8c5dc808511be23bc4908e4f0e36227463e8cf7037e28bc47786490b8d06fe29885e3037e356c2ee8f9910f2396c442888918d2351c7d4869f20f634d471388111f8a35f462390771e6630ec6bc8d651a9e1f0c66a8cc1208a321463880870c9e0eec76a44c39c6220da1ddc4ed077500d601a892f03a223fc3bd88c50e1d055e0ab9008893f23a4249420f8bc219120cdc2310335055e323892103a223fc7d8871b11fe0c8c32389270152053c490892b212a0a9c8c28157041d01a60348530812b43cc04a449391fe1e1c51744859e6641da239c77308e511ee47b847a88e723ac239400b8bfe002a221c443010d0d8e1b1865a88ff35f461d447b8fd21a0c3fd44738dce200c29141d18c8e249c04f81d109161924380441d883a151a0e8c64703a22484187446b898e2c4416d44639aae350c5308d5a8867353c2194457990e35ea223cc7b1ad510ce7688d6a8857336434e40b58cee262a005c5d50856157c5b3858d20222e8c7e986fd1f5241ec66c8cef1022)) (q (ReplayFast.packedGroup 6 0xc540578929008e249c06387ef0032023c47f871100b6297c3c387d5016e127c0368270815f1fbc52f878711fe1c443ea83410a7e134c2f784cb09ee1ba403f81790a3e1b5439487f6811f031c00c854d008e1e1c02d854511fe3c9406d89290e22127c138849300da1eb4777406d80da249a02dc0470032127c492401991fe46144178085125202bc38387ef124e006402d89210d02137425e88a71db6192c51c852f11560bf404786e30af2233c09b875103561cac255405ba30a24a43f7800900b6017c292808d9f3a3d5202fc92709220e3202dc929008e02bc8c28927105e07d400c800900b629cc56c8cc918fa33340638bdb18ce2b0c29d80db0a9a07244c084910902121c01a81db173233dc65c80a307761c4c6468fff194602d40688b5f00f2212c5d186fd05d6389c4088469011a2f6c4938009230a20bc0fa80db1732034406381c90902121c4c081db016a24a402380af0032124467b805b01c2153402f40e19a8e03da046cd5b01c2023449440e19a8e3f140e8912d1aca2d346a7858d02c6038411940f788da29cc66689290a9a00d465c8ac30a76028c03c884b0dfa0bac7138c7d1992319c1dd8713191a3ffc651881108d22e8c5af808515b21c1c8968b4d0b1a038411981631a9e111c0e886010f46309430380e7003a0704213815701e718fc5d8401d95b200740f940e784620bd442a8f7a81c32b0c07340d1924e031c8c2882f01b600240e48481090e07d44c081db016a24a402380af003215345ed8b99092233dc02d8ad9199a034404281f5210d0346068805f9252017c7aa40d194e624a401a8cb918fa33246338ac30a760eec3898c8d1ffe328c6a3869f1ab60604051912d169a09a44258ba30dfa0bac71388111f8a07446b28d4f02c608cc1c585530ed20f0c0e2808717722ec40798f54816b07d4068408d80be131a02dc7ef124e24ac28d877b011e26042bd81ec806b0c5c7aa4019803224a484d892080334614497846d105e021449381f512521c1c3f780c7027a00241aa83f7011a016c4948047230a02bc417892f0012031c1fb808d18fa33245ed8c67158614ec00c80790cf202d43898c8d16be249c0fa8ad90e0e1fbc06d854d0a9207244c084910902121c0ed8b9910962e8c37e80e1006a16e45a68aef15da057407e88ed03d63e02070ca73199a24a46648c6718fa3ea42e88ca315b2249c2488cf7173229cc497846d1aba02144948707199a2f6c56180e119720bac713881108d203dc212849b0aba0134119816320ba066c4418f790f1e041441640f792520214497846d01c21c1c07b811185fa098a02dc519055e016c0e782f705e6100c3f284910902260414881db02320ea408e410585fa13a207bc8a5125e11b46ae8ccd17b6249c4948f7b0af208ec21a87590c623d541c5882d046608d2070c7070ef63d5417e84e902810236493846d010a07d438387ef125622841d3851b0ef608ac25f82fd011e0dfc29a88cf012226042988687011a03da00cc92f06aa11b4042892703ea04840db8979083a0da420c89d5082600640f881050c420e942408089037624e419b876e815f24a40639185015e24848968043046d02be8c28929018e011c05788ff03d20024158892711fe04a459d87ef0a4a050c042834703ea1c4429087d5135e08b412480ad01661f946c68f670222134c354857309ee0382124c92711fe0d1c0fa853709ee1aa412441f1815a02cc0f842b1924e011c8c288ff03d224a406d854d04e2092604281f5068e024431f8249050723bc51782638f1e3d52124c3470b8e072c3b28f7a83d302bc49487ef0a8a14941b68f5482531fbc495851b0ef6137c0f640af84924614493804712520ce447f838d010a124418982630b4a04a42f382671472012405741298a8a16443f782630b4a1c4418885e703d228e43ef8a2f0dae203446c8a650a1219fc34681291eaa1acc29c862d0b6d09268c28249018d09c649588a10d6e3d52124c043001108de2a18928846b058c82e819a81cf0134244838a815f24ac28d87f503d901b6497846d03ea072c497821d015e039c21485c7050601b2073c341047211b4133808501ce081a0cdc92f1aba298469a82dc82fb192c1384179843a270a063c04702f224a4496892702fa066c494892d0a0246140bc87870fde072411a8929125a4614063423591fe09240d4c5251ea9066e3c3849111fe0924517864b0c9a3d5454f882d0f563bba0bcd185008e06a447f8929125a0e9c4938179092218fc0cd892911fe1c1c042892d074e15343258f55147220b451782fd11de13a20cdc19b064e24ba0cdc7070fde1464157808503ea11b448181cf0b8e066a110c3470b8e0bba0d4c92d1252220c4938929125a14048c281f50012088438387ef071a21d41a58143108e1a1c04283d5074e06a4497846d1ef608dc201863f120508864938143041f036c2de41a9925a230c36087ef125a14540d485710a4a1ae42cd859911ea23ec21841c9924e036c44d41c783f61d020d4c7ef0a2a183c7aa40c7871a031c49085df069d04e649584550639011e47f804682531454094411f884e43f42ba4105820a02fe09c8926809b0e2c6e490fd169a110a023c9230c8e013449480470e0e1484491811f125e06a449080bf0006192c76d852e835324a4491804d0012249c0a18f310e0e) (ReplayFast.packedGroup 6 0x14ec2c381110ed2013201bc5c70a61003e49380b7006e00c431f89250c9624bc036892d0032193432485d916120e3445288c91d3216a43708669061a15e400782c680e71fac401871b20de1f7a01bc019125e00c4493805f118a18fc3248925071a1ddc51788db11c211c4326802703ea02dc036892d213a094c202864b189626bc2d487790dc200dc4e189ad00e601fc0e588b5143a0c2448940738c9a006412988c50a361ddc6258b09135e276c37083d1135a0a6c289807304ee0cb443290d70f6a275c204861280db00c402f88030c96271c2f4906f02d9017e018805f228101a61aa825309220fd4736815501f9017e070801912560344496892f1246249c018811d124201b41aa835900be00dc4528927016e0c6c38d8069124e02dc6c0811f10fa156c03f830d01ca232201bc1f50636094c0138037023e38c408c8719092501b649780d10032047449080e1124600c4095805f803224bc018892712560344496811d12420384094806d0c92017a095c9270bb224ac4968405071e00dc45280b706361c6c43685f10bde04ac49680b7125616f47aa830d0b52291c15d811e82570964034c25f062a21f201bc4050636094c10e9047006e01a408f41298e12229410e909d004e16544ed89c30bde179c39c855b0c3d048678d8913082a0b4c352411f9b02270a08ec019124e24ac452871b037e2762088cbb1158614ec2c384b307be0b6a07ec253092246040a9831881c32494491849f0061034649180d10c9a192c07e803101a218fc492864b0c9a249c05b81110062034449388c30c7e2494324801904a61e1c49784710c9a05f4325892b1e4e276c2058eaf01c104464528b0911920cf404280e481fb24844428f2713b503962bc8a4681c30d044928239010a171c10340d1803224ac0df892680e7229443b88c90dc21e2c4788b7907a21ce41299072806300c4004406389a2235a02dc6250c52169a026c46b00f100c6867804d006224bc031804d006224bc00c833d092209743bd87eb1e9e249423680851246146c4628dff0b9614d402d8ecb0bb2248202dc92d07ea0d541cb83eb02aa378c7188f4700b5018e3bd87eb11fe018c492846d010a07d432486050b8e248c7a3871b087a146c4628eef05fa036c6ff8795119e14d4171406391fe1dec75190cc809b433c00c892f006206fc491877b11fe271c3c982fd0c9218fc51780db0c0a249447780b9010a07d42e380e701c900c647f8923202600243238019125624bc759863f124a02140fa89030fca11b4561853b00e62e64051892d06aa29846a38bdb037e33dc07e8a73197233346ae80e1125624bc31f892508da021400c81bf01fa1c6c07388a517622b0c29d80731732028c496835507ea08945308d4717b633dc7598c7d14e632e46668d5d0bb6047c56c8031003206fc496822507ea249423683550bb6047c042871b01ce3acc0fa89030fca3b6c3d48063022100c65a6800504d20134425839b10aa1bf463b803121063ffc0758a4d19460074408883322423f1469a80d081c324845a584c11b921ea44258ba3073631a437e910b1ffe328c34f8d3501c200640df8edb0e36202c2a2814b1689038656c80e116be048420c80eb027603dc2df8135066e12041d14063925a0d542ed8925010a07d4481846d1ef602440728145035a03741c390d505961d8a018c92b125e24b41aa85db08da00642df86530061013656c892b125e24b41aa85db03ea0214236801907ea3acc7bd823b023a00c66ae892f125a29846a38019125606fc67b8a73199a32e4561853b014609a41cd80fd10961bf48858fff19461a7c69a8ba306aa176c63e85bf04c202cc018814704ca14c40318b5f0b9a1f042c6804d210629344088fc505ba058c890857d185a242c51690c2823f1c6c7bb8a6d1016448c80e8eef04760a9479c82e881c3351c00c892b037e33dc07e8c7d197233346ae892f158616341c5908318e2293464288110406038208ece31138602b4156826d02550416059826480e70064495892f1d6603f47658921028618fc492846d010a07d448187e5114a1c6c07386490c9619342de88b503620f94072834b05fa21543c78a3920de26bc29f8f9d09e6401c824851f0e9e01cc59540e58e3622947bd857904761d2c891879505c6039207ec923125e24ac05c918481ef24942d880eb87662492070cfc501a3058c16e40c79f6a021a00cc649003101b64528709100623fc0c1854910ee1c54370806d04e9007656c815716be2d344908ac3003a0f0c08f40af884e40bc047401d969a2b645618b5f02ae00743a2408f999a0e6200cc9230c8e006202dc925067a07d413385c7032d008e20d803c800b2ec45618b4d04d22e8c5dc89251242021c26c80230aa600140754057958609a45d18bb9077e15941f0865e808f2b645d88ac30b1a2e6481d8925030e015a00cc9231252006404788ff00b6249c0fa89290fde02bc490868109ba011c38380190f0e28ec24a87410be2188c2a280db100624a438387ef05fa0214467857903561bdc24e40af8032011c494805b011e200c38387ef124e15342a481c911fe28ec24888c913b60f3c370806d0c3d023e47f818280db1cac2674047811e011c490868104ae2482023c04700323db4047805b00321e1c49487ef018e249c497813d11fe1c443ea838d0626)))) (q (q (q (ReplayFast.packedGroup 6 0x248c0058647124e122c331814d038e1c6c03a8667125501d600589230c8e249c0fd8009029a122c08e870101662c0c42382ab003224940ce8465010a04ec22c875d0dbe1124049807507de0ffc1fc4083801e24b449185b5204243a441385151b2901d615580090016248c3238927029a122c00c8925033a1194042813b08b2092c875841107fd002e0048f311e9e002a00bd083018e0a9a005c92320260064004800b04aa003c44f80170bba249423289230d02066403a892d068a0d74555892b0fd6146c462877b1bfe0fa40f3815502a63a6c5108083132a0d1c3e389a505ca08ec19d853902720184088824301b202c203ac9250332177423289230d02002400788850b6a09e404589230bba221413c89250d02146c469808503ea06c41c88074811724ac7f288c31b4a209c6cd85150cb639f404288228017248c80989230c8e003c44f80170bba24942328085033207d4856871d0362171c2b78c7d17322b0c03c8bb11c3a248c3408dc916be3334004801917b6002c4928199001e227c2ee846512461a04004801907fa04f408c880f010a07d405680b3036242b4581871d1d960dec49587eb0a3622343bd88c51bfe0e4425b400b969609ac3488ecb125a351c1fa8aab125632dc3f5851b118a1dec1c8822905b20fa43018e8b0b922f1c32d85390272109c08785ab0b9a2b64053832f107e072467b8cd5071231a406b85831ab6002a03ac9230b6a003c340851b11a6196c33686c2802f3d3c004801912420ff4491800f124a022c495807504aa005c245848f124e153c33d86491c5224b4324892708ca17ac37d83851d5e0d1c0f481030e19005e2c08019001201d412a808b1256249449083fd124e0ca449381431eca06642328347002e008c0428373081e3e8a023cbb117322b640ab8ac300f238745a6892116be248c1bc90fd008d01d6491864700e900ce019803f205d01d6045892b124a00244938fe5125a248c007848b0332192c65c8ccd14e62b0c29d8b99014601e44258bdb01fa395c6a28b5f169a16344908bb11c3a136437e9083149a20cc55181430cae00640f78cf71022350c2ac801d101e07d402f832f0256356c66a8c691f8a1f0c2dd8d7908fe05e483a807500e7023c0c88c2d00e507be49287c881171604490871b124a0024493848b0286195c3338925124e119415e8f47011503d607a8d46830f061c33e41ed8fd61dcc3c641eb86021c2a0f4c465010a1e82030c3fb047a01820e7cac300f22ec44928e1d010e1a447da86030ba500ae015852e8223044411e861a823b249c0d080ad147901ee31e87210c76003c2e1889f1eda23ac10286e7023a1c1427684f31dd6366c40a88191036145403d822713b9072e0fa83cc80c7153403141c9801e384435e906e8377003c00c8444809f192c02741b7924a0ad41a380851ef61a2435841ad8d920cbc649900b0841057647f89c70f2505660a883828273151443940d3810a108c4248428805724b43db800f0dca23ac44f851b003213e4299802b04560eac46280d2823305640ae884681c324ac3b980150fd61a042ee851b0c4e135c59c823d048a142c2d080e1097a16ac09c8f2711fa20143ee4045801e18ec31e87730fd61a042ee889f0a3611cc76d8119008a14e42d788c513b9038626b823d048a03820d5c6810b5e17ec1d88538802f005c20140d7996e24ac3e1831f18fa035a0cdc8f911be22e2027c19b0a5d00ce63e8019158600cc027419b9612415a026c553009a087c0cbc64717b5063e11d8496830f025c3778374830735fc623417d9afe30ea0bccd7d0b9d05b66a88d6482c7353c30041499ffe10aa0a3d03f1fa5051611089248283066c496411f823e249a09ec54f039104de47f8216825b065409e4015911211ea006c015001904a62b1910a81fb1bf41cd910a801f003c07e80091e9e2494094892d0e6238a2094c00f01fa0064004892f1e9e249409490cf1d9624842c0805f101d04ae38d88ff1f3a28e441e4129801e3cc400441218e261a645ed86391d2d047e0ed81ee823b123c245848d0f12409c1a6866e82331a0459c84ed048a090c2d5917b20dd0446257824c81fb3d3c2c08927001e03f4245800881fb003c4928581124e06642b78123125e1bac302892b0ef6248c28d87eb118a37fc1f488ff114a03f449086810bba0e447a5871d0a7239f432682df1dd201a42fd856a81fb249c0cc87c9039210f2072c0b701b61c6c0c740e18b3e142a039cc7d1762249400c8ac305e20642036c921125622144698030801f003c491406996123cfa007c647001d017e49281f5010a3acc48187e4806731f42ba915d0291003e47f800e806324ac28d89450cba0e72007c0312282248c02f80310eee192c007836f00e5003e00789210bba192c625803100be192c0078033161218fc497806d124a3fbc493892d06aa01a400c83f504ba124445289210bba02dc46287770fd63e7c0398a4704a2079c2d481211d360c1c15d4069837e0062019c64d0062017c31f800f125e249c036892500d2248407081f5068202dc00c8253125a006401887771f3e177431f89250c9623144978c4b082e0fd41aa864908e200cc0e5812d045d038602f80310c9607f2034c921118a146c3bb87f5111613740708921016e0d04496801900d2150a070c2c307d212e2068c9251586) (ReplayFast.packedGroup 6 0x13e00480530031006e007800b11fe248c193801a808f05cc3f28342802f1bf400b401b98d2248c005892d1186003c6a2802311fe2ec44928035125629cc65c8ac30a762e641dd80a3199a002400c83dd07ce0f4c1f29013090e124400d8cf705523b2c5a68269109604840498ad90172015c6ad912f1cae1a7c0238925039638c41a381f5010a0ad4028879b036e1f94477811b036a39c40bb8089045a3562023c04719162934408833f0f8633540ac801d032d006e63e800900460f941f38c691a8a24b400588ff1762249401a892b14e632e4561853b17320eec0518923199a003c00c84870922120467b8ecb010a2d34134884b0242013c56c8057003644bc32381051cae2f6c34f800521061be45268811007e33543e18077067d006e4928b99158614ec051892d0016002401184911d962d34134884b12462ec401a892b11fe0f9c1f28487090202140278ad900ae31a41dd812119ee31f40078aa31a8a29cc65c8ccd16be011c8418c770df20524526801b0d3e204466a87c3086607440b1808f0066065a049c71b2026192c004801907fa1514783911d01ae0a0203bcd5b00a73acc075403f9762249400c8ac30d921ebc3d8900b007e06f407d403396be2b645a68c7d176224945cc892300320074019404f8e3624b4765800f114e230c004801907fa151440584f5224644ac77f8f07223a013c11d8f3909de125c4658273131e08ac151829f1d3a24e448581db1d79012e00c8009018101063e087690d5614c417b8076807b15e430e401b976224945cc892300322b0c19786c90042006c805803f207207042d940239246404c01a892b0032031c6d982250012050c49283fd007a09542c08b3b0126072c04281bf03ea008c1a3887d1c62075406d80ad0fca1a1c6c68f730b16103c1478289050a04ac3788f7b08b609ba01ec0351256006449190130012050c0df803d0fde083c039403d9246249480980c7007a191c0048019020a014c0258035125604ec6d9822502860ff47aa84f30bde182c32485bd0082358420180ad04b6092c0ba813f08ba1622049c0091676003c453801909ea0dac2a288ff003244ac0048b3b0b0209546d98143001e02f2039cf9d11fe06a2025c5a910b6358405f403d9246404c0048143041e248c3238ac30a762e64051807910962d7c6348923006a24ac492800b2026031c0818019001206fc67b8c7d176229cc65c8ccd17b603f437e8e571f52012c01a8cb9199a24ac5398ac30a762e64051807910962f6c07e8e57007a20241a58bb11c3a31a449189250016404c063810315b2006400481bf19ee07d40428c7d0e3623fc00788a707fa16a43c78e09145e1f5447787f30d8e3dec86a80f510b6356c20188b5215a0d8408582a709ce13ac526881d1022351c25484691f8a040442984630dba43cc0e78e8b0ba6109c37c902f035a023c251809280973e0429f8edb09e617bc26584cd01ea2d34023801d1ab603a41978a4d19aa012c3e1846920ba355c0398092807b248c32380351256248c80980c7001223fc38d8019037e1f5c3638eef0f1e1e444d78f39124a021400788a7007a24ac00c8923202600240df88ff0e363bbc3c88b44807b13cc30586091462063c01e41038032404c00481bf010a1c6c47f800f114e151440584f50c8e448c77f905722561fc488e8f07047613bc79c8497007a232c7aa403d8012435400c8db3044a050c75f8fdb04b60f5c14f82a31c6200f48068938818f248c3238d450032002401a892b1246249406381bf19ee32e46668a73001e002c47f832718d22b0c29d8b99014624b47658b4d04d20eec090884b1762008c1a380d715b2015c8978e570d3e02e46ad802703ea0214271864b04aa229c5ed800519162934408833f0f8633540ac801d0986107c028810309e617bc30584cb099a41240e28293084e0f8c08a410391fe28e47aa85a9118622e442d88ef0d1202fa06bc00909c6003c3258ecb0e3623fc00c8255114e050c1fe8545101613d47bb8f0706ee00640048255001e045a063c9230c8e35140638cf7006a32e4666892b14e62b0c29d8b990776028c496800b1d962d34134884b124a248c5d8810317322ec4561892d00163b2c5a682691c3a14ec051884b1246003c47f832718d2192c38d8925010a031c67b8c7d0012050c6a28035125629cc65c8ccd0a8a202c32384fd22463c1c0a5905717b608ec79c8a391cc603f437e84970a7e133472b8ed50d3e021c84186f9149a204407a8d5b067e1f0c66a86c901ae1ebc3d8858d16be04ec324900d03c2211a081cad900ae04a472b869f001e23fc1938c6918fa00645ed800521061be45268811020600240a1801900be16f2081cd5b067e1f0c66a86c90042402c01f90f301f7154c06b40f5924a002400c8eb300be21f206bc32f0d920be421340c7806a24ac059c019001206fa058cedb1f01029e00786731f01014e493836106be1f940e6403591fe248c3238927001e002c31f8925010a1934462851b001200641fe814303ea029c0ae87eb0ef63d1c38d86490e82153406d856d0c9622e417e83dd090e12041f280351eaa014c1d68687115623bc339822b116a06c449680890a62082c86b815b0ad607946f683b901f5029e2ec8008812705b40c1907501173ccc0be8d7901ea115a03ac00f0421002e3248f4f0012)) (q (ReplayFast.packedGroup 6 0x31f447f871b225a3b2c5278eef145e31a46a3887f11121ffc40488ef11b21a7c2958b270cbe013437c9083149a2044011864717b6109c0d68cd50f8610cc00f800900323acc09a80ea80470064004800d002e06fc67b801b197224945cc8ad912462ec40028b4b158614ec05182691096015c4908dc9001e002c3258edb14721c6c47f8eef1012229c5278889145e236443f852b009a420c52688110ffe10345938ccd14e60eec0948e571d96351c34f88ef225a31a417e85dd03ea021463e8b5f0b660cbc66a87c30866007c4928085001e229c004801900be20d401e401f9ab616ec00881d1011e35c46b9902f024a0afa00ec0052009005e0028921002d006e491800f00160014490864b1db628e44538925001a002400c80a7125a0fd400b808503ea006c47f81370c9219347aa8fc3145e0c5c17e88ef0a5202444678f7b059a171c0d890ad003e02241c9853109d60b3c0b083db0445006e00680b3124a07d404289230016231400780051242192c76d8a39114e23fc4e386490a9605742ee819b075e22e418182fd01b61d04294840d0af205c200bcedb1246003c45384f51aaa3d52006c9230c7e002c00289211256248c28d87eb118a1dec6ff83e9124a02140fa8edb0ef61fac7a58923118a146c340800f11fe271c3248f550c9a22e403486e311de11bc0d881ab0ed900167a780351256248c011801b001a00140048b3b11fe24948098143090e12042c08a5b039607d47188017068e021400580db01be10a408f809105160a1c7bd88ef08ba28bc79c822d05da0cd429881851271005e80980090fde12440394005801a002401a892b09c6006c59d801904aa002c01188ff124a248c0079013092200143258edb076e28e4777834b1016072c04281f51c6228bc00b88ef0a5200fc7bd81b101b60a2c0d24005924a00d4495800d0172356c491800b004623fc809801b00122cec00c80271c620d1c0fa8085197233345398c69158614ec5cc83bb0b022f6c38980a3169a09a442586fd225e395c2488cf70902121c2c28bb107ba00cc56c8005191629344088469008e00740ac8cd50f864174008808f205e01042a680db085208041414041924a006c00680351256002459d89230016008c47f9013010a0d1c00c80271c620f742438491090200cc0238255007e00240118923006a24ac00588ff2026124467b8c691972249400d800d0b022f6c561853b1732028c5a6826910961bf4243848100662b640028c8b149a333453983bb0e2644bc72b881108d22ec400e815919aa1f0c05c8d5b20ba00440478b5f00321c6c59d80271c620d1c04284e304aa08941fe8145002e11743c8878f045a26bc0e08263200e01f4106818b00820ed2023c7031ac21f9201fcf39055e28bc36388ef1f6e09fc7bd403380321514004814309c60894025816a802f002c00782fd009100460b68d570306022c83b400d9246008c47f9013001200342488925010a1c1c00788a70032004406d808d0f1e1b8c70482fd0e5a15e421a401192463e743f781a8801b248c0cb80510012008c4918035125623fc809849100360f940088d5b0e362494042846d01ce0024809801900be07d4006878f1dde0bf43248795075a181445a82e2801b003c325812d08da002400c8eb30e3602144538f5520de14fc27985ef13860374803800d07820b4475f40118012008c49180351256002c47f901309221c6c1ee805115b224940fa8cf7003629cc65c8ac30a762e641dd80a3199a00640088181020a034437e81291cae00cc01a892b1246004400588ff2026002400c8105009e003c453801b007e1e3c00b403f8012008c4918035125623fc80984911d96003c3258019020a013c38d83e507a624940fa80850902050c00d83fd1eaa41bc12385ef1ef2401c40b8ebf0d8e0c9421e82af0a32192445886af1072048c85690db02fe234408640339a8e1a7c019864b1db628e47778a2f1eaa23bc2d4885b05fe3584023403380a22b6463480090046248c01a892b001623fc809849119ee12042438c7d00362ec45398cb917323334007801915862d3400290830df2293401f881119aa3f143e18d570b76060c0e890771ae235cc1de8f3301f221441e38853078a05f432f8e8b21e602bc22b40179c12216c517881d0a52048c27540118012008c49180351256002c47f901309221c6c007805115b231a467b8481090e229c63e801b176224945398cb9158614ec5cc80a3199a006403c884b1c3a03f400b8e57149a20442348011006a24ac00c8cb9124a2e645d88ac300f23874634853b0146212c00b8a4d199a29cc07e8e570012008c491800b11fe404c2488cf7102211a40288ad90902121c0078aa31d9634d45a6801d000a00cc0a8803f011e128c0b6814f1af2060c23f84848023351c7e280530c963b6c2ee8a4f147221fc2fe88891dde28bc3ff880911b22994593852b0bf2021c2e986f9035a33543e185bb03a235cc00880b51062036c12082e709fd014e01a892b003232e44928b9917622b0c03c8e1d18d214ec051884b002e29346668a7301fa395c00480231246002c47f9013092233dc40884691f8a355c0288ad90902121c5a6801d000a00cc0a8803f011e128c0b6818308ae41dc0be8f3280a3248c01a892b0046006c00788a7001223fc809849109ea35542a28019020d) (ReplayFast.packedGroup 6 0x3c00440179d4619240b48924801f003c8c2864902d1004e76585dd12560cac01c83f3114a23fc00b892b0286077c04f88ff07ca004c0ff8a3e802f396c75f400f8012003c014877b118a1c6c04f88ff1d46192449281f500362602007c00707ea075c5ed802f16be00a456c8b4b1042025c0c389211b92051c37e910b1d96351c38d809f2282333447f8cf7125632e45398b991cae07ac34f9083149a2044007912d0c9645d476d863f1472249417e8a2f010a006c0fa88cf11de26040658f7b1c6204c4761400f92423b2c6a38b4b104233dc6ae8fc50282003c5cc8c7d11fe426c63486f9002e03ca014c0090a82001c1fa802904aa23fc495832b060a001c495822506560fd4014852704f646142ee802912562cec1f98007044a0cac1fa825511fe019402182d68053002447f880b1e52001c199892b230a001c1fa802f11fe426c8ba82251eee1c6c0328d8d02be001c1fa802f11fe426c8ba80651b1a0894891823b1eee1c6c2968eb308da042400383f5005e101a013c08501e1008e49281f500ca02144818a268043098412d8e3102d1004e1fe892d044a0dfc1aa832b03be00e434581430e4a098412d801f0b16004c44b835b02ca042c46a844d01de05bc02e818901aa3b6c16a8a3905fa0d4a00fc26106561a2c513806b01aa03b406e8f92803b24bc03381b2801b122c36c81e3013e06640ee81f508fa0d1c04284650906288400688cf01e206c422080cd019207e4272401b813e0bf406788ce803324940cc856f0afe048c8864001924a11940cc85c7010a07d42b7809f125a0d1c00c87c50036117c1b2809b000204cc217837c8037249423281990396288400c400d924a11940cc837106e62c14245800d0db207d42e383c90f2e1cba008c14307fa00e40ef832b0916027c423868b033e06845138daa800f001c008892b0ef623fc1d08928800f23fc008892b00361dec003401b80120044495877b230a24a43f388ff0e0e273405587dd069607d404288cf0f2a209400d892f08da0d54583909b12422e241e986210cca0e7a00dc011125223fc49587e70ef61c1c8c280ab03ea19242eb801a8033027c05d4007925a24a449587e70e221cd400384a7049d004632391850032027c0fa8009002224a400dd12d12410066004863f230a24bc23688ff1252402424c809f03ea02140788015125a0d542ed80190a9e030a00cc92f06aa0fcc04281f5013e050c236806507e2175c24383e507a612d44e180290746068c04e81b2802b12ec008c6490bad003e6668a730aa1003604f81cb035d002e49481951c62289c10c4005800a002400789230016122c7b6400b801e002c4918f6d0009002e491863f0012003400582b2801b3d3c002800f0dce0034492819911ca2304091856e801b24b400c800d00120f2a006c92d001a24944918011001e221400288030dce1c6c44e81a71186020a008c921000a248c006892500f624b2006c00d0012003c00180b0801b24840cc8923000a191c1c691408017001400589231eda003a005c00d124a002c0fd8009029a122c49580050fd61dcc401871b0802192433187410fb500360cc800b03f600240a6848b000a24ac3a0880303da24ac00284530cc1002e4918011001624ac3f588c5124624844958015000a1dcc2ee8681001e227c28d8009087e0fa401887b910fe218c43080e10fba0e740d5847906c6251a005c01112421774491868112561fac002877300da006c0108923001a001400889210d02177449587eb016e002424583410ee601b4496800b002a003c44f851b03ea066400e815502a611dc462843f07d2094401887b90f6a21fc00f84670356196c164835103a6006405b800904aa1fe419080051246248434085dd00da24b41a080a502f61b3403f806f07590086492863d0c763c9c015401f92421a0428d8061119d0076004835d1256006412a81e6801b00148a080111242248c495800d000a00744958005001e081427b80e503ea18ca00ec0451249004606280090916001449580e508a6203a006c00520d6003a005c113000b433c00c8009003a007c0df800b12460014490800d00221c6c47f800f113a192c2ee8ecb1db628e4496863f145e3bbc59d892511de237c46c87ff0e92072c04281f5081a38c485681b70c39007e0068019003a23fc2a2912b12460014490863f124a1c7c38d9095001e002412a864b0bba44b403a8a390376016200ec00f113a002c491892b118a146c00680051242177431f87eb0ef63d1c47f8011124a37fc1f4819b0c9228bc02d808503ea23bc85680d301b602dc0ae400da19e00347a7401b8fd6018a00bc32f0d9200848058094802322fc2a5400d801200742408487001623fc00d8cb9199a00345398ac30a762e641dd80a3000a2d2c134884b124a005c56c89231762015c0948e57003206fc67b800f1242192c76d8a391b92229c63e871b225a3b2c5278023145e3bbc17e8c69125a351c43f88890c8e237c46c87ff1f521a7c2958a6517b62c9c32f8553009a17e4213828d065e204466a87c30866004400480191d66017c07b40119ab616ec00881d1011e01c40c6401d803a006c65c8ccd001a29cc561853b17320eec0518005169609a44258925002e2b644918bb100ae04a472b8019001206fc67b81f5010a003c00589210c963b6c51c8dc9114e))) (q (q (ReplayFast.packedGroup 4 0x3b2c4908143110d0046497800f005e248404f800b0916001c11f80110bba1dec47f8f070c7e0062008c5bd02aa054c1ec81931d36026431f8081125e11842a38367091624942e3860503ea1b64013801d0412015415083ec801f002c245892f000e24ac195800f03be00e41fe8143002624b47658f411646049c087809f108e004401281a1033e10dc83f8a2704560052009c00f0286001c1fe803903be24ac005836708960894071809f004a004c04f892b044a0cac0b28b23003e0056170827c801f001c495800b12421774540821b000e3b2c49683f51256070c005c00911fe003c4968015014224844618017001e24b400a863f124a24ac0328007065623fc050892102860ff401c81df064e027c0b4868b0042059c00540158012006c007892d118623fc00b801b125e003c496892b1d96001c0ef8143024e00e4591863f000e0cac0ef8039013e1a2c1fe8925004607d400a8daa80372484278800f8012001c014800f11fe006c44f802b1256231400bc77b002d00ae0a182550072077c04f832b13363f243458e53024e2872014c009124200a4007834711fe001c12a83f500561dec00d912d0c7e34a451789250c9223bc25684db006d00ae003800f04aa00a44908347013e24ac195801b225a3afc06588cf2309006e0219184801f) (ReplayFast.packedGroup 3 0x249412a85dd1cc614bc01d84a50bee363c5148a8d052e0a6414a80d90371004e49689251fca11940cc8001068a07dc0cc835d04aa122c1a28e9b1dca44f406c82c0801b46144e38007000600bc0078921225a227c47f864b0016276412a80130c7e193415b81cb0019004e0058011125a003c47f8921005e227c4ec835d000e000c12a88e50bba43fc896892b042a0cac84a8fbb148227bc7e0844f0b9a136c1094003a30a002c008892d001e24842ee88ff21ce000c07f401180123b2c490800b03b24612007c0090016122c04f8013001e027c497800b06ce122c00383f50022050c70381a1033e1dac1254013925a)) (q (ReplayFast.packedGroup 2 0x22001c003000202a42de400392420c3c490829d00020c8c12e84911bc61952000c6470002002c31f89250012027c09740018e3600340018011125a00bc007889f000e23fc49085dd21fe192c896800b0662293c4ec887f111209541ae8d29057223143bd863f124a00040cc89fd222e1f8400986b50c9a) (ReplayFast.packedGroup 1 0xc9232026000400290128003000400184910011000e31f80010152000c49286471712))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 22, ReplayFast.get4 done.1 0] = [0x8080408008000000880002000000000000000008000000010000040000000, 0x8080408008000000880002000000000000000008000000010000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8080408008000000880002000000000000000008000000010000040000000, 0x8080408008000000880002000000000000000008000000010000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 22
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080408008000000880002000000000000000008000000010000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080408008000000880002000000000000000008000000010000040000000 (by simp)
  refine peel_all [30, 52, 87, 157, 175, 179, 207, 219, 226, 235, 243] 0x8080408008000000880002000000000000000008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080408008000000880002000000000000000008000000010000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8080408008000000880002000000000000000008000000010000080000000 (by simp)
  refine peel_all [31, 52, 87, 157, 175, 179, 207, 219, 226, 235, 243] 0x8080408008000000880002000000000000000008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
