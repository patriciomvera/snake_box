import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x20238440861)) (.fork (leaf 0x18628c41803) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e41a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12581a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ee76282)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbc5712e0)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x125643274)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf1ddc256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c668cb)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe45c1380)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x149e8c288)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x133e604be)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1696cb29a)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x19a2b44688b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x110e1a268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x144e82502)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc3d802fe)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12ce52278)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12e82c)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x161ebc296)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb355f2bc)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1388c0)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x150e9a28c)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd2d9e33a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1408d0)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x173ee02a0)) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023fc4087f)) (.fork (leaf 0x13623445883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10de14266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdcdb2362)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc05792f0)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128e4a276)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf5de4258)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x15e6b5294)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728e3)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xe75c7250)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14ce92522)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xcf597242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1025fd3f8)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14f8ee)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8b3)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x113e2026a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe25bd24e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1448d8)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xc758730c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf225c)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1656c3298)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x11b806)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215422815) (leaf 0x12163b272)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee5d5254)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1488e0)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd65a5348)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13be70280)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x108e0a264)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x17a6ed2a4)) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xf61cc35863)) (.fork (leaf 0x15226444809) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ce12266)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdbdb035e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x140e7a284)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x11d80a)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126e46274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf3de0258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14a8e4)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63ac6d8cb)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe65c5250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14be9051e)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcd593242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134e624c2)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x130830)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x16bed029c)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15a2744680d) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x111e1c268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe0dba24c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x145e84506)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11f88e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13d8ca)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfb5ef3dc)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c868)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xb5563234)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12a8a4)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x15369f28e)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13ae6e280)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x106e06262)) (leaf 0x1be344678c7)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1776e72a2)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1348b8)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12689c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x142e7e4fa)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11e88c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13c848)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf7de825a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14b8e6)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb155b2b4)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b62f26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x129822)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1468dc)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xd159b244)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x137e684ce)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1035ff3fc)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x150870)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3946a8c5)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114e2226a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe35bf37c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x148e8a288)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x120890)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x132e5e27c)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xfe5f525e)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d86a)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb956b236)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12363f272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12b8a6)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x157ea8290)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13d673282)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x109e0c416)) (leaf 0x1de33c4784f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x17def42a6)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xea1cc32863)) (.fork (leaf 0x15224444809) (leaf 0x15587a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1338b6)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdb5af24a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x142854)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xbd5732e4)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x125e44274)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12c828)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x15b6af292)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c678cb)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1288a0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x14585a)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121812)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1346614c0)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf83ee)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14e86c)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c5d89b)) (.fork (leaf 0x19a2744888d) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11161b268)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe05b924c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x145683504)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc4d82302)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12de54278)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xfadee25c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1626bd296)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xb4561234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11e635270)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1478de)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x123896)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a66d280)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x176ee62a2)) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13623c45883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10e615428)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14267d4f8)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc157b2f4)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x129e4c276)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x12d8aa)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb6294)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3ac738e3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11a62d26e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe7dc8250)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14d693524)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x122894)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x102dfe3fa)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x16fed829e)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 49 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11462126a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe2dbe37a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x148689288)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc8589310)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e84c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12f82e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x165ec4298)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb8569236)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12263d272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xeedd63aa)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x156ea6290)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x124898)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x141852)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10960b414)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x153876)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023e440879)) (.fork (leaf 0x1922a444809) (leaf 0x185703604))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10d613266)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbf57723a)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b8c6)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf4de2258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15deb4294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe6dc6250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14c691520)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xce595242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x16ced229c)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x19a2b44680d) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13583a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12781e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x146685508)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc6d8623e)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12fe5827a)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfbdf03de)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x164ec2298)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb6565234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1546a128e)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd5da4246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13b66f280)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x132834)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x152874)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2744688b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110619268)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdf5b724c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x144681286)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc357f23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12be50278)) (leaf 0x1be36c4f85f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf8dea25a)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1616bb296)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb255d2b8)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd1d9c336)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1386694d0)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x103e003fe)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x172ede2a0)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de39c678c7)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xe3dc037e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x14968b288)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xca58d240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13365f4bc)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x168eca29a)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xba56d236)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a8c4)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf0dda256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1498e2)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd95ab248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x154878)) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd219c32863)) (.fork (leaf 0x13224444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x133836)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12589a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbcd722e2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x125643484)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf25dd256)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x15aeae292)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac668cb)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x128820)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x149e8c516)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13466127c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf825e)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1696cb594)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 48 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15a2744888d) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x110e1a432)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x145683286)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc4581300)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12e8ac)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x161ebc576)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11de34270)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xeadce252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14785e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123816)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x139e6c280)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x1518f2)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15623445883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10de14426)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdd5b324a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14267d284)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc0d7a2f2)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12964b276)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12d82a)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x15e6b5568)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3ac728e3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1378be)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14d69328a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x122814)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x102dfe260)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x16f6d729e)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x113e2043e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe2dbe24e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x147e88288)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc7d8830e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13165b27a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xfcdf23e2)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1656c3584)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb7d68236)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x121e3c272)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1566a5290)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x124818)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13be704de)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b264)) (leaf 0x19e32c4784f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x17aeee2a4)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 43 3 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 47 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c440871)) (.fork (leaf 0x19226444809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10ce12422)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xdc5b124a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11d88a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13b846)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf45e1258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x15d6b3294)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a8d3)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe65c5388)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14c69128a)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xcdd94242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x16c6d129c)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 49 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x19a2744680d) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x111e1c436)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe0dba372)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea19422825) (leaf 0x146685286)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc658523e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12f65727a)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfbdf025c)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14c8e8)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xb5d64234)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11fe38270)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xecdd2254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x153ea028e)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd55a3246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x107607262)) (leaf 0x1de344678c7)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1776e75cc)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15a2444688b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10fe18268)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdedb624c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1438d6)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc2d7e23c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13c8c8)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf85e925a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x160eba296)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14f69728c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xd1d9c244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13866927e)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x103e00260)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1508f0)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c678c7)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114e22442)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x148e8a512)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc9d8c240)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13365f27c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfedf625e)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1686c929a)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb9d6c236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a844)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf05d9256)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x149862)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd8daa248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13de74282)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x17e6f52a6)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xee1cc33863)) (.fork (leaf 0x19224444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdbdb024a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbdd742e6)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x126645274)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12c8a8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14a864)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac678cb)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14be9028a)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x121892)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x134e6227c)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f93f0)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14e8ec)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da394568a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11161b434)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x145e84286)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x11f80e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13d84a)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfb5ef25c)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1626bd578)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xb4d62234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12a824)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x152e9e28e)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13a66d4d8)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x176ee65ca)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 46 4 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15623c45883) (leaf 0x15787e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x134838)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12681c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142e7e284)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11e80c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a64d276)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf75e725a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb656a)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb0d5a2b2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11ae2e26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe7dc838e)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14685c)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xd0d9a244)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1035ff260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1706d929e)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 49 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da394668c5)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114621440)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x148689510)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x120810)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e8cc)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x12f8ae)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x165ec4586)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb8d6a236)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xea15422815) (leaf 0x122e3e272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12b826)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x1576a7290)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd7da8248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1418d2)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c264)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1538f6)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023f44087d)) (.fork (leaf 0x11e23445883) (leaf 0x15687c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10d613424)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdcdb224a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbfd782ee)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x128649276)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf55e3258)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x15deb4566)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe6dc638a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14ce9228a)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xced96242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1025fd260)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14f86e)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x13e2444788b) (leaf 0x63e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11361f26a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12789e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x144858)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc758723e)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13065927a)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xfc5f13e0)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x164ec2582)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb6d66234)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x148860)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd5da4346)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b66f4dc)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1328b4)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1528f4)) (leaf 0xee19c2b847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x19a2744688b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110619430)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdf5b736c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x144e82286)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c651278)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf95eb25a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1616bb574)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xb2d5e2ba)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x138840)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe9dcc252)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15069928c)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd259d338)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x140850)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1736df2a0)) (leaf 0xee1cc1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c668cb)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xe45c124e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14968b514)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x133e6027c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x168eca592)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbbd702de)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf15db256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x159eac292)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd9dac248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13e675282)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1548f8)) (leaf 0x1b23542c855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 48 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4741cb8d509b67081c6d94dd3823a0d1a6e6cdcd0ae53746150829d1a01373e0ac87849b9b14fc6e5c53d1b8d37262ff883d0c05371e30786091a0537162e1873d0bf5370e17c83be9b8312843bf4dbf861636f61ec83b29b6f19346db4dbb8cf219c43cf4db984d609b467e4db78c9e340a6dac4a50efd36ce1008cfc9b631e241ec8daf810206126d6c0eb01da34026d5c78907b602140c24da987b60eca6d3c6210c4a33fa6d2c3b31b47099c1328cfc9b431e343bf8da105b233f40de82169b431dfc16c80730189367e12e825b19f9357e30f8d5e9b3b08dc11e8d009b37307c6174d559aaa29e26cccd5514ed365e6aa8a749b2b35545394d939aaa29c2692cd2513213646692898e9b1f34944c64d8d9a4a262a6c5cd25131134b669689829b1334b44c04d879a5a25fa6c2cd2d12f9360e696897a9a6334c44b24d819a62258a6bfcd3112c135f6698895e9af734c44ae4d799a8e25526bbcd2f11f935d669788fa9ae734bc47c4d719a5e23da6b7cd3b11b534d669a88ca9adb34d44644d379a6e22f2695cd37117535064568d411a56227a6b5cd41113535a63be84389acf07342c787909acb199442286689ac71e0404382ed01b935863198d5f8d2a198a6aec26319f9356e26c84db0f3d35663c885850dce1b426abc0e10f0135565368d0b14dd354e4b384e712d135460aa87849a9f1e0406e8c4d01c53536039806c9a971d9c3814c538f1a085c629821e9a931e0c28888130a1d349e46988d51a4311643c34d2388c2022c3c44d3192b234244ad4d2d92ee25e408f87849a53259c3ea89689a4b261468889869a6711e43c54d45928a250c48b87cf123134fe49680d1125d351e6a3893f125a24bc69c8d471a7a34bc49f8d3f11da23f44878d471a5e34ec49f8d3f1282249449389171232242c47d8d4511d534e648087cd120534fe497892d11c61f144724d479a8e34fc69788ff1a7a23c469c88e11a6a23446998d251a5234b46988d231a4230b461588609a4334844374d239a4621f2698cd31110d34b669688949a5334a44524d259a4a22d2699cd33118534fe6978d3d1a7634d469b8913122a240448188fd11da23bc47188e511ba232c45e8d3f1a56349c44e889f11322234663888a9a7f22b445388a901aa34fa6a3cd2f1a7a34ec494892b122e24646a1890f11fa23bc6a2c8db11a61efc46a4d439232245c48087cb120535066a088891a0a222a6a0cd27111934fe25a87809a5f23cc68788f49a7b34ec69c88de9a7734ec69e8d2f1a56349c45788b11152227444f8899111a33144454d3d9a6e22fa69dcd35119934e669c8d371a66230269ccd35119d34de45b8d0d117134d64628d07118d34ce6928d2f116534966948d25114534a66968d29112534b66988d2d110934c66988d33185630a442f4d339a4221b2698cd2310f534be6928d2b114134966948d25112134a66968d29110534b66968d2f1852309c42e4d2f9a4221aa696cd2310f134ae6928d27111d34966948d25110134a66948d2b184e309442d4d2b9a4221a2694cd2310ed349e692887f1a4e34a46118c2110ad34a669088649a4f348c4394d259a4a349c6128c2310b1349e69088669a4b21d4691c77b10e134863bb88629a3f0024408800a9a3b0024407800a9a370024406800a9a330024405800a9a2f0024400800a9a2b00243f1800a9a2700143d780069a2300143d680069a1f00143d580069a1b00143d480069a1700043d380029a1300043d280029a0f00043d180029a0b00043d080029a071df43bc879a9a031dec3bb879899ff1de43be879699fb1ddc3bd879499f71d0c0054cf98e82002a67bc6a7001533d62d2800699e7168c0034cf18aee000a677c575000533b6279800699d713c40034ce989de001a673c4ed000d3396234800699c7119c0034ce188ca001a66fc463000d3376225800699b711240034cd9888e001a66bc445000d3356221800699a711040034cd1887e001a667c43d000d333620b8002999710540014cc98826000a663c4110005331620780029987001c20680049983001c2058004997f001c2048004997b001c20380049977001c20280049973001c2018004996f000c2008000996b000c1ff80009967000c1fe80009963000c1fd8000995f000c1fc8000995b0fd40044cab87ca0022654c3e30011329e1f08008994b0e9c0044ca3874a0022650c2f50011327e1798008993b07cc0024c9b83e2001264cc1ef0009325e0f68004992b07ac0024c9383d20012648c1e70009323e0f28004991b078c0024c8b83c20012644c1b90001321e0db8000990b06d40004c8383660002640c1b1001131fe0d7800898fb04a40024c7b824e001263cc125000931de091800498eb04840024c73813e0012638c09d000931be04d800498db02640024c6b812e0012634c0950009319e049800498cb02440024c63811e0012630c08d0009317e035800098bb01a40004c5b80ce000262cc0630009315e030800498ab017c0024c5380ba0012628c05b0009313e02c8004989b015c0024c4b804e0002624c0250001311e0028023000d31160028021000d310e002801f000d3106002801d000d30fe002801b000d30f60028019000d30ee0008017000530e60008015000530de0008013000530d60008011000530ce000800f000530c6000800d0005) (q (ReplayFast.packedGroup 6 0x3c147718f031d6e247c4828d711d3a349c6b68d2b1d6635ac44b87b511313c1669a892d1dc61dfc48c891d1e063ada69cc917123a34e475b4f03920202a44814e3d965e38f45984f018526374414f829b02e605d43ce4eff828e1e0a77ec67b08ee359277dc3dd023a39aa77cc0b1015e33f277bc77f0ab6115c6e04ef58f0a04dc08b8d509de7198c42086689de31e1408881631be93bbe3c081a7009a0372776c30519f93bae07187809dd3315c6804ee78e16210c3814eb39d6622aa69acd35126d38067008bf29dcb38045f84ee39a6a24e2693cd2711ad3a7674e88e698b31e3401e8c5904313b863c48087034e3a8a76fc7030e0e38e42ea84189dbb17843c64edb95be08fc5704ed9942e14ec50c4ed7965e19445984ed59a9e3402769c78d042e324c10c4ed19a263402767ca531a862942766ca25144e285c50c8a0d0fc22812765cadf0c222b82764c6570f3d3b1e10d878c9d8b04741a74ec38f1a087c3d9821a9d831e241ee807f1d45395e72b84370f013afe38d8e929d7b37241a787ef06993aee0ae87849d73188c3138dbd9b7a1e4a6a0c3dd1d4535e61cc813106f134fe27c850119fd350e3c58d43035a1e126a1c5710f0134be22f84bc9a7b0ae4328878e9a77140c2828cfe9a8f1e44180837d065939ae1ce8e6a9aeb341420c4d778f1a16ac38c85e49a6318b43148cfe9a5b1e046ab87c301cd349614f829b0f3934a6333884d0cc53ad675a8d291a4a34b46c089751a6235dc6ba8d471a7634f469789551286255c4808d431a7e240c48089451286234c46a80b309161dfa69fc8db11de34fc4818901128a250c47188e5019e12a43c04d3f91fa23ac47d8911124a34fc49d4d759aea242c6bc8d45124135de6bc8d451aee249449e8d4712ad34a6753899e9d6b26cc4d88eb5134234a44d14eb59b0225c46c48d911a6f3a9c4ce4d819b0234dc69a893d1d6a35dc4934d3792a634d449b892d125e25444a287d1128534d675a89231242350c75bcd73120d3ad66b98d75121935ce6b98eb51d6e34d469b8eb31a813ade69388d89d6b3a744744eb39d661e04453843711513ace4538e5711513ac652f8d1514c13abe54c8d1315353ab655385c9155139c6738878116ca0bc45b14e7196c61a945b24eab9d5639c43c88bc70e562f12755c78d1d5639c43c88bc50e5a2f1a755c783178a0e3c5e34e71978a39145e34e019c022fbc7318bec9c031e447008bef1ce22fb2700ce010f2535be6078d1d18213aa660b8d1f183135de6ba89111aee3a7469e88ec9aeb35d47548d271add3aa674e88ea9a4f234c3c388d51a4e375c3bf4ea793261e2c28389949d4b2a340ef8a8a9d4706143c44ea18226058c0ae4e9f8f0a059c0248dce9d3b238c69188e49d37107424e4e999a06343c6804e9783ae08240dd4e959a1607fc0df81ba9d271c2c42387049d2311ac20e84189d1f16ac38c87089d1b092c308878c9d172ea41b08baa9d131e4436888390da53a1e740853f1bdd3a1631f878e9d0714dc3c34e818a86151c6e34e7f849a09146804e7d8f1206340c2807f1a02065c0c9879c9cf71e3401e824d043139e603f8d009cef285c50c854b0f0d39d65978b311c4e196c3c74d5d84be3572739c18f0f1139c61e58e630f2139be1dc87929cdb0a3464782929cd707741a34e698d621acc67f4e678a1a1e0a732c4ff0f15398e3aa87869cc31e042608cdf1cbf132c6814e5d8f1a087c629879106620cb464d8c791a01396e251877e9cb316ec2e08cfe9caf01543c24e5586ae0d646804e5386320c5c67e4e518f1e191441c864699bf1e042608cdf0979393e320878e9c9b1b343c84e4b97521bac5d54e498cb219746814d4b8cd620943364e478e06391c17c82ff1a961e4a723c6b50f2139161c587210f19390e0ea83571c830d443ec834a9c0f094c7034de58c72379271fc5af19fd38065f68bef1c021d243c74e3d8caa194c6814e3b8fae056a71cc6bd0d7633fa71bc9cf13c538d634c866e9c67205c2634e3181ca1e02717c6490f1d38b617c8e109c571e146fa87d91b9d38a65ec8d1917b5389e59782a3166138960d380e69c47039c3c04e2184a60ee270fc7810f820382691c0891a461e0270ecb03162d339e5b78d1716e138565fc8e149bbb00ac017802d006234346ee878b0f1a1e0c38f877f0d0216ac2f086090abe339c6818ce108ee127a706ce0d0f19386e18583b29c331fe41dd4e1786020ed26eec78d1bba1e0a68dcd1b1805385668d8c009c0b38143c74e138dca1b8c3cf4e1187920ef2707c785067e0cec0ad4ce78f06157c6734e0b839e382a706c5f10bde1782673c4fd19cd382e2c6879099cf1e0c2868ce70a153826246848f0985381e1e483b69c0b0a043f482829c072ea41ad8baa9c032fb41e68bee9a372ff468d8bfe9bbb37743bf4dfb9bf61e026fec68108de1a746fe4df38d0237ca6ffc5310a5e33fa6fec5b30ccd37ee25e881d097d37e627e870a9bef0fc438384fd0f1537763c5855f1bb937d60af87849be711bc6f8c6990ccd37be305860d0f3d37b62cb85fa9bd717f441f85fa9bd31dfc2af8ddc9bcf0d343f7834e9bcb18dc67f4de38b561c1a6edc7830abe13f46ed4de1876e1e4a6efc57d0bbd37763bf868108ee12726edc783084e1c7c2854dd983fa07dc67e4dd780ee116c3c74dd58f0a) (ReplayFast.packedGroup 6 0x1e3c33b8e4e9eb31dfc7ac87bd1ea940165c58b9ea0072e2c5cd4d2796fe2d6c6935001966a2d1a7ffcb0b16493ff65858b1e9ff72b9457d4ead9d5a2b3a700cabb159d3abe55d8ad49d633ac47574d6f943a28c27d9ca1d146d3eee7d88a089b2b27cc5044d9393e6283a6bdcd7b13c53a9e75389c09b1f269c4e04fb99d4e26ea7dfc9a713753f167e18fc516913f0e7e08fc3166d3f067de8fc116413ef67de8fbf16193ef67678fbd15f93b3e7528ecf15cd3a967568ea515a13ab67568fb91b1e364c5414ead9d5a2af27dccfb91b2a3eec5244fb99f6e3ee45194fb79f6a3edc50f4fb59f623ed45054fb19f623ecc4fa4fb19af63ec44f24d7b9b0635ec4e84d839d4e360c4de4d4d9a0e30dc6cf8d4c9d4f362c75389a89d5730cc6188d05009e37640144e99849a185c30e82451d3134762b28d1d0d0e1cbc3a887729ae71dc43994d819b0235ca74ecd8112663a74755894a9b1736046c58d6f126938a67148e009f9738a47e54fc79f8e3f2a7fccba7176d3fde5d28bb69feb2e9c5da4ff3974a2ed27f8cb85172d3fbe5c28b949fdb2d4c6954feb965a2d0a7f4cb2b16853f9e5968b409fcb2cac5a04fe396062c627f0cadb15e13f7e56e8af09fbb2b745794fdb9afa2b1a6aaca3d1aa93f6651f8d549faf28545144fd5942a28aa7e9c9eb13fd3ad675a89dc9fa33ad44ed4d739266362a6c0cd811ae624226c0c905123d366e6038d9a9aff30146cd4d89980e302a6c8cc0518153f3e7e789c49a6f3f3c4e14eb59f9e3ad44e34d8d9b1a26aa7e7cfcf1a6e36446c48d7f1b0225ca7e7cd8d135d3f366c689ac9b3730246cd4d1b97f6346a700cbeb1c013f2e5f48e009dcb2f9c7724fc997ca3b92714cbc31c513f1e5e08e289d672efc7594e71977a3aca6b5cbbb1ad534ae5b08d2a9adb2d7c6b64ce796ba339c7388b6899cf339c5ba4fc596663f0e58e8fc196123efe57c8fbd95c63b3e5668ea59d5a2ae26beca891af936165438d849b0f2a146c34eaf9502363a756cd931d5a3abc53f8ea5151d3abe7578a9c9d5b3ab45554d55949e35526ccca4d1b31365e5258d969d63291c6ca4d939f76364c7588a451d9e2952758ceb114c53eee5178fb994363ede5038fb593e23ece4f08fb1939a35ee4dc8d839d4e26926c5c9491d393a9e7558ea71b16360c4b589471af53a9e75389969d5724c46b7c905123535c644c8d709d53225c6b84d9b9b363aa46b78c149d533aa460e4d9b9b363aac6b78c129d573aa460d4e299c522f5c7558bcc9c5338a45f04eb39d662f547558bca9d6738a45ef4d6b9ad62f4c7558bc89ad738a45ee4d2b9a5639c45b64d2b99ce2de26b6cd6d1ce22daa6b6cce716ed349e6938e7116cd349e6738b729afb35f46938ea5152d349e7578aa49afb3ab45594d859b0a35f47528a949afb3abc5514d859d5a2ac26c3cd871b0a3a945494d859d5e2a826c3cead155d363e6c78d871d4a2a426c3ceaf153d363e7568aac9aab35546c78ecf14b9363e7588a6a9b3336646c78ecf14b5363e7588a689b2f365c6c78ecf14b1363e7588a669b2b36546c78ecf14ad363e7588a649b1b36346c78d7f12de361a6c6cea713353a7674e8d8d1b0a35f44b64e9d9d4e26626b8cd711d3a349c6b68d2b1ad63aca7d7c4e90f0d3eb62148ee30efd3eae5ac8b571f562d5c16d8b589f5719f43c74dcd8d4a0bc43c04d159a2a15546e64da58f260f5c6d24fa99a1204dc08b81029d932cbc5988e751d913e9e68585b90b3215e26f1c71f1bc53a5e6858e969f4b342417e810702053e8e68380a3010201b2703ce070f253a466828e909f43341c042806c9f3f341c039825500d9382670487809bef0fbc6fb4f9d8f2609a46d44dbf9b7e1e4a7cdc2930fde0a527ccc2970f860a427cbc665104619b27cacd1106b2044c0b1810902553e4e3c983bb0ffa0eda70fce1f1c613e4668780a09f1f0eec3c94f8d87661e4a7c5c3bd0f253e2628987829f0f09f43c74f859a1615e27c1c6cf0f213e0668e83f29eff03243bf4f7d893a1dfa7bdc49f0efd3de6323878e9eef190c3c74f759a1606ea7b9c6450f1d3dc62f2878c9edf178c3c64f6d865a1e427b5cd0902053da613d878e9ecf09fc3c74f6585021e3a7b1c2850f1d3d86141878e9ebf344427a4f5d9a0e01b27adc0c30efd3d66066877e9eaf03143bf4f55818e1dfa7a9c0cb0efd3d4610b878c9e9f34140144f4d82b61e127a5c2150f193d2668981f49e8f0cc43c84f45865e1e4268ccd1907513d0e0ab87849e83053c3c14f3f82921e0a79ecd0d00c93cee0a287829e73052c3c14f37829a1e0a79ac1890f113cce0c587889e63061c3c44f2f831a1e22796c21f0f193cae10e878c9e5308643c64f278da21e42792c6d30f213c8e28887829e43142c3c14f1f8daa1e4278ec5df0f193c6e68e87729a3f347c3ba4f198d961e4278bc7450f253c5606f87809e2703743c04f11876a1e4a787c4c30f013c3625e87809e1713143c04f09897e1e02783c4c10f013c0e2a9878a9e0b347c1fb4eb786ba0d8c3ce4d398f221ca47318e4c9dc7010c020878d085a1e0a6bfcd7f1dc625344a789451286351469c8ee3129a35144a18945129e13444978933123a3adc4808d33120534e63bf80f30f0224b4499891d1d6e34d6480848512053b8e7718d35125e24b469c8d35125a))) (q (q (ReplayFast.packedGroup 6 0x429c6b88ea69f9f35c47e74fbda14e42cc6b88fbd163d3a966b890b3214e3a92756d0a71ae242cc7564fbb9ae2429c7dd4fb59ae2429c7da4fc1a14e42cc6b88fc09d9f429c6b890b31d9e2bea7dcd0a71ae23ee28a8d0a71ae23edc5184d7b9ae2429c6bd4d839ae2429c6c14d8b9ae2429c6c54d819ae2429c6c04fb19ae2429c7d88a0e9fa73f447e94fc7a13e3f1a714d09f1c513f2e84f8fca9d67427c7594e71a13e39c27f8cea91fe13fbe7548fee9adb446c6b64d2ba2362d54695514f9d522e028a6cea91705382e238847319fd359e6b38e0b0f1d452e08d8f6aa29333f46ae914783b60a328a2c11d1e5d450e76689ed13ed450638887170f3d44fe2a485451a0544f628d87869eff3d4c3d88f7ea1831664860513b8f02029c7754f898f063e244138e66a2732b7c74c8ae0a26f1e3401a904e9baf375c3c3513583fe081467e51338f0e11542a38e82a263251426889429a8b1e3c5838e271a8944be3c483dd023a3cc2896cbb11766392c5cc8b9ca2571e0c20e85631e4144a65d491111755449e8538d71136e35ea892c23904761e72891c6950cdd4486217841b1ae9447e08e8ebaa23b427c5d190e91ff23f2c73890139a363eae7e48e15223142d669d87029d6b0fc43c987690f15445e1cc83a30b66437e38c870c9fa335c47e890df136a354c88b8eb4a1bf34dc75a4d53a1ae2682754cb7b20a62df26b8c9671ae2259c4b48ea91aa61e1a754c10b0f0535c63c88faf12d1427e84f8784a14f429c6b88fad1d51429e3c190a71ae2437c3bf842b1d51429e3c68ea9008a35c2859d0b30f1e429c85a878ca2372d645ab911b1f56404c3c6511ba1e61dfa88ccc0d1b35445e6c68fcea22b07741ca8346a2271e4c1eb8e2ca2231bcc3788d02a21f0e7c1cb8706a21b0b5c16e879ca0cf38148338d00a217373434b8296a0df41bc3c85109873e0e5c386510783aa0a747cc5105928a03cc4a1510388fa120467f510180663d3a690cd2108ae3d8272dc77f0996109472d88191ef543fe26684cf0f3d396e72d877e9cc31e0468184331cc137766ee80471e9d43f61cb8378a1f7167c37050f98e5643de7228790a1eb07647ba50f3a1e61a3c16d878ca1e71a343c750f189aa134c3cf50ef8f1a371c68185851ee143b603c90a8a1d72e8c7fc909d21d3380c5d850e7849a3d2a872c9c902ee272a871c11306b2379a74ec9b71f7d35165878b23167136066c08d451d39438603a901ea1bf3aa47718d70a1bb2afc56950db9392145c4e550d997521bcc5d54e058f1e01d41508e04a1af27240b589caa1ab2cbc1588b30a1a71e0c680901f21a300e483450cf86961fb41a750cd8f06138428b8f22a1972e345ce50c993de27da863c5a1052d39265978e49166143161c18d189c9f1c7c3824ce39c5e338c72750c383b60d1a860c57d1f0942fe1cf8784a17b01ec7c850bb8bfe20ec30050b9886617fa85bc0491e8542d653d8e0b14f9404e5ab901316b142ce53d8d6714f942c62c486d6a15f285c2a28a189aef1e342c48d76a15b16846e250ab928a250c07c80fd1a0142a60378f5ca14f29ec83e8a7ca14b01448174cd99e42336479150a397422ec2850c59f0e7a181269ecd3d1a01427e5e7839f17a142767e38e711a363f246c88e151afd426e2cb857f0d623e1284cc9f71419425e1aa8393069d33a67268ce91e3d42563c6871919b7162478ecf1d19b63dc272dc4250996396a849c7910e321aa482150918f02132422e8f0ea11f0dfc6bc508d8f1e16243a98e4ea1171dfc22b85631ef942263c483dd023a3b8280bc757202e1e3a843c61b0c321e7a821c7912076410a828cdc920a1421682f828ca1073e34840c3db0f1141fe05580ad19f941f66b381cb0f1d41ee3c4807f1e6241e66378c6b1ea541de39b87110e193e9e2c18fa6a0eb1e341c0803f1ea141ce79a87d71e6541c605580ad1dfd41be27186f31e3141b6389870ca0d71dfc01c80fd1ea941a63c18f3f0fa63d02833c78f038e0a747b150658f063b4c80f8f3ea0c7040407f879ca0c3107c6ba505f9a46021c786505d8af616447c2505b85ce029c1664cdd8ad615bc7094cdf99be3c1c66e903aa0b313ec27b8cfea0af10846ba505585fa0bec67e50538d860c543c95051823a0f7477d86030bfe077c1cf8346a09f3ca43f38f2aa09b34446e8504b8f1e113c3a99006a093120c3bf855b099211443408dc0a08f1e443a985891f05401e3c78589200d41163bf845309923702821c7911e3e3c942c284e31a0533ce7928cf31c99410635586ad19fd40fe2bf8f84a06b1aac81a503d82da05cc6e8503b8dce1ba468150399a421dfa739c7891e5e1f1c7394e3b8f0a38ec6e7503789fa1c6c38750358b023e9a776c3031dd940ce0d281a90f3940c60de8f74a05f00cc056812f1e9d40b60ed8f749c5b38b43c9502b8f260f6c7c6902982fe05f467e50278f1a00dc80e502582c6059c6e85023837e33f4083830902fa408608b8f6a9dff0c4c1888cfc9e773cec3ed8efea03f058c0b38d00a03b1e340e483891ea1406e27e871f1d2540661e483bea02f398c1e687909d7f13f475f5015806a04e47a7501385be1a2c3c750118422084c67e500f8b2e3e12806c5c70cc5402e805867d05b61e3a805c6830f19359e6b3858b0f19402659e8b3f1c4e2c8c5828b0ea00f) (ReplayFast.packedGroup 6 0x493626b84dd1a05492e4248668991f322c6478f60a493327464b8f60a48f146c29385290f121e4c1ec825907de386a922c7830ab24572921c3d91ba549068d98c30a47f1e447c188371e4948f62948786a47711ec23f8cfea47305a40b2879c98ab1c3441587029a9f1e041738d4e9cd739ac1ce81dd10060d22626cc4d18aa3d0a91bcb1317622c9c5d08b3d243646c28decd31237948d612991e5237a1e3a919c57d1a623e12918d16d1bca198a917cb3916763b5c58d8ffc9fe3095c315878e9a7f32cc69f4d87975a3aca66fc16f02ea3742748c6330d2e198a69fcd3f1d213f561eb83151cd53f5e7eb8fd5142e28645088a050fc2280a826c6770c5619ba670c5c70e093dee7bd8ce11ef935668ed8f029a6b1e044968d351b01398e2db860d0e6e10d485d5043a0861e4481d8e6310521d4c7938d590b1a340c8268f6299bb1e0466e8cdea29b1e44709879f0e963e0a76ac7811aba0b9c7368ed4a10b0f6c842511ba2364532695cd2b22993fbe6958fee9b2f365c6c34d379a6e275a7e7cfcf13b145368a68ff09afb45345c94ce799ce2cd45a64fc59d5242cc8538d711f8936166c290b31afa2b22916cd851589453e6c28ac299cf339c8a74d6d96a235b2915d22b0f0e15a40d1877ea4571e0c2b38786a42732ec90951f1996a47c285ecc4521794876344921ca39f09848e75175820a45d2860c5a72181426e2d8909a9f4f1aac7d350838a4e1e4c294851b210535362938786a02b081c80a4e118d721e4c35486bf1c221e42762c3d91d8930c66188d4ca203013488050f5862243d2818c201061a40c2914c6171cfe187484f51858c6e46128dfcba917563a2c8df522785f6097c0ed8e94a44b323464d8348a09f413c3c650358c5240d26c7cfcd1b1d488e33d846f0cd148862e385c519fd3c5e3ac8f16a43f0c341878cfca43b115c90e4f6f884a3dba90ec5890ea6192a90dcb4f1ad9484e9098790a43301447a752178f220e0c1aa8f46a42b3eb420e8f52a42740ec2718f82a4231e0c20e915ca41f0c1c1848cfca3a347443c34d3385d20b328b6d16d1a661dfa718c7811dd61ee4718520da2363fba880c0a5025e4402905d1ed23e61e72904c67b0f1d481e354873d206d48165c38791200a2ecc7e58d1b223238547e48eb3175a2ebc7258b992005480e59c9201a29e2d2c67351ff8abe47da8fec6ed175541ce839878899d733ac68151fb988a310c4a28943215603d43bf91310f0144b63c88b87171a2e8c7fc8fc71a36446470a8fc9225a39c28efd1e51aca19dc8ef51f98e9a3c6a8fbc8351e0547d62de91cca3e72b7c7468ae0a3e339a48f7c5811f0947b65708adf049247ae765878ca3d32b7c3fa8ae0a00340047544fab971e2e8c88e8ff9170e3f1c8028d1b17663eaa8f2c62f23c9479e69491e584a61e3a7d5ce711f55478e2e28d3aa3c31e2c7818d43106a3cca8efc2530f1d38fe2da8e3e9f1f1e4c78887fb1f1d477624484871c71476e3b7878aa3b3140c35e8702a3af1a6433d866e9b8b167c6e25017a02e1e1a8eac359022a433a8e9d1c919fe17143314f7f9efe1dfa8e8c82f1d05473e129878f0c5e3bf28acc77f12324562750cea10f094736336881f0cc542f66d690bca3970d1c648834ea39318c431a8cfea1eb096c0de81f721e9471e01a8f50a38b03bc0788eb71b59470e24191c29d9b289c7668a031419470e31986971de5470620e8d74a37f0d9c3ce51bd8cf619928ddca17227e28628dcc78d1d8e1f9479451b782f205ec3ce5171a2e2139c3c151b581063d728d9c0a3014a33f262cced318b234028d8d14d172146be2ae87251e3546b63f28f64a3570e5c1a351a9872e0d3a8d3cc4f1a014696244848719fd468e3c781c723393c4e78987c91e293ebe3c88faf1e3146860ef8f989acf0a4c3f58290a0fb41f46b3878ca33f16e4693519d8f1e3d8c3de8f66a18f166c863519ba01619928ccc0870525465e0438780a32b367476350398ab6115c7be4dd79bae40e28c9d1111a1a34028c8cd170f3945e68bc8784a31f34341558d00a31b04641a3518b809234028c4cc790695461e2cd8f84a30b1adc81f517d8b3645f28c1c7891e5e1f0479a51818f0a3d343dc8ebaa2ff1e3416c9074a07f16bc81f517d8b3a0d1a8bdc5af1f0945e60249177834e35426f4c77f084e37a28bac10f026a3daa8b9c10906b20cca6abcd5718c63c4a8b8c10b1f5e1e428b7cc691a9e39b4680516d815212143c04cf595962ba45758ecb156e380278ecf711e3a33d46814c698f0203ac03e8eea9eaf3d5c6348f54a2d70bb48b4c0870519397e2648e5ea2cf1e04783881b1e1545962d491638d02199a8b0c78d03863cb28afc0ef01e21e72818c25103b640c28aec78309ca1c6c790515b8b7a349a7cfc0851f3d385e3c983c91c2d45666c08d8b220a24b28abc47f09f610d482b4d398f2215fc69c51558f1a3d2c3f98f2a9ed31e3c7b487f71f0d349e34c84830cc543ae3c2811302c63d3284fcd111a05427684e909f21d542763c8909f17463fe4896909c9b1b35c44db87850f06268c86b8d8d137e274a7f6d09f2139446e88d8fec9d533aa488d8d269ad7427c6b54ce7a236339a7e6cd711f993ac68598eb09b0f42cc6c34fb79ae2429c7db8a369b0b42cc6c24fdba1663f6a69bcd711a6d454e6b88d8c9d4f)) (q (ReplayFast.packedGroup 6 0x4d1e3b684830d324cf29a2c19f1e7d405602680a520294d0e91d8cff086a35d2860c6bb21813a1e0be90209d033a047434e979d2e33f2755c0351d554d060438f129a971a542de8d4aa67f4ce47fe533d8cee16cc337533b8a4a33fa99cce011ff54cde2be9186a66b332c71c53338c2e42ca998c78d05a63d42997cf130f014cb62938792a60f3964983532b8f26096495652e5942e4b9450c53298a4e1e2a993c26105a6416a6d4c2611b514c962a0879e9d0b162474251d1a3a21e1a91ac261246940de3549036a3a31d4c27291d099af335c6e053238cf63df2807ce590b021ac480753218b02403a6c3cff32362361a759ceb32025423622b908ca63f4b94680531da1aa340498dcb2f05562cc298cc7190b561c3a98bc6a31a3d4bfe30f92fe9c9332f47304d8797422e345d88b9d1b0e404a8c7cb2f166243548c78e48a59f1e442c392cea62b488434b866e9f87343c6814d718b7a475a756cead1ff5429e23a841f1ef942ce30088170c093aa621a90609f8b185c68152e18f260f041e78f8aa573389c5824e979b463a5a7e4cfc91c2944661e083c50f39337e66f91189f57337c7d5520599be4812928d25125724b847e2522ba4a24ae4970922b1d5242cc8538d711f862d1a6aad25119be3552896ccdf2259427666f909ca23b337c88e5127a5c24ae48934fed99be3fb27fdd2511ff53ede95c92e11f6d3f8e9288fe29c3b494470e4ea7a5723a9a7ded25125724b849158fbc9d4b4ae49708ea49d5b4ae49708eac9f774ae49708fba9f6b4ae49708fb49f83494497092b924563f027dcd2b91f71454695c92e122a135ee95c92e11af5360695c8d809c6f4b8471b4fb1a5c24ae47d84fd3a5c23f4a7e8d2e11fa227ac5004d1b99be346a70accdf1c294c4e9288afea6234b844f4530fa5c2279a986d25116014b2669d870ea6174c2c3c692c91e594c2e344842b1ef94c2672c91f0a11b1a2484652ff8b7a4bfa719ce331e1d4c1e3508dcb886a17ea743ce871b9637ba982c46d1cbe129a964d0f325914c0e33d876d08ee1992980c1071ed549f601b927ca5ff19ec3b6847722453ebe3c0846d0d4242447304ecfa5c2494495c8ea51ff64b9c767501399be3f2c8095111a4de343c8884f83a2e23e0c4298faea5fb1c6c27e8704a5f70f748d552f98d3216f43334fb39f66365a97bd0f90e094bd60898352a5e71fc47a552f18e321abc38252ef98fa3402976c2eb1e094bae08781051ed54ba63c683891e954b9e8f48aca99bf2fd41ef8bf69d9b284c766503da07a337c6924db59b8220546da52e58a7606743c452e382661e12810c10720413dce3c7861f0cf63dca970d23d13bd450e3c48a051422450a96fc79304c20f6c9524e178f260fbc12c8e16a54b1e4c9528f8ca5bb03dc78a52db807a08f48dc52d9a3622e8296bc5b90b7e33fa96ac79306024b4e3c983db1c0d4b467d68f50a38f0b648e352cf8f221b9c78f4d478f2207246a352cd9c024b2e6b78eb09f5b3eb40228782a59301147be52c798ea31f473952c583923cb2961c2950f8e0a5a960ca170332286295fc77f00ea0b647bf4d83a5721e0449791051b054a7e23b929ea57b33fc8e48f84a5770f6c7705159a5721e0449691311b05362e95c8d8b22b14ae6480916d120533ae4fc8a0d19d548f691e878a9c430f6c71052b78cee4ad66988f96a5671a6430352b1a29e2b5a957c78f0d12115c74252ad87920c0470b87df1f1545ee318917aa55716c42db8cfea55333f4953c08505194a964028e6ea547148c2928cfea5431e3c742884d1eed362e6c58d81226224ba94fc55f1e0537fe6ff878aa31b3bfc0ee918ca13f0aac32c909ea53b1dfc0768f58a2d30f748b4529b83ba0f748b5529995be39fc57052979b2e288451a529595be48a4570529398f6340291bc253246d4a4614687f7051d48de6e89107052601f46804d999cae08a42fd4c6d9f0e31b47b14fa582363e926cbd22b1b2d3f169158fc49aab48ac7eb8a131aaa28947ed8a391fc2366470e914f1fca2b5c9068aed1fe62c0491b8fec9d6348ac758528fa45636627ecd22b1fb14a369158d549d4b48ac7524eada4563ab2767d22b1d9d475e23791d6a5171e3c6808dd103863d82944c46f0d0219ba943c4e31cbd4a161ee925580fe0a4284fd09f1a0143e687c92550f194a0e11f8f28a5031cf4386527f85260a446e681df0c0949f6058804d1e9d43867b18f650386438293dc3c3078e48e293ccda31bc13d663bf80391eb149de12b862f0f1d37f63b68dfc98bf060c0c08d5098bb317462f8ea2a4eb04741a95119961e2ca47f5920d1fe63f1c68d91191c2a3f247388bb1174246c490d8b3d20123b5c58d50c9944a3b3476c90c8a4e71acc75f527184c23e2a937c36906d63402936ce6f06e63782935d13f0f0d49a64e48519139542be8578786a4cf2b7c30e8ae099d7288c4f68d94a3270dac8c94cd999b233ac79152658cee16a46a55171a2e21e1a931c5570ac21e7a930d00b0cee41d28c9c369232534d669a8fbea4bf1e446a3837d24bb31e47a351ab823a46aa8e1c76b2385496e85f873d2485462608a9188a4b316f46af5257873a490a92ace45071e1e4438d8782a4a7021c173828ca457290c9158a409f9f3f3c4db89bea4a32bdc57a82570c5e1e3a927c47320c13c6678c88511c99) (ReplayFast.packedGroup 6 0xe249da936ca26b44d467e53e7a29e4f9a7dbc62d1a763edaa07c7190b564db29f8c77f08e64fc2a06c6290c5a502e69d938ca81300fc1698f54a14f1dfc34490a69b071dfc48c8d82a55f212c957540795da4c32a02d2cb1db21e1aa01c79305f20f5c6f04d979a56365aa00cecb156d33264268cc91a613b7e76f8dc8a14f429c69853ff95963b2c99c4e2f84064c9a6cdd37d1761346e68d8d9a9f6f16cc3b68706a67b1db4241933ca72b48f42938f8ca1a305f47d251b78f064c748db90d0a33309848cc4fb39f664e547db53a1807e4e8278ec1df0b3e494a8ccc2e72331338e6718f1d1c5d38d62418e34a7fb2ce46b64d33814e34ca9fdd22d15ad4fe659d8d6c9f4705fc7d153f79df234ca9fad23d1cdd3de62298f78a3330f6c8cc53f389be39329b3c78907b605f49b34d939b264e8a6dfc17f1b7d35fe2c091869b2336446bf5261a4c21dfa953c3db254d49364a2924d12854fc63bf8689083e40e29f7c34106763e32788c8071e214fb62918786a6431ac499053eb827638aa651c78d070a328a9f4cd811f7d4f9e56b93e595da4c426b5c2611ad54f8e6dc8dbca7c3138c2a28e82a0c725148318942a007148c3c350a396523ffc8515389a7122ec26b5c3d71f19499e9ba931324ce38048dd92ca9dcb0f0c7c94e29971e2e745d98e711c52346c6cd8ee51ad62eb45d78e03170e400a9efc2531a4a0a4a9eec69524c94f6e5948b3ca7b3012472a53d7810e38c27f1c78924fa33f46c4c17f1b61403e281900f1a7536c63c481a71b61361689f8e82a3272ea48c98baaa6a335f48968ba11c062ec47fc9350a1c31e3c16c90e0a31b30dc619918ca48330dc61c9240a46716bc65b92329d5316b42358ea89fb33f646c2528da51a36127edd28d1fb5346e68d8d889b23346c6c8530da61a3f8a9ead30d16294c469868b129a6f34dc9884fcf9f9e4c42947ca3b251d4c3e4ea930ea7534ea43c453d38a361e2a93fcd6724fd4f4628d878aa79f146c3c553218c424c82853d0a70efd4b6e96d878ca5774aec3c451c7a38e1e32956d2ad0f25388671087929a7f32bc69f5213997e484a8f8ccb323e142f662190bca79b0bdc098837f21f94f2e28d878a9d0f0c247434f8187d23e02755c0a51d554236846878e9f073e0c3c84db59b6a1dfa8abc5ad22ad45d61879174a5734ae46a253c9a36244b2758c03901da059c0248f3ca7734ee475853c78cee448a9e2c78122be44ea851cb3d1672428a689c9451286344c855527d840a49f292cc76d24b1439e01e90e6a78704bc0968cfca2a34544758527d825e49f2985d30b0efd4f063b685bd0e054ef613693bca77f3a8c6328f2ea77b36e49078e86a6174c2c7634ceb94423eca9d1d3a319d5365e6be8faa9f6f3edc6cb5039a0721dfa9ddc7910e32162472653258d2a4282983c59f260d47d634a91f4a67b1a5c99e4e77942e286473b93249ef3193c7bc4e379c6e364a9dcc9ed22a14ede33b85b30cd94c5633d846f26294ed63548790a497492c33553b38b5634ec9a185d5221d4ec69c1902ca75f1e0c18e83211e6f3cdc3d88f389b1b3634987531395d64c4a9c1c7190a0614149559382a75b077c95453aba03e3ce29d4c3d704c21e0492981db05ce021c95d817d02fe3be47779148a61314149848d3aa74f0be499653a5a03e38aa9d1d39514414e861698220a73f1e144db90d71d9d4e767a4901e9947328c7a5521da11a1ffc90e5373928a250c9b990aa9e8b1e447a387d31e893e061c383c505aa06847c05021825a40829cdc17f1b554e6603a8d009dcf38e477353978f2609849524d639ac61e029caced9140935be6b78eb0a36b01cc8da4d139a2649329c9cf130f014d069a08780a6671654999531f942e28640cc931e9d0f04b47434f13810e069c7895391942e28648dd819d03323b429c7d21b236244729c6c76d0b7a40b29a2c16526894e2e6be8ba09efb3eb47be4d699cae35a26b7d3611add3f1656f8ae124ce3f129c4cba11ada46c2664ccc91ef9335e66b8f7ca70f1e144db90d71f694dc64d187830f0a26dc86b937099eb4c4c8f48cf4a70b2b4c9ba50dfa0a6437a9c1ce6926d94e065978b3105520abc3ce50df85f2437c3c8537f94724a3a9becba924de2eaa84fc2b1213d4dee3c6803f2661451e1eb8cfd1b46451a9bcc9d3261d40b638388530e0544d689a902ca55335749545377846e4582901cb8716362c9c7f5920d0f222c3c8048b2324362e1c66f91b117522eac86c912d06d6463c90152a784ce4a9a9bacae92625358e0d38d62a6e734449264d658cee46946b2519ba662466c7a853719f7e38da9b7cc6518e6359a8dbcb2f16624c7415782a9236d4db6384882d0e194dae38c86a91fda20b438453698b563a3a9b3c1171dc14d9671b89f8a6c71e0449691311f614d8671b8d94a6bf093c9aecdd11cf138565978b3121aa427a772cee51c294b369668ffaa6b735bc7588e01252a3fea9accac115a5427e32e909e9cf30a5c14981d11cf14d5e51a8d96a6ab075c1465353922e1dfc3c0892d22623eea9a8ce7120254d3e0438eee9e5b3cb43c64f7583ae3dd27f6c6a921bd3cb679687b71e55428e7f78d6d1fe646c48518feca69b077c1464e8f8d523a3c39e882d21bd3a3e39e8e8ea6972ea48888baaa693469492c52b996222c8c91792b91671)))) (q (q (ReplayFast.packedGroup 6 0x167c2fd4f6798e631ac7b3510399fe440c82b512b84a2076c7cc5041854201f40758f90a747072414353439cb24d0a832c7830efe1e3401f8f5720c93ec66c58fcd137e4de44fc8fb127461e1a9a2d3450f054bee0ed830d25f545a60ed91689d2f2ec47e5ce711f9550ee3c28ebb2396407a732c71b0e09463e5d48bab21b20dac8c74f6f8c1e3dba982ccbd084a4c127d9cfb51f653c8e50291509e6f3cdc3c14d918f0224bc8828fb8a0272ad49ff4fcb9f96404c7e491db1b21322e82982f92775437e18590dea0971e3c316904aa1474c447f390a2a1cb27244e5878521ca322a63acc7d18ea3cc295bc78902223b82a27c0871cd9384e6e8919ca34309bc13891a126070a4c6e685fa9f2f059c0258e3a990b167c35085faa85b16e48d2535197324d428fcc67923f136c63c38db10616498a6d8cdb103f61e1c105878d285a1db42e48677190a3e5ca13851b0f1132166d8820b03f61e343c3942d0ab20824107876d0c5e18ac314862d20b2321428d8786990b1e24a13902b090635649518cb1190950f61ec8de09b6336c43c993290f0d474672a81d306a14f1e2d493c6a11738fc9444d418f1204746a04db18eda36c43bf87870a46422c3c3851b0f12149c91e91d107de4b7a845c67b08ee422c20e92a30b8a46f26d8cdb10f0e146ca1387889b6336c491e91d106021db4a1e8399260618bc24182610f0e156428d85230a4a1e24709878d289e0df427e8ec306f2488411c823d046e0fac1f383ad2336356401a8d431b46045c73e4e138cee38fc7cb5303a47a4744180876d287a1e1c2ac851b0a46149498187890906420c1f783e71c2638fc95b84fb1e45384e3c6944f06fa13f4761942f1e0608e411e82371a860f6c73e81111b3a01fc9b78f329b6304dc09c8da31b62384c3c6943d23a20df47618237047a399409b8139247a0c043b684830f0e156428d8f031a8650ec3c38525285e47443c3830107de420aa1dd43b1d2d36c63c3851b284e1e22981c51b0f120fac1ea93949c2704dc09c8da31cca47443b68e131e461e1c28d94270f113c8e18084831e061e1c2918525190a0fbc8414e138ab21e1a92ed25d1ed94f7630f93dca19b43346e74f4f814a3d3a8e8c78723a2149c3c951d189fa0c2c3c8871b23a2384c3c080530f221e1c2728559247a146c2928789034e3c8c3c483990d52490c8a2811d283e074c9814f239e4636c4820912b26821dfa6d8c789034e014c1cc8ec52486451408e941f03b2074c6328c7d1b623362981cc6528913366a0c8d0102ee05828e8c7910e364744709878100a61e443c3875309ca1db4a1e8e4d0b02336428d85230a4a4a8c3c491a5034e4c0c89593410efd4c0e910930324c2199266cc7910f0e1d4c2728e4d0b121e342c08e130f02014c2ac839907de505c66c8789034e4a8c682912b0efe3bd4a2651d18f221c6c70987910f0e1d4c27285591c9a160431e863b23a2400c3c492a3234a509c74d877e9c271e1c293879306161e1c28d87891df61e4435484fd0f221c6c70987870ab21db4a2a84830a361e243c887531df613947448f030dca1b8c2b5856f1b75384e3c385590eda5154241851b0f221d4c27286291e064a8c2b5856f0f121e4438d884d0f223bec7448f1b1c261a442e38d28a8ab1e4c1f7830b0f2609848418786a8a70214a0f54518c563e72a27c37b04763b0aa26c2d31b7234caa25c1111a0151260989447a03e0582a22c61f2861510e2ac84e51e454bb60d492eca883069c77a4d7f8d5635fa66cc7910f0e4744272875308aa3a246798cd899b7336c3c6543fa25633fa8f0ccd91e49498e2938792a06f488481b543da87a1e1c29387929b7736ec931527587ba49d2784cf0b10423c2293ac1dd24e950e696b91d6a35304748d44c8b82e2340264bcc97191536be0d38dae9917322c1a44c938a4e1e4aa1ec4fd287a07ec10587870f1a50b42ac8c93284e120c29185250eda32147814c938f0e146c3c4543d89fa0e64a1e878100a60bb4649943923b61e1c2ac923d0a364aec3c487d702220f6c6b19427010e3c548b6877f23c231bc33d8d0101ee3bdaa1ec48328720fbc8ed87870a461494a1a543b8f120f6c0428dab23c204449b78d00990b38fc69492b7096e415a7c7c193224950d634c92d71a5150e63c3907d2872414c18087910ea6139438d8e4ca8730e643c3907d287250d491e852721063e3c6428267064a50641bc54399df6146c3c45437a0fe0b4c16654358f221c6c3a984e51e3150ce0d38dd4a8631a5c2418ef2a85f1db434b84831a52148c910542d8efe115c6f4541982725062a15c789034e507a74ece9d2853354c9bc54278f02014c0d39340a84b0f3c089836506a5508e391879ea40f1db490351fda3fa2ea2a10c76d244219ba903c5bd240d4f265888b8725722c8c9008b3f24363fbc9e4511587ae4452976c3d325d9507e3c483d9283b0474751541b87b249d28a2c78907b24512a0bc3811af13a766c78e9d261d34be2b68d2ea4f30f6c93c518d87ae4632649cc8b192608d2867c11306b2433a9a0c78105da4d02931c6e30dca120c33486910d36384c9319416a83304dc67e54178e4e3c6aa0ac5ab25931c6435492c89b2727b44fb8d930f0d504e3c080a70f02069c04382e722dd33be6788cef26d95046510928e9dcf34ec77353b5a1f2) (q (ReplayFast.packedGroup 6 0x43e42e4923d058e4d3c96f8791296a1e3410282c503fe40ac829876d25fa1e0ca54879307b61e1416082c925fe187c3bf803f0f0e3b5468380851eba42a480793c1217e1cf408e8c9d1d1e120c7504e8f8f02353c9eb94611a0202f463b8f3a9dab52d43c6820503fe0b1c9a782c520563bfc3c951ef9dfe414c3b68d07010a4a9c0ef91ef0f0a0f6c08e8ed5023a120c9f0948b0f0d3b569d4851b0f0d4d3638285050a0634c477f8d07010a403c9a691ef8a0a34ec2818d3123dd3a86a4593e19a8615b475154a9a69e0b1c162923d0f260f6c7379017296a1e3410281ff2056414c96f879103f252b43c282c1059217243c78787023a3bfc68380851eba3e7c03894a91bae09cc3bf86950532077c0ea83390f161db497e847727c21e0c80f851b1a82350ca4592e30dea51747a653e18f0a04743c3876d25fa156c382878325c6141469d8503203e146c2a691c920ba460483993e11f5d52a604294a91eb94d3e3c585270f0d32760ea8349193a0a62a5ad23d0f0a52d43c08087034e4d3c3c5852d1a814d3ea5a87810f0a0b241608087269e48f4a5682c7058a17243c992df07b61e447c6878b20a61c643c28781034e1db4727940f0e0a1e0c85f85030a0a4b8c7508eff062651846838f5d18d634ec76a91c9213552d691e94ad058e1724a5a8e8f0f16149c3c34e8fa5be1e44747878a9a9b120c82494732125312e7438790a0db1cd483654b5a95a52d42e482c5058e48f46258d4d0f15312e1ee8f8d25be414c3c8871918961c143b6878a9897141c3c554b587ba48f4a5682c1058e0b1416485c90f161db4a5a8c4b200e52d46258e57295a48f43c282c90f161db416085c920ae37fc65b8d0b0c6e1b047278783295e1e3c9788fa519fa1a647cf8c88a5e31e44978918509060f7434c92910a9a417a6ffc785059252b491e878b296a395c62590571bfd401e3c98f8d25be39bc77f90530f22405c68380851eba1c646eb87050a06141469d9007010a1a647ae8f9f04e61dfc9448f9aa00f1e3c3149006a51347249444c89a5121dfa643cc8719120d1a82bc4830eda04741ee85c9196232bc659850520ae493c97887830efe1e447358fa50d3251343c78f9f19fa41546438347195e4ecaa5ac2c7247a1e2c2e482c5058252b4a5a90df0a4e1e1a86fc7850f161db408e83dd0f263e3496f8e6f20a6437c77f87911c9e42fc68380850e321e0c7a68d510e0a058c0d485030a0a34ec2bf94af0f1e0f1c948917b1e0152d6163923d0f16120ca56876d05820b142e48d05041a081455a8699296a4d1c82694af28a24b7c281905329661e42a5ac78b296a34143c5876d26e2149c3c353718f1e389c5838ecb15961e143c5811d07ba2e645dc89b717c63e3496f8e6f20a6437c3c88b87202e1e1c4f6901b217e1c647e9878313463d346a890d702ce40948a981a71a6e26fc516892d13f64de46c08fd721924dc47ed937f1b263f848a793571c3a2b5c55f8aed15a64dd458792a30a3615fc5028e4d1b2a14cc50c92cb27fe428c5d4937d066a52c2a5ac7930a4e1e1aa59c7191d2552c603f8298a69f4d3c3c054af9a624d1a6e9d0bf0e7a0f746e953d7a7ae1e029d9c43527664142a56c78b0426084416382c51a9a1e4c185902a9a9f1e040d38d4ea6331cf498c54ab87ba390aa0ac73d282952a613982929a9f1e040438d4ea9431e3401e94a09e773cec3c15497a92e1e3aa53d0830f155296951878aa9474a8c3c554a1847a413a71ecd111c794a4e75d8c4f2525527e951878aa11f0c0484752ab9a7633fc955923b20ad52766358c611e61319e6398c671e613d160e38f449a7b2cc486a8d3ca9371e0472f8d0308ba3c2aa4ccfad1e51525e0de8f869c1b2e8c902506188e6418420f8e0ca49f16dc69d924ea60f1cf49835495870246e299ec61f2679524e951878aa89738ec75d804b2895313e75d8c4f1aa152466d6819722bd523e24186991a51523639e91dd2781522e4188f029deb3bd438354898fb63d0aa43c71b0e321e0c01f878ca90b149c3c5548380e63e8a962c78d06fa4b12a40ceff28ff074c92b4e4f89fa393aa3ec63523e951ee7138b3ca8f330ec61a8da307b60a3287bc72d21ed51de6e682e70ccd51d62bf9186a8e71dfc3408e5aa8e3077c2cf8290a8df1e0407882e31dd5469e3c292fb2832469aa36d3290f0d469e3c28397023a375476291cb1d7631f48d351d1a3a23402a35cfb126ad51a66e68695052537b634a8deca8cf4b5c6934c7b82223aec63d8e729edb33f40e08f6ca8cb1e048d98cfd009a34b2985cec3261545863c682370d3234a4333878f2016458274fc78502620e5c8838e9f28c71e1480f8d0102264602a30c11d034e0642a2fcc511a01517672b85fa9bcb456c28185051bc946b663591aca8b71dfc0b1901f1b5a516603a8f7ea1c340948705457822251226ddc16302223aea948c1df0b2e4a42920c083248139f60888e7ca36b46cc88091b519f939766368e5ca8ab1e1409883991f2d400e3c08789010e069c95b916ea89b16a4826543da87a1e4aa20c7850732014ca20516b87b645aa77ac8550e0949866388c6305254ad691092b4a35b1e3c63991ad1ecd3a767e68785136e26fc74e50c993ee450c50990c8a2c716cc8b14cd9988630f403e8dd1052537063bf84570cf637029a0c6950b7a) (ReplayFast.packedGroup 6 0x3f7e3c4807f18ca3cca69ec25326b93696a76878498f71e1463d87889ef73dec81d4c35987630d43c983111b494af62cd92bc9c7b38f469e4c918f0a3b149218c911f353f767ee8fdf25ce2b5a91bc3d7246d542e1e183c70f39542634c859925ae17ea9aaccfd1b464d52a3cc2ed010e075ca3c4fbf9b163efaa83c3e907da1e72929c26124a5541623b869522c945de3c2811d22ed3b763c78d3121193dbe7b7860f084a3b727abc78318da3e1c80f80c11e7d46766989264a9af535c3c84d258f1e34948ce4da987de36a282dd4a920b5471e3c68207238d50b62438489285a41527eac7051dea3f527aacf551da63d5a6d0c781238a38c2832c78320ca04b40978da0a36f098478e52ed87da4bb2991d3230efd3c6678c87909eb334946e8819f01f63d629c0c7832702067c8db51418f260fbc8148da8a31b0e748c654b99d5e52e2676c79109c633b42a1853d22823c92a81c5930af64af2a80ca11144953fea6a86690c6a4882979c71925e5499e5658ecb270952e6a5c9266a2271e4c129911298cb31946398292a9fb0b8414d92c2a1b749a486d4e499972392283ac1bd20e953ee0868df4a9f319ec840c457094d49563c78dd124aa4a2a925c76d2495392665d8e489b6b397c6da4ea186763a827a4cd0103863d22925cd290cf6171c698924aa2cf53c48b39080a44740946b35277a4ee094c91154f78eda1cf4a068d70a9eb1cf42de936c9fdb16cc7f65223a4461e3a6fcc71b1bf153ce96d935ca59316cc96454f18f023c1c7858d2327c1386e70d8792a9df1e4c1eb8e18a9db04440b190dea9d74a8c3c354e99b521e4a979d48721f24bcc3c654e78096059c0b04f9b8f1204746279145283e31947cd54e5823a395ca6c8dd520593c5e78b87929b6b156c6da54e38eda47d2a70ccd50c094bce97994daa9bf1e4c1ec8e18a7c74f8c3c952f7a0a60db497b54dd9a76533a795c2371e55536e87c94871ea1536672b90bf1aa1535e78f88291e4d5356333884f0cc9534e27285149c7f1a0471f54d18b661c6477a5093a39247d27d9c9ed1f653a2628291d2a50f070c79653178eb615bc39d9316a59f1e443a992cf250e3a2287fc7910992132c87f874b2125533e39e93c0a6bf0b949af54cda52639ca82bc5bd20ad532e9608d129da34b0476891ba9bbf1a246ef4db588a236d296ec78100924b728bdc71f22f5370e1e48dc29d531414754501d8f1a0b6401f901ca9930df41cc83789be316a46f854c78eda16f4a4754c58b8e35d28afd21b24024d466959350a38b47141af836522bd530e30882450f1953063c6838103f64b6aa5fc78f20cf0f248334edd906e3b72a29d4530f1152f63c48117257552ee08a834ea9734b9c9ba54b795a63a3e9ba8e8f15c152c63c38a0d27962812780d2e51e01428e5d093ff9fea3a5a6c9c78d038648948aa4f2b83863caa9b8c78502720134a194e3f9c7e199aa59c0a722da198a7bad20f19fa368c0df8f749b870f5c6e154518f0a076c6e9504d9a62359270dc3d71c35406612c90189e033b648dd87891a1a4b0468053378d764cda8bdc5b31dd1437e3c28ebb0f7637d29d9c78b1dd217142e394a29dd313f43b68ef49f871aec2e2870ca4e31e4c1f6927098c7318c6378f30a1b7436c7e190e49eaf3d5c774904ea0ab33fc2cb92bca89b48f42938dbc9f374a4c0898d00a76f1a5430f93b6a20f0f5c1299106a0230b44a2c4eed842608447769010a51301246964eed82323bb2980c21322013bb667e8eed260146163c0946519fa46146d6505f8db22e6285cc60f21714a4697190bf1f2d46163c2812f034e01347784c898f22139438d8cf29f4b1e4c1e482f928793cd6691845f1e6947561ec82f923a94bc620d84311ae937fe6319072a0af1ae4803c73d0e055216a428786a9331e342fd86071aea08fca4c4ea1867e354278bc8331e2d3a3e9ba92670c2e2b7a64ece2716714c862dd93209e231e4c7888e6ea01f198c8e6866d22da402ca2c4f458f22340472a8f44a4c302d405c8f869e2b1e041ed8087034e39b478a92611a0142a63c190591e413d7672b90eaa8b31dfc6d694591a013b562268db4a23f1e141cb911ea3df3eb43c64fb78f0604240b18f369f63377467e50fd826243f289accc1197e44149268780a5a31e340fd92d09a6f34dc4e48fcf22a6268c4d087dd139539163c88e450e61469e1ed91a6a0c341843c6544ba8961e12881ce3f22053ece7d98786a06f1db481b4d5d9aba44d298ac61f26294d0e69d93429af735ec7d8546b9af651aa982ccbb260933be6778fb6a4f349e43c95307995e4c1a927ccaf249d50cea1987849f2f3e5c3c24dbb9b761e126f2c7691bc951d635594749edf3dbc3c65275873a49d29a6c5270f154f1e30f93c6a81350243bf4d2f9a5e1e02a0bc1fb282d4ed61c093b49b7f36fc3c94f799ef21e3a6b5cd6b0f254cde3109336a95b0c4c0be914a9c331e4c70c8f8ca917522c3c5548384ba520a820c07520813c267848780a3ef47dc3c550a5841a4292919ccb3246534f669e8b2ea0571e3416790269e2f3c5c3c9534f988230f487254b58a4e1e2aa54c78b295252d43c68205058e0b140ff934f2056414c91e92df0f221e4c1ed94ad058217243b6934d0b9248f4163934f25be1e44a5a878d040a0b140ff902b29521e4c16091ef295a))) (q (q (ReplayFast.packedGroup 6 0x4c3c4db8fbeaa9b42fc71d4cdf960a1e3c5cc8cdeaa3354643c24c8f93da1e1c94b93571db228149b05249a492323c1a44d518f0a354471d81a92a4b549480f4e4f9e024d6a7bbd0170e8e39ba93cd13f0a82152c309879e9f0b41f439e870318aa34ec97187850b32407c7c28f370c560cac18d92789b6f1ba481d8db708aa3dda717c3d107aa4492881c4fd248938fe01d904ea1171e0449691311f71550e9bc8d531b01449e9b08d53224d372e0d38087014e03a29afc16702c64d7a858c72921613dde3c787531eed3aee8c08ebb055a407aa15c789205250aa657ccaf25ae372a8a0c1db22813a6e705855f1d35510ea218782a977487c8a155099bae3a0a6e7cdd725153c161778f049b2f2b2c69b953f137e4de490f8fd71fb63f8470e8fe513ee283494b8abf0efe246488291511d5a48ac7e08f2316223ffc95c8ce7167e35b46cb4ebb8f0a46047f882a5054e407a91bcdcd0d2a48da7b8c5890cee3dc2a96d52d207a3aec6e781131f6701246e8552d8f0a44ac7cc8cfd068a54b27eec6950c6a198aa88c397289155263b695489b03360498789b727d14abe3c785890ea64abc8464fd39fa65442aa2cd95243e3f5c8a19544a9db53b43c25185a30a1e127accf590efd3a9ea9f8ea6a6232bbc98853d595de4f52986caef26193fee57693d49d4b3a947fd522da45a3f727e8d22d15b1453e8a78fdca51f288c947535794464d5a69bcd371fa13f3e7e789faa43f3f3c4fe4d959f9e3f42893d1271b29363e89389f89b17362c6c74fcd9b163f326c0cd811b1d5396a728784a85f1494a175503aa0633fa61ccc39243d324664887889f373e6c3c252c98eda4b226bdcd7b1f653bb60988eec9b7b36f43c94cb7996e54228dbc3db236d53ae65794ea98eb1e2463a94baa0ab4b5c82a4f759bb23dd28cac6bb23293a16742878e9e173c2c3c04d3383f234caa36d46d25a936a66d48792a5db0e84976505b849e416aa6dc71929b5377e6ef878ca6ef4ddc3c64dc384a6370a93bc26124ed46be3a791aea6331aa498c4e339c661e02783ce571a86036c7835521aa421e1269ecd3d0f254c5e3b29316a66f16c499b530799624c1a927ccb3249d35fe3108d7ea4d732ec935554b9a0e38e2a9bc697239219ba74ec5a90cee34c471a5549aa9224646c58e9d145a552448c8d8b1f9a3f3c28d9536aa8f4724a1854758b5e18c4a3a51238b52448aaa4c477269a1e4caa08ab72a9228b49e59537136e34daa9bd5372a8d5526aa48d8d0ab63a746c0892d2a96550c84585230a9a12e425d8e3f0cc2440c6788e2f1c9d422e27e8f02aa973a746c0892d0a4a156caa585230976422aaa5c4fd1e0555264978d811d3938be1f78e2eaa8732bc65a94a4a51b26dc69b8d8d2a6e28b4946937f2796550a789c2e71e2542f663390bcaa233f5ca885547a51a550c9bf5545a6fe4a32a88d5112519550e4fe9142aa8355044db8d36aa833f444f689fb1fae28b47ed4d3f8b8234faa9fcd811f9954f63c8953b9cd23afa768c7690d5e3afa69fc4351a7d49a618590fc9cd7047473555018f12280c76c9500a69f4b949a792691da154e60e28ec2aa6f3f444fe8fd6aa6b1e0449791051d4d54ce34b91d2aa634c1c72c873d1c721c0aa97cd09023204b41898e592a3e50ea628cc511a01325e9128c971e95501684487809f6b3ed4a025013a0261e32791cacb15a633d29f5c68108ee535294ec78528b2516c0d3929d00924faa6f7cdef0f3e1ce430251958b76461a92fc37d24be4652a64c1fb2832532272ec7910f1a1e3c0e482591cb95016a028f229c03380424187809edb1e0c3c883c91f6e04bc9078f6ca3471e3c14e91a2aa5b01346a84e018a5a380282fcb9920be1b74302522f9ffe48ba700ce010f09416e168905a9c0348f48444d638f02014c6b14c379cfe3d2aa09c26128253d567aa81091e7530ce3c48087034e4adc7ef8dad2a2a3402801c78105ce400a70fc62b1f39496e92d8784a16f1e140bb90b6a9131e141ce811d2a56069c0299488a16f1e140d390b69d0b1d4c7424e138f1e094c7094c5796363512790cee3007e3c82a8bd5170f25532e9659151215e532a64ecb070f1e3ffc64e4ce3a6424d22a70d4e10bf533d667a937499d333a46714c5198a2315c70f4ff18f0a48e40989180a3cb47947f88792a41316f48f28253241219ba61dcc3b186630dc3c98e5322814c4e9ba931325ce3802699c2d31a6554ae3c28053073a45daa94c1d924ad47fe3c584fd23fd549e3a38f10a25b2e1c5c6912d23b64272a92c2b7056648e2a91c20307de0de26f4c77f08a237a2a90c131188e310c61f839728c547fe3c5847723fd44561859114a0731dfc23b9038a08f1e4426f9046a1531e0c6598caf0e5210848544eeb8f020b9c775526b998649aaa8fd0bf072e40b26a4c7830e363522a8ed0f3059e4be2a8dc789217e1e140d3942b023a0364a8cd4891aa135de6f78d76aa2f0c2ca6f50a3a362428a635c79125a61e3a940c5bd250131ce6398c6b1ec1545602480e89e0b06ac78255139a6219baa88d0c926fd543e3bf847726453c2e26786931e154c9ea549326aa1b1e241858c909a7b39bc4048de0a9bb32cc65794dca7b31e041ab83591b5a0b9c6968c6927b136f68148dbca65f373434c932ea43f0e5c90f81db06a553b6a7683db1a79) (ReplayFast.packedGroup 6 0x35c2679ce6919e555ae59e956a9f234724a715081a10209841eb8f91247a146c2939089272e386c3c094f70f2152e696594b8a1033e448408781247a146c8444f918f1e094c7c8878d247a149c6e18e1b26d21e427c8cf912ac21e443b6943f0a461e3ca3e825307ae384423b8e57023a48f42938525289a5674a8b93ef24420cdc19e83c707864bf43c1959921d6546471d81a902ce40f491c8297250a327c7a44f918a361e22ab0c78f04a60f5c17c9394a8fb51f428d8788a8fb11dc3c7947d04b20f642938e2d0f2248f478883c7202e5134189831120a6491c9f785250a46146c08e943f0ab6395c3b6956124424bf43c68783059e54647f1959903521e0471d948b0d2e4c5c7c88ccd1a76424468b9503257a41f4a7a8e610d8e33b47418d21056a35429ded3bd2549411e3c886ad208d3c4e7898780a18f0f6c6858d312466077c86392a9243a312a840c523210146b69f891ad07b648f42939396a35b16cc8d64d6fa7d235baad0ce37191d567e1ed935f1c75567691e8e20ab374c4c5874db5998236d2ab0c76d0d525584a6855998266522aab0cccd2ac1565e72b816b1c754fae3b693eaaadf2814ab7555f8d3e557aacacd8f1aa64d9271fc78d03f208f471f5593a14a4ef29a7c92d1b021e0489891592a7f54fca5d928f21ae1e0c4d08d8f269d3e4693d923907a239baac3d58725954e162f785f9270946b623b876d0a4646f2abbc3db0f1e094c03f82a12aee46b47c84e7da47a146c951843525761e02a89c76d09fa522aa7cd28f1db25042a2bd4571a01415e2de873d20ae391c969547d8eda11dca1f85230d2a51f48e98ccd2915420623b924b0cf61db425690810a4a331495a528fa6ca4a3aa99c76d034e522c3c08525199a54caa1fce571a8648f4293851b0f1249dc3c9811d1baa50fc6858dab283150fe951843521121e02847c20b07de423a93bc5510a4e1e4c91e851b21121e0425b927709561e2408e8d430a9e153429285230ab6395ca1f87911f4a1e3c91094f90cf63314a8954a18f1a0e243c494a11e52340411c823b1cf950fe72c943f2a3e5462ac8c781014e388a74dc4770ed63a6aac7c6810b6654daac6c7191cd21c129f5c5b327d5562e1bb8dd4a19f433c8e8558993da4322811c63128154e165709384a51f28145069587251d50fe3c1871b09ca3afc93986b1287d35565a28d54aa9707241e48c6ca7ef0b3c0fc93f69f0f1e3c16c80731f0d426650290990f11549655f9310a61f1cf4987533b886a4cea733ccd3199e399a72ec79106021e341be8e5ca32b18848ca4e5d840639727b1c78f03920f247b18c6d2a4955be9b2956ea87f1e0c82c943e9cd70f747354f858f1a52a49bd902f1f0a552c8114f85837e0714743907f205e408c8148d0721da39647c25585823a0e74a8c538595964e12988cfd1262142664f690992b0953ee0b194faa69f2814506878928224a3c9a7958793da4d82ac2cc8f269e4a5aac1c7370e2a1c1aac0d1c9224555fe39e91d8a7e71e443a9862d1a6239a49f9557d8f1a0e247698f51037e33f408393aaaa1f00fc7d6950eaaf717dc3334f8b8f260f5c1858f8aaaf315b49df4f9198c63e42abbc78907b652727b1c78f03920f247b15575a47a3882ab9c1331c553e1e3c781c907923e1aab8c343068a5462700ce0117c531461ac82f9022a0f641a54e238f0201ec0758e229dd716f481a91f103be0c2c8d54c718f0201ec8cc8c711dd55256a4a878c9d3718cc8914cb3a0a60db487c8e92a83b1e240d3941c996332c46598e9a9c9f2864299878699334ce496092e5253143565978b3121aa326432e86591c9d4b3678092cc9aaf355c628538f961e4e3aab7ca0d191d55b65cc8ffb19be2c9c7138fe7167a483490d90a2aad7315c8af55699a8a457aab3cffd26a148be7ff922f167e35b47f790a2aacb08fc8275351967e2ce46738d6d26a14e3e5c48791245e3ffc9008b3f171a4e3a6ffc59929c1542e51687850f06435c6c693652962323a6d7cdaf0f1154563c1837f1f6d37466e88dad2a293dae67e8eff1ed6326e0a98de6a6831cf49a051979b9a1a6434a91971cd9513ea6393491a521e046e6944e9c870be47214c41988e3104a07936d0f1a43e4a4381c305b24d147a582410486326c64683530736542c7094c37a71a14142de8c45188e1db434a91c90cda198c8058487234a39a482a93830b2e4db483e878d0c0a43e4a438c3698df31bc6ff55638a061c1276ac55b1da93cf60b3804b1e7942062ad9080aac333fc8e4859b207d55468ed9550aabf1cec3ad8d1eaabb520c9b38cfca0cf1e0c3c7837f1f6e419aaadc7850f124dc4a154e5d8f1a1e443c783c9059e39726dacdb50efd448e3409122aab31e2c2938786aaaf18bc3158f8ca45f48bc64e5555961e2c4499c8b070cee2adaaa9c349100e0d32aa8c3ef0cc53cae795878caa4f405ca9351eb97521bbc5d555238702548a94cd29923d54c36a0392e726193df63c68d011b3a38fe1698e3ea6234f9498892e7a5ce2b4a712c7810102014c6d680a31c494b163c6837d258a46e48058f7caa731e3411b95389d8f1e3411b81c51d8d31a623b916d18d21dfaaa7d0bf0f0a069c08e80492a313c663c884e50e9e1c9c78c4d47a2e213943c883c91a8d4a263c080ed25114c3e72c8c54a3df10ac8f74d8b9b16)) (q (ReplayFast.packedGroup 6 0x35b47f58d2b1a422c6c7138ffd19ce35f46e1912c9a4316f46909324999b24644db8fbe986f1e3c3c4852104a6386aa69c71b29a54e169c28c371d714f0648c8fbf0efe4d84a654c37a40e1e0a881c71b27654ba63c6803f05b2072480e87f125d14e1675c878f1cae4e143c091031a66148484451038a361e22699c1a7023a537c19d95189a4316f439e876d0d520b64a0b8d211a6653749798fdd20fa4af4a054d3384b234ca9c2ceb90d521dfc645878d0f1e0b6472b93850906440c61b83d9278230dc08e8c8b0f1a1e3c75c910309061db43548e570a4e537c19d95191a86522c6668503239253d42de94871a4d4f06129952721c253d4a6785bd02664f04a548de529be38849f78337067a3a847078f5d0352059c812927b24aa4b0c9428277193e4e729e0d0f90e7a1aa43c6803f29b63b4c794907d2666484c6818d0f203e383ca264c378a361e22881c4830eda0e5c185957b0b7a1a648f3944d0f121484a774eb99d72333c8818b070efe322c3c69549156e30dc3c08a2d12323f34a9a892f2a86487c3c789ed21924dfc8a78e1d13ee3ae466989cb19a2251465d8cb91f8a33546868cbd1732395c3b693c1170e38dc3b68c370f021dfc645878d007e3ae43c78e572aae0f6408e81a7290638648f095911b260c2c1888eff27863d3c75585c91fba1a54a05859729c1555e28d87889c6f2c6c88383d704a6389c2de8f011c323f9421889b71b2238dc6478abf2a4a2c9c59e8fef2aae1dfc920825305b20e5c1c0957b24d254846d98e1b246e51646849230aaaf2ee475f89a32aae04740d3808723c255cc812927eaaaf26dc3c78e27163628b43c689ed160e2adc48c877f1406555ca5c8c571ada46c45d08ff9273e3ff46738e29200249445a28d331595505e1859416986f10cc75cceb90f02146c84453c19b861e3aab9cdf92ae640b26fcc397026205826c9c3d91c3204743c6803f05b2146c9df8d93023a0f641ce90f528fe37e26c9cd932782140c0998c372749364e1cb8d93289137e69e19446ab231e3c3c09483034e04741ec876d1c7a49f4ac88df91dfe16f49e081331c5655ae620901e9d733ae49c2cdc30f1d38f61cb957a9d733ae44db8acb160e1e3c3bf8c8b0f1a552455b89191f9a395c3b685bd2a8e1e0c4d18d8d21ae3efc90f93651d9a38f458d83d704a6389c9c28a2d26fe453c70e8fe52ad61dfc3c785bd2a8e1e0c12983d7295240bca268c351f3e3bfaab5cb452ad60c2c9ca556b9772146c2938a052ade2f8c4f68abf2a4a4d8459394b72ad54e1628d87889c7b1e3c2de95470f061db421a8e3d270a521c8ad863125454e1628d87889c7b16f4241876d12323f344db89bf102e10d45c38b99160e1e3c3bf8c8b0f1a552455b8e5721ae4de428d8789140a52ec1ec811d1c3228b4884937f2a32453c6a181a703523874a3e9513291624b471d89a30a0605a40b38fbf239238f49a593912ade198c55f952504b23f9cabd8bb90e1a4e145878b290a4e2f8c737922f13da0f1c1e190631d9d521e64585bd1cae551c1ec843504b24e54429877f0f1a1e0c16c8311062652a481794db19fa41f4683852320a9551e3b6851b0f120f6470c954725f955ee18595229d731dfc645878d1cae3ae41ce877f19161e343c782d91cae1db4241957b0e364bcca4387830386146c3c483d92b0a350ca3e948b1c76140c80f807518de3d4c61a9532aaf71e3cabd8f4920453ae62418eb90e361e0c28d90e10f113ae63c7957b0eda0f5c70c8d20a207440c3c150e18f1e094c0ee839d2b0a53f46a181a928fa38ec93d90e09a4317cc2fc870c986b09648389394a0471db48ad85f30bf23f748114f498f1e55ec2f985f926da414c3578d6aaaf7146c3c49547a69a545a8bbd595141950167df9364a5931cf496452239cae317e71d8c5f2445555e5019361136e3ee2645cc8b0a361db42d99557291e5012aabcc8b2aae16cc3b687191772146c3c483d9140a2d1448c8fcd1b2a395c3c78b071c32558c97e870d0e0a44244db87831346363466681331f7e435c90f94bb22ee4d949478fd70f0228347ec84832a1648b470e95471636389c7f2957b0cfe19cc765936920ee1cfc6f28e7717c627b49b08f48aaaf146c3c483d919161dfc72b830b2aae1e242939516aaaf1e3caab92651b9a205c9c94f498bf22b2c3c78e2716362c1c67593fb27ca2c9c59e915f18ae4e145608a2d25953f762438fdca9a7156427e94d299171c64645851b0f120f647a487530b1230d469082f91d724064858878907b256743c4811d1b5e069c8f0940f1dda4f32acec7810a465672858c7830ab213f427290b11cce0d6c6db91a91d8a42fca074d21986a3d243a98c8b2776137c990903c986b414c3578d6a9e93146c3c483d90f1e3d2428d8e570a4e1dfc3c48c350f1d3d2617c90189c33414c3578e18a07b1db49e3d1a5278d5676990933a99170f5c1308c8b05f24e52645c527191538460b39110aa4704c4a914c8b87ae09847bb877f1cae35ac838851b0f12400c61a878f1916137c21a94ae986b35ac838831320a609847888c351f3e33f46828e11295240ba708c78309ca34e495151e19cae42fca8c55618f12047497f93a9086a5582a23d3bf288d567e1ce959e99131e443c184fd0e36139464491e0a8fb1db4a8995990f055586291876d1a62) (ReplayFast.packedGroup 6 0xf2417c91731f6638aa7abc2d91ead46ce23b855b0b7a1db4a63867b1a521e04a3b923d0a36465c0d380871fbe4adc680804925ba4e4c6e050b58eda2d1477587830712268c8a990d7145a4e0c565852717c61e4c5dc8b1b0efe2464aa48d8b13da487c86489f726fe42d471382530792072416c851b140a46cc5838e05223a149c3c993830a36069c043923d283d44763c0892d136e3efc9e095a1158241a49fd922d1a2a4c346a28b271fca4804a3d921b1a5635f488e8fab171a400417c917317123ff494c936926a946ce3bf82d903921e4c1298783007e16f43b6957f0e7a0e241ed94c70f02021c8d9829d232e51c47cc8d29199632348ce8f4aa367531c3bf82d90f0648f43c081a70efe1e4c74383db25a64adc18391b321e142d651689ed1dd61e3c582851b140a2c6c4d191531232362c90f90c926fe1e0c86b938313ee531c6c195a11a2a2c9c3c08087034e24bc3bf85bd0eda55fc5a2873d0a4e1e4c7438be317720be4a0f817f265e34a48b691dd090e12248d29289216a46746ff9391136e461455b8e15188e365a997cdcd265e01348a34eeb8a4e1e4c9c183db05f23bac91e8e069dd73bac3c08fd30a4e4e0c6458793244e04743c18e870f1e49c623693cf0eda16f48eb862d0c5234ec91e948b2926350c6828dab19f955863c0846d279e1db42de86992ac2475c31686291a7648f4a4994f1092635d27e9cc8b244e149c3c9826127060f6c17c811d212e390c3c183891d0e1dfc1698f81295241fc7e983c90392381c938917302fe40a47ac93c31bba4e649d14fd3960a1e0c293879327063a1c64592270efe41fca54803f1f020b4c48c89a322a63bac4968d81243e28b44f68fd313ee0984ac4937f0f020f6c17c811d212e390c1c490d715962f8c5dc8b1b090626dca5893e9191e48b468a8e1d164e3fa428d8a0526c2532c8348b0f164648f44188523210650f41f683c120f61db4582878f0f062b2c58d8505026652bc7db934527022adc905933f26a141ee6ac8d4320f636ac67e93c31bba3edc6804c8b9dd61e04293879305f24e0c1ed94c70f1e48f47034eeb8a4e1e4c9c1811d0a3648f495d509d89fa1c743b08ef4a23b44748ed909caae30134ab84e1f83fe4cc26cdc9b71f7d4e0e28d8788a6131e3438c85ab0f1e14142818d3120963dc498485eb2705458e5cc8b451c4e2c6c5838d15164e2cf490d91b1174211dc3b6920d207e2adc8b18dcd19b2407c7158ff90092366a68acacb27f633126cdcd9b1f9540fe9068acb25622c1c5cc8b1b198a2afc5938ad3167a457c90d8d4523624dd474bcba1197730fc65d8ff926963a5a826c78d0e32141428185bd0eda34c4826919d1ee21ac42f4903ea21b01fc1508d669a4b0e1c1c18329064e349279ecd9d1e7a3402998c03f071206fc9985303845246e2873d0e70f1951c6a3893029e8f17242d5901ca8bf1e347c294a905a600fc8278ed328bd43de3c890e321ee3d1a820c781034e1dfc94480871a0245bc8789041032a066c177910ca1e31dfc3c0928928b142d668594512169372e0d38087225e0b9c7c08c9b292201346e54c9b810e0f74a1581db24a552461ee811d212e52ac6d694910736438a79dc0bd01763cec7a08cb319354c262819308a0d32b045698cf4a4c350047565355956e4ce29b7c78900fe4dbc9aa817f20e5379e6618c4726e5384608e8e3b1c22379a7aac7830efe1e34169803f29523d5287bd0f7221d49ae50c926b142d311e6238c45253132ee65c8cbb1f89330e6608cc31f8930fe61e8c3f25313da67b49261016e41a26f7cdef21e23452662d3e528025492a88ccd10a4e1e4a689c5270f25561eac38ac0a85350a46c54f719ee21e3282fd05f29ad334691e8cd09ecb1e3c91c927b203e01d415d8f64a35f19fc8d750afa58242bc6898fb8a3fb2ea45d591fd22521bbc878535b936e24643bf8fbf273e4d848fd913526b5530e48c877f26ea3a3c56f8ae126c2530c30b93731f7134b63c091071a5a03ac6d681132a2146d68d2948aa3f31db42ae871723f143ee27590fa99a33344219851b21121e02668ccd10eda46d43c1855909fa4574662851b0f120f642928e691d7e0c2ca4f8e1f1dd546d68da87810a3642228daccd1236a10d481a92a2a36b46d458d877f19161e3486b9547160a1db466887532a922adc48c8fcd1cae2e641eb85bd298e10d471e8261136e2ee44df93790a361e24502908929760474a54892d145a40bc9bf914f1c3a149473493851d7e2b2c4d18fbf2ade2afca928ad3164e3fac2938523289a39f45f193971a6241c477f8581170e38d48f88fa1010a077c2f689ed1bae0a4457093c125424dd499c95550cba44a491753858b7a17e42fa940b281a47c28daccd1086a4c849515547aa8e1e0428d9088aa8f16f4aa38cd1298e46d4a54877f1cae40bc12c8dd9289946d628d8788aa8f551c3c14dd99dfe41c47cf5479837a536aa5ec253290652f4a3c8dd923693346668938519a6333c75c878f1cae534c3c184330f02149c6994cd58266533a668d38519a6272c6688945199e335465e8eb9160e1e3c3bf8c8b0f1a552455b89191f9a1e245018ed9186e2ee428e94d30f06268c6c5921f2a0233349b28a0d2822453c70e8433136e14843c0892f1f762f8c67589ed145a2afca92939f29722c4464e8b2928f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c348b18e271fca27b488393871f6a52dc9ea8b2727924ce461f931f273e146c5025163a16a1e4490187810efe16f439e902d2afe4e0c04381a70a4e1e4c3c79035281a146c8d28d3b0cc64d9c683932ea40728b44d19153125e360490f878321ae42d43c889b727d24d94766937f27061e040d3928d170e149c3c983db17c62ee458d92030ab6473c23b91b30f1e2c1c713910719ea48b470e8fe522c604cc66f5203945a1e0c4d190b522a624bc6c0921f21ae1e444db93e926ca3b349bf928d0f021dfc882891928d648b49018e2716362b2c9fd8bb90a4e2f8c5a28b991d2e3b2ca038fe50f26441c5c389ed1f6a2b048348ad327aa55b45938ba917564f243788f011d5a146c5024cdfa47a47dc8444cf5934624bc4db93e92a153a5e7138acb22a624bc6c0921f136e4fa49b28ecd26fe1e043bf9105123251ac9fd8b870f222c6c55b8abf13da2b4c98693871f6a3f94a5b920d27aa2c9c80493c924364ce48d88e96a40724bc86b87810efe44144db891928d62e648a98d81243e4fa49b28ecd26fe2d142938acb17c62ee43c78b051a2a38749018cf51d964dd45698ac113da3ed267acab7160a1e3c8a9892f1b02487c6c193651d9a4dfc3c0877f220a24645cc8acb28d62afc68a8ad3240633d44f68fb4a3af12bc8eb54919a5212248ce50b58a4e1e4c85a8253270648f47d24ef985ce46640538dd0aad32c6c5a294c72ad142d63b690b50f1a3be43c794910b5655fc66f8ea91d39337e66f9589270555c61ed81a724a655c464d55898a4e1e4c08e851b27513be6a48852727061e0c66f8ef9279e28143c78457216a1e34344855b260a3aa42369131160a2b2c7658a2d156a268c8a98d9513da3f3c7eb8fdb1fc2387470185ab21ae2f8c5dc8b1b136e3634ac4937f25624f945938fe91dee149c9c18cdf0f261e0ca4893cf05f204741ed878f1b96558277bc9171dee41147df93612a162afca5b93ed20264b2c8a8926b272224b46e3954f096612bc2ff53ed960a2c3c5cc922f17124fb476e4ef98f260f6c17c811d212e390c1308e870f02069c04382e7233245a477c8d4f18e238c47778d01194236f48148f9507da3e4c0c99118a9231db485a878d29221cf466f878f0b5655fc86284830d324d1ca57862d1a0a141421a8edea18b1e3439e877f0a4e1e4c13085ab0f064e0c1ed87811e26504c0d380871e3a0b9c0538e57009a44eca37860101de18440b1879323320f6c92982e704c20be41ac8f9522d20d0c6558dbd218a541aa48c76d0a4e1e4c9c1878319be1dfca488b1b160a2b2c85a878d1d9628b455a89a322a6365448c8d8b243e3f5c7ed8fe11c3a56249bf92b127ca2c9c7f489ed05f2380c5cc878f21ae2f8c5dc84830cee4d1c3168629136e34ec7df950b29162afc2b7856d0ad62b4c5028dcb26ea4d844968b0f29962c8c8098ffd245e4d445c48e7523f235daa48c2f91f020f6c3c09413034e021c1738f95292244ea66fc78f0a4e1e4c9c183db0eda337c8e791b299bf2d1458d8b05159642d43c68ecb145a2ad44d191531b2a1e3ca63892f1b02487c7eb8fdb1fc238743c0877f220a24646c78ecd26fe4ac49f28b271fd21e0c6c18cdf26d22e24906876d21ae149c5f18bb913da568455f89b7270e3ed4a5b9013271d43068608d64a12b28b44db946a99bf4e0c3c794c70f022d143c68ecb156a149c86b8acb17c6380c66f937515a62afc4f695a099bf2c6c5938fe90f1a1e3c33b876d160a16ac5dc8cdf161e40245c48b2322be412c84a8b392762553c70a5265a65e499285ac76d216a1e0c293879327063a1c7c28eeb0b9216ac8158d5c9dd74e0c3c18eeb0e7a42d428d8f851e8e07241678389195e34141028037204e088430890b30b324a8a657d3830f0642d47c285270f263a1c6ae51d79e3a12cc2fd4d5d83921e4c13082f91f4a05fc6ae4f478a4e1e4c3c0927d19353e162de8f851dd63d1cabf878f23ae32bc6984f478a36149c3c990b50f064e0c3c0927d19353e162938793216a0984775873d0f060e249c18e870efe52a43b68f8503923d1c80e93a10c22146c61990b303be166474a86991b9130ce61987809d2b1cf472b8435205e3b9c683920f1d2a33f27c2c78f0efe3bac85a85270f264e0c28d8c330f023e142de957f0f0652a4130808500fe1494a2f813327863bd468593310bba4d0aa2fc699090616f43c1803f29520b4c1c48fb728be341428284351aea3d5cabe545f8b7a55fc74e945e9eaf175c6e44f85890616f4abf87830efe00fca5482d307120f6c08e8caf1f0a51f491e93e09f0b1e0c34c85bd2afe1dfc130873d1d3a3e148278d990b324a8a657c6990e7a537436f8cae986709841ed8087014e0b9c736923d186542d677587830712268c8a990d7145a149c3c9938307b62b2c5f18bb916362d143b685bd216a473c23b91b30f1e2c1c71383c90392415c09989b71eae245c6c6928d1f7e487c9b293630a4e1e4c9c18eeb0eda42d41ed91cf23661e3c82b87830266146c8838fb2a6c74d8c7668781125a53e4a8593cf226237cca8e922d1a2a28149dc8ab72a96387459390691fca2cf46a2921b240234ac6be8fab05f245cc8009299267d3ece04381a70f1e07241e4838907b604748978fb32aee4a4c1a18f989eaf1e3c0e48783071200fc8d18f56a0af48f482b4fb3a04a) (q (ReplayFast.packedGroup 6 0x4da43c682d3007e45243c78f1d1f3e501449681a7010e16f41739199014e416c7368ef9276a0a6c14f8ef11b764d14a838e5701a6328c8d08f7ea80b45243c78e2716362c1c3bf90b50f2244ec9b4878d2a922adc51689a30f06435c48c85270f264e0c9018f1d280a4dfc8a78e1d1fca2e1c4db8fbf2a1634545938b3d1fde27b4169873d15962f8c5dc85bd29524f4c7da90691a8a35b48d8912d19ce3ff49ad851b14093c763c193690f1a00fc39e826107b61e0478981a7010e16f478e82e72332416c72b93b50c020a7c1f683e9278a3a34a5491b89f3f1cf4099902d0b76170495153d38f1a00fc9da8ed323724ccc9b95149a16a1e4489d86a929ba40d4951513b9346454c6ca89191b16487c7eb877f240642d45c387910f06435c51693831596149c5f1879317722c6c5cc9413280a4dfc7ec913b1c4e45243c68ab51d96453c95894071fca27b44db8fbf2a162afc569937527aa2c9c59e8fef27a642d48a4878d0a4e4e0c3c1920322761e4c3bf934728254f4e5838d45161e35b459191b12ace2e848098ff91f962ec45d48bab21b21bc41b58369249a3ed449681a7010e3be29a3c7910b121c643c9826109064d1c3168629281a4fcc69d90bf1a0a3384a4593d320a6350ca288dbd20520b2c7cf93c319214526293879327061e0c901877f2276452449689a31232362c4f68e2721ae42d43c89413280a454c6ca921f1fae28b49bf8fd917322e1c5658be317722c6c4db8fbf2a1648b49fd8b071a2a38745938fe5167a3fbc8fd8ab71d96146c50293c120d235145878d6d164646c4ab38ba11ff23f2c5d88ba91756436437883691e02493475651fb970e2c6c5838d15164e2cf47f78b9912321dfc3c88acb157e2b4c65d8fb5128a250c8fd913509ba44a494a8ff326ea3f2c6a2938899772e1c58d8b071a2a2c9c59e8fef17321e4456590691a8a2c3c6b68b232362559c5d08cbb26714fee29387932706480c3bf94130d32120c2de90b50f224fec38c8589268e18b466153fb959628b44d1878321ae42d43c889190a4e1e4c9c192030efe504ca02937f136e3efc6c5913b13da542c9fd91531b2a487c7eb8fd9245a45244968e2717322e1c5f18bb916362adc55f8ad3261a3f9428d8a0526b6379c95c8b1116464f545938b3d26a23fbc6b691b117423fe47e58bb117522eac86c83690de20dac9268f0122723ef2ab3cd15164e559a8a4c26107b6069c04382e72332029ca41910724fa45a48a48dd127863bfc81492eaa2771e0c85a87910a4e1e4c9c192030efe504c984913b134624646c5878321ae28b428d918ea6131e3438c85ab0f1e04741ed84832612412c9a38cef2916547c749958d1a8615b48298d05239651448148f9b28a64f0a8c7c9b71f7e55ba89dcb1b160a28b44d1878321ae42d43c889190a4e1e4c9c192030efe504ca02937f22a636546c5921f1fae3f649168e1d1a2a2c9c7f4913b125a1e3c5f18bb90b7a120c34c851b231e2adc38c85892096330c9a3518f940a26dc5828acb157e2b4c6f38b0f231e27b49ad518f96362c8c582878f17322e1c3c88ffd245e463c9a85461826604bc9e187071dfe5142661c62927e634ec21a8ce11aea414c2eb9050a6b726dc56593c12672311c565933926b6330c7804de792321dfc83493751bce4ee289dc77f2276149c3c9938324061e0c93e851b193544ee29387932706480ca0990b50f221e0ca54848326124404a45856d193550168a98d8b243e3b344db9404a8270474130878307b61e047899413034e021c173804d02c645a489d902928c231f463b8f6b1f4602ec05e8f3b02663d02901d0b5170e1e444d191530f06435c5168acb0a4e2f8c5dc8b1b168a26dc94692031b1a531c90f878f160e389c84a9369156e4f3c502914326fe453c70e8fe5241a40fc2938793279e4e0c04383db247a507281fc92d27d255bc68a8abf164e2cf490d91b1225a48046a294b713da4d8284ad203298e1e3c7138b071346454c85a87911b1a487c94689b70b7a2d145c3878321ae28b42938be317722c6c84a8df3279e2adc8a1937f229e38747f28cf5207d425684a892d145a268c8a990b50f22363490f878321ae26dc48c8fbf26ca3b349bf8b992406531c3c78e27160e4a345a28b870a4e2b2c5f18bb91636561c9168d151c3a2c9c7f28b3d241a55a490d906923622e847fc8fcb17622ea45d590d90de249344f68fb499eb55bc91e93e9211224b2ac3c9a3136e3efca855095968a42d45c39203298e1e3c7138b1b160e2b2c3c8928d1772149c5f18a2d1346454c6c6921f0f06435c4db89191f7e4d94766937f212a3b2c7f08e1d1fca48343c991071732542c68a8b27167a55a490d937523622b4c5d08ff91f962ec45d48bab0de23c04ac3851b140942564d189b712323efc3c78e27160e2c6c55b914f2a1638747f2903ea4072d1485a8b870f224a3451689a322a624bc6c0921f0f06435c4db93e926ca3b349bf920326d22adc8a793830a4e1e4c1ed9095239e46cc5838e1d16361e3c7138fe5241a2b2c5f18bb919ea2afc68a8ad3164e2cf490d91b1225a48046a28e8f13da4d849e88a04a12b28b44d19153125e360490f878321ae42d43c889b727d24d94766937f1596480c9b48ab725624a348a78781168a4e0c2938be30f262ee458d877f1232441484a8abf15a6) (ReplayFast.packedGroup 6 0x3afca8f90530d6226dc8e58ec5247639f495589bf13da356455b95431f9e43246a1937f277e514c7cd92c7229e4394a3090ab1c3a26847f293c128d632eaaa5d1db09fa1e040d385bd19be45b4944954b1d7e49cc35891a49b431e041f683e905ce3682aa5c78f05b2094c3c883c90392552c17c94bf1caa43da732c5271dc21e3c88987910f26094c73290b49dc33b848ed8de3287242d2ac1d1db09fa15646ac943f0a46149472c930f238238e2a1cc4fd0ab211dc2918cdf0a4a1e04a1c8d3f1a61378e9c18de30f22149c3c98ee123b642d475f86a9023a146c358905324e61d4c272877f09fa15641ed85bd271a47e48d295832a3e1cfc6e9923d254639f46ac8cdf23963b140ef8d0525e235d46a18781258e3ccc8a293bf0d32340416982cb0c06313493c95092429378e3bf8de30a4e1e4c9c183db023a0be484b8e031c862e6448c8fcd0efe552477091db216a13f42ac8a2d15962f8c5dc8b1b0b7a560c77482612952489c1f683e9059627b428d8a05275248f424189b725a6500c8448d59137e2c141e0892d1a8615bc2b5942920c63ee4a2993bf213254fc89390e5245a345470e8b271fd2480c5c48ec927824b2c4d0931f1d0e4f0c7d84ec9a0d22c3c8048b23245e3fbc7f98fcb17622e848d88d6d16723b2468e931a9dd3531c3c0851b247a42226f1d0b509fa149c3c98ee123b61cf46f1855927060f6c2de8ee9299e5234723909d2afe48f4292851b0d76356471c8d431a0a3ccc13094a905a60b2c1618f9320063f7c80b8699268615bc2b584351b923eb4284904f245244cc8434f3387b6531c69487811b9a021c9b392b727263ccc6d1804918ca513c680520385f2547c1918ec49dc33b843c890b50a4e1e4c28d9203298e0984732c4fd0eda16f47329053294d480e3c0923d21113b86293879327060f6c77094c7247a4e5a770d3830a4e1e4c08e83db0f02146c91e8ee0a16b1db485a8b870f22268c8a9878321ae28b458d92032276504c9b48ab7268e1e3c5838e270a3645244db8d8d251a52ec9bf914f1c3a3f949a985270f26480c85a879128264da43c693470f061cf42de93b5271a04cc4f6878f059e00fc9c194a91da6452479493331e021aa49a294dd0d32389c58d8b0722764a3455b8a2d1346454c28d8d8d29764dfc8a78e1d1fca2b2c95889b7140a2e1c86b83db17c62ee4ab88cf5125a2afc9f492cd1fde4d84a5b92cb1a8a35b48d8912d19ce3ff499c91ed23e648f429292a30b3232dc6cc9081205e541c6ec8ee4a6a7245c7df956f157e34545938b3d1fde44c43c88917136e28143c78e27160e4da455b8b8721ae149c3c9938315962f8c5dc8b1b2ae224b49a993b9296e35146b691b1225a339c7fe9339187e311c98f89ed1d9d452628d90b50f22504c9b4878d0a4e1e4c9018783270645243c05347a16a1e44a09913b29ee4d1a966d0d713da43565028acb163655bc9b08abf296e2b4c9ea8b2720114c6e55b878d15962cbc598931b21aa196456f92cca68f149c3c99203268e4e0aa09d13b240642d45c387911346454c3c190d7145a4e0c565852717c61e4c5dc8b1b1732504c3c78b071c4e50343c68ab51d9616ac4db8d8d251a3f8470e8fe51d824f3c2368a05297633d49bf8abf1a2a2b4c5939375167a52a43408d45161e3fbc7b78d6d164646c4ab38ba120263fe48c98fcb176243648948db513da4d849f4892d2202326a760d383023a480c29387930a364ea2a06d4130f1e389c5838b992276480c85a8b870f22268c8a9878321ae28b49c18acb0a4e2f8c3c98bb9163650349e7913108da26dc6c6928d140a52ec8a48cf526fe24b49168d151c3a2c9c7f28b3d1fde3b04a09878f1c4e2c6c58385270f2628b489d940d136e36349e78cf5251a268c8a994bb26fe48b470e8fe527061e0c9019149125a4fa485a87910b7a428c75492e502663c72972d13b281a4f3c502878321ae268c4db85270f264e0c9019149125a4fa4a098a2d216a363467a915329764dfc3c78e2716362c1c946922d1c3a3f9485189ed26c21e445c386811d521c6468a8b27167a3fbc167811d1732156c1308acb17c62ee497286811d521c642de90d9260a114422684971b8e56346648d3aa60b43645d48bab0de2397c34086990b7a11b42ad93052696059c91e852522ce55349d852e59fe63f2c5d88ba1236235b46a2906925964b049728e4f1a1a373c9824e4f942e28642a4926b0f22340c2928e4f0a6a33ca760c91726a64ee47609069156e35146b691b1209251cc5d0912927fd3b065c3878f1c4e2c6c5838d15164e2cf47f78b9919762afc8c94cc98afe179aaa6ce572a99428e5c38a050f061e3c7138b1b160e34545938b3d1fde2e6429390d717c62ee455b8cbb157e464c4f69360a3272e1c3c88acb16364b2ca5b8a1714324b946a285491ada464c851540da706047429387932406146c9d45413a82642d43c8913b08ae4e0c08e855b24061e0c293879307b64d1c9e7846d0a4635c4316940d1a623324682923d2916350ca298ec11dfe54bca289270a68f047428d93a8a82742d43c892030f064e0c293879328264d1c89d85270f264e0c90193cf023a1e0c1ed91492ac14d1e3c69347261133d63c190d7134633d278ec5252b19452693e8c9aa277149c3c9920304c242d43c8878327060f6c3bf913b0e7a))) (q (q (ReplayFast.packedGroup 6 0x149c3c9825320360f6c85a82e526be52a439e85bd25024ed49798f37237253cc0de8105044a434a7a2d1a326d21e42821c76d29a144d64a28943226a137407e9042a34749c480d90b50a4e1e4c6b1878f04a60f6c88687831cd64ba41e491a30eda407c7a286a91fda534488b81332522512c68081a5035234947db4f45a4e2146c85a901b284e1e0c29387931ac61e3c974876d090616cc12983c9234639ac1ed910d1e8a04cca3e8ef51a8643e4aa287831d0e0444084939b1ed95516680804b2b093d163c1878f04a60f6c8868f44a31b1a443398666a4e328b429387931ac61e3c1298e27160e406c4d191530f06435c85a8bb916361dfc48b855b1b1649c45cc8e6b1df646341ce81dd023a4a6c5c383112aa61e04496915908da44c49e7956f2a7e2814aa2922d1c3a3f943c9825303ba53f41ce8a2d07b644345f1931117563a2c9be836700963e5cac28133025e350c81990291ab20f1c788531184a64a6c49681dd1c4e0f6c86b8b1b136e4ee45609311164e2cf47f78ff31f962ec45d091b124362d1417292a900a204bcacf5271945a49c49e7936b0a4e1e4c6b1878f24e241243c1901b216a1db4a01813320ad500e3c193690f1e094c1ed910d1e894dae6b1878f1c4e2c6c4d19153122e362ca5d937f0f06435c4db8fbf2ade2c1c55b9525164e2cf455f90b50f1a3b6caa2922d1c3a3f94502877f2262149c3c9825320362f8c5dc936b0f1e1e4c12983c9247a500a9b5c791170e1aa47f7936b168a33545c38ab7157e1e344db8917203642d429387931ac61e3c12983db1c4e2c1c3c190d713462f8c5dc8b1b05ca4d7ca54873d0b7a45ac9da892d29e64ee49608eaf262635146b691b1225a339c7fe89ed273d4dae5c38b1b243646c489692011a8a4dd475793b9253624b272ac39d05f249d47cb8e549e8b0e747cb8f44a09341243b6879126d65342938d01b216a149c3c98d630f1e094c94d8780a2d7014c8b5822f1c75402658d90089ac7358c29387932706358c293879320360f6c3c190b524e24eb46b18ec7298d4eb677d918d03ba0c44a6390d385ca42949544f3d8f061e341c495391f6e00fc79e8d9d21a602fc8274ec78a4a3b1c35494cf206a34ea763cd6309061db480d85270f260f6c85a82e524e21e0c85287911d0e146c7638525275a522c6a1936f2466012cac25233a03642d4293879305f2395493a53ad8a0a34ec71c8d0b275a48ca763c79307b60b943c190a51d0e4dbc7c094a925da1e34998803f05a60e248148ec72a7256646a194a0a4e3358c80d90b50a4e1e4c3bf924b24e2358c3bf8523264653dc3c852719df6463408e831124e1492e241877f0ab6370433d85230eda492c258948b0a4a141495a4c6580fe31948395323a03652a485a85270f264bb4172877f08ae358c241855b264647bc6e0867b0a361db41ed87831d0e3dd40979599247a4dbc2928d4309624e5ca1083e9057e429c827878d046e52827bad01b29521dfc22b8d630906156c99191ef0a3642d42938f75203652a485a82e50efe115c6b184830ab64c8c8f787830a4e1e4c9f88525235a38e467f82cb2432431a7bacec724320b2c91e92de9d8f52a43c1878d07123b1c3c98e8725da0b941ed8f7526de02140bf901f1ace41cc9cb8f3f18fe32ac1f482bf224a413a95bcdcd05ca34a26b1d0b52036509c3bf855b1ac645b429387930f02021c0d382ed00a61db46e092dd0a36473c78ac78107b63c5491e92b6a6d71db43bf846d0f221aa46a685b30e324dac3408e5b235e20a4836873b207643fc7938ed52a6940268048b271ff73fec97393d49e8b0f241ce81dd07ae0be47a28e5525e931166228c43187a1dfc0539010a9f704b4a7d501b8a361e22a9ac57f1a754e0e1308253298e1e3a770c4fd1d7e547c82991cb1f3542d685a8ee10f1a45ec85a8ee10f1a1c7c2d584fd0ab24e0c293953523b6406c8298d91084e337c69f923d29261ac46ef8c6a99bf476c3c0847719bd3646770878d216a149ca9a91db2706406c82985ab09fa2ad42ac8d9122ae48f429185252b1a1e449698e9d0f1d36465658ecb145a1e4c8ed89b71a6e24647e689bf2852487c7eb8fdb1fc21dfc80d90530e3e16ac27e910f1d8a0f6c08e91cb17c62ee458d8781125e36440d3808719be4414aca916d1d9a4a246d0937f168a4ac42438489280e56343c88b891c063954ab68c691c464dd46e68e5715a6414455f860913da436cad055359dc21e3485a8527270654d43b68f9caa6b54d485a85590eda1e0427e847719bd54d6770878d216a149c9c195350eda3e768ab901b247a414c95194e91f3a467aa9ac9191f9a36543bf9383023a2e6485a8ee10f1a1c7c2d58ecb156a13f42ac8a2d0a4e1e4c1ed8acb17c62ee458d8781125e54d40d391050eda550c80d910f19be26dc90f905323963b148b6848709123644944958d2b2a4c7c3c88b892226380c87193d9160a4c746aa4ee1a16a4e0c770878f1cca48ec29387931cca476c770878f04a642d49c1954b1cfa48f469f85251f4a54f273ed54b1cca476c85a84fd0ab21e0423b8cdea477476c91d879109fa415a91dc6a91d7d552e9c1811d0a4e1e4c73291db1dc21e3c1298e27160e42d427e8559145a0f6c5f18bb916361dfc48c95491f9a552c91e85230a4a146c7d28e59140a42243c8892d0e36) (ReplayFast.packedGroup 6 0x4caa964d1db07de16a4a475511a102544283ad48305b236cc83a8cfca7771e44354876d206a1d4c9dd92c909be18b4860504d8f1a1db48269318996340a4a3655a193da5682846d3290eda49c4846879306160f5c65883970efe11dc9e58789023a472c8e7923d2106544c1bb8d431f3532c6293876d0efe42343c18cb10f1a1e4c9e88acb24e20c2c1cb9523168a0f5c5f18a2d122e3f346ca89a31b16487c7eb8ab71fb6435c5cc84771636473c91e85230a4a146c69e8a0521124d3c3c09159229e4ac4a1a956f0f1e2c1c55f8e27079238747f28b8713da483486a9361243652dc8d88d4517423fe49024cb18eda149c3bf92710f260c2c2d491cf247a146c841908907de32c29e8d27106163bec9e88788996337cc3c0508da11a149c3c9508d8eda423282cccff20b24702846d08d1962481c3c84cb18efe473c8468cb124e23bf43bf91ff21193bf63c4923d28d932c63c7867b08ae32c477e927106020fbc8414efd9dfa18a4a4f508d8eda149c84695750f1e336428d878907b61dfc8e791b30f061e243c787910efe156c3c684572a1e49c41c0873d0d521dfc23b927107de420461d878d04060f6c3c787910ea636948e7867b0ab6115c66b8dc10a4632546b883db0f1e069c8eb808728ee46648db92dd213e17ec32f8e509ae31e0434c8d710bf634c40ef85951a0a48f472f8f8d24260c5c83e92a9057a3d4266cd5750f1e146c3c483db24e20c043bf91cf23660fbc84155758eda149c7138b1b122e3f344db89bf2852487c3c190d713463efc9b28ecd1b2a3f5c516937f1fb2423455b914f2aea2c1c70e8fe519b22e1c6d28acb25624f44ab78cc5164e2cf47f78abf140a1e4472592710f1a2f8c4f69361296e35146b691b11fea48145a2878d1c7a49c2902c9ed140a1e245838b871c4e245c4db8acb0efe2c6c9009031171a2e8c90290011ffa4b04aadc789010e556a960c781125a44c49dc8ecf267249ac9609138aaeb149c938908d0a361e243bf855b08ae1e0c3c6950f07021dfc93883db04a61e348d983ef04060b3c7a882792ae9336693893d10f1248f4a36508d8efe11dc2ad8681211a1db466c508d8f1e370422b8cd7211a1db4938878f1d0a49c43bf847727e216a41f7852323793a163bf8301239e420a846c77f0f1e115c3408791211a3a14672903aa65727b4ad04cd999b2149c3bf85a924e237cc1f793cb0f12094c9958d4d202e3e2a66cc77f0d0216a423b878128ee1e0c129927127a21e241ed81a719b23a7a6d2d2711b4a36c43c7877f0eda4ca48ff923d0f124b5490387909b4b36942938792a11b1e443bf878f211a115c82390a69b4b325429387830a3636943c4876d0efe11dc7438f151b4648d468285c525453c56938908f0f12515478a924b0f1e48f496a4da5a4e21e24a2a83db0eda04c43bf84770ab628b491a8f151b4a1dfc89884770eda48d43c88e4b0d522e1c48b8fcd136e26fca14921f0f06435c4d18fbf26ca3b349bf8d951fae3f64ab7922d24e21e24a2a8a0517c6156c58d85050df241143c78b071c4e53b470e89ed1b9a0bb41728dfd1fca199c4968b450f1a2adc87993b9241a07ec1c08abf1d5e4c4c9bb8fd12012351498f921b24023b3c8d88b8d1ffa3fd45d19001240953b6938878928aa0f6c098839929da4d740d281a902c648f49518e3b24da342c028901707860f1c6a6878d07024494729808520e64f7c63e8d189b4b522c91e8d4324da369480b8d4d0f1a07ec1c08e7905ca4adc8b0878f221a340264ac5c50b8e4a8a73cc78d0f1236941ed94ed18ca39e43c78d011b3a115c64a930aa08b1e443bf867b1b824114265903b259d394e67e8e53020a3ea278ac7890f02014c1768f14a4e3149c3c99271216a406c28d87891cd63bec08e879120a61c6c27e876d19c23f54ac1c5c5294949c680d92712b06440c7a290b524e2560ca13901b0906544c6a1917b0f1a440c3c893b321f2149c3c9923d0a360f6c172826125da52a416992df1c7e3194a9c83e91a0204449638dab1ce6065c0c99125226e483c93a4f45a03642d4a138f450f2213f43b690569e8b531c3c74f8f9f1e3672ac1d2710efe149c3c984770eda148c80d84fd0a4a488491a923d07b63bd438d87912b064a92938c51b0f11406e85a901b24e2509c29387930f063d1477d811d0622120c6b1812f28fa146c9e190291a8636aa6b1c783203642d429387931ac61e3c1298f4507b607749388efb284e120c1ce811d2aa653f48d1910d1f2e49bc870839d1f2e1db482987910f1e1c642d994d70e0a558c83e857f0a0a33fc6838eff00a2561471d90eb035249ec70950e18f1a43840288eff04664a9a7a2d1a30f221aa43c18f450266533a7a2cf450f1a36344db9271145a358c3c7901b0f06435c4d190b50a4e1e4c62f94bd23462e1c9af8b451ac61e3c7138b1b160e49c47a2878d2a922adc51689a322a6363462f94bb26fe453c70e8fe5241a28143b682d9216a3b6c3c886a9136e149c3c9825320361e0c86b8be317722afca928b27167a486c8d8912d240235149ba92811d5e4bcc1ce929b03863e5c49689ed263e35baa5ed23d2ade52f469a4c5f9ac61e3c9388783216a406ca13856d0906149c3c9825307b60e740ee8c5f24461a641199084a6bf1db46b1878f24e23d143c682d90f0600fc8d187910d52)) (q (ReplayFast.packedGroup 6 0x3c9468b854b0e4e508a8e3c78d06fa07248e38cb0a91f4aec3c9927107de476c841878f04a653bc18593f3291e1e44272923d0a461494a1e915728ce4a8c6788d38a91f1e4c841878f04a653bc91e8fa4a57753bc3c98781023a146c91e92baa10753bc93887932106523c9c192710f260c2ca26548fa3b60fbca4785b90b7e4a8a841d4ef0f02021c0d3851b247a3502a77c51b0f1155763c490152ab94fce3c992710f060c2c9f9838129de420c89792690402081c9c18dbca25f1e4c9f9908324e20fac897878f04a653bc28d8a05211a0f9c8688b871346454c4f68fcf05b240c47138b07072e1e0cabd848302620e043b6803f268a2d14aa4830b07ae2f8c5168b1b06ea26dc6c690c926fe556c67a892d245a38747f2920d25f216f493a8d15164e2cf490d927b0b7a4be434c90d7136e2e1c3c88b45072e04c451687191be6174c2ec93c120a22b047918e57086654b46a28e3b1a8648040b3948b26961bfc82f8d86a4f745fc8dc923d0f260e5c34c878f04a60c2c1eb8131287a49ec13b8247193e092463290511eba4a2a93dc3c3023a0c2c1cb813124f61e747a68e5720a2174c1c8878d06f63ca46528e8d1d7949d63c1813103ba49d4a2a910d29fa3adc80f8d0118f23cda868c78f05b240c41298783026243447b18f87079232c40e490671ed236cc6ee512fa4e21e0c3c993f3072e55eca639083a4e242343c1879327e61e0480a94ef010e0e04841927127e61e043c98783072e423480a94ef010e069c08e83d707d60f9c28d9089285644bc1d8916918720b8c6548ff0a10749a4100851b285553be28d8788a7e749c43c9830b27e653bc84194c7260153be3c7923d29dd420e93893f30f260c2c1309082a6034fcc938879306164c04938908d0f0644f43c092530f261e349f98f050f221c642de830b07ae1e343c88f710c223ac433b8cdb0b121d4c08e839702624eec8d491cb20de43bc6879462a6031e3c91e94eea4a71e4c18583d724a64c048a04f05a84e1e4c1eb83970f023c1404381a7023a0c2c3c1813122264f34a8a90d10f1e1db4a54926528ee3e2c9708dbf22da0f14997946f24724ebc6fc8ec52836395c856513da27a1e229f9cab50f1a49c43c9830b07ae0e5c4d187830262435c5f18b1b23b60fbc5a293f328da1e445c391af25921e3c12989ed209616a497d84830d3237cc8c68df1201642cca6c8d43291646ac6a1892d0f221e3493883970f0604c43548d8b0c1e183466e94252b2e17bc2f686db0dca40ec68f8dee9b172e1c3c78e2716362c1c5168ab51346454c6ca89ed1f9e3f5c7ed8acb0f1a3b2c7f08e1d1fca483448c8d8b21924dfc95893e5164e2cf490d91b10f22392c7fa86a913ee49c41cb87830262435c8468dc91cae10cc71d89b72962059c81293e9191e4e4455f87190e7a499c89a927f1a8a06049008a05171a48ac70651ab973246ac8b281df17561bf485c85fb1cae3842a6cd0b325f6412c3c991db24e20fbc3c684831be216a48c6869925924fcc4f6946d0f2246bc5c3811d156a0c2c1cb87830262435c4d18b1b2a5a41443078cdd17324594627934a99bb1e443548cdd284954b672b8dd4a84b172c2e794d6a1674bec825879324e21e3434c85a925921e3c9f989ed28da2e1c3c8811d07ce0fac55a830b07ae1e0c09890d71346423458d81a721661e4c8469483034e094c93883d7072e1e0c09894252a5942ce5cc91ab235245940ef8bab222242cca6c9050a22318443078eb122214bee3c992c90f1e49c49f9908d0f02520c0d383e707d60c2c1eb92fb0f2649c4964878f04a64fcc84687812906069c1f383eb07ae0e5c3c18131284a54b297dd2fb23524714a32851b26cd50963c9851b26cd412e93893f30f0604c48258165034a447a825c79325921e3c129927127e60c2c93a81dd29fa0f5c88683e707d60e5c75b904b284a477a825c78328aa34028efc35f0f394b26a3693f30f2649c41f783e707d6476c3c68783211a16a4964878123be12248258781034e45b4944811d24e20c2c1eb83970262520c8838d2d009a3aec2d48d0902fa4bac91b94909d7733f475d912aa3bf021c2d4811d07ae49c41cb813123be34a48cb8ebb28d151b69f9927128da1e349f992710f0604c43c990d1211a54541f791db06160f5c9648781034e021ca3b916d090e1224932916f1caa37343a9919d09be1e342c48719209a39a436b835b23513956938878302624234a8a93f30f261e3472a92c90f02069c8ed83ef21a2021ca3b916d25124c7458d8ecb159628b455a89a322a636544978d81243e3f5c7ed8fe1220a11dc48c8d8f1d9a4dfc95894071fca2d145c4920d1b06380c18590d717c656844f68abf24ce402490d91b11fea43a43c083d70792441ca2c904104ea485a874cb05161e2c8c59c9201171a2e8c8748eb3175a40148008ffd202626dc7da546d8f1e48f4a36526584ce479493254778f0219dc2d483d723be34a4a3b932f014645ba72ad2710f0604c43c9908d07ae509c964878f04a6443472a53f38a361e22825c78d0f22412c3c785890ea619dc38c8e6927e633a28d7c763235d459651691531b2a3f3c7eb8fdb0f260fbc2418b4523b61e3c7138b0717c62b2c34c8ecb22ca3f8448c8e1d1b163f9486489f7241a4dfc95893e5164e2cf490d8d87240235149338abf1b36) (ReplayFast.packedGroup 6 0x455ca515371a15204c46cf81a70eda3a448d79083023a52249b883972a42447ca19917902d6395c34a93dd0b523f74689926b07b20c2c92191a9239650ec85d81df201e343c03d8dc7222237ac31891e509c61bec39f8e811ebe50ac2958539236950aea158f3119063d9c80b83c9247d35862d48695072e04740988d611de653543c991e520160f641859243192250ec641807518ce3d826cfc51b0f1142a63c18e910ab21394854876d210616cc7ee85232137472484d8cfea88f014c3c481a7288e36263c4811d1b11511ea40878922ba04741ec839d025a05f4a234e918a363a44281850509fa1e0c6cf90830f121db4a4487810d2e120c29291d29b3f146c6cf8e9109fa268c8a98d8d243e450c3c190d70a0a420c28191c9136e28143b68ab72a822b2c34a85bd29c63f748ad8ce30cc624647348781125e360c3c78b07285a44149478a2d1af627b48a78fb5157e34549cf8e1d1e462c4464e8b2928f63fac700921aa30346046fa90bf28b93a462de8e90a2bb3bfca948cfc9d23367c3b6902d0a361e248418d13023a0f6474884770ab6535491e849b092a4574781908308ee1e2408e81a723c253142918f909e071e0434b94f124ee3c0a748cd9f0eda146c8418d13168a3a4428d87892106367c68983d9023a1db481690bf0f1a069ca2195190e7a01347ee952f218612247348e93190e1e3c841852319c5430e841851b0f12047439e8d1307b242fc92c878f29063bfc8618cfc9d231e0434b84831d2253548f38d2920161e3477a803f205a1e24689873d291650a46a19585046208a4115925725ee3ca2a14cacb205a1cf43c68ef5007e435c583878f17c624b43c089191f9a26dc4df9429243e450c3c490831a2628145dc8ab72a8228b4a45937f1a86453c70e8ee113463efcab78abf1a2a2b4c6f38b0f165251ec7f5915f193a27b49ad4ee18f12047481691e10e7a0f6485f92fd247a3b84829943d277e451409f81411d8a472c85d8c7d1a02313487382771eb53bd63c190831a261e2481690bf0e363bd497e905324860f643c0923d023a522c14593e0990f0b64a418cfd190e51e2a21c789034e344c1ec811d0eda40b485f87830e364bf4a218ef520a642dc76291cb247a460c9df92eea4372d1490d911b0eda2ee4900915f1afa53d4364912c99c71db4671542b8f12069c1ec811d02620e5ca15902900f60204a238e532315367e6cf851b247a42226cfcd131b3e420c3c09419061640d4098876d072e04741ec912121e9367e28d8788a1eb472c241948b1a8615b491e8f9aa06b146c3c487810906420c81a92590f1d40d6a0c83970f06146c3c084830a524d34a8b951306ee54366a1950ca833506481a90f52912367aa0cc51b0f1143d681a8d9f21ea146c3c450f58a4e1e4c3c687831b621e3c87a9483283254aa6cfd0830a4e1e4c18590350f1a1e042418d9f282e1db489083eb07ce522c2b6942f0f11367e3c084832106149c3c9878d206a07ec1cc87830ab213946d8878f05b2146c3c4951322421c6c2948d431b3e3c847958f9a9b3f149c3c9830b0f0636c43c783d9023a1e3487a82d909ca156424186a903f60e6409c81370a3650648148d9f1b7e3e1ca1e83eb07ce0dbc6ac83c326ee350c2b5856f277e45147c78f291d8600ec7718f2120fa34047c487270e4605c40c98c7d229a34648c8542f8f02420c2938793206a1e3424186970eda0e0401f813103f60e64a17923d0f1e148c29282d925d23caca4a92210472479c7b28e3b1cae45fc9a28e2f224a0f0c6f0512189061a5c3b685030e0214148e48662a2ff420c81a878d0f024c5c24186970eda07ec3548db109fa1c6ca89878f0ad6148c292917f29fe488481b91d320fa1cd4890878109ca3c648a694d719ee3c2481d5035a106149c3c9878d0d2a481c3c1803f206a1e3c35490fd0b7a349c83a875d2a421cf41ba90a1292a3a6437490faa0eb1e3480a85bd05b200fc098859f0d2a1e24a41907502fa45d43c483d9023a069c9df878d28664ce472b91551cfe180a693d0830b7a1db43c08d270a464c1c8e450fda106149c3c9830b07021a5487e95111b8940d684190350eda4d2484192070f0604c4a6387810a3a1e24a198e5726814ce61cb81bd038650647cd4d2f8f02120c6974f0988ba3c22891c76d2246148c8e4526b8dfa1c042fd85971a7541863c6871908ee1a0489186310c6a34eca0590612b19316e23693f32a6d32463c483d9023a40a4a0f8c911f363bfc62d9248aa5f1e240be93bf2a5d4a1e3c682cf250d4ef69de8792a73f26dc9cf93b9142e286493593390a923f127cbc39d00963e5cac28d432b3142360289584a7e7171495154ef8a4a148c98a50398efe19ec81c527188da420c8fe958ea17742ec30181df24b54aeea448780a3fb1db423b855b0a0a493c93b8f02a38313ec8e050838a4e420a6f8d00b05a237c26add1eb1ab647f29f3cab50f1a2b2c76593e6a107420c3c792bb24e21e4c1858253289a53ba95dd2bb0f26420c3c7825324e253bc18593f3211a0fac1f3851b0906523c3c6903105b255748e3923d287a405ca298d432a25514e3c8878f24e2351c818848304a6047418583d7072e15648a29453283e4efc8d394191a4653343548c4f223e375463d81d5053a320472b928b2836442c7868dd706d23adc2b5856f1d06)))) (q (q (ReplayFast.packedGroup 6 0x1db485490831a261e3c12c8b0717323b4486b8bb915961a542de89b71a6e331c1ec811d145a516c24194830f1a2ad483091af1d9624647e689bf26f2487c7eb8fdb1fc238746f090530d5e1ac45f1915713da268c8648fbf26fe542c9f38abf24ce2c3c5948feb247a149428d92a31f4a4ec450284351cc62e1c85f873f2a3642ec8e5892d29e2182478093731d4a356c9174de199a2520c3c690830a4a426aa41d45b0906331c08e908319a2344c1ec8ed10d2a520c9e785231bc21ac491e85252546502c9a184351e1d378666890831a263b448548cc72906148ca2d93cf090604741ec86950eda1e3c91e8de120e20c4418994a91fc65314691941f18623bfc682902f1e0e316a6f0c5250a4e48f468990a9198e516ca4193cf023a0f643c782591bc2405c71993bf2152420c6688d130f1e0964663944d058e48f43b68ebf1da2520c8fe945b090604741ec85bd05a2503c72b927723c255cca3e956aa81f04741ec85bd0d2a1db43c790bb281e04bc971812d1d26547c9c690f9190e472c1a78e7b1a5d3c3ea8d849329e13c1e24a8f06a98b120c2de90830d2a1db4a62843524ee3c3c62d54c5a47a120c3b68dfb29e215342498495298a54da787c4951e1d38ce84185230ab6120c2de86950eda350c0d3948b1c92141462d9503093212547d78e3309c6361479a54839da2516c2418cc7023a420c6688d1307b242a42de86950eda1e3c12c82d129063f3c82988530d621acc91e8525289a4a8c69d940b058e0b2c21a948b221e42eca7894e91a86472c1a790f51a5e39ec09e906a9f9f520c496908319a2344c7688cc7145a24647e689ed1f9e435c3b689b7137e4de4864937f2a92516c5658b070f1e2e645dc8ebf13463efca858d15245a387428d8a05278241a45878b291fd63a2c17c8b870a4e14945f1909b156e4d6c7ff922f17522eac86c836b0de20da4926913926a13a2e28d8d13198e0f64854878f04b23b44745923d289a31bc16592be9d17420c6688d131da242a46638a2d12323f344f68fcf21ae1db44db89bf26f243249bf8b071d7e268c7df950b1a2a55249168e1d1596516ca41892d0a3628149e09069161e2ca47f5878f07b209645cc8bb9247a149c292944d1f4a37845f1909b07d20fb45c383c3156e4d6c7ff922f17522eac745937d0de20da48318c3f26a33c049a8540f8d2a16f485d876d1d7e00fc08e83d90f1e503ca1d90bf221231042fd90f9203e077c8dc8f37231239faa41ced1198e04748418cd11a260f64854876d0b7a1a543c782d1014e069ca41927d188a3bfc6cf86b10a365162a2dccc7023a420c6688d1307b23b4485485bd0eda1e3c3c081a72906516c830851b24fa3bfc74888530d6248f42928f2f277e34eca05910f2a9e472c977834e9d231e3c8418cd11a26331c3c0948321523b442de876d28b6418493e8eff0a46146c0d3811d07b20964168923d0a4a51349df82c71d224a74a6d951f20fa141482a51fd88ee420c8fe9122a8b73b44668876d0f1e344c66387812906069c85480a7023a0f642de82d1188a516c3c687190a364a7482986b128b14a76749910902665464a1d804d1dfd516e8418cd11a263b448548cc70eda1e3c3c08c452906069c053811d07b216f434a82d124fa3bfc28d8d9f0d62516691e85251e5e502c85f954f23960d3c63e94589b3f1e3ca418eff034e04741ec8ebf1d2242fc6cf9109188243e4a2d8f3723024a740ef91889d23520c77f81a7023a0f64748943aa81f16f43b68719281e426cab191e1196a53a62de86950eda42ec2eb85d30cde18d48e48d3b2989331e28d8788a6a33f047139350a13716f43b687192ac6426c7495529862254a275acc311dfd3a4608e83d91d21367e97185bd2a3d3a46971812d190e3a4a768ccd10f063b44829876d1d7d3b463c18cd11da213f492290831a2642a47488d9f26423ad4939851b0a4a4a8c72c8cc7205a496c08e83d9247a420c2ac94e91ab2350c1458ea2a9d348f4a744eb599a21e0c7688e9121523ad491e94e89b3f420c6688d131d220f6408e87830e3613f4922855921521e3c12c851b1b3e3afc93986b1289a48f429292a31cb2331c6fb8d5924b6350c1458ea29b3f344c12c8eb528993a4628d878899a342a466883ef1a253346668830b1a2533462938cd1215248f4a744cd18a361e22840d08119a142a68548e9121061db46cf911f0f02120c8e194310f2618c431a9445222a1c642d98d3b27621c14a68958d217e414c6828ec528fe54a408e83d91f2e40a469794159a86522a697c7810d2e478469793bf25de3cba88ad083222a3a4488f87810eda50c431a8631282944568418d9f1d22447c3c091c30f26511408e9114a88b420c748876d223e1e04a1886350c62470c3c986971b3e16a4a2287191a761c14ac69053086a548485d54459d22420c3b6911f0f0242a4a1886310c6a367ca0a90830f02120ca228d432242522aa22c78123861e4c18583d9072e047409894450f1e120c6f895050d2e54b46ea943b1a5e01d46318d6118923dfa88fcd9f0eda42a47489083223e3a4484193dd21064dc474894750eda16a47ee9414a7bb4f743c7511f9a2652242d981a70d2a4f747ee878f2762520c85f811d2a3247840268eff21765484281909b8a0a426aa90c5b30e321c14ac686b3091253142e894fea2af) (q (ReplayFast.packedGroup 6 0x420c85485231da21db43c782d121361aa494094dd25e647249bc4ed18eda3b44668909b26d21e3401f873d1a6e1aa48418d1321524d0423b85bd29ba42049da957f23920b1c8cd93799f4e4a8a753cea726f134de2de8d36a6631e34743933120fd34de84d90831a6e35fc668873d0a4a502a69bd08319a2344c76890a921361e3c1688d37190a410c3c6803f03f24c8416590810e7a167c95993b525054c8664290a90f1e0b447688cd121364c848418d131a6e4294821878d007e07e479586a90eda4bf424182591e8643e497992db1e52419483e81bd033e068428d90291c5e31bc80f8d011b76476481685052392461c9514f4399a2426c354876d250136ee08890a5205208ec11c81f9217e1bd4a458d431b763d0c797812d044e065ca839436a087420c82194750a0a4a8a642d09b19a2420c69b90a91a263b4498393690e7a1e3464293b5007e42048ed957f09064724163919b1f4e4a8a69bd321284e4c843c081a72152029c3c782d119a2426c76890831a6e4da439e91db0f1a4ed4816803f02664d0416182c71cae3b4c7948ef11aad4f1e28f9220a643146c3c44d37a106426c2cf873d1a26420434a85faa9df1db4a77509ba13634dc97f9082a137420c84d878d1a6e3b4499093c7267a4aea9e3cd3721361e348418cd10f121db49e3509ba6420e7476890a9214a34dc3a990831a260b4c01f81f90eda426c1ec811d2a5240a495d852522da187c241933d1f2e41c409984fd0a0a34ec8f18e690b0247c40ef917d06920c4c17c8eff1b7243b49378f831e3e43e476993aaa0e34c8484d8ed119a242a48418d13007e07e495d876d2912120c7cb8d37267a4294a949029023a0f64169839d2916350cac290710b8a171c9515071a05a41c4829947f1a5e3b12838c39d205a1c1487c8ed31e5234bc1118348a2db420c69b85251da242a48528d132a5240a408e83d90ea602ac8b6907120fe52049e18f9724ae342474394ad25d6077c8b88d012af2522c2828d3b1cd2369c2c091f10dee3932abccd432af131be63790791efe3184839509b8a361e22990d0831a6e334468993210eda426c99385251a76146c88785bd1dad443e3c687190b561c14887958d20a6490c682847f2916350c6a04ed793da3b5c6688d3721064c8499385251a761db4a8f8d13213642f4768803f21520b4c28d811d07b20b1c241948b1a86478418883af19664efc8a28c97252636ac9e151e19a6e33448419321264e149469d876d205a344c76890a92136120ca45811d1a864784a8f90bd05a6146c9d886a107b2496c76291cb21763a4c7348d051a813a4e74990f91cf648f46974d418516076c8148d409daf149c8418d371dae55246688d1326421db484d93270a4a42f455b8ed1215228b448c8fcd21ae26dc4df9379243e146c8a1937f229e2b2c95893b1125a28144fb8a0d252e2afc9868ad329863fec7f38d3b205a1cdc39f951f007e04741ec8b9917722f8c30f91f9090638d4a4586711a8615ac3cf952f23d652a49f1905305f232cc97e8b872336268c9ad8b11165248bc582825904f24fd29f1c11d07b2472c9f1812f247a3e6a9f1d3e328a240a285ecd3b0d421c642d587052b1a414c35984352686175c85d53b199a24c9c2928d131da21db428d93b11a6e420c990876d1a263b44854909b264e149428d81a7014e34ec08e83d905a600fc85e933d18ea16f48e24c759da2334468990a90b7a31d29d8c78d0b564ec491e951aa64f420c69b93270f1a4c8494e850320794a768418d37264e1e343b68cd10b561c6499087050d6640f2993c5bd0eda420c6898ed12152426c28d83d9023a1e0405381a705a600fc85e9327253a34dc99091c50a0a4a8a8e2c3ed07d20f6408e80a7034e0b4c01f90bd24fa362477f951f24863b14a1d82c7238a4f0ca048c83215d4a768418cd11a263b443c08d89034e04741ec8d3726421c642d5929d0d6640f2993d09b1a2642a4993878098eb49f46c48eff05a6069c053811d07b2547c8169519239650ecaa78d01025a31d4a548db901ae0b3285ed49d20f242f2857c13d26f5426e28d8788a78f4c849e3851f0d66426a94bd297215e323a70ece1d1fcd34de768908319a2344c854878f05a209643b68d37214a0e7466384770a361e24a2383d9023a54a481492490a463e5c29292211f7e33446898ed121521e3c16882590eda34dc852839d198e146c3c49529288e1e0429285270a4649c43c681f9007e11dc814811d07b253149818d23192238cc80b9527287a0b2c75a4fbfa0a6214c3588ec51a76522c7df8706a49304741ec839d0f1e52040399248998f331c2418d37073a3b4485490a519a21db48418d1323d2414c358923d0a4a146ca058d3b0f12511c1ec811d1f2e51fc762948b1f7f350c69751e992323f346ca8ed121ae33443b689b7137e4de490f8fd70b7a34dc8f48cc709060e7485490a52106344c3c7825905a22c1c5cc8bb91d7e268c7df93651d9a149c29185250a362f8c84d8789140a511c947878d156e4ba4a948f97125a3f6401f81f9229e2e1c516950b1e5627b470e9525157e4c7c9e08eaf26ea2c3c5948feb260632446a181a50352522c28290552a0641f49b98f2d26f63b3c11c838d237e48ba981d2e32b323a4c6a190f926065612663cd131da242a469b90a50f02146ca234d3799a2) (ReplayFast.packedGroup 6 0x1e2c27e91db24e63afc3588e0b0a4a4a8ca458e59217f50fc8e04e9ba4c245741298e9b0f1242fc3c3878b0f0a420c8ed877f2a3e140c28290930f06547c74d87870f0a473c93e915d059e49841f7878b0a0a1e2408e81a707b2476c3bf825321060b1c97f958128764efca4e83ab292e40a285fc791247a3e92a1dc78b0a0a1e149308d89239e49f477f915d059e4b8c3c4811d034e0f64a1d90bf1bdb16f43c290830d2a362493e8eff0f12522408e81a7247a14949518e691a16165c6f6936d1fc6437c72b90f9229653ec0a18c58aa3f1e1474d8789023a069c93083d91b121e0c3c3878b2106476c3bf951f0f0a1e0c74d926123b636243c591cf07de49f477f938caa3f47d42de933b239248f4a8f8d05228a4efca8c8eff00923b129c6c789023a069c1ec85bd271a547c91e954f228a4efc7624e9b8f16146c3c3515d8f161e1c8ae90830f0945763c792ff0efd4986930878699cf3f047138ce6a0b34b5c82c52618f26149c3c54c9995964ee464c9260a4231e0c2b192109b0336043c252118a0248429fece2727f942363c2908d22b9473e91e91cea1971e2c99d876d2b1d380e70190caa39f1e343bf91cf0f161e1c74d90830f093a6e74d8792a39f473c3b6878aa39f1dfc8e7878b0f1a1e1c3c28e9b2105473e3c687870efe1e2c8e7950521061e128e7d1cf1aa61e2c3c687870efe1e149279581a6765602927c55b08e61414927943f1ab1473e8e792af060235aa957c7871aa61dfc3c68791255e096470d91cf8f161dfc8e793a707ae4a929d3c77f0f161e342d58d530f221c646b590532396558cac04d538f161e1c8418784a5df3bfca6f51cb8a0a16dc38253db9c4e4f6a848c7810d2e4242767c76d239d449e48b892d2116449a8fbc55f09fa47da845c91721161dfa930cacb24c23b3a943c6330ece47d2912d225250d498e931878a9e2f1e4c31987670d723c5a738cbb91ce1401e2de9006a01b120480650cb970e432a762c11d07b23b148e592eea4c7498c6a993a71a6e531a93cd2790c2a44fa69bcd370f22438c18093b70a4e14a46d453b78a361e229d3d0e30f02354c9d3876d21064edc3c690152966146c291876d21061e040d38ea72692342c8148087283d4e9e87194b32106354c9d38d370f223a9c8478db12682395c789508f8f06423c9a08e571e2552ce28d8788a74f438c1cb8d531a6e1e44841861f274e1db43c086950b7a52cc996933d023a3b141ec924323960d646d693d6a67b146c3c453d785124f5a871cd5321c6531c6a9908321c64cf43c684830eda34dc3c882d3207a52ac1c4803f1c3e466c753852729523a1c7c093311da6413c98794ef04764294ac9823919fa40a48768f7d02223d5481e8d532106438c99e8d370f221e34a55838905a600fc8cd8ea729523b4c3b6930f2b26387c852902926623a1c67e90ed1efa0444241851b2a26350c6d54f559eaa3cf428d819f28fa38bc6a193bd1e5e065ca83519b9aa6420c871933d0f1a34dc3c894ab1c3e00fc1c4903d05a614943b693a7023a466c91e85270a46146c8108793262a41fc1ec94a918de3e4c9bd8ed3203e0cac18f8f391c820d3c09781511a81466e81e811d1aa634dc3c890830c3e4e9c871933d0f1a52ac01f83890a4a120c3b6923d0a4e148c3c9922129520f648cd8f9327c20c7c1458e40a95752ac69b87911aa6420c871933d0f1a07e43c18e3f05a613f499e876d0b7a167c39e957f2686533a71fcd370f22354c84190e3267a52ac71f8783207a120c9d3811d2af2324c1ec90cea9571e0c27e908321c614943b685bd295655fca9854aba1c61e0c81e8483023a55e43c1903d023a354c69b879121064e9c871933d0f1a0b4c91e85270f260f647c993e1295652a41458c511c82340418e831f18a555e691e85270f260f64abc9512a7c3120c9f09512a07b146c3c450e38f02438c996903d00f6069c28d923d283d40f628d8788a1c7498c8418d531a6e438c81e94270eda187c9a086950b7a167c39e957f1cae4c94a7093371e2649646a58fdd2692122499a86791f8635a467d843b1ae6391281ec51b0f114cde99b903ca1c7438c3c08d370f224e9c77d81a7023a0f64944839d2a524754a3f91d11c4a4f0ca735289a106354c3c08d370f221db477d86950b7a187c9d394b325113bee28d8788a1c7438ca1387890f063bec28e93c70ab213f43b691f70e7a477462a4efba1c634dc3c893a71df6146c3c450e38f0613f43b690831aa616f48719341291a395c6af8ee31e261e22871c7812106354c2de861f0eda1a54a598d370f224e9c944851b0f114a263c081a729564a246808c5121c6077c14490bf28ba4e4a753c5270f25479e12c91e69aa7149c69b878f0f2248f428d87891f4a1e3c12987929b0336046a98ea6ab0311dcac04fe195963f84a00914e99cf2ce46734d959b2a3f5a7e3cbe31f8d3f265f18fc8a1bf437c8c04f979f2e1e12ac7c46f2b1d4af695e8cfeab0b56143c2529fa53e1e2a65accb529d5470623991c09dc7146c3c3533b8a461e2a9a1c6bb0a4a3964350878d26864cec77195650c0d4c3e8418525260e1cf471c930f1ea24cdc773530f8a464c3a7a8c78d05a634dc3c8878329520e2401f8f5120fa420c983919525454cd639e8c55266a17ea82cce0b20b1433e1ce90ce9a6f420c69b92ff19a2))) (q (q (ReplayFast.packedGroup 6 0x3cb28aec78b0efe535c97f878e9f4b48f47d254d78f16420c3c24f7b8f221c6493086a90efe1a042d991cf264a17342eb860f1ef6535aa7fc2cf201653fa6a4c4e51a9149863c3926122ba1e049e794b5269a1dfc3c5846d0f0a531c2ad8785072e1e2c1f783772242356491e950ca69b4d34a5a93cf0f121dfc3c2878b298e4a1ca5a9261279e0c2c3c5878907b24d3412c93950f0d4a1e943923d2a2d531e8418786a69b4f3c3c494b524c20c2c3c7934d22ba1e043c594c7247a36a29a6d34d0f0d52d63c28787296a420c3c554b5a96a1e1c6fa923d0efe49848ae87810f0e479448b8fcd226224b46c0921f279e450c6ca8785136e422ca9f8fd90f1228148bb8a2d08de484486b8c8f245a537ca778b070f1e1e2c3b6933b0d2e52d408e83d917323e947cb8b87159634542de8d7524e6268c9dc93591c4e472c3c58ea92195472e55b91cb2b36350c9ed90911c923fbc8948ff31f8e346c7e490bf25b227b464c8fff27f9472e3bf915d0f021e1ca77878f296a4f3c3c4926107b21e1408e846f0d2e1e2c99d876d23ca3e5c2de8d752396414c4f6941f1a464efc7978b07226224b448b89b7211654fc5029177145a484486b8c8f1a2a3f346c0921f228636547ec922d1596537c93989a327724d647138fa5170e156c78d8b99239e2adcacc959b193253c46fd90bb27b63ffc26584c90ade49e47f7929514323f028e5c77f22ba1e043c394ef0f1e2c1c3c293cf226224b448b89b7211654fc3c48a0522ee28b4237921121ae323c93091e51f2e34547e68d81243e450c6ca8fd9245a2b2ca6f83d9023a1a5c3c5933b0eda16f46ba927313464ee49ac8e27296a3e945c3855b1e36472c83b8ab72b32566c4f693db19323fbc7ff8f0a9beb1e4491e93cf0f1245743c092610efe53bc8f28fa50f1d3c6e3a78f1aab331dfc8ae87810f0e53bc583926123ca3e5c56593cf0f12245c49691310f0a28144db908b22ee28b4237921121ae323ca6f83d9023a1a5c3c5933b0eda16f46ba927313464ee49ac8ab72b36473ca5a878f13da32647ff8fa5170e54fc68a8fcd1b02487c8a18d951fb248b471393db1fde4efc5cc8e57287e10cc8489599252a37d47e08167272135d63c094ff2126141421a8d75092253c28f2d4ef0f1e1e2c3b6869708de09648f291e7201a4fca7cbc78b0eda1e1c9e787890efe45743c0846f24223e5c9308785073a473ca6f94ef0f1e4cec34b811d07b256146a18cad034a4244a4585250a0a474c9108e692196540c0fc82bf07d2489482a8e6120fa34447968d01044a44946368ca72aa556169e787890efe45743c087870f161db423792111f2e1e141ce811d24c20f6479793bf2b0a3b140288dab1dfd484690895830d62528aa6fd23d29be2b2c3c293cf0efe45743c09131125a245c4db908b0f0e54fc5168a0522ee49843c483d908de1a5ca5a878b0eda27b4893935729de2c1c68a878f241238b45c385bd1f9a360490f8d9522863f8499d8b991c323c448e595831d7e0f1c1e18ab721ae268c86e93b91932389cacd8fff27b63fbc7bb8d43034a06a4a458e49241614942828fc12a0646ea7bbd261279e1e241ec877f22ba1e043c394ef0f1e52d43c5876d0d2e11bca6f92091c5a2e1c5838785226224b448b89b7211654fc5168a0522ee27b489393571a2a3f346c0921f1b2a450c7f08acb1c32472c55b90dd1c4e560c86b8ebf13464ee4acd93db1fde32647ff855b1eee3c6c2de9077267604745cc91cf277e3c2ca1f8433086a42448e492a3252a41748dd8fc09e1749849e78785283e348c3c483d9023a4efc3b694b50f0e1dfc8ae878108de26dc5029131125a2e648e7891729e237ec78584c90ade4a5473b8fc0a9bf1dfc8ae87810f0e53bc3c7878b0eda1a5c2379261247a537c12c91e523ce40342e292a2a9bf1dfc8ae8781279e1e143c394b524c21e241ec94ef0f1e0e748e7878b0eda4cec237811d1c32537c78891cb06260f1c1e18cb503f20b3cac18f97244a42346a181a50352522c89285250a0a3cb483e9054a11b1e141ce8789023a0f6479793bf2b0a42346808c5d18fa0b341169552996b1e2c3b6933b0f0253bc34b846f196a54a46a1948b0a4a3a22ac1c78b0eda1e0c908958325f954a63b6878108de1a5ca7f900b0f121e14a94839d023a0f64ac2908d1cae014468394f11922474c9108491026635d265accb52422148c8e954b5a96a1e1a8e5c71923953f067e08ce727f14a7e3c584fd253d45de6c091769c4f389c70e53cfa79e1e1a9fcd3f92715472e8e585b32ac6563a9c5d38b1fee3f1c68d8fc9217e380c5d98e70a17f2ec47384fc797723f1a648cc910f094bbe9778792a9df53bc3c5553f9b0254fa78dc75f1e3547de8fb878aa24f449c3c24fe19fb23f828aec78b22ba149c3c34e9ba3924b5e34a92d70cc545768ae8e9b217e444c3c84f1b8d0a1c5c78d50bf8f161db43c290bf0f0e1e2c74d915d24c21dfc8fa878b0f0e491c28d87850f1249846c491cf22ba3a6c93e923d25dd47d68fa933b239248f428d8d050f12362497752478f1645743bf878324221494923953aa17f1e1c3c590830f093a6e3c58e9b09fa1e1c3c2908323b61dfc85f87851c16476c3bf91ff1d35382e3c492610efe45741298e9b0f0e49cc3c8923d1f4942fe2de933b212642fc94f527387de) (ReplayFast.packedGroup 5 0x5304a0a87851982014c1cc91cf070211dc2928d0f1f4a07ec99d851b24421e24a6a81a726ee515a6f4c78324c240e43bf855b08ee50546f49207258a557c3c8830124b940e63bf941508a2343c96291cf2abe07ec841878f0c9e19ec30f90391ee63de472891ef202e41f42ed87910602497a660ccc1197232fc3bf847721064244a1f949aa4bb4b14aaf91cf0f220df40e483c924ba3672a4dd0830efe1e0434b949aa82b5054934877f258a420caaf933b08ee3564282870123921a54aa84d59a58a557c3bf91cf0f0a420c1f793eb26760e0423b855b1f4a07ec9308d59287e149491094d52016167c39e9498a4d3557ca0a8785239e4b140fd838124d1526634a94991d3550563bf955f258a50541f78fa50f064cec94f85250f0a50fc3bf847725ae420aa0ac7832abe50543c1955f23ee36c43c254158f1e36c43c251f78f061dfc23b8fa523ee1e143bf84770f0613f47d29415258a48f4aaf8399239e351c6ed9083253e4cec9948525287e48848e094a51a1654dc3c0805328824fdca6a900b2992498484192211c724af483e878309fa1dfc2ad955f248a1c6ca81842325a2340c1b890cca9931e4418092ad04ba53228fbd1f70f1154de84191c924c238e4910877f258a1e0c8e7955f1a8e376c27e84770ab63e9434b9537262e15ac8e686850cea385c72e8c891a9240dc3a58cf90f3d4b5e96b863120b13e963b6878aa7ef09649fb52c5a1063c5c9305263a4c61e126ced1cf2abe07ec3bf8d0f08a236749625377a0164dda841c7870f16420c3c2555f8f0e1e2c28d87890f16149caaf87911f4a535aaafc78b0eda535c93086a92abe522428f851d2442533c28292bd0d924a02a67c78b24c21aa4a6754898f12557c3c594d70a4e3e969308f170efe3b3c97f8fa50f1d557e3c5851b0f12557c930878b240e1e0ca44955f239e4574a6b878b0eda49842de957f0efe11dc34a94ff26d21aa4a7a90f929ba424c0fc9377240e1e0c96d91c90cde19d480392ff1e2e3b3c3c487850ab61e0498b923d0a4a153495192bd2a063ebc7d386c50d8e344467683d91a0231cc74190731a463822aafc78b0a36535c9308f170efe1aa43c594dd0eda16f4abf90930f0a557c8e792070f0649f480392e322ba11dc34a94ff0e7a156c7bd85270f1236240d3923d023a0f6497793bf058e37b2aafc78b0a36535c3bf878b0ab611dc7bd9261240e1e143c19341287e42443b685bd0d2a1aa4a6e957f239219bc33a90932abe4bfca7a91cf22ba53fc9928f171d9e1e2491e811d07b2149495192bd2a063e9c36286c71f5e33b4a548781239e1dfc9148c731d063cd470454a9a952)) (q (ReplayFast.packedGroup 3 0x3c5c8ed81a7258a420caaf92612682395cac551db8f1614943c0955f1e2e0fbc8ed92c521061a54930933b260e474a78bd08324c23c5caac878b287e146c3c4543f8f161e14a1f90831d9e18d48e74ecfa58a50fc3c2878b1d9e1e44aaf81312106498471e86312926069c9a0876d0b7a34eca724e3da87e1e148e7878aa927420c31892c524c21e049839492a39f420caaf91cf0efe38f4a714ecf8efe557c76792aca87f1e0c3c2878b258a420c930877f26821db4a1f929ea58b1e2c962955f282a0fbc9f55415a82a1e146608de92abe473c1c09039258a07ec6bc831706324fdc9f5d0392abe37a43bf908327d6) (ReplayFast.packedGroup 1 0x1e1c93190831e2e1e3c3bf92ff0f153c5e3bf8f1708ee1e2a78bcf17290a1e4a78bc78b1e2e146c3c44f178f0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008008000000840000000000000000080008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008008000000840000000000000000080008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008008000000840000000000000000080008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 103, 174, 179, 207, 219, 235] 0x80008008000000840000000000000000080008000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
