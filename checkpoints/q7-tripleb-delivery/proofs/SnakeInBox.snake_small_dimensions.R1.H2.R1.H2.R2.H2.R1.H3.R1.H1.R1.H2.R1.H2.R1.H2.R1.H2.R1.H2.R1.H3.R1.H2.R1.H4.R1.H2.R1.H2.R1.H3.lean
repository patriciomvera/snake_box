import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105603262)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x138840)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12e82c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x13224444809) (leaf 0x124e42274)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x115623444)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf825e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd65a5348)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13065927a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10de14426)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x15623445883) (leaf 0x128649276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x136e664ca)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c145) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106e06262)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4b81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x11ee36270)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11f88e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13d84a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x19226444809) (leaf 0x126645274)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11762726c)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x16224447889) (leaf 0x134e624c2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23542c855)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb956b236)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x14227c48821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x12a64d276)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb155b2b4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e00260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd159b244)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x137e684ce)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04406)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x11de34270)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b924c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12d653278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19224444809) (leaf 0x125643484)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c6786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1288a0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1368bc)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121812)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x124898)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12f82e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x73066)) (.fork (leaf 0x1822844f891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc157b2f4)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12964b276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12781e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c578a7)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13583a)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x18620c21803)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5a034)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13b846)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x117e2826c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13666527e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x101163) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13a844)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x114e22442)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee35c5b897)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f23c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x123816)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105e04262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1388c0)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c5d89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4581300)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15224444809) (leaf 0x125643274)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe615429843) (leaf 0x128820)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b452825) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13466127c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124818)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12163b272)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x72064)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x128e4a276)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13766727e)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x11f637270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x14620c11803)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc658523e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10d613266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x126e46274)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11762744c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13f84e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238440861)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12363f272)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f897)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x13866927e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12a824)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e635270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394568a5)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11161b434)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f80e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12de54278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x15226444809) (leaf 0x125e44274)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x116e2626c)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x130830)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x14224447889) (leaf 0x134e6227c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x109147) (leaf 0xd7da8248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12263d272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13e84c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134838)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7506a)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e80c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x129e4c276)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x139842)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12789e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5d03a)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13b8c6)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16224446889) (leaf 0x136e6627e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14227c4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12be50278)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x140850)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bbe1b8859e9ddb229c1708eeb80da0362774c8a705c201cc06c4ee784ca098c71f4ee59a5234e274ace9517353b8e74a8b989dc33a545cb4edf9d2a2e5276ece951725399e7338ab09db7399c5574ed99cce2ab276bce6715553b567338aa89ccb39945514ed39cca2a82768ce65153d3b3e7328a9c9d9b399454d4e639cc62a12765ce6315053b267318a809d8f398c53f4ec59cc629f2761ce8914e93b067388a1c9d7f39c450d4ebd9ce2286275dce71142d3ae673e89fa9cef39dc4f54eb79cee27a273cce7913b939b673c89da9d0727347418e6d137d3ad674189ba9d67228c10a4eb1913e0812757c89f024d3ab6451805a9d571ee44b687bc9d530be407f4ea78aca24cc2b14ea589d6158a751c56909b614aa750c4b5096e231274fc8b30d0220f44074e9d8d0220f43584e9b9c92103c3a084049d33040c4544e97975a1a6c5d74e95971e39345c84e93950e138c5444e918bb617742ef85e11c8a1ccc39a88c49d1f22a407f8d6502093a3603680689d1727cc4fa8e69883222b2731ca791c9629ea732ca9709ee2a62739ca8711ee2a22737cab3156a39ae0a185151155399e5528e53154d39d622e80af115d3a1e5328a63146e23c451c4e81949a03945274e899d12297c5268a4f1cf63a2473f8e7114be3a045068a1d145e3a247388e7d14be3a045308a45148e28dc51c8a2b14363a1c5054e7b944223bc5114e81949e293450188e314093a267448e811ce2287c73f8a111cf6280473b89f11cea399c7358e6f1ce639947318d371a6a2602731ce63131d3996732899c9ce739cc4d34e6f9cde26d2735ce6b1389399e73389d49ceb39d44f14e819ce239fc73e8e771cf228cc51a8a21144628745068a0f140628144fe89eb13ba3a047368e69137a26fc4dc89ad1b6a26aa740c9cd138e27240758e809d1339c473f8e7d1492292c51b8a391d0a28bc50e8a0f1d0f27ec4f988df13e93a1651c8a37144223ac5114e839d0626a472389aa9d0739a44d64e81892222a2738ca131ca2285273fce7d1cf627fa73ece7d1cfe39c47368e69139e27444e489bd137e26e44d68db3135539fe73c89de9cfb39dc4f64e7b9cf639e473a89e09cf739dc4f74e7993ae393c4ec4e7793ca39244f34e759cce39c44e94e679cd6399c4e14e6b9cde39ac4d94e6f9ce639bc4d24e739ce639d469a8d3312fd39d6731898c9ce739944cd4e719cce39b44e04e679cd6399c4d84e6b9cde39ac4d14e6f9cde39c46998d3112f939c6731898a9cdf39944cc4e6d9cce39a44d74e679cd6399c4d04e6b9cd639b46988d2f12f539b673189889cd739944cb4e699cce267c7348e6b1a5a34ac4bb4e6b9cc62612734ce651325399e7338e691a5e34b44bc4e699cc6261a733c9951ccb228c4c84e63913e260a730c0091252002a72fc009124e002a72ec009124a002a72dc0091246002a72cc0091236002a72bc0091216002a72ac00511aa001a729c00511a6001a728c00511a2001a727c005119e001a726c001119a000a725c0011196000a724c0011192000a723c001118e000a722c8a511422302721c8a3113e22fa720c8a1114a22f271fc89f114622ea71ec00b113a002271dc899001538e644b800a9c6f224c0054e359122002a719c889001538c6436800a9c5f21ac0054e2d8fe6002a715c7f1001538a635780069c4f1ab40034e258d56001a711c6a9000d388635380069c3f1a940034e1d8d46001a70dc6a1000d386634f80069c2f1a740034e158cde000a709c66d0005384633580029c1f19a40014e0d8cca002a705c50b000d382628480069c0f141c0034e058a0a001a701c503000d380628080069bff13fc0034dfd89fa001a6fdc4fb000d37e627c80069bef13340014df58996000a6f9c445000d37c622180069bdf11040034ded887e001a6f5c43d000d37a621d80069bcf10e40034de5886e001a6f1c435000d378621980069bbf100c0014ddd8802000a6edc3ff000537661fe80029baf0fec0014dd587f2000a6e9c3f7000d37461fa80069b9f0fcc0034dcd87e2001a6e5c3ef000d37261f680069b8f0fac0034dc587d2001a6e1c3e7000d37061f280069b7f0ee40014dbd876e000a6ddc3b5000536e61d980029b6f0ec40014db5875e000a6d9c3ad000536c600383ab000936be00383a9000936b600383a7000936ae00383a5000936a600383a30009369e00383a100093696001839f0001368e001839d00013686001839b0001367e00183990001367600183970001366e0018395000136661c880089b2f0e3c0044d95870e00226c9c385001136461af80089b1f0c040044d8d843e00126c5c21d0009362610d80049b0f08640024d8583f600026c1c1f9000136060fb80089aff07d40044d7d826600126bdc121000135e608f80009aef04740004d75811a00126b9c08b000935c604480049adf021c0024d6d810a00126b5c067000135a603280009acf018c0024d6580c200126b1c05f0009358601980009abf00c40004d5d805e00026adc02d0001356601580009aaf00a40004d55804e00026a9c025000135460028023000d353e0028021000d3536002801f000d352e002801d000d3526002801b000d351e0028019000d351600080170005350e0008015000535060008013000534fe0008011000534f6000800f000534ee000800d0005) (ReplayFast.packedGroup 6 0x413637986f110aa0f344558049114d412e36082350f7141262bd818b1c8a3954721504796ea40d45b95045968a2cdc4848b38a0872ffc3928c00a083229c06c88e701ad40fe32a8624a07b11a4312503b90ca0d4c45a50079e2a401c72250398ef61ddc462503787861baa81ac659115e07a433188a8a06722bc0e38f9aa06322bc0e381bb205f066c0cc8e3e9d0710bc24b4ec391560ce40c681609d0313d42ad4e859b9237443744e71860e22ca73fce47077539f645b83351ab63b02744c8ad0b4e25242d14ebf89b2167a760cd7b1b0a38fa731c4ed0bba1742732c7410e7e390274cc8a91d3223840844e67855a0aa44614e738f7625c43db502ba05639cc7338e651d962a547318ec11d7e3a2473e8e7f1ce229d45318a7714423a147408a231442299453189f313ea02d423988a69d0327ec5078e81144628845328a6314062814070848711513a0650e8a0b143628c45228e8114b53afe75f8a2b1d863a1c5204ec19d863a1c7608a4514ba3a2453b4e73a0362afa815cad315a240ac5608e73158540ae7658a911da63b6c73cd01b15793b2e7658e791cee29748158ec1148d39e65398e7714ae29345278a7114ca23cc5314e77a056290c5208e85205b3af4513502b9d7a3afc5164ebd9d7a40ac8168e771cf240a4741502d9d1627e2815d015141140a64e383e31391409e5c08e57170540965dd8e551779408e5e486c11795408681088a918e60bf4638502198e21fbc639501fa03e22cc6688857199d407e6678fbd19a1407645c8cf91fd633da75ccd191cbe346a737cd211cc2348a760cebf14623b0480a8e7f14193afe75f8e6f1d163ae2737d01514153a2e4f988ad13ea3a2c78f88a6a0372acc80d8ab31cde22bc28d8ab4a03722ac55a8147116d3a5e5d78e97116a084c5d6501989c2167a80bc4f50ca2175280aca031ef22812809ca6314ca131425f8e44a0232fe46058c0d17fe30045f9891517d5403e35d87cf07821baa806c3cb0f9e3d52805c7cf07961ae4375500989d61582803c67f0de540162ef85dd1e29400e2d288aca00313842d24fff9166389c70f880c9ffb157c7f88dd31c893fee459880f12c220427fcc8a91bce37c424c4ff79fde17bc79c4ff58e9e22c27f9c59d11593fc62ad8dfb0abd3fbe2f885f51e293fb632e84ef0ab53fae1b78fe111653fa61b388b89fcf22a42348fe58caa125a6c4c29b1b120a827f1c8ab02820d140b04e019cd6146c4574df99bf238042ae4fe190f622b27efc8a909363f447eec4a71c893f6e24088a69fb3026404e8e3e9faf0c5c18a8e3e9fab0ce41a188c29fa71cc439b8e449fa322a424d8de3092d3f3e3a888b09f9b202c4594fcb90c6156a7e4c4c1098623127e3c83f107620e441e8e45097612f44624fc5996a210465b4fc38f161e447224fc18f7e250c3e04fbf8f161e1c3c88e450aea23127dec33f116d3eee45781e3026a06f27dcc7db0fca23127dbc5830b0223127dac5950b263ece35c8e409f6313d445a4faf8f061e047224fad84e209a42278f869f1f229c2528f8f09013eae78a86ec9f532bb45814fa78fce1f0a794c10711513d0601c88ab007600dc453803d1c8e22e479f8f411e623ca426d88ac9e5322ac45c8f3f114e3d043e786b50dda3c54794841111593ca645c8f29116d3e9645785110c5d3e8e18788b69f431d644584f9f8d32218c7974f9d861e22da7cdc1bb115d3e66417896510653e5e26b84ce9f2b22dc48e83349f2737846f4849c9f23338c72d8ce49f1f37846f484a29f1b24140dd4f8b915e07747a34f8984c2099c7c3c6b50f7d3e1662182b118893e0e65a8cb7108621147224f81821222a27bfce450cfe1d627bec65d0cc23a627bdc25b06cd3cfe79f88b69ef3020c21888a89eef30746174f2991563cc4453847b08aa3ca418388b29eeb31f472c8c7e9ee3340c7b84f739152078c0814f539ea634327b8cf531a153d6e7ad88b09edf20ec41c88c49edb20c445a4f699ed212727b5ce231c4e1ba27b4c92f093d3d9e0ce8f6511593d8e1018f629ecb17742eb4f638d1222ca7b0c7ef07c23d2a7afc44908093d762c784ce9e9b22147a64f5b851e243c1484f59996a0c8c65b4f578e3224cc38b4f558dd625a43744f539a0e39746844f4b9e9622a27a8c7cf1e893d3e36386d50e253d3627a85cc9e97125c49f84989e6f3cdc4534f4988aa11ea7a3c8af03263c9a7a2c44f1e871f9c3dd4f418c8622b279fc855060e22ca79ecdef1c06391279dc55b12a2157279cc71f0e42231279bc47b127e11e279ac69b11693cce6f88e449e6322ac29389510a493cbe38889690e1d3cb6453863d1e453cae0de88ae9e133c244584f2989ae3904359867b0dd53c9e0dc88ae9e4b19543144f23914e1f3c22d847a9e43089c1108e3e9e3f01cc20d88b09e0308c47804f1d89e2156a78dc2af0556390a78cc5ed1e293c5e38989650e2d3c56391871d1c893c4e457819902a606e2788ce150ffa3902787c3c90e461bba786c47f114d3c1e3bc8f069e1709cc13a8e3e9e1338843aa8f078efa3912782c483114d3c0e77d830f11693c061158e3e9dff01bc2cf4efd8822105477488b09df715944a6855e9df30c3c45a8307063222cc43c8ef49def04340878e429deb1a0c41e880c9de71cec39e8e409de309bc1368e3e9c4322c43a88e210ea9)) (q (ReplayFast.packedGroup 6 0x45c60f981a0a2df0bfc10b501d85fe081a75cc2ff00b9407e1c5835c9d7b0e240944ecb9d963af280acecb14a6405480f8a6a9dab3b2c76a8eb914a93e467c8901ca043408480e51379f2244da8b6d021226d45ae6598cc2a2d332c46615167996633028b2ccb11981458e6488ca2a2c33244650515f98c239b28aecc4118a5456e61f8c52a2b331046285157987e31428aacc1d1861454e60f8c2ea2a32fec607514f97fa303a8a6cbfb1821452e5fe8c10a2933b1c5f34e9596be3a528a3cb611d29451659a8b48a2872ccc5a45141966a2d2a89fcb0b163d40ae8158afaa27b40ac57c4ebd94a63b52765cecb1d7a28a2765ca25147d3b966888ee49d93343c7724ed39a22345276dcd0f1a2944ee89d8ae29cf344ec570502ba27640ac5724ed79dae2b2a89dd13b1cf23b6c7698ec91d962a4a89dced7159d44e676b8acc9dcb344c7724f539a0a3d4a80eccf5203944de679901ca0bf33c482f513599de417a7c8cccd1f2140866658f90a05333248144eb5998e3ad2736cc6f1cd93ade6368eb69eeb31ac7ba902118ed3dd67ba8c82a08f2fb474bd02317b13b1e5d58ec69d9f2ea47674ed1974e3b42812cba31db1408e76e9023204a2e8474b8bb0a04b40945df5023a0462f3274acb711d293b8e5b78ee29dc32db4770502796d23b7a76ed1331dba409c5b3904716ed409e8138b84a2672d44898cb3b225f2c94896cb1122572c04894caeb1d8b2b5c766d01b15893b565349014a037407c80d8ed51d9a2a2c5338ec4a037406c55b501f94a23ae65128a3a9d7726e475d4e6f936e3aea772cee51cde3ae468f4e6f9cde349a772cee5203e3ae468e501f9cde34927c8cf9119c2407c66b4f919f2233aa814d02919be407c66a50299f2233a275aceb519ba407c6694eb59f22339a736ce6d204231ea736cf75190d3ade75b902118f13ade7ba8c849d173a2c8108c749d173dd46404ec79d8e3a2c74b8bb89d1740945e34ec7a0462f52767cecf1d8e3a5c5db4ec7a04a2f12767d02317a53b467688ecf1d2e2ed2767d02517853b468118bd09db33b647688e9717653b468128bc09db3408c5e74e959d2a3b648238b7e9db3409c5c64ee39dc63b648238b7c9db3409c5c54ee19dc23b648238b7a9db3409c5c44edf9dbe3b648238b789db3409c5c34ed79dae3b647648a8f1da13b5e80d8abaa02b405476b8ecf1d8e2a3280ad01b15713aee75d90151d163adc7368eb52051449e27288aca24b0c4c45a83090ff622ca891ccd92076336a890c7ef05fa22a27dfc78f1f7d447e72686bd0d2a19c288ec8af028240ca88dce4908121012804c5692011446645786552079445e724808f00f601a27e5c05307c63f2a88ac30711713e5e7258f969f8f392403f80689f9320e441d8fc91f8d444e724806d04ba01a27afce491ebd3d867b088a89ecf064c7b34ea39d4622aa888d03503dd3a7672a8e9c9ed70c3c45c502d9c46389c8168f6aa21f15cc0c38a6514c612cc25690490232229a886c46f0b223a6a885cd6d1aea0a7a884c2a511c20a7a883c7b912821f02882c8af1f3623f40df5103915a169c49b85a49f273e4c45451018b4622b287fc5a1115943f62d388aca1f7395c33350f98a5a22aa87bc28b116143d672686709cb7396c43750f3901a22ca878c82d116943be41a88b4a1db20bc45a4e5d9cba222a875ce550d6143a641588b4a1cf20cc45a4e5f9cbe0e32872c47b114d438e23e88a6a1c318ac45750df9ca2111a86ec7571161436e3a988b0a1b31d5445850d79cb21fd286ac2891161434e14688b0a1a30a3c45850cf852622c2866c2911161432e729850ca193392403450c781ba229a862c0d9114d430e06d88a6a183391c01a50bf82ce22aa85ec161115542ee0ae88aaa173058c45550b782ca22aa85ac335116d42ce72584cea163203c45950af902222ca856c529115542ae29288aaa15314ac45550a78a4e22aa852c8131165428e72f88949cc3398444d50a18c5a22ba84fc59f1159427640488b2a1370404454509981fe22a284bc1bf115d42560e088aea12706f44575091893a22a2847ce490809423625088a8a117125c4545089893e22a2843c4991151421631788aea107126c454507f8c5222ba840c625115d40b64b586ee9cf722cc42a8fe11f99417602483cf11553b26764905d14da29bc5328a631d0e39ec82e8a6d1d0e298c5328a6f095a22a45278a53147a40b45108e75144539ee4538113115229345298a3d205a39de510846d1445417682e8e77149e293473d8e77149a420482e907f205a28fc5128ebb202a3a2c75b8e6d20523ad44db88d91371420673b8a4d20ba229c51c8a3d20fe40b273dca37147a39ec816507f9442025c511507d83be070a7d7cc431f5e311283dc8af0c4e2554315507982be22aa83bc7cb08b63aaa83ac233047238fa839c0ab014e38fa838c8a70c6e105c786506f8f6e25ac3de506d915207ac02980fea0d72b9c2b68ae8a0d339841c95067820a22a2832ce470d6e0f7c1dd4ea58ad23a92831cefb1fe215ac72250618f0a1e344625029a052272a73bce7714ad407680e8cfca0bf407467d505d9cee2962745ce8b13ed405680a8a06a0b722c434287d70ea14166456841520af22b42ef85a2a0ab2ffc12b8c00a0a72cdc2f18b38a0a322b42ee84db0b4d413e621877f1889) (q (ReplayFast.packedGroup 6 0x400a973c699106d3ef642b8fbca5cb22ac42a84e11e613ef67de88b2a5c719043238f38a5c31bb470f86eaa5bf0f341e590c125bb04fc45552db915e19243218f2b026a22aa701d09f1c06440296cc04321813d2e454842f1e9537f66fe855ca4cf01d49334e1d9c3a43a296bc4b1095e2312943d28719294b5645781c702823caa969c1e31151496678a92591c894b462b484e91d4d494e60c8c2d1876494a967cf151c8a1a04379527fa4fe1bca751c8ab0ad2136c751892d21f1498e45781dd24c54b366f28def210d4b2e2b48e449eb332bc8b5924d197a32fc7ac8ca519554b2633a90f4a58f37a46f09086a58b2cdc2f48b38a587309c960cc371891405645690ff128a4402743cf150e313b2e7658e87202949e60e3927911594afe737905d1d754af65ef8bf2a57732d44258cb69eb722c403882af1eb54ae6573818515d14ade62182bd18894ad64558e43234a01148fd52b3993232aa958c8a901024262957cedb1d914a0e74084f525054ab6573857b15d14aae5878b16a5531a6c15252a789d217547038562a54b379472252a39e52362477b52a1821e22a294fc1e31e554a7659b85eb16713f0e6218fc3188937b67d08ded1f9d4a6e33c90f4a533063c0c88e3ea52f076479552958e26258c38a529387ae1c4a948c8af038e04d4795528f8ade3ce2946cae70ae62ba2945cb9d1ec62e7a8cbcc65232e319a944cb9d0d0e2e7a943c68510294a1626890b2a50737142b15253a2ba463c8af8c5d22c23adc92952819ef20a6a935c5db24d549fe49686f0a4fb0f84454527b89be20fc84e52058bba481293cc4e1115549de0e388ab039a40044565275881e3902939ca6514c6046408d8e42a4e342cc720526f9c0a400a936c8a903c64262935c5e1118949a661d8c4ca4cf01ac8645265915e078c931c14f1e4d498602b91aea4bf37246e09086a4bb077c7a3525b9e2a39143468718a4b31a04377525789b2390292ad0a71b9642a2929d165191e4934928cc9d249f32b465e524da2da40a47a991351db63dc4764524b915e071c7dd5249832648c449e8f66a48f177c72252458a1e144c7205243962e2caa920c6ed12ba1bba91fc3e11f3d48f620a875aa477229c1e386ed243a374449a8fdaa473102c84752379f9a38148525235915e3c9c47d9096a4670ef473f523189d217742ea4dff9c1637fc2ea522fa11a24ec8414f7f8d0a37363758dcd0de53c264588f091e0e10547bf522d878e129c7ed522b915212942129090a45322c434288791f9d489e1e588550dd54896215908ea447229c3ea83cb114e105c32190e49ecf13a47b3522189ea10bc44285cca33b21f48ce88b0a3a322c420a91d0a43f1b4c36c90a4a43b37446e690e2a437427c6f59002a433229c25284111e19485e45991b7239547ae8f5829aa0b722c443c905aa42b18d47d252138136027c71f5211a07642d2907c7c70fa63dba906c8b3215e46dc6e48dcf2155482e72091ef1cfd48260cb81952329481e2ea85d309d2108c78a520589da1752901cf7900fa422a900c63523ff144431851fda07642d28fdc8ab217a23d485f51f9916207fc15590cea3273c542f39192a3ef21e445651f58846129425151f390c63a028f8c3c11cfd47be28f851d1c8147b609e8e3ea3d73de4040908aa3d322cc4628f6f109e42c28f3c2f3012a0b1a8f2c64f0cb63dba8f1cfd1210637448db4f999f3222d27fec70f0e2638647fe51e18a32145c72051df878639fa8eecf792115476e7298f1aa3b322c4207887923a1475e23488a70c6e129420887cf1e19468683991a0a3ab37946f79090a3a722cc43c868521e53e5e28b8f96a3a322c4342918ca39f229c20984a51e193d962768f64a39b391478a868f0e31472e45990a5215e1a048e4c4df1c89388e8578e231f99471e3e287cd1edd47168028f152387137c87f51c18fee1fe472051bf8cf643d28dec14f027222ac31a8e01210946ee21185df2373175c4a785d2a23f19e488f51b38fee46ca8dbc83d107e39128dac67b223d39a673488a6a36719f488f51b183b607b446151af807e027c09b90c0a35b0c1445c51ab832e065471f51a98c9e18cc87051a782fe060c78d50bba17623e483c51a582fe060c72151a3815a468617982c6a33f07740e38135038546767f083731165466e020815121814666230908ea32f0b943eb88b0a32b08ec11e8e3ea3273ce42f28f14a3231a4c87a4e159c2a3844874518f989a313c7c28c371842309a8c6c8b10f923f3a8c5c8af0a2218d48505189915e147c2389080a30f229c86388dd2185461664b8ca89d17322c6348e8aa307311c62b5181984a30e28bfcc25186945f66018c16a2f7408c5f7517997b62fba812cbdb17e9409e8139024a2ef2cf45a95175967a2d62895d129164d44c65898b26a2672c4c5964ec59d8a2c0a80dd01b15bd3b765638ade9db3406c56c4edf958e2b62823ce97208e301274bd0231d2e2fc2811d0231dbe3b6476e8ba4a047408c5ee4edfa25e3b7c8998b6aa25f44bc8988b54a25f44b48978b3ea25b44a48968b28a25344a48958b14a2533b148948b049d8b3b347628aee9d9b406c7668ada9d1b39246a08ee71d19406e76a901b15913c8669e8d3b1c8e01547908034a2e7392404c806d032201a2824c573030e41227aec51d0ff2392c27884d91eb9) (ReplayFast.packedGroup 6 0x504e5ff8725180150468e0867721e93a2e5ff89151801460e8c18e8aa81f1d0c12d88b0a81b096c458540ba7423ece35d8fb2a8131f9ca03c3e10e25501645487e72115500e2e9894b0ba146768ce88ac9d8b3b1422f8a231d96293c526934d012628dc76a4ec5914e28e49c98a231d89500622a840b0b164fb29ffc13b027e38fa9fec9571fe54fee12d88b10e8641da9fccb2320a62cac5a053f7914e28e476253f5a05249469b89250a7e71f9c45452f5a5ea22c29f8c4eb10c615744aa8560a0a322b43219050a7df1d143a38e40a7db1d1c216908ea7d7055469d823100824f82822cb47208a2c8c59553e9a12a23a479353e7a36e439a7b4cf6911514f96453864327b54f8e05490c0a7c338fc7ec90c0a7bf0f7c289929d877e39fa962d2c5253a39129eec51320c94f6e45387cf0796438a9ecc7cb0f714f5e05293d29e4b3c94457535f966e4d7c59c53d59156071c85e5127a24e138c45553d380fa43229e8c08f012238fa9e7cc4d197a31746568eb7279b4dc464e53cb842244229e4c08127754f1e31c885121454f167bc93baa787243486853c188e211bc72053bf916207fc9db509ba132239c84d53bd9e6a44229ddc2a112220a7a9dcc6bd24994ede45890cf11ba434a954c69725514eae9d588b2a76b22d4877894d21d94ece04082a0a763020445453af8c6e39a620b90e49e3f3c7c73453a791560d149d353ad9c9e390a8c4d189115d4eae879894721494ea672782b71c854e9e0239078a74b1a5c87a53a38fbe3e7a9d0c45b0f9e1ee2747ce8f24354e7e35c91bea73b1f443e490f6a7334e64457539b8a2242a2796c8a707963cb28c4c65123114a8622d84692542229a9ccc65123154e5e455912721713a3e31a863b2179449e0929127116535c66b88e8f272b36247215393812e11b44545391a086301a9c7c6f31b9a3894722522588c648926b8c8a9021a01dc83350c5a18a35c4861538d915e028496a538b84b20284177930aa7132b9c57481870316390a9c3c2f901020a6a7eec4a51fb94e1683c8d7d217942264549083127242229c1c6b50f9e1eea9c0c3e121054dfe455833b1166138442c90a6a6fb01fc889537b860e22e29bcc8a708a23c32929c043251704fc83c4ec59d963b549888a4c9db322cc33d8e7aa1ab22c486a891721ed49363f384690f6d3c962348f249eb3394c7225123812a02b44538e7521094d1e9a391231eb14d1e4599123195e45ac9a3924ca57f11348424e6f9cde2b5445392bf14723b647d493271d89465e89191972516303460d8c0724a5408e891924ca043448c810515fa32e457a745d28b232e3a2a75ad1231d693dd68cb8f74a27339bc89c5027a512409a75dce6f25123aec8118bf49da34a247684ecfa5123b3a8a4d289229139e67378e789daf39bc76b501b9d7639bc80d513b9cde44ea74bce6f25123aec74b517b9d7639bc944917aa25739bc75d912aa25b39bc75d912ca08f3aec7379289208e305a9bbcebb1cde3b62897ce6f1d7644ba9bace6f1d763b12766ce6f1d763b3276ace6f1d763b52765ce6f1d763b2a894ce6f1d7644a4596513fa27a44fa8b6d12322d93e468918f90a26f448c89b5029a24640a28b1d28b22c5458694591609d6f465c75b4e6da32e318c7365373a51632329b8d28b191d4dbe22984571c813d8e3438f6311614db6453810f008a431a9b5c149029a38fa81fd03f115d4da618188b4a6cf38044558141116d4d960a981551c7d4d8e5868b16a6c322a46d583d51fbd4d7e2fb85f31c894d76456858726b7177c7445359916a39148db868f1ed94d5e45581c7028241e279ac2131e694a6e34a929aa6ab436c4ae90d8a5eb1f2c97a535387c2218c387535185660ae44614f1f9e3e22b29a7c229045e38fa9a6ca65095a298a961c8b118463e14961534b915e053c9a4c1dd21294d1e65e8cbf1f8a329c655531d996a4c7465b53459d7639bc766906b1f514d0e1a281412683248485a533f8fbe1f0a99ed05526772fcc99ccbd717bd4cc67a991351ee24cc299bc5cf12ae1732815c6b30d6e3902997c58d11594cd61778259053544f6737913d266a2b54749932f20554cd673c902a9d274ae4560528b916e44946444e6f950e39bc5438a8925163a4c456528b824a22aa737c8b3224e2a22891d123116d3aee75d92bf114e0f347375289a5124a2c458519798ce31948cb93338fb2229a998cd171dc94cbe76b913aa65b118c214908ea65722bc04981e325214ca6049813f26094c9e8358ac2a64b073493c909ea64704fc9815321916210543c88ff49bbb37746ec908aa63f013c7a090c0a63b212c4248e44a6370b7417188c2a6330b9c16351f99152118c214908ca49722bc049924a9eb73d6c8fc8e42a62f44843f182a4a62b08341559108a62719cc34590f4a62329940898a629c3b3874873530f80a64c363f388a8a6170b4c163530991524c1e23184671c814c1602a9303807e4302843cdc51b9e421a6dacdb51b66422a980d0911b86422a97fc8b31c8a472c3408e270de54bf645384a7078e48b497dc93521c54be625484ab118948b691688a6a5ef22a4252842321194bd620b8fcea5e7389470f90daa5e34ba449a91c2a5df22a472283d71fbd4bb645484a508464242975cf41009a43027afc4291ebd470e45685dd23854ba645685dd09be)))) (q (q (ReplayFast.packedGroup 6 0x50cc17794ceaa1b0504a85c34521695426a2e85fb1d8d541e36186c521c954167b6896721cd488632e9220a8d30b2ca34528b915600fc94554df856e1e2ca6f5503a0ba011c378550187be53faa6ac8a7021e5352a7fc45923e153f6457863720f553ee79a8714a9f30204a7954f79dc22d045ab54f58bca432aa78c25b29e153ce14d8917053953c678d9315054201dc72154efa24e41e2771c7cb1dc551be82b946ea8f70f8c02a87149ae743dc6b990ce9dc7105c3ad4ee1a2763b8274ad13b228a2cc474a8b4522922d6c8a88ee31eee4dcc8ab8bf722be302c8b28c1b28f6408a813d13b204d53b689d8ee2a28f44ec8a354eba2763a5274bd13b1d2d45ee89d917aa08f44ec82354e984223d5aa73c25905360a7c1788e66a9cb41242ae54e3a05e22e2a70c44f0f9e1f0aa6fcf591c855376150829f22423cd438c516b994a22d49448cad268e45ac64c9023192a3f1465e54db8156014c86054d98fce3ff272fc36b1cbd535e32e84f508464cdaa6ac8a7008a461aa69c8af0a3a44627dac6bb1f6953461528d6f0535533e1678259058d494678b83d92399454e5ef8bf92022452c60d91531856455c61d915f189a4594a1d925120455336455804726ad532e22686370c614aae5a2904520a64aaaa64c8ad200a440aa63c8a900b23a62a62cf15200e0f2492054c3a24a22daa60c3db293150b61ec942ca97f13ac2b78562a4c722bc9a588e924c552f6573858515d152ee1f086551fe152e65ff872b180152de35f83df0e1d52d645a90e912ea43c2a59c7c90d6a3f0290ac587115e19449cc8943242946163f190a8a30744ec65288b522662d045ab8ee117be2fcc6038c19184e30dc624941f251232b48b5913122ee409c8bc917d22fe460c64d8cab230952c632e84f50bb1461665f90291f223d4c9578f7120be3ad465c8cbb1f8a32548c254af861e22da854d3071c821aec3df50f9a1f224b485454ad915251747635127a24e22b2a55c7c9294d52a61ec856b0abd529e3ef8f869fa72ffc7e98c00a94b136c2ee85692195528e27990b2a943071c4558879284d527e43f85e10ba144ee5b2945d16c5458e8b1913b293a2b7289dd13b15e952765738ae912062b52a4dcc151826097c3a188b0a933115c8f85497916613843429495a13a25d47e6547d8ca21974a3e88aea927373c7225491896612e47224ddb9bb637dc720548fa0760d3c873548d885e4c02a45c2c705b20b344614eeb914e38fc9098eeaa9131aec9195487828a4c12a42d3d11d1943ce45990f312be42baa41cf791e6a1dc417c829aa90311842328e40a8ff1034847547d815a22a2a3dcc2b197a30ec6568c4d28764f32a3ccac31dba22ac5788af325722b5476f5477915e02840e38f8d915e3e3479553d99cca4f62a3ac65f0fca51ce4418e60a4bb49744575471a0b251be7018e44a8db19e473290f4a8d7096c73382a2a8cb0f84a32504f9892312c8278c3322fd51a616a88c2a8cf19ec91354658cba3a027a5c8a90fd63d2a763c8af1f3623b484a4ed18ca642028a0c8711cb945168a29141166e2ce45978909164537a68718de921c9476e4548a4d1cee3b2a8c9d1bb1e2e3c548c984ed0baa208c4108f2e9fc3485c45991b71fc2252443c90b11d3e1a2472291db219d479645491e523c54dc64598f6f118a21c487951eb86fe47aa8e2d1c5115939b67369370a2c339b48b04ee19dc23b4273cce7915e9458e89d8af6a6e34dc48b15289a6e2327a7bacf75188e316a767cecf25123b1c5f454639d9e2f929b9cecf17c53dd67ba93729d6f317c75b5433816250caa30d39308a222a2a2fd39308da22a2a2ed45d115a19240e988a6a8bb22ac32288aca8b74e4c23588a8a6134f0445780a31e56078c984543fa32a50faa18cda9286150463459410a4934cbc92454478faa511a9fdc26927f54dfe1a2937ea57f22bc32a92bea6c336a49b0530581224c129b4c8b710c64da294dc6b325354d0e9a188b6a4f3071c0e69279214d4bc697888aca5b718dc96d52dd8c6e22bc324864325ba3caaa2cc44d0c9e12a48415457a42a22ba8d4d1a9115d46662c8840f2331447e39f911ea36b1fdc8da519b8462466a77acef511653a3669d8e8ca84b014ca1252258e8e48929eec3c327b94fa69f488aea6ab4d544585323813a4c8aa2ac58b080e107c8475453832202c41358fc6a8a3163c26a85172165513e2c8841d080e46628d9c73f23653fae7f58fe89cd74cbc73586151e4d3b7689c8edca89b40d43299092a7db162c9f6544ba06a077c99b54499fae22e2a23c417288551161e386f0a8871a1443c875aa8830c3c45a543f8d821f243df543d8f7e3f04795845f0146229aa1dcc5d1d6d50c6a1888b2a8730534a1bc057218150d62778589285d50ce0598e3ea86346dc26f90f2a85f136485950ed916a20f434890eca85b15ac2b0542b9c323912a14c30b061a38fa9fec8ad27fa427aa13c8ad0c8a13849fe9324a7db103c9f64f2985ee0b1a73ac0a5015238fa9c9d3931cea229a833c8a920ce236c794515fa2be4582a12c091026e4c0aa11cecd26ea3ea495c8ad49d633d8c75854219892507e9b98c591ee950763e4904a9ee722a402c8f72a59715ac965541b8b2a164c72054199a9e35345328a6324e60454453934d1151505e7b190b0a82b503c75587c92819) (ReplayFast.packedGroup 6 0x46daa4dcedf1f513b869b98ee1293558f682e80470dd558ee22a93d89b0b361418d532d8b164cb274dc58b1d3558e603e829aab5b1f54ad656379be21d6ab09d613196d58d6276883f09be17748655633a0e64f4ab18cfa916313ace6c4829b1e6a3acab17cfa9226158b65f08bf2a9bf1e44a6f562ba26245dab14cc072b1a309ab13c3d50ab958968db8f6cac472b9c57493891ca256e2b10cc33165e4aac5ad94ed26e62cac5a0914f17ee2d5c6058ee12b0e2f7c8aa961f97e6465ab0ecb192ae54f3e8b295cb279e408a998d3cd19da4cc2929d25311554a9e95388b4aae72c8c9fc8b2b2ae5586e61b9420ac332d5c77056179f522c645955615841e0a6a813d43b22ca4f34998ccad197a40a4998506d810241b2897d12f204d493e8b293cd249e408ab09c325064e390ab08cf35053556b678a95acac1f0f1c37652d18ca24b42ac8cc29186e413cac88c48ac1b073c85e560b89e650bab04c07720cd581e029809123353fde1ee8e7e9fdf3fbc7fb560580823c82b01c26905ae028416356018102426aaffc3d1291157f672095fb8856466281fc655207e256483f517ba2f63a5c8be905517ad57e694191b6abef45e48be55f58cf24e92af9c5890b16390293ad31324ea38829aac77d26a957c63418814a03322b443c9018abdf2cdc2f18b389aff3c9c6bf8f9a9cc3195c73052c98d164b22af6c26905ae479aaead5bf2ba957ae27790b2a0c73a9472283d520c557a670f8ff4abcf22bc0569264abcb22bca8c94fcabc71a147fa55e1a06a4fa2aefc8ad10f2577627093fcabb73dac45a55d988b6113c92e88a8ab87253cae15471915a105c93790e51b9251c27b8cad51ee1575e3f387beabab570c97755d39b923c32ae8c4171d7f21e475f55cf8f964392ae6d5b90ab93dc69bb95c8a32319f48c85583882e560aae0c0bd2b81417e7c8905f1ee1572e95b8e43254b310c15b8c44a54f4a9c80b8e1d254a1732ae4cfa9264e39daae3c7ed1cc157169158e44ab8736ac6d795b2a5df4bb497755c1817641e29d4cc43188a4adc9d48fc2ab7f36a46d695b29ebf10347af554b91661a0caa555bd8ae64fc2addc67d1f9d56e62b9857b1c8956de7ee936107aa56d649d908cab6722d48db90ef1f321a3c2768e44ab6346dc2758f6cab5f370c6e7855eab5b49041e390069bfb381c6fe55818c8e19044624f199e323912acbd597115d56aead588ae9e833d04ac055ab838a075484a55a9a5be4392ad3d17b22f93eb63f38facab4b11641e090e4a4a33c5492855a388523d92ad0ce1b1ed9567e38a89310e315676441887f25c5566e43c92f0ab330f1c7225597838a075c84a51f187ba47c2acac58b1ebd564e2bd90bca5eb19f497a5297915e071494b55919f0a3082ac7c5df0bba49ac3938e44a55f16cc2d790e89ee33d4c7b892ae9d773704a11cdcb0ab944d689a8f70a2a71f2c39c9565889e1f8c3df55398afa396aaadd55b2a71526ea4d956522a545aeab2916aa3075594a4d91829cef556c73b94229d2b526cab28e94a68f55949a35197a93655948cb4e6f9cee556c7375345aab639dc9a25023aaca408a8bed49b22f944eeaad8e7722763aea8aad49b22a93ddea4d8f76a03739dc80d517b9cee556c8bd512b9cee556c895512d9cee556c89653779cee4dda897ce772ab644ba9bace772ab64dd2765ce771d953ea6aad8fa8a253556c73b9128a27f556c89f513daab644f45858b209ea755947a94f71aaca3dc2ac6d49b1831562eaad8b08ab13556c5835587a936306aac2c7d5079a4392ac1c7d524513c6634791cd12621c527fbcff71e323ce2ac0c04b218155fe2268fdd090955f67108f3caaf722d4275883f2a0955e6997819320f5491e2ee9246aaef010c7905047808602ac7904e97aab6526c73b8e9722fa559c8235331aaca44dc9985575aa32515aab9cb43161e44c27fec3e11fa23ff2ab8d13122eb45d4770556f8fce52caab6c8a90fce4e02ab5c4292aa553667e894d8aad31a14a8755679d162faaab2d565116a33fc4438d00aacb33fc1c18d00aac72cc48225561915a1c743918f150822557e79e926eaabb47bc32a8630a4df3c344958f049c17382c9374f3da13e3cf4880555b95fa4cbc57f5559917209a41bf951daa3a22e2aabc20f1c7d55569e68cacaaa71af435f8e40aaa30c1c45c554f965e53b45a28b5aaa9b36bc6d591b7060e22caaa5c8b3107a42928f6c14523d955263e5875aa2ef45dc813517380fe09748b955478f921bc2aa2c8af03be39d491a55439c7e3f647788fc6aa8311643e786bb0f754f7e22c86bf27bd54fe431868f0d7e0f7c38a553d916620f49d5553b8d1e1c52713c2a311ca0a9270cce191c4e4ed2a9cce7720d622ac9c49419284554de45781df015a48d2a9ac1df0282071c04981c2aa67386c71493b4aa63048c85c4ecd9cee22a452793111d9954be7de90b4aa5b39049f790f4a7ef39dc4548a4d269a3b3276ace771daa4fda73bca21144639dc9c988a8aa570f843f5871a9ef70dfc7bd55298f92399488355278fce1c6aa92d37317ed548e45887d5082e3fd2a90c65710c23982a8fc07f0535547648f8fe8aa3709ec15255198b1e1644720551791623fd44b890daaa2b543445b4ed59daa3b2c9a68a4eaa270f0435d87cf0de1544618388b6aa1f22c43e48fa0a99f)) (q (ReplayFast.packedGroup 6 0x13d470e4ec9816202cc7eb4edb9db63b22ba1c8b509ea5c1aba0d397213d570e45a95c32d095cfe1f19302ae7b22bc1988317062a22ac1a280471fb240c49ea817127d55cee97892eea52322bc76a8ec5252228dab9cceaf1b3204ac80f835aae6f2c3458b5735915e161c3289084ae671a44a5a57319ca64d62b97ceb72d9555ae454956b28095c16adc9704ae5b0dfca8f572b915222d4abd87e32a0a36ac91591b6adaf22a43f196d6ab5f56bc72257298bae24f4918572797be5c969fc9618a9232994a488a62ae4715bc2b888c4ae43229c3ea83c1275d5746456858f0c6e5742b8fcecb1daa293c51c971d8c6e4afab51c1c7026a5a8ab8dcecb1dbd5c665fb97179816562a9a4c8af026a4d22b39c8ad0b1e3afa811d023189259cc65e57158b0e532a7a5c8a907c219747a55713915a2c34829962aae23510cb87cf7905624eeab86c2b105415c2e5eb90dca0b7096c73382a0ae033d74b8050c7a18e430c8c38f1f20b55c263ef94b2ae0f22d4442869929695c161f1855cae070a8415188871e6a52d2b80d1b327815bfe61e8c4cadfb2b9c0c48ae8a1bb40948219648aa1f1f24a87893721b9592eb258ae6adf74ffc84956f99f52455657395b915d1432e26f90ca9d9f2c3474b54859a82350ca42546d8d723694a36563b9b3658ea8f8c6b7089647c2a08cd9f1b4650429f5cd3f1a7a4faa8a3d1471d9d53aea758ecea293451c8a44ed3a9d645227a9cf531da53b6e7a98edaab0f561c8aa56f7ab0e30b2ac5d587185539e673c958aa2c7458cac554ed96ba53b2ac4caf32b115bd61c18887116959beb3788a6aabf557c4535561aac2229aa67c223299d550e94c95429da33b444574fad8f9e3eb2a6ed3bb29b950a6a1488b8ade73f5c45c56dbadb622bab59d6b3115d594eb2988aead4b5a94458503da07a22ba6c2d4c31b0940fe81f88aea3231cec8c855a5ab4a229aaecd45f2bb154d60c99534ab0b561445356f1860e22e2a80c6bb2a013dee7bd88b8aa1b543445b54c18a3e5302b77c30f116d50c66d69430a8eb21a4a3a56eda65e067ab5ad6b5115d4cb63a0932cac171fe4b05559588165652b02c0912c09560eac188b0aa134cbca84526fa4de229aa7fc6bb29fd5416a8288b4a42b48544575459a8b222a27cbc5930ff213cc7cb4ead87c63ab2757d1271d5d5646ac892c29bb736f46ed5577827e55dab75c2d320b554ae45487eb07c254aca5d96e99fa23c52b73c3df1d014cfe3e4933eadcb165421686511e993b865ad8b5729da3b82a5fc64d297d49ce1ea9082a4670f44919569794ca298cb4b9272adc7229c7e491b7082649ba75fcebf1159584eb098cb4a04f457c6269026adc32d34b0c56bd910a1944b5e56df8ca25b762c386309cc3220473056db8ca2161c84055b7968245d26d5c8a91b5656da9d7d3af114d5b6627985890ba15b5e454842f116a22149769091260246dca8290ef09da1a447ee56d588aa116472056d3a66e422c2798dbb1c815b462138774ab6b22a47ee95b51fbd5b3e39183d90e355b368ab8c3b22be3134a1d96cb994a22d44598c931f8a493ab64d57b2d8f3c1ca2356c59f5244cab61c8af03be064c91a505f87b6156ab60d6c1115d3ad6624943b283e4f3464c8cad195632f465c90291d6a417ab60c1932a6d5afe442842f0cba5af627a9336a5834b0475b56bba9aa3c6ab5cc04b1c855ade85b88d7217151e6a3c9588ab1b3024ac656b5889a194cb2956b3889a40fab58d05316815abe6f3875aa3b7476c76a932b146d595eb5582a52cae0a7ab56cf1528115aaeac18919288d5aa6532811714c559667d4965915d159165328a632c8a49cab53c2f92c995a9633f878b2a1d58ee6d0963aaaef02a4abb4d7191520204b0083e3053635c479a8e531e2a1c52b51c1e303853b462c394811da146662149198ad4358447b6569fa3764814722569da0865882b4dc8b904d25472b4ccf7905415a566e78dc30ab959665619659115547ee03693d2ac7b22acb1e91fb2d2a21e445956979caa5242b4ad1fb217e449c7e65693915e4fa4849809d205d5a464578fbb1d8e066473a4e1fa13622a2b00d6011151460eae59182ab3f1a3cacf8e251c3e1d6ab47d45d1f355a3651b88a7158622ac4548a4d269a39dab45c8b5107a1a3c87751c9a3923feab44c1eb2131556645c9559032e3b02b43ca4f1ced426e04081eb21354eb60d593acad0b36c46d58daf26b140f6329903cac1b0604b065683a51232b2b40c2ef0446580ab3fc1c5038559f643f92f8acf7064c7bd56799f52460aaadcbeb2c41582e2c4960aac9f28dc561964f1f523954aad56778d2a4d4ab3ac3d7211159ce6568eb7279959c66db90e4acdf22b42c584552cdb51bcae9d5d321c959ae79a94f2acd3476c76a924b146d599e4578fd920654e469c8958caccb22bc0509032acc72fccb24563985e658e2b30c2b50576230ab0fcbeb2086587ab2fd1db1daa4c1451b565d82f22b52b2dce531c8559667d48e77221e2b9ab2bcf791ec159565ad94ecaca7161c31b90e0a9bf0af4a6f565195e25622b27ca37114e2b0c4558fa91cee4a34809564d84de58e2b25d04915d1547e137951ea65b103c9965649980e5632b23c04727a959167299490a237107c88d56438f924f047555641907620e4454865507c2420c7e8963f9d42) (q (ReplayFast.packedGroup 6 0x58f413488b509ea066c0cc9195014222ac0e3814120764e2cac1832906c63f5c01f90c1218e42f41f1824922165392b1ec6b507c21f9ca04855d26a6494491885730ade21fc44188232c7a214479c4d81a18e36046b291111d5a3ae40f8525b916e40ec3e488ad24b6481c7da88b51eba13d443c86852b3e096c8da94b32ea64484b81559f915a496c45a92071eba22dc81d91d9236a5d4ab81c40f221a1d6c7bc82b12e055d3e18a83171fae4f4403e8e8c9f6b3ed4ba78fc0a1530c5c7eb93d39de24f4a903d25b116a13d445b88ad2e6e1f24342903b115622bc0a081c7240e1ad48da90a9116e40ecba1825b115622bc0e3814101263b1c96a832f2ee942a6454865d28ca0f843f3932d215237dc2ae87bf0ff246eca2f95c3223a56e40cd963d1f7a4f5401f8fd6a40f2d3c45b925b116a3154456905310f22c34591973715863b5c56a8add0f921a1481d8c212b06543c8ec922923a228e476a8edf2b122c5c9fc96190d6a5d0c8da8c33240e22d48da86b5115622bc0a084f52076244ca88928f115219741f087e7215215743fc959f0af6374c702976ea40f481c8218ac31dae458c58d8b2f168a2d3cb2a946317d62fdc605958b227a450c8a3914f1eee30ec8ae86b515aa2b7451c8ed51dbe562458b8f1f115622bc0e38141198a1f24342903b2622024c76392d526da066c0cc977306563c045eb8bdf17e659248c7943b1cda460c729928d2b9659e28c1cf152812540c52793851cde460a903c8a928121f9c88390a91e2a22b480283e10cba13bc2c4920725d238e42ae56af882a177cb5757758336024c0e3814106c63f5c01f90c12ee203dc07896ab05415abeb5785d6aee7024c0e381411fae5dc601f90c101ce431abb7d50327a94a3e4578141260a024c18a9030a4b7248445b504184860904820555b8d6a1f243ef92492ab648f63be923caab73c54aad925a9c7338cc71c8e35251d556e1ec9294a2a738ac84557699eba3902bb6cf6f118a2134858547b8ca2147c1ed8e80a4e347bc9385473911e1fa4a394e29927a175ab9bc8a70f925cdc22d88ad275e0f1ca2397210c6e105c43c88b72076161ca3791011c3638a449088b509ea3db487891c10b66443271dd1c1273e3902ad0c8b529860c1ca1895a0ab3f22d48db90f3116a46dc278959eae5f4584b974e059f7a0d1419e90a51f9a38149c757659cae23127dac6bb1f6a22d27efc25b27655046a088e44ab533ef41a2900eaec7104c3be875aabeb1fdcafa559f89a65686ad08e44ad933ddcac596cca54f3de41514e85914e0f1c7428fda9f6b5b948e088b50d725b947da865109ea22148f792a6ae6f22dcb9b8921065e22d445388ad2b06098420b96ab288e21e445b86b5115622bc0a087c90d0a40ecb6488b5114e22b4ac18261082e5aac43c88b70d6a22ac45781410f921a1481d80ad09ea567c45a88a7115a105c43c86b52076116422a91c1062a46d4bb5559fa9860c5418b91b52e86570cb73932f06c640bc8d182f328e24ef415092dd059e52d4078959d209a4f8ab64c8a9089e4bf4a618315062e0c1ca1896c90cba567c457943325fa229c20b82ef058e0a0c14297631c4e3e34a29824928ba56a2acfc7e707c2567c7ef5737916e0cbc5a78ac31dae458c89e8ad515ba28dc76a8edf2b122c748a288b7114e33143e488ab2e6e22ac45b88af0282229c3e4903b2686530c18a8317116a1ad488f9765115a21e4ac196ab082e5d24a538eab0f7e38ec89087e704b622a4b7396c3265e40bc1b1804321824ef415084f52b8651ec7bc949f25c651c2b9bcbd71da622b4b9b86b52eda229cac1903b29860c544908317060e5da412d8bd7169e22d47e28c93194a105cb55887918aa22bc3e48e752d862c8c8299043236a454c3df96e722420d8c1528ced0496556abb6c8a9089e1f9c3df55a9ab5238fabb1c8b52ec613d4b7a82a51fd23cd49978f6d237646dab47c8af1c8e5694817968eaed75d248a953b386fe4eca9f9d45f27e5454e20b88790f921a1422c84551c8213642c48ebf21fe11d480286f0aed322d44538417288e22bc3e486850eee5da49d296c922a6213442883c711521bc473a8dd12d863f6c22c88b5110a13d4a0094b51c821d94b6c93370cbe49aabb4c68510f249ec453900f082e1f243be938f1e0e1ae41e38e852ece11547ed57679c82470426c8fccabaf113caeb5765a8be39d49f9d3f30f7d5d8e45a94d72a663912bb0c8ab02ea47bcbab90bcaebf1f9c78b565d95863b5c8b1913d163645145978b4522924544a76937317ee302cac388ab1cee44c48ba8bdf17e65924b7b8c3b22ba463ca1d8e6d22d6507cac8917d22f245dc8978b4d2cba5d7681781c703855d6e2c3924722055d5634c87df1eba5d52bacd1332d615d4e8f797531c815d5ea2e81c72e695d56a5b8e40aea70f7c3288e80aea34e14721574f916a5af444284f50ede52d2ba6c47108de4f048e0867d27495d2e2c392470b5142ce26990b2a54f4a0c95355398b0e51bc9fe8e892b864e5cac7926b0ffe54e2b73c8b5115e050473a8ec724ca48d4a2e90352b8643949fe966f09b239046db96e6ae9322d445588af02820d14a2f844f08b211544548e412b8613642c484f327fa43fca2e92471f363cac7dd83d9205e40d42ae80432b253cce26f8f32ae8f39047238fd6ae8b) (ReplayFast.packedGroup 6 0x4fce13493f2ab5b1acc35b9766a8ef22bc8179664a87b10a4845523f8fd648fa9aac87926a936d634c87eb26a545d68299174add753b48a3563d87c23f42743c6371d115dae1ef94989ae33cd43b382a4a7e70bcc9d956d1ad2a46da9aac41526a95a3e6f6938f1f4146d68e294449b5736a46d557378d0a22dc81d88ab0f925cdc1ac8351116a1ad48da968f29860cbc18396d127e635c4456887928625dac81d8359065e35c43428351116a21e4a61830728623a1c134837f0f9258f404082f32dd65a94150576b915211a43f395990f861054bb594432a32184c3048de71b695b46183832f062e0c54a6183590d6a0d4445a87c90d0a40ec45596d12b8650f490988ad10f250c4a3b85872dd653ec454543da0760d641a896d118662c8c194832f062e0c5466288b5236a410c5f588ab257204e45618c55115a2c34829943d296656b467687e7147222a45278ed51d9a4c44a1293d11dba56247d48fd72c3a3924b2e8bd7008e42e4bb04db59b6a3fda743c6b50f921f7c34c923d1d0d35c63e486b527e60c5c18a86852e1252cc89087e706fe22a445681eb284a4f4443c8fd71de2065c9d98d7126fa4c82a7dc7e70ca646ecacc56eb84d20c5418b92130d6a0bcca1291e72bda4c2c7eb96eb23a201f478f8e451e2a432437883631b8253ecb1c547782724e34818817726053e9e2348fa6aed721e435a87c923a21054b1e9443115237c46f38df308d21f9c84891010bf21f0aacccf15239a0f5c78b50b9ae0222d2ad6d4b30fca1f6c2c388790d6a22ac09c87c90d0a41dc20b863725e22234880935d27fa3c5493595ad224e540c42688391cb6061485c543d8d6a1f2445588af2656071c45487e702f250f2b57cc491d6d5b4635a88b50fbe1a6444297070e3213b43918f151e0e5b42b51c0932d455a3e45388ad288e21e4b4788b72e6e0d4445a87c90d0a40eca618315062e0c1ca1895c32d5e116c83893af1be25662b57d5c3114e105c43c88b5236a22ac09c87c9115e50ccb57841710f21ad4bb556afad5e4cbca38945d25b63eec81a88a90fce4bba7c5c8af28663e2ab57c8a72bce3e6c454945d1fba49baaadc7ff2b85496e42688392149495eac88eb6aa7321347dc568f914e22dcb9b86b506a222d445581390f921a1481d88ad10f2105ca23968f08b652cc83b863720e24ebcac287db0fca22346f88fc9078e56b4a9c568f914e22dcb9b8351115a105c43c87c90d6a575c45488b5236a22ac09c903b115e530c18a83172b865a4473a945d2d1e59bc92b55ad90f23ef41a2833d24f656b292bd25727f95cde3e488b7207622acb9b925b2ab622d445688792d5e51dc88888b72e6e5abc489910b04c20bbc985809f01363f5a885c8b712260d541a588ad2ab622d4455973724b65abca3b8f5d10f21f24342903b2a1e476491491d11f663c7c88587c9116a51dc7ae91d91f6621e481d95f52e9a47bc72095ff1e12530cabd510b86fe09a417794c3062a0c5c1838331065250c490982c705b2442c45484690caa547c723803f260649d47208e3b07c64aa4bba81cf2cc1444635a9701222258f4454865528121f9c1f087231fa247343e194d909be37f42ff8613200544468da86b51eba47648e891ef1c825d54aff83df2a7e0dfc13494bb1fe222a481a809505e635c2b1ec26105a60cbc8f354d9915219543f394d89acb0254794505f8caa417aa3bc8af028251dab57c8ad116e556c45a925b2e6e1f2481d88ab2d5e22b443c955b116a496cb9b87c90d0a22dc455834b06aa244c6b28315062e0cc4194963d1eba4444454977106fe096c6c0825b11560c5418b963d060e530c3e48fb31f82441c3ee87e9111a3ab4140827d055a0aa47bd8d991186065c72b81cf1fae3dbc01f94ee9d5b0dfc9dd931700fe3cd47568fd6ad5f1ad48da96af27e63f047ae964322421f9c4548eb904b64ecc14082b11ef6510c0cb840f2e8d3ae645a97011eba46d443c91d923a247bc72083df2bfe54fc26f8ff127e217e43048e07220554fe78a953f1c8953bea7790f29d5b391c71d5111862e0c54a4393d11fae065c03d8e8c9acb22ac45b973724b6556c45689130f9248a478f833122161f244558315062e58f48ec88b51eba3ecc7e087e71151442ea43910b032e3f5a885c317062a521c9e890a8aa3f0c5ca61837f1fae3bc403f951f27763cd4b52939f1c7639148f795feaeeb41e485e91272b72474c947c81f0ab958f645781932ccd3606207910d2e1e1d6abb8c7c92bf61f8c7d98fc0ae07518c5fb56afae125abaaadc921116d445e0cb9116acaf0f6438a53f3915e05040e395351f1a51dc9f94e03882e18dc70156af915e05040e38f8d28ee517ca55525b916e40ec456925b2d5e595c49088b6acaf22d47ae96572076556c13486850f9221e445a84f51eba0bcc8da97532e064762b2bc8a9233251ec8d98e40aab722d427a88852d7a1dc4a5a4d9983a2397ab94c4e90bba5ca2b57d25b115a21e4b9b87c90d0a22dc81d88ab115e4e340a081c7206a599499796af115e0504b32819b033246549c68d99206a02840e388790d0a40ec1a7955b04d20df41889031007e43041f1965705e65dc49859582acaf22a43f38f2f1e6a595c6c056af916a13d4b57963d115e0504b32819b033246549c6903510f21a14947955b04d25dd2b1ec8a92d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c439f87390cba22a43a188b510ce1ebca3e96e69d8b331439c8c3312e240d44568bd721ba5bdc61d915d231e54444598c9322c25b2ca1d8c5528fa4e3479588a728ba105c7625207ab4a3992afbcbeb208657da7c1cced115a22bc45c91110e864d9ca7788b510ce13d439c873f12e23e0c3d4879f0f5e481c76494c3060e0c5418b88b310f25b9c45491bb1b1e5a04a6788a7082e4d8497891b71c8a3db470b90469b1f22d46c788aca40f22b445a8867240e30cc4579367116a219c27a88ab05e602b494b917d06aa0d2ca8882351e5222cc6c996f5115a21e4125964d221209f48da88a7290e3f5a903c8a91b1e544417792072dea4772903c8b3115a22d427a94b5115213d4ab6868f2d2a5a7a7c1d111198a1ce46198ced115a414c5918ac31dae458c5868b1b165e2d1489e9143169e59548a388b90e8653bc45a886715aa2b744558c551f06315488887410e7e1ce44b888af11721d0c9b394ef1156481c8cb95112aee22cc18a83171fae40bc9eb96671d8e3c7ca2e8ebf1c8236f4b385197a222331439c8c3319da22b445c94ef116a219c35a9043232e0c1c45988790d0a5ce452791bb0fce440a8cbc8ad20a62c8c5618ed722c62c3458d8b2f168a44f48a18b4f2caa451c5f5904322a21ad46628739186633b445a84f5194a2b542e685d5232e3b5c56a8add2ca256245748edf0a6614d42988ecb0b9a175452784952ee9465e6f29005162e50249fc8a4f2c323b2ca318edf17ee302cac383071166324c7e294b5232e1a3c5f991551d593e0e4548a4d23763b2c76f8f831c6a544482a94c31166324c7e28e1d2dea22b4a8888b310f253bc45a91110e721d0c27a868528623a2a70ec8ad20a62c8c76b9163161a2c6c5978b45227a450cb2a914715aa2b745268ecb1dbe562458b93f92c32518c8a788b5115246ec27a8ca51c3a37fc8aa96951f522994b898be120222fe4ac39197227628e4227956c9c6b38d445a4f83969e562466288b510ce32945eb8f832a2222cc649824f2df13e0e5eb8b0d162e22b48dd905309ea2c8c5f587e707c21ad48218f2f1e2e1574acc8723246237e4704856f1f0621fc441882329923ce4b1088771c6e4a1a823ce1b1fe95b9e18b8315045a22bc45582f32bda468c94b96e706aa0d2c8239469205e38fc1ba8fe900fa5672b73c8ad114e105c18388b310f20c5c18a94c311560d1445795c32dce51c41b194e328ba010c92992dd25b24e1475780f1025a45bc759559d9b2a0a828eec8a904960f848ee829a9b1f46eca8f93532b320f8440d88231bf20c1c8e94d93915e544445985cd296a3de479a94830546364c6c788c303920d8c763517d998a22b45a788b5060e22cc43c86852a3e45f452791bb220545f645688b310f2324c8298b2315863b5c8b18b0d16362cbc5a2913d228659548a38bd726e6410c8a78beb17ee302cac388b515aa2b747658edf2b122c5c9fc961917be2fccb2496f7187645748c791612d963adcac8917d22f25c4c7d4964f15d24a3495693110a6a473473787132b3a4162a8fc4f50b9a17549028de5200a547a745c8a9116a219c127824b0fce0f849ac829b0aba3de48434e3589ea0f842ae87e723761ad47979599246237e47048823060e474a881d3532b32208ca185739916a22cc7e28c93115a414c5918ac31dae458c5868b1b165e2d1489e9143169e59548a38beb22a222ac1a288af10ce329456a8add1d963b7cac48b1727f25864a318bf71816561c8cb8bf317c25c4c7d4964f15ce2ba4049911d25aa53346c8818703325ce2762d5a51d7e3992903cc55198a33b4456905316462b0c76b9163161a2c6c5978b45227a450c5a79655228e22bc45a886715aa2b744558bd7240e544448982f91166324cb7c8edf1daa3b14b2f8a37062a40c2903cc55115a22d427a86b5240e293ca0487e723760f84391871d0e3e1c848028f150aba5a7c2eb8df90ade21fc44184932206231471a8e72adf322d47e288ad20a62c8c5978b452caa4dcc586886709ea3294ac48b1727f258645ef901117f2452cac396f92dea30cc4568e8b0496465c14d94d1204a3de4b8985d71f6a3ea2b7cc8ad20a62c8c5978b452caa4dcc5868b1727f258645ef901117f2452cac388b51f8a30cc27a8ca50b9a175490294b51bca3f4c8cb90250d1e5be4b894fb58bbe592a903c8ad20a62c8c5618ed722c62c3458d8b2f168a44f48a18b4f2caa451c8218beb22a22f5c9b98bf71816561c6198ced15aa2b747658edf2b122c5c9fc961917be2fccb2496f7187645748c7943b1cda0c1cb6557479bca37fa7f6c651115211a41f08fed2ad6536275cc22d2bd946d634288ad236a548aa77c921116d395e81a947d24693ab65f08fa92e2546d69788685115a105c3ea93210f1646d47224d81962e4fe2bb8c68f106d5dd68028712a0733c1c2bc9038a22322dc88888b8a4eb4dbca7e4dffa1ce38746ff8e44aa3f47341ec8f16ae272c8cb89527da4fa5012772c4230bad59664548a4d2cb13d4e7a98ee4ae9b5cdc18388b2abeb40bcb515477847651da885c8af0c6e116cb9a571fae3e22ba888d737060e22cab1cc417114d380e70188ac9fef15ec2ae56579e2a595a85cc8a90caa42e2811d161186e459481150b98d6a22a423487e728120f84b74565d8ca2161cb94561da2ee437284ec4df2139) (ReplayFast.packedGroup 6 0x293c9889376abef2f5cafb5621a26e44d476d56f9861e22da8ecc8b10e824762999c2db266546fe34a91bea7134e2483588aaa34309648d04dff9e364eda745c2a122421c3aa98c8ab1e36469ca984e1d860e22da71ac8ad11720c1c1878ead916a36fe6df88b2aeeb49ac3978e90a20711a4b6e533f8d6a4cfa6dec14f216953867d994e0ae131ce4b84519785ea0dec83451b59f2e22d26c9c09121815b7632996dcaa7b22cc341953c9e53480c889517d9eee455aa3ec2ef04d251f2785c2d71e163592823c139234a05f270bd4871c7d525e45c830f116a22b418388b310f2525a80cc40f20313fee45984dd107e3feab9cc7390fc65cf28eed2cb0acd39a636087c91f8136fe43c9496a8a313cca284dbb882e4062a4bc8b310aa525a813d0831fa258fa7aac7d507963d52808cbdf20222fe4ac5914b1876561c8ae9026a06f1aec81b4ee1a2923b8270ac739247951f690982d7058d4fb623793ec9d8b1f8c234906eabfb3bccafe506582a24192b00c8a900b207acb004db9998a40a2a84c8b50e121c0c87752e38b9e256c2e8547588e211bc71d54719f66489aba4d19d1f99547e1bc88c2ac7f20e441d963eaa1704e4a85538d90f25d9ab9ec7c926133ecc3df532b9dba41acb2856e78ca63a0a8f8cd871b160952942c4e72509580645482f92c0141960a58e3ea9730bbc1635759961a2c5cbac88aca29b2fac8a8914d17fe3004a5c8bf70e524dcc9629761968253b2b6dd1ef2db543be877894f1ed953bea7788b6ae334dccb8c511197ee4442b34cda909be5d2a888cc3322215c8645384572e413e0e454865325dd53be194903b29de3e0c45c974d2cd20c1c45c5207914e1f549035669916622b44b896690e821cfc45688b306a222d47ae970123de5d848328e64acd3229c31b84172ba2481aa7dc6b50b0e53eabb0c351116a23fcb809760a0cb417483252918c6e28e295ac3c721c540ee81d88b6a9df3e0ca778351116d3b364538a391d9935266a492b4a9df22d445694ef252222ccb0588b9116e5d347328f83194a33b439c873f12e21d04aa99669114e22ac72388b7115e47c445481e32dce3f5aa91c96f2a4559a645688b32c1621e47e28c93116e0d6466288ab25722b0cb348edd2ca22c3458b905316463b5c8b18b1d165e4aac89e9145169e59548a388af026a071c995930911521f9c1ee90890e2639fc6e4973d2d3a1a1436b8c5524f64b3c9c690351fa15cf6b9e88b6a52322dc18388b8a8ef08f4a3b52b59a8e352c95a50959816561a735d17720a622b26fbc8ad2256414c8bb5707946e3b52888cbd720862f7c60595872c3d53bea778f8302f222dc45588af026a4444b83932f1bee39ac84a93e928ba229c456841728c259c2b83c8b71f060d4445a8179222222ac1ac85490a8e152c45c88ad20a62c8c5618ed722c62c3458d8b2f168a44f48a18b4f2caa451cb838ca5198a4ae49488edd2ca2547c18388b6aa3f324ca8f8f8302f205d445c94c3116e22ac1a28f8306a244444b8873f115e04d445688792b860c54b9e88a7082e5d24a38945d212a42f4021902eaa3f1ad45868b1719da22b48298fc5169e5a7462a879f0f5a4e34a8f871328ea229c43f900525c65422a77c8b711660c1c45c5647ac8e22aab38c9712ce23992a84c4171d114446ba688b8ad3b2fac5918bd72d393e0e7c191110b0e22b29c9cfbd068a377e34286eaa22322ac45b88af02823e0c997911112e2377c81a865d246a4fa445488ad2726229ca848589078239926efd11112e2377c45b8f8329de22d443388ab1d0236e47328589115936e61ed8db31b723b144544ddf915622dc457814122223e0c6ef94ef116a219c27a8df728fa40d42dc865d1cd638544549393115a39044b88db72a1151f67c194ef222222dc45c947d115622dc4b8873f1bb622e46fb8e651b6e3b146dd8dbf0e721d0c4578141265e22d44338e6929860c5418b966723ba229a734c8b7115622d44b88ec5115213d42ae94091ba6530c734547d860e22ca762c8af028254244564e699152501421185bb2b655426457932f1d8e54240e38e69114d56968db91d29f0722dc88894ef116a219c7c188b9115a22d43a0873f2ea63d7418388b2ac7351740e396392b49363e45a84f525065d1e2e697470ba93e0e45b9111115622b445c8f8329de22d443395111166582c73288af09ea5194a8083df1152229c2ad8093206a4b52b89c09325a93e0e7c188b6a3bb22a445a8867049e1f9caea96f523b93e0e45788b922222d3ca778ac31dae2b5456e8b2322c644f445588ad161a414c58d9143165e2d14b2a914719da3e0c81a865d0a6622a45278ae91d96594476f8b171f524fe4b89961917c2518c8088bf92296561cb738d8f1d8a55dc7eb4ec591564444a7788b919da3e0c5a7853315d22b54561865d149e3b2c76f8fa92e2622b45868ed715ba594458b93f92c322f848298b2322c62c6c5978b452caa518c808913d2286451c5fc914b2b0e363c45793671d8a51f462a4ec5969e22b45868ac31dae2b5456e8f830a662ba4b288b1727f2586432e8a4f1d963b7c7d4971317c222ac88894ef115e4d9c45c8ced20a62c8c8b18b1b165e2d14b2a9463202244f48a1914717f2452cac38ec5198a1ce461988a920860c1cb9c4d8f915e4d9c76256e7915e066c0529234a8fb)) (q (ReplayFast.packedGroup 6 0x4ba482c86b5068a3c5419e88b30d0a3ef43e486f2a8a333b46198b231172516c0a08f8528a23154234846f08e2116c4548a4f114e28e40f18ecb038e5a8c98888ad161a44e40cc819b2036414c89f91632f16450c58d95cb162e4fe459594ed228e5fc4780907517ae2fac821914d26e62fdc605958722ae5fdc69f803f2ef6530ca518e41223e308cac58c3b189a50ec73697f5114e096c19e836d2fde5aecbf957f7917211a4454845b114e5a8c0cd8fd6afeb3314be996caafe74efc77b57f1917211a4454845b114e5a8c0cd94251fad514645c825b28a20b4c22d88a6a8a3514423488a8a8a3468c11d823d08b657d445354a3838e186430f94a32c16514489388b3067a4a2abf7c17f024605a2949c72325255fb679a8f2eafd71f246ef54e99e6a53a2845c8a9206a10bc84557e9a06a078c8f957e79f0a3122bf2c25926155f8e11a97cea3bf14648ef57e1af56104478a57df947202fc51b57ddaba23992bedd6f506fa52d2becc45b111e1f949c157d79156478485357d58faa21cc428863f21455f4e18788b6afa322dca858e3511555f3e1308d64aafb22c4453845b0f9618dc20b957d20e13c761f088631e395f36116950aaf9707ac02c817caf930f8c987870eaf8f102c72057abaf561bcaa8fc3752a3d5ade455812302fe5adabe2c195032e41d27b8ced51ee14d169a28e7711555f0e6d78dad2622524445457c1879618f424257bf9152113c3f18f68af7b206c40b8f2eaa033c5478b54db9c820f6c9054e05a8ba18dc7cd4e799cf22b9c8b18ed715862b044808ae8ab430c3cad056b9ad7222a2bb6d76d116556b6ad688b2a2eb45d44564f0b84463c2aa3ec22328f95d9ebb388b2a6eb4dd4702536b9a7e4daa832d06529b55dfe9ba977eac731f24b1c56579b52595ab34cdb12cd15d6ebad88aca4eb49d44575755860e22da8dfc7f7237d5e163fb97849b7b36f445b5453862e22da734c2351cd14cfe39c933eadcf5b9c45457a9861e22dabb5c51f2ed55c76b8e88aeaa17542c45b5559868a22da6ccc2e31b3151ce32d9472a4b7496c459527ba4f622ca9aad355116139864308e60ae2b194cb8a5569aad222c294cd03b06b5420684088aeaf330994bcc4e299c521752930c23724c1521e11c9486abf71cf4afd546d9b3e51b2995d32b28f1351e6a58d47271135366a88d4d27114b367e892cd0c06185c880506da0da22a2a87d50f1161482645b823d0476482494c8235057e0b0c16286c1117255647b5837f29860ccc7eb88b500fe5ea4a2988b906fe3fa4459807f2eaa39248f7950111595ea6bd488a90fce48fcb08d61126a5482645b8235047a0afc16182c50d8222bc45c955906fe4824a618fd7061e22cc7f48e4900fe432445a975523de54044565755a37e46cc3a288b104fe0a82a80c8b31eba218c03f90c91c9254044598f5d10c63c7c8ce911f0d0a0a1cb808e412eaa50c4a8b92332a7e1e44150550191624df413f88a7054254049f797852ea95eee79c8fb91e2d5cbe61d96492e5d55f6ae9957ca17742ec45557b990ba396ab97cc932e5d5ede453863d2ba53dc67b89786af6b4c0472256a1aa0a5a82b97cc33231e4b0cb9757b38dae3c5436a8de8af633d8c87b4fe591520f6c2328fe4af5f04e44555057a0ae22b2bd6d2fd1c895eae49586eea0af104482b57a983be4a6479357a788d25e963f38e72a10341fc4ac90809e1b18dc8718f0d078e10448db57a3855e4342bd0c06d27ad591e45583452c8d5e7e457902f1cea4992bcec317116d5e6e18388b6af3301b488b57978ca6217ca394e259c36389438857958d82575abc9d26b0b0e46e280cd01911595e4609c90b49a8b351469f8ef106fe0a6abc7d12105e61eeabc6c8af089a53f2bc5d65120d651e2bc4c1410a4222bab56c6b52d595e1e56a88ab158241aca4d51b5860e0c3c8da88b2a30b367c6cd8d9d23095e1633d93a4af07229c3e792fcaf033cd434c829ea54722d443194b4ad733624b5c92a2ad635ac4456577f9c0a5862bbed1210fbe0a82bbdc8a927a238fc0298e98a62f0aac1059316aef343d48f74e17a0ea385abbbcd8d1b0e4c5a71cc0d301aa42f2b3ccf7f1c894a8e95188a8a90b01f4a4251fba7a250948fd8e3ea16f449c27090b6a1a722bc319864b21c1446688c88ae9adb194c99b5119a3de4462705d21b1c163912748c37f270d531635a94c4aeeb5dd43968e90a1cb51740e390e4adf722bc7ec923503365bea6bacd751ada0a829b5d36b286d4f0e45893c321a5572e58b8b3125555bee45781c72df5460e6a68d4700ee3c6c1505743916a218cba155dd915a190caee5773914e105c3e58f0caa3709e4a8d536d9152197422783e128095dbe893945d20ba148c83c4e059daa44e456e9651163244a4b5888acac1b58344555621997a40a4b104ea391561444751559f879621542974d6585a63592847c591211d3ed67bc80811fcd427645988ad1c164272bb1c7d52ec53ace18788b6aecb22a48db963f07ae420ab30c7872cc21e3cbb2516f916e04e41a692dd867242d2929c34d216944465f59463222151163919444a9c71b043785637914e104cb1b8f0cab3b378c8dc5175a25a45d2a34d75929d95826454810d2c115a26454807b2d115adeb5b88aaa50f031c0659078ac3f30ccb0f54db9c7e4654a6d4e379152) (q (ReplayFast.packedGroup 6 0x608c45991b71f31613e45991d92ecd613617682a91c4d612e26f9358b093192c3184f838d1e3e0ac23c8b118463e14b64584597ae4dccb6450918c9e4242c21c7cb307f105c2424e2f9152194c7c195d52dea38bc7f45835b06a22d445c830f116d60d645b9835013a02647eb88b8b06b60d445b98231166516cc1f88a6afab2234bea5839b07222dac20c8a71152516c2529821115960fe454865526c2530cc1f830f117160fe45483e11fa246dc43184f51ed960f6b7a969eb06f60dc45b572f984630cc5eb904317be302c5f9958b2e5d60ee7ee9820ad93324c5f5904317ee4544b645839844a5452c1bc359044a542ac1ac8b7015202947eb88b8b06746dc8775027a04e22a2c18c30f11715f7645888ad114e5f74abe5273915246dcb1f9272b05f449c85d4f5f8e823d7a977c83d107e4bbabfbc3d72fed60b631b87cf0a2213841e58f2d2b3e37a420592cb0d0251c270cc8b50d2254cc70c8e9cb04318dcc10581fb03e22aaab9c8a9085e194cab94dab9b8e1c628c2c6372fe15ed67229247084e1762ab9d5730fc637bcbda4e2fa33a22b42c392f0a0bf13ac82f576591560f2c85550b389ce42ca973ce411f664b9a9bfc6811c8956d607780e3149e298c9a255419ef23f9ac14d829115960ae3b593b4b05360a445b555da14a2524858542f8f7625cc3dc5829b05222e42c8858f0c36516c18b8315286639d47ec88a9114e1f8cc03582789c214bac03c7cf300d60a6c1488a7013a026445b8fd7117160a6a2d8637305222dc45c8317062a39d44549225304e1884a1787452ab950be3108ec51151609e45b88b9062e0c5473a88a9244a3f641879829304e530cc1188b3036e516ca1787cf305550bea1795412b6a22a43f186112456223c44688b50c6e22cc3ca93ef0f4e4dfc45a903b2eca54129bfd0b526fe3ef491d83c1236e559487186ed2a0a21c471792f8ab6b22a445a88b32b6a1f3c8c255b59c821a5c9cf5541916650bc91287e329c255049f7537f916e42d4a86937f077e22aac15c8b7062e0c5473a88a9244a0c3c45a982b116e0c3c45a98231eba22cac15c94d116e0c5c18a8fd90c6e516c73a88a924320c3c45a94c3304622ccc1588a9116a1a5c3488e410caa55ecada582bb05636ac8db582b861e530c8774dab8caa36aaadac3db2b6960a605980b111723f5c45b55659f7a485a917d22f1151609e45b9827061e22e2c13c8b71abe609c0528fd71171609e45a88b7304622a4c1388a9116a1b0445987cf2aca3d74a6093eeb04f1b0411a8db4ad93302cb64582591623c6c9e15823916e0c1c45c54d987c25362c10c41124dd489620592249e871ad47a1581f8796429ac0ec8ab0c6a4b9280cc8ad0c6a4062ad7d4bb2b5d606e7bc8081303322a432a846924f9605e720902b2ed53d6e1b68f5aaf4722c403897a2b02b390c8d2804527a9604e4af86ecae8b5d1445a58119fa2420cc07cdd11c89603692295eab0171384beb5621995a459cb10580992a642aac03cfb30f754ee670893b89ff33fe49638ff4b00b22aca8186f31f7a42eac01c30f1169590e7329642a5b3051411892d8b00317546f285ccabb7218caed88b6afff22a423487e71fa15ff6a188fdca75b22ac1e592e49dc32c5c89f91451d2a572c7708b3716724d7c9d693f8a3bf366c7d991deabc30f542b58efaa32f07841aa9196af731cd42bc97b89adb35b4af09336aff74cbc0c99220a1bf105486f57f987c601549d15011816e02d487b50f1916a221434c90f0afe70274020936aaae722a421787e30ca611a484850efa1de22d2a14c1931b0322b45868d80a08b3904349952c9cbb21e42f08789108e3972afcc2ab053d5e4685293ab1f7a5e444554f2ba06a19447954fb1adea0df47d89336ab93572445c54a39ec654b2ae4d5c9061e22d2ae4c8b92b92528cb5d86190c1e187c23488a92a6a3d3421394c32bf2544445c55f9abf222ca973d3ef2f0957e644284f510c657e497355c988b6229aa51d4a326f622caa51c8b92d76528c45a88ad1f8a2b5473c8469149e3b2c89c8add2f162c7422d8a391152229c9888e372b922c645989045227a4514a148ca51f0a30cc307861f0c460504a9a94692ae6451c27a8ced161a55c4a3197f31a7634f401f8fcb27c64facb80919517ae308c62a8cc5222a324c80857f3a05e5214a2454299c9a4f04a5188b528523d744565429916634fc6a19428a9470c3c45c55719646414cab8531586fa096c98a4ef39de65b1a9e7c8052005584e0288e98afdf57d488fc23d28495aee45c96bb2fa622d28a6ce55234941a617d9068a543257c37856bba8b6050445c96bb0326467caec88a6aef70d341ab88c2afe322b4208935cad775aec30f88ad1166582cbf8869908de11c49f78e3aad770c1c45c57f78e463c5aa28c4f523b95fc6bf89451184222c46768c33164622e40a0846908de11c422d88a9149e229c51c81e31d96071cb519311227222b458681990336406c8b19053227e2c6cbc591432b962c5c9fc8b2b29da451cbfb8beb2d7634fcb03803f20ca5dec5eb8c55254204348219373229a2fdc7bb8c0b2b1630ec8ae911f23823314be988b3192a3294bf7961322be4f3a88fc45b114e447ca5193c0ad7722e423488a908b6229cb51819b1fad5fdea438fd6afe3514445886190c0a0cf445988ad10f2) (ReplayFast.packedGroup 6 0x360c9e78e471a7619445618ed722c644f458e914506ca33b46bd94c3258a360c9e78d5f1ab6358445591eb1b6a0d8c1b293b3034a068c0d38d8d021635d48d2817d065e22da8f5d6c911594b16a32851d116e33141839195046222cc62a8bd72b8611a43f38ed326a657049498f35308e4b148f5954eae6311a43f388b728124d4c18391ed1e6a4ef445991eb053653446c68f7901da128c8dc8f411ba237bcb988e42aef35654bbc5541847222daa4dcad529355b269fc8b0d162d4f3e8d58d80a55f0cb445b5869a8f23b2c52787e71b0635eca3c8ed5146e3b2c52788b530c20d8c1b288ab30d222dca3c8ed514723b2c5278d831af628dc9e888b530c20d8c1b288ab255e521c9a98db51e6a0a6c07995b4a55f0c1c45994791daa28e47658a4f089a360c6bd865d116a3d8c1b1836529862b0c76b88ab265e38fc81791ab115a39246b5978d2e3e46ec91086371eba362428f91ef2c9a3cd49a990f50f2a3994447888d1162460c9c4965115ba2b542a5854d306e43bcb1f91b7094637349578803279d61a645796fb205e5fec07a829b1e6a4d4ca4388b69b2f3cd471d58619b0635ec997912130be61847658ed5149e293451c844d115a18dc6cb98611daa28e46c1985f1d96293c52680ef01f628dc89095b5116d365e71f902f1c92194c84288b7061e22d48f782f92ced47de56e9650ab6b22ac7238d3b115a18dc2268d7b265e0c3c18391ed1c2e22d44599303232a4e0cbec888d0f9e3f04c32c8ad26a63d7443186951c82501c6ebcdd730c96186a3c957115863b5c8b18b1d1b06617c1b1836519da35ec4568b0d2b962c5cc3094ed2b6a51e45868d7b1b0622b458b986130be47dc45b830f060e22d44598f5d116238fc72391d923663902adac8b71b06530c1878307116a22b44598f5d198a22dc4538ac31dae458c89e9479163a451458695cb228e38fc72391212b6a465411c823118aa116c3e795c10f7e22c461193ef1f0a365aadac8b5115a22cc7ae88ab116e47b46628a3715865a34ada88a71dae458c89e9479163a451458695cb228e38fc72391211ec61f3c77a9869114e18dc72393ef2ff24e948608e41079a5b22c34cc331f0a0bcc17c8c551f8261a445b88ab068a4b64aa090b4b0d33994c34543d91525204a1e8e40abf32934454883f107a46dca4893612bf1618e1969078abf328e49a24d9798666112b64c40b1e4561a661198449deb229c45688b11cca560a8fbd1f71dea61a44558d7b1b0622b4a3c8b0d162e618471f957130be0d8c1b0836529860c8445b8fbd061e47b4b648d9920ea365ab64c8ab1b06617ca3c95712d9255646cc88ad064235ec5868b1730c238fc1b1836106ca530c18791ed1e02365ab64d4792ae2360cc2f88ad1eba0c84c348ac31dae458c89e8b1d228a2c34ae594ed228e35ec58b98611c7e391c890836306c20d9467694c311562f5c45b8fbd26e60c3c8f68cc51b32365c15f8c551f0a570461196c918664fbc34c95f91f813bd64598307116d47de45a830f116d57e636a8f56ab833994a5954edacaa53b4a148b4c9b2f22dc7ae88ab007e391c8908ac3216a365caa093232606364c5a682c111522934b0c93f9034e570481d8e552bf236d4abd93ef06b252447e087cf1cdd5706ae08edf15aa58348b783591cce5e049a955c191563ea4b2c9623271228e4bef95c12f46449c8fb8ef4aa8340ec8908ac311560f8c126817b0e1e2b5479a868f0d323b7c7d48d471a9a588c78d95f922125502c34c8ab1af6360c4569479161a2c5cc308e3f2ae2617c8908f6306c60d94a61932f116e0c3c88a88b5116647b4aae9869107a20fc45691211586250c447888d30c622344478943107e20e441d88ad1eba391c11c823110c6590498891d507c2293c9a28a390c6e5eacbf09864a3ab223444788ad1e2e3cbcbdd8fef1e2a1a543198e41080e3a22c31d86327a222a4526865529224d1493991d514723e4c7435869b0d222cc43a86390f9a428ac34d86911065482c34c8ab23da0d8c1b2911511660c3c45a8d7b1c7e448456198692622385cc3382bf30d6116c2349686b0d7218c41f8ac311564e0c3dd8a39238e39dc3198a4f2af253eac33c8ab007e4c449e894251b26618c07d845b30cd61a641e883f265e22a4526865508d252449a2927323764a44abc55f99b0e57e2b43ca392d0d619e5278e6eb0cb3fbc744586391564c0c1f1912115860944431870f0d325904a128f41277a2b5478d8edf1a9a3ea2aaed55d116561860cd819727f25b82ab8c8ad161a5d64b0c957103262d32c2fcd7b115622bc5a79619285251e47658ed5149e293451b80fd2df561764588e67276d616ea61830f2769616690491e6a3ff19448ff585780da4322883c74304d2441ac2ac1932691614e6f28def1ed137ee6fd8e091f31573eae788a69c5f07540f088c2a92b52544594fada0765432862d0c520913e9645786551f493e8645887391f41608e18288b8aa9f4dcc591954eb0a32cbc5a254a589d25292b15cf712c5560d645a88b9061e22dab31cbeb2086598a741c8a90cba3a0aa55d45f0e7252aac20c8b711720c5c18a8e751fb26104c1a88b9061e22d4c288825062a0c5c7ec88a71cea22a4a619823116606d4a2d868f1f5a38bac28d4c311720c3c45a84f5062a0c5c7ec88a71cea516c454865526c2)))) (q (q (ReplayFast.packedGroup 6 0x22b431b92872fe250a2943ca4f1d9651e445596c92c9e22a4a12832d115a0c1c1878ac32ae24c449a28a39285261841b1836106ca35eca6191b7250e46dc4548d3b115600fc69f906500a6218c0a280911c8e3d746c38e4123b235a46b988ab23a657049cb91212a0d35ce9db8d731c7246940b78d6e9f03511439183c7302535be6b78f80aa0f58248d24d73915635cc87b91a501a242f2943c8a92d9222aca12832d028a0c1c5618a4f1d9651e4ab89311268a28e4c30836106ca530c06680c1250e43dc456912723a5593e5278ecb28f222a456188ab2ae228dc73b88a714c6299426288ad2d92391ca148f5d298635ec1b2964f1dbe2b5425f8637116e0c3c8db95071b0e390420581370992131ca0c8d3b06c64cbc72d8d55065a465411887cf23b25f644318d69234a4e5c6c68875213d36369cb8e89213e3fbc43888c5109a36349674e5b949e3b2ca3c88a9158622acab88a371cee229c5318a65098a22b4b648e4728523d74a618d7b06ca593c76f8ad5097e18dc45b830f060e46dca838d871c82102c02981370992131c1b1932f1cb6218c8db88ab2ab23ef4aae87cf23b21a04967957b2cb5396e85a81751cb6010c9f1939724ea427c446888f10e23c8c36f976c9cb7218c4538e471eba39042058637236e014c45581371a7e34ec3e78f23079a41949f193972fb249d474490f3111a3fbc438976d118a201c72d8e07259d35a68db8e552af639126c6d7231cb555ee275957b1eda0aac9de4d87a36e218c34a90eeaa0f0c1c5278ecb28f222b4b6494292986541c6d1902aaa0f229c7238e4126de229c20586371e46541c364955cad935b246c38ed5146e28e47658a4f115a3634c30836306c20d94a618ac31dae22ac997844d0c6e22dc1878307062a3f5c45a88b3205e46ac9e78e491ad235acbf89735244214848f792af1cfa594456e8ad50d2a43bc8db9657306e4eeca3687cf0cf60f1c45890f70dd6469c7de8e389b0f22bc0cd8fd7116d5b26a3c93cf062a22da73ec8b5255a45548db868b21dd4abe2a6853715aa2ba48fb4d8d915a22dc1878307062a3f5c45a88b3205e39244578f5d1f65618635a9860a9a34fe45868b169e1b3f247865869a87a368c7d94d839dfa4d72a14c8af169e50a4b0c5861b0c20c3c45b5861b0c2360c7b1836306ca35eca618ac311564cbc45a98691152293476594792ae25a349e78d3b007e53440c993ff28525fec0e38fd9115a1974b0c8d8d23762d3c9579323116e0c1c4598f5d2e622b5476f8e7d1f5153466c19869149a3b2ca3c93cf2ae22b0c45498611ec60d8c1b288ab115e2d34b0c94d1115222d41b183652d92361c6c58d8d1b6a550402b825506b222dab64ca4d1d9651e4b6481a7115a22ac09b88af2d1a00fc45488b506c60d94a61932f034a068c6a78db5085e2214aa094372962516c2ee87e32dce55cc2ac97449a9f22ac09b88a9149a22bc72394c315860a6c1508f351a9e22bc7b194c328320abc9a288b114725c7428e8e652ef1353e8d288a90caa22d42348d4f116a13d481d90e90b9649f26a7c17d00ae4c3c9a956c9ad9222b2a68cad51dbe3ea4b2c8ae715d228e4a6888a9089a19546a78d8d20925ddc91554d1ac464e244578e47116a0d8c1b294c3265e22dc18388b3107a53449978691115a3d74912952ca9a3534479a88ad21de14dcb8e573187c6391c4549437261e4d4cb70c695287939f645988b5255a4e248db94d12aba3cd47de90ef207639f29e7d02f279e5b82c34c8b530c2360c1b183651af62b0c455932f30d255c4b988193033640bc9ff8e75285258645a78651035a06c47288e551b1a48847a68a4f1ef2109c765909922aa014ca4d4e519b0639d445a84f51ec6530c9578e512442221445b8a4f060e596c87688b29ca3194445688b5298622ac45b8307116639441a28fbd2aba20f4b2d8a4f237611a48db8dcd2f061f443e7803f260603a48614e51915a22d47ae88b71e82194472388ab1ca2010c01f8d53114e4b7c3e78ef508b618dc3788de9230642d490e91b71c8640ec8778e5328555cc6c34957130c22d34b0c9731149e3b2c6c193cf1a7622d41b183651af6530c56188ab116e0c1c459901d1abe08c443197432b863634b118eb11f52082476f917115aa41b4b76501d916a218cba195c31b1a596a75ec8b529862b0c45593d1114e28dc45b8ed51cee0c1c76f8a4f11662b54b8e883d0a8e15347b655cdaa8236d2728cf41116a13d486090bd270a0f8c0298e4323fa3944ae195cca55f360c4558d551ab64abc83c9385063e3abc0968ebd203a0c7475892d91b0936366c38d8d0549596e7658ac31156588c7d48edf15aa50944538a371cee5064b54965b20255cc66c193cf1c8e34ec5a688af116a3d8c1b183651af6530c455932f2e620154aa091f1034a068c0d388ad116e0c1c70b91ed1166229cb2f8f5d22164e9473288b127de2b0c4558d8923064e247d48edf15aa0d6482353a5ab2a5de48f78f35274a3a428f8c8b5244222bc6c1846900aa34ec32888b529862b0c455886307c21f9c45b83071c2e47b445988a72cbe570c8fa91551f523b7c56a835923e24b1479a94830536534425180ed1fba3d04b2d52c58e3643bc39191b6ae63360c9e78d3b0ca222d427a836306ca530c455932f1b6a218c1f09731116a36d461983e110c6) (q (ReplayFast.packedGroup 6 0xd2c96e55c790c2571aba6d74d1161355e7ec936b9c7e41d401f936aa9831aeca6051f58cba47d27c6c1411f195cc68f690b49dc740bc88e51b1854644247bc96f50b9947d61f087e723e950fe56a906b23ed3546ae59654ac8b2c34ae55833b06622d2af6d2092bd9534690d91b69acf0764b3f5795845a5e526b1cd631ace42f27b8cf712261550645c88b7062a0c5c73a88a90fce6102c34d6f51fd14ffe11290b4b08f35148d55619949e22a445393111cdd52de34c8863296d614e0e483491cbd453e12d8e3f205e5e828a5d14b229e559c5fb54f186fa53c29c0d381115139de9358e7711895f7e58695caae6722d444297332f69404678d82f9202139de43f9016a02313d49d990111ef20a8491582a2a02346e47d885df23064122915cf352fb55cae7bc9247237157e61f088630a3a35ec8f755cda9a60f844318d7b22315fee12d940f2b0535ee3f386952aa61c3ab0ace3f1de25852a32c86328c9351617c8081041e3512b46ced51dbd5c7e31b841710f259a2b07c5dd200a583ab29c45b2ca54abe5618ed728f24abcb8f5571a6c63a529a9c45b0fbe4e0ab27cf152c1f583c96756c9ad9222d418788b6b0c322c47329582ad935b24c30836106ca530c56188ab265e593c9a98a4d1d9651e4ab894292d1a1954234803f115a35ecbfd87e3116e0c3c183814511665734afc8a4d1d962b0c81d923f06b22b5476f96591f5228e4574972b0a625c72afcd0b51f7a41cc91f95f924563b7c56a94372022298c73b8a392fbe614a6bdc8ad2c9e4d4c5268ecb28f250a432a8ac31dae458c89e8b1d228a55c4b64986106c20d946768d7b265e58640c981b5161a46ecae594ed228e611c69f88ab1a764ffcb4688b7065a4c8c1f188ab2d1a00fc5268ecb1c8e530c56183071f7a22cc8398f5d22aa3ea476f986915a9611ec2388b7061e0c1c4598cc51eba5502c23d68d1a7e22ac69d93ff007e4f545268ecb1c8e2b0c991817315aa3b7c7d491551caa22dc18388b31eba611ab0cc8ad11565b249a98a4d1d9651e4ab8968d007e593ca1484690caa2b0c76b9163227a2c748a28e471a7661841b1836106ca33b46bd94c3265e2d3445b9619061e0c1c0a288b31eba534458695cb29da069c8a3964511663d74234968d1caa36248908d511cca57e4ba6943f216959166629541308e0ca41a1834506723ef483996232c8a3ea473b8edf14722b5431b978d2e3a1f3c2a591b110f23994afc8685082e3b8c93d91010f425cc28d8c145007e50a472388b1276e0abc15682a9236206948238d5730d153465268ecb28f25342c29c0b921ed48aeb2c8fa9147248ac8aa55cd8d825732b98cdf3271d61a698798692e61611e85a8ac311565cdc45893b71b320abc15682a927123ea476f949115a955066198e471a7655048ca823118aa2f5c3f395c126e6611aa48d60d2ef55cde7329736abf322cc43c8655149a2b0c4558fbd0d0a5574a1895f92922614c7c98e77252244026a8cd511a9637fc458507391661a0441e955ca6a75b249a980a9115e024445b83071166229cb2780ed01de517c69f8d7b20e6391c1b18365265e1f3c4568f5d2f1a438c24a87e30f360a6c91c8d96a1c7438c9f792252611438eb6493530122229c87183c7015222bc51b8ed528f255c445b83071166593c6ae80ef01da0c3c72788ad23ae46dc99786371eba1f3c0728a631abe34fc1b183651af60a6c1508d891e6a5fb420591d926f2460c78d93891ca63ea475e8fdcafdb0c1c459830f2d92391ca618e410cf643bcbf6955ca1c7593cb6493530152024445788a70f9e438c456964f2d924d4c05488af0caa517c04888a70f9e356c7c794c3116e0c1c4598d3f1af641cc6ae8d5f1c8e3d7497e8637236e3cdc2058fb31c821efc33d8e112aba5fb4ad84e4f946e3b5445388af06c60d94a618ac3265e393c6a38fa91dbe2b5445691d72e3a46dc2a685472d415fb67de91fca6a7593cb64836306ca22ac9a997ed2e0e593c23496c926a622aca6188b7028a0d941b197ed2606229c86083cd0caa0c3c18388b31e42617cb085707915e50a4991970728f1438e4538469091e438c31b88ac9ab7229c24590e30c6e22b2ad8d64f116e0c1c45988a70f9e0c3c23486551f1e56c497e88acab63530c8db90eeb0bf229c1e687cf10c60f843f386b51f1e617c39186f92b623c52c2fd8132099584645387cf08d2218c1f087e70d6a3cbc45686951eba18dca6d840b1e6d5fb61f180fb01e61f9c02a97f90536218cbf64f21828a010c96c8f2101f603cc3f397f90d6a58429a9d6c91a7635ec9a99075116d4d4e45686c12c9e5b2432e923f10c650243f393531e6a617c45b830711663f141188bd7198a34ec6bd919518aa324c1878ca50d2a0d941b193bd0e3a30cc8218beb1ab634fc7238ced15863b5c8b1932f1eba2c3472095c1163647646118f8505560abc9438193169a3b84a3c8ed5147256d451b5287ab4653eac2fd6c91a7e0d8c1b288ab265e617cb61829b115a3de480291b8ac9f593c4598307116d593e45b8ac3149e3b2ca3c95711152593c9889345147250a4a61830f10c64a1c56a8edf1f524a3495688ad09ea4d6431b97f0a50f22acb2788a92d922b0c5278ecb28f255c4988934514725094b0386c10f9e3e04b2788a91586293c76594792ae24c449a28a392852) (ReplayFast.packedGroup 6 0x22dc76f8ea51dbe55ec45b924515aa39e4310862311721b04112965929b254d46c088b728ca0c3c45a4d819b0e293c7659139287e2c74b228d812dd53a969a1950d1e7e22d4a61830720763a9483988b3116a4a0c6c18e44a9b353644545659916e218ca204edfaaf6491476f88b9116e3b2c527862128ca0c3c45a4edfaaf622dc0a081c7274e449c561924515aa39e4023861b0c42184445c94791dbe35cc58e8b0d2b96451cb7594ed1b025d64a9a9659115228e4a6095eb044a576c7f655eba686543445a94c3062e0c1c18a903b2bd622cc740986107c64df49f05225a44a4b9a922c1c7008e22e492288b71fc622dc09a81c702de05d40b981c32a2a4fac0cd8ec0a48b22e4bcd88b92af660dc35a81352fa622d445b8345008e18843088623116649140cc819b1e023f5cb05831524224f84723960707c64c3cb7097c8a48b04d40e381c303c61ad445487e7206a618c27a927d10c60f84b3b9245084647746d88daf24a155eeabd8a391daa44e48b192752d624ae4bc58ac328f235cc7d492751cde5ac445c8f252af65e2c51c8ed52272458ca3c8b1d1ae661446c096ea9f533b347d48d6f28d2451abc5d78b08d218d42c391fe9e4b064cb01919eaf175ac4737957b14723b5489c9163117222a46b4978b163a3c94c289535116d3c9645c92751cde5ac4454957b14723b5489c91631ad25e2c6b981e3012604d40e3914729da070ab58d57b14723b5489c916315824cac6b996b10b0e3c92b58c8a9149e4c449a28d6f2eb25baab0cc6e50dc6429a756cf9d1d5a22c2792c8ab0caa11a49004fa78d6a1f247328fa69cdf55ec51c93992af628e476a8e6f28f218d42888f249cdf2d34abd8a391daa44e48b18d73163a53acb2a8b0d2b954e665a68ed52272458c4548a4f1ad24c44bc58d7329d6161cb2a8d6f268a4e645615275aaf628e476a913922c62b5456e978b1ae62c7493a957b14723b5489c916315aa2b74bc58d73117239bc45496191ade2c64b7593f92d6244a4a9a88b6a4eb2d34a759655161a572a894cad511562b048359128ac071f9cc204e6faaf628e476a913922c62b5456e978b163a35cc58695cb2dd63604bac97871cde22e4a9a88b69cdf293473794192f86592cb0192751f51580e31a8511220549d65618edea25322a45279311225155eeabd88ab08b618dc2c391feaaf7116c31b957b0b0e47faabdd57b0f9e116c7a192749d8b4fbc7624e9f9cce4eea93acac31dae458c45b9275117222a452795351d962c8c6c3947925563604b75557ba4ea22e445b957b11562b0c76b91631d3e22e493a88b70caa580c93a86152db9580ea658eb911720c3c45a8655045a5a04b018f61085257e274fc8a9149e54d47658b231b0e51e49558d812dd55b7622686372db9609e28892cb304d55eeabd88a9079622e445b87cf0c6e530c1878307116a22cc27088551d3e1444c138569259655fe208957eacb71ae4c03c7452f0955ee45c8eb9116d49d622d8b4d117249d4b5a8a4f1d9644e48b18d73163a53acb2a8b0d2b9549d631b92750c6e55eca3c96b320f63b2c28e8591149a22dc3f398072cb6538293aca4f1d9651e428896deacb70b5c13b822d23cd55ee28896b2b01722ac31a980aa1370bcc84d5559961a490a6a8d1451aa13e360e38f8ca3b7476c5a78d73163a53acb2a8b0d2b953636b2a94ea9aa33544a754e5b9d9644e26b7cb1d1632558aaebd32d0f963994aa995d69c734854a3c58519646414cc285507821a01c406f57bf9ef212b4bdf4d73a27a2c748a252ab963a2cbc9554d699152293c988901a9b0f2c8c89e9143228a414c5878b1ab013602445557af9c6a5eba78ec51d0caa3c72735c7d507824392896d12d1cd541965f58bf3272156d63e7845b285d43e687c88aaae630d14b98542d90c650b2770c8c524d643ea943cf39118a216c38c561187aa3beac2fc6c50dba3f02a54c86329523a9472253bfa77e22c2790cf152542593a9dfc2ab277d601693f9804a73b1bbc3768f632739413e8c0904ea8a3218c3289450aea7218cba9585985a66162b83cf391f721c62b8ec8af23de5c72af1c8792bc55a863f18fc09bff22c412d8dfeab6330cc9615751915607f41a29750a53711a47d24e13a0ba011c8534e8f861e22e2850d0a112864212bf3cc2311624604bf35397915a4e5c74758498b0e18ccc2451918fee4644709929a9b5736ac38755df915a1054aef4f8f914e0f2c6f44d5b8b0e194c8dd53e7a7ce22d275ed2372d1d4de645690ff213e18e47f7540fa81e22e2bf6d45f08b63c9a6afc8b904d23fa2727ce4109aa6032951c4f5254545e669e8d411fae22e2ac6d6492b1a559c8bc561585f258526aec51d2995618e4548463085249f2b2fc8ab2cbe51e26aac8ab028a3554c3154458faa5112c04d809215943ae34090eb0f160ac445853ab9166135c9d593098cf639028e6cf151e2e218c1ec91cca68f324c64c93469f0f1f9c7c351dba2c639e476b913915aa476c5605633aa8252e26a1cd431a8258ca6cbc4f528813f6e453845b275d4a3e40c928ea5f74bec7ed50e3916613648e9582b8eda60aa6a5d7991fad5f5e4558d9f1b3621541e197d6a12f517431a9096a5230bdc0568261058d4006456864320013e4e1b2836127854d460c69350ac434f34b1055c78caa223c44095c6a5bb))) (q (ReplayFast.packedGroup 6 0x16acbe450cf916208041b690ceaf9322d42d692470d1e52d2c17c40b1d11405645688791d124054c1790fea70319549c0518baf1a195451c918b2dc32b0c76a549d95aa51e49bb949cab1751e4887cad5149a229c51b934d26ee443ab12c307061e589445958438226610a99ed717267a562ab10cc3b22b231348af943b2c41413e8c0904f189e3adc9a8d1612c41362689082f3296536ae34a8daaa07f22bc234903ea76344843f387df27623622b7ecae715d25bf49a89388a61f614458795caabd72f7ca6d583f8c6e60fa6b7c3e31add46168c288ac9b0740d43288f269eb722a40f194c6ad6f22ac458833d2d6e3d6a968c51125a136060cd9364b07760ec4534fab9f1e3eaab48cbe12049415e456905728ba18dcb4857e7859e4682827d04f2fcd536671a926111554fe636082350f754a7e4578093253d534618388b6af1344c4b1794192c953806700978911553b7e45483e11dbe4e0287bd311203651a4b2a976129da2d3459596a315823b72887d63115d22b9c4548a4d221e5272a1bd0952ace561aa4bced5287e2b0aa7cc21107020be4a7c547995aa51e2756d7172b16559eab38bf29f135fcc71f52c99f664b247204f9ba8ba18d47cd4e13a06a195479350a786fe09a4150531f82aa4c7aa4ed631264e3b72ac4c8b309c221d44299494a5c7174c2a892e29ce3138473852a791562154c0f56139152043cb09522fa11a48bc9534ed59daa5944ac4949d2d19586645780ad03c63c9aa54c8ad20a653dac17d45d305d4da68ce8fe8a1b720fc8db8f07082a436aaf8ce45236e57c2b75c8a9149a4d349bb5469aca23a4c76553a78fba1f143e14d7dac8e35f49d350db916221e486d4d6f80b2156aadacfb32b6940e63bd972320715e1e20a8de70f92578ac05c8ab10aa602aabfc8af0a3e40fabacc64327594cae1e192e4aa2f5a34b1750779cca41da6f9cdeb1be6545ac05c3c330154aae89087df29e13aa602c8ea8a0231a143e486f29dcf1f7c3a387b6a8ff1154a3f53dd8ca21732af6c8ad082e21e4aee54f5907e15fca7a4d8787961f3c3765865a2420bcc837504786a2411aabdcb2b2ec1491692288b92af622dcc328ad51b0e57b45618ed715ba4f74a3c96512b12293c5268ae715d2351c6a6928d255a5a34a438a392982195445b94af116a161c27a910b255e14748ef831711665cccc308ee720214f76922986515aa2d349668b0d227d4a6e7ae9860abdb491490a4d87a42a22aac32d57b248a60dc90a88aa9d973b2cb289589293a5c6a752c09b1fad51e672d8add2b1250fc561971aaa47548c4584d519dba58c48358ac2aa471a1443c95232b0544fe89f8d509b1b44cc8d8914530a2363286bc5ef1bde37cc2fa88c51f72435ab07c5df2c1d406e72d901aab173034ac556f7981a5bdaac3cc0d2b0d452e60596f6a8c7518c8a55175a8c62fe29b9d3732295536e9b98bf89cf339e458d52cd9cf22c7289ece792279458e8b18b1aa363458c58e5133a2c644f29a2d345226544c69a291309dbb4d1458c4ed59daa3b7289cced522713b2e7658edcb05b60b445354518a225142713ce272361605609a9814a58f4b1c9665731ae6222da6aec58f1ab9393eaf98e4ea7574eac8794d7b9b4a35eaabed57d11594116aa99044aaeb55d44575481a902536a9bad37522e936ee6dd88ac9c733f5c45c55e3abc622c28fac44f23e94e2e11a938aa9d708d445b52dda5ba22da951d2a31169477e18388b6aca7594c4575855b0aa22bac2cc25930b16086c1088a6a0d3079c83453c790ea4f1abe6d7cd116d422e0f1908aafe7089cbf94d9d9b3a477a7d8c37f1f615e8612e97a0ae275c4c45756579b4e595a764cec9116d4c361f1903501f2420a6b9d0351ef203d484652fba5f6229ac29c2df30a542ce3fc90b2a37f1acc8df576b8d6e5daaabdd57b248a2d345868b171ae64c348b14d739ae62c74a7595632ca955eeabd8e391286223c44686b5116e51e49229214a8f351e47658ed51d4a293c51c879b298218dcc3297d31171619645a96772a324454c3288b29c7322e471c92452af622e46c395ed253616442c7861720561e8c9ee529babda51e431a929a9b0f22e46c38ecb149a3ae445b4d87a48a361a71cc8a91d7222daaf6c8b91d9657b45264d87a272458c5a68b231b0e53acb2a8e3925554c3676b921515854f76a3c865527ba55d4be99677116949169228093261a6102922d24515823b5c8b188ab265650fc6b99759248a2b0476b916311564caca1f8d732af6181c31086111172293cabf8a391daa5e1c6b79469228d5d6676597871ade5d64b75557f8fce0f8435a8ea311561f3c1e593ad2afe22ccb778f1526d222d438d868f295155fe6d7957ea65722e4bcd9245265622a4abd88ab0c0e188431188b91166138442a9619214e384c36686db1f123ab445588b310aa22dc0a7861b0c0e18841128fa3292e0d64a1b94c31fae22d445890b521ee467445684e124aa534485750f785c201b487b4eadacb2502287bc24521ed3e263f38f891d594caeabd88b7248a2b0476b9163227a22ac30386212c0e2c3458d914526565e6c45c532b9166138442a981f14723b549958b172b965bac9fc88b91ed622d46df88b12f325122752cecb1daa293c51c87cf1f0d3b7e7e895aea48b49140e380472af6181c31086111172) (q (ReplayFast.packedGroup 6 0xf844548d692ca246c4889d6a3169a5e64aa88f8519da2c347eb95cb227e581cb2a8cc530895a761f09600a3f7472cba155a98a96428284cd09907b2161c45891cb116a56a4561863510aa138412d937b29864dfc8398fe9248e5bd480b55a999da0c1c6498317062a22c4ad4825b147244e476a91b130a244cc8298b2322865f5462a91cb116a3f1465288a707c222a452793112d4652148fd8e1721ee3b745a68f01228e3314b4e5099915618d442a84e1273556a68e59742a4db521470b52e38b0e109c2ef92e2a6ff4674a4a92e924364dfab94c5570aa61564b949732a37b2c8c898921515853bce8bc83151de55f5645383e32faa0f8484d57d5a39622d445397d51162229c1f1912307c222a4a428fd6afab22c41698261115618d442a84e11b8a5f5442a88b104c2530c18392b4afab22a48f39485047a3f5a752c2351d4a52e28e3d1c7278e3dbac25d3ef30954ad66ad85870ca660f28e5d831116d40b6722902d239543ee319864b0bb643ea773c46f1dcd60fe43c8685246e1f2439c8f7f247a4bfa6b2c2351ac9382e8798e231c15448e11e91aeabaf45c418788b6ad8f1ce4b635085a88a19e49b7549ba2e20c3c45b517188b622e445a9171293642141ee95d7224622cc3ea983f1ab646dc6c2971f1c8a1a3c95a8fa6a2470c1c45b55d7916a526c8428d5b07ba45c43ea983f2bae448c18388b6a24722cc8db8d84a10b152c2c385570c6e42148b89123293622cc45497d505e61f54c1f83e3015a46f49365123860e22dabead7d5116646142c385570c6e448c8b897d511661f54c1f88b5236e36146df88ab1152161c45b83e303c656a484c95c0a247152c84257d5860e22da964ce652591526e45c88b722e222d4a4d83dd060e22ccbea91b32a315f5645a9171116e526cbea83071b7e22ac45983dd07c645e4891831524265b8c0cb807f22265744c305123916a45c445b949b0faa60fcbea8307224636fc455863711664a9c43c868504d20dfc20b958520e24ebc8e791b7298650c492d91cb2aca5ecc7ee88510d925d0472a868f1d3a1e2487592f9234a217c03c94dcadc73f5c8ca91aea24722cc8c895d12bf9526ebea85570c6e0f8c454949b0b0e152c89157d5916e45c4bea83dd1262570418395d111655f56bea91710d6a22dc3ea88b507c6387c89087bf0e821cfc183976911655f561f091710faa22dcc1f88b511520c1cb9097092fb2105c31b88b32faa5b8c6c292072b826184b5591211fbd361645987f921c5426e84d88a8addb07740e395410326070aa48d1df117146f67bc91bca2e322e422d91709f2722d4ae190731f7a484295ac7ad1b87565471d506d85a6484c11a94b8a37b155c2c388b52372491c43194c32b8556762c3959cb0975154720559d8bbe5674c10517187c2530c2ab88b10c6e161c8b8984b115222dc8de86b50f9e41b46e18dc7078e4ad47c0848505c2011cb0383451e3e36647eb948506c23e4c86a82a9055a3d8c11f86f5216a2154a48506d8aae22d483686370b0e45c445b8315062e5bb443188b4addb570c92391b91ef25bb44a78d8507c6155c83688b70b0e22d492391b91ef222c431b917130965e3c18b8315115239d493692d922426102bc7c54b210936166c295c3248e22a435a87cf0b0e22d431b83e31cea49b48c28db51d125e3c9ac86f70d2a102c31090b3302639026c2c54b21095bb631b97f12b65612e31b93aca2e322dc18388b2a0db0f8483656c5ad8a52a2836c58720da22a48b888b306fe22c412d88b50aae18dc2a983df0a96218c1ec90850326530cb5193692d0a612caaf506da2e218dc9d688b2a2e30c1c45b549b91520bcca4d52a79c0204e4953552d9c8a5a7ca969430b07b485c839983d26d13ac6ac68c26a03b2b74a34542b910a4812acfc6372b3d390e839955f0822485ac1dcdaf30753bd681d83590e31354ea9797cd2c9d60a60c99829233d430e446888f0f9e116c786559fa3c2567a876d7991c2d526e45481eb25613d3676e8e932c615da61ef9768aedb5db48bb57d1afa222da84cc7070e02116c3e5983f060e42644595841b082096c2c388b529860c547a68fd7205e36b47b2920530663de4b7a9781219209fc7f45099a98636d27a6c6372986570cbf88e44af8f22d431b95c31b6a491c34a97c721f9352eb038d4a9ca3414cbb0552dadea4da29cdc8ab0a824e6a779d21326fa3f5a701d5d11c063bcabbbc411304237bc74450e998465c5aa89d6492ded604e3e78db33026544a9c6c8b30d0a4e32bbcd12b2b6d4cf6b81933caae72f7c73e55fd87ba57f2a2dd6312d8952c658b957a9a9f0da47f452759b8649d26dad185306537166e28dc121555f461ac97d09b1722acba0804724dd39f68ba8eaca443470433d90b0a71f37c49c74e07916a4704bf89832aedb2c34b1752a7a54e22aaa70c22d059e468a7b0c5c70b8652d2b6ec5c50b8252d2c21c30f116d4a9e27092a6ab5322cc3428879115222dc09c84170c6e0f04b9095a930865f4c74c88b5017a02ec6df9079224e427a894c307116d3c96a0787bf04d222e2c21c7cb08b618dcc218fdab07f370c6e0983eab3f1384acf52b59b864ad2737c8551b0d3ea68ac8c4d22be50ecbfa578b861e22e2b58c4df21e549d66e08f04a3bb530c7b6584b916622d4208840b236e4704c2590f2af93) (ReplayFast.packedGroup 6 0x50dc3428879116a22dc09c91df06b233141f18c212ae6457462a823504d2514ca9794c306c65b8c90b8d6b26420a82812cbd72e164094b7b515d986630ec8ae88b51926457cb65943b189a1504b1a8fc2a9930c3c45b5123916e507c45391fb1152581cc1b88ab242a3e5e45b819b1fad507ea0f97d32e85507ea0f84e10c6a3e5c42a939a9f2f507c45391fb115222dc1f18f97012a448c75c82f304d21ad4a6488b1261608ec81792149f2f507c51c9139149e229c6b4946923626144899914523f653b48a38c551f2e49fc6198a392272293c4538d6928d246c4c289133228a47eca76914717d6315482191511152507c7cb8c231eee22c47c29157116e3314b03984319da56c4649915f2d9650ec6268c3b2e2e5c0c18a93cea4ff5f4c6198c2311623e1445b8cc519da0c1cc2254c989c218d499787c90d0a532493f5807aece22d2ad8c307116d3e5e45b9843116a46cc7cb84e10c6a4cbc80c8e4107a63be4bad541fa83e1ad4ad898072a61507ea0f8beb23f6293c51c88a7227235a4a3491b130a253b4b649703226645148a3946311562b0c8298b2311524c4466288b7265e0f8c6199043212a5fd404a91231d720bcc1348bd717be2fccb2496f7187645748c792c323f622dc45488a72fea3ae41798095115645fc8d986850a960f7cb808f5d2eae35da8bfcf9d11694b0e4588c2325863e149858eb7047639b48178b0d169a44c48bb95f722fe3dd48b583e31d3240d4ad4516b99da45aabfacbeb23f6293c51c88a7227235a4a3491b130a253b4b649703226645148a39463208642546198c552fea31548fd8a4f1472229c89c8d6928d246c4c2894ed2d9244cc8a2914728c6507c45b8cc510f25adc7e28ced2fa632949a38beb149e28e445391391ad251a48d8985129da5b24b819133228a451ca319043212a2b0c8298b2311524c446628b0d226242ec0d68b4d22ee2f84b0f9129192542ee45b88ab068a229c02390bb224e4ff478f904129de542a9a3d111060e324abfac8b118463e14b8b915718763134a1d8e6d19da44a4bfa56b7afa622d2a6ac5ff0bfa1f0aa0fd41f0d6a56c4c039531adca5da2ad8d7d31169507e5f591fb149e28e445391391ad251a48d8985129da5b24b819133228a451ca31945d2086425445b88ab02722b0c8298b2311524c4466283e31866507c04a8eb922460bcc1348bd717be2fccb2496f7187645748c795b123f6517445b88a9114e507c75c82f3012a1a14a9891b30a96582c1ef8d76ab6322c461195b11f0a0b4c98594d51d6e5adc11d8e6d192640bc58693cd169a44c48bb95f722fe3dd467693469aef4f043e4887904d21ad49978e651c824764724840f28aa4c2c8ca8d77238a6012a98cf9d1169507e6198beb23f6293c51c88a7227235a4a3491b130a253b4b649703226645148a3946328ba410c84a88b7115604e46628c55283e0f7c31995310a965e1c447960b2fa618e4ae087010fb61c1c7b794c321dd507e4588c231f0a5c5c8ab8c3b189a50ec7369843115633b4a0f96cb2c92433c99d57878d6a582cbe991b3278239cc38087db0e0e1f948e394c321dd54c6be988b49a931f349e351ad9ef23bdaa0fcced2b62507c94491ad22d5433e458825b05c2011c1a390cf1a9254c2847c421080e423a8d6d1ad268d411e8d897df29d93bde12d8f1b27753b962ef8ee4a49f50ec676924e9d3322a498a8e99021a3bdc0979046afa322dc11297d0a3233f5c18b808f1dfe4f4ab4bcd4d2d2d472e8b993eb2de555c67c28cc519da55c2ba7d6072e9d47ee45b83d923f5538e34287c929c547ee8fd91cb116a46cc45391912f0e4764bb44fc7a3b246cc342887907c6426c134912307ba45e4a8c8e41062a3f5c90984d91b0a3f1c8db8f1f1be643fabc3d1b307c655446df88ab2f0e448c7795787af0e1ad48d987c90d0a21e4ab783dd2f4e1d343a08f111cca5464446888f24b613646c2937921fe435c8db57879c3e4484a5987412ed146461ec91cb116a47ec8d9919123b25da28c8c8a7239647ec8c8978717d622d46769043147244e48998b2320a6450c7e28ca507c64dec6498dbf11562b0c95c8ed5236261446e088a9149e3b3498896a31e9a43dc5a691472e4a5db445394851156448c7eb576da2a25c0c62a9095198a587cbb68be09b8346cc6ad83dd265a46dc72091c121c55e1e35a88b50f921a1471a97af0e1a1bf438288ab2f0e1a1471a88ab0f921ad437e95030e0a1c2c2c38dc729661d2c3a68e9d248e60dc3798fbd20295e1e8ec98370de236cc8e08315062e5e1cc194dc784b653641698ea4a32347ec8e588b52322371c6e097090fbe3bd28c8c8a7239647ec8c888b5110a1a64b8485870d0a21e43e4873927da1f7c86d8f092856398c27696dd1f321bec8e08db31de9464645a97090fbe46446e38dc11deb1a6434287c90d6a1bd43788ef510aa5f344555191ae12098445a91910d0a21e41f187c90e7248f49bd91b71b7e361445595fd224622a47eb806d1a855e1e2c3868510f25e1c6ad8df3115246e49e88d82a9c7371c6e094e3306e1ba2bebc317062a49b2a71d83729c654ba7d0c7c91f4147ee8fd88ab0c6a21542708dc52fae426445891cb116a096c1bf955126d2525433d951929864da470551fb916242648fd8c3325725f5462a8c23239628e489c88a72d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae46768b4d17ae1f247698d6517d6410c8a894451166324c7e28cc525ee22d47ae886323661ad48b8971f1f025dacc0b953b1cca515297bca391d9a3b74ab1965525ee4442a22c8b7060e22e26b2cac3149e3b2c8618b4d2c0252446b2888d288a5c945868b169acb52446498b4d15863b5c8998a4f1d9646c48a28bd71da6430cb0098512caa4dcc45485872fe231549888ced1aca5c945ef9175286e5bdc8af8cc52d9650ec8c7970b29fa28e4b045445998a22cc3428c93169a2b0c76b9133149e3b2c8d8914517ae3b4c861960130a259549b988a90f92161c82997f118aa4c4445a8ced17be45d4a1b96f722be5b2ca1d918f2e1645dc7ae8b0d237a28e431b84172e3e46148858e890a3e17842ed86b5288a5704a9c92cea6a328e46fb514ba086598c61990952296463c61d943b22b64d42b04cb4d20a645dc58691bc9acb3b2c76e94fd14715fc645a88b721865fc44598fc51926331445488b91d722f5c179809504d22b0c76b8a4f1d9646c4652913319da2d348298d65116e5fc4459887911721a142c388b52c121b0411a9209209e116c23784710f4a46cca6491c11c823c5ca1890e32c1613cc78a97bd2509413e45b90c32fe222cc45488b91d72414c45a8fc5192633145a68ac31dae44cc5278ecb236245145eb8ed3262232946768c33046a48245f5985120864544b2a9525212a413c45b88a91172430c75c823520862d345618ed72266293c76591b1228a2f5c7698beb22a24824c2896552a4a425411d86c12fe222cc43c87c90b0e414c6498cc511564c4445a813919da30cc7c29157161a2c5cb928bdf2cc6463c8b096cb1d6e5644afb9177237a28e431b917120ae4bc47c0953b0a9a5cd2827cc212e2e30ec8ad904f0b0e560c3d694fca09f28e476e972517be598c613904f2bee45dc58691bcac1322dc45490c31d721f2404a82f32c1209a4455911f02724c2c8f3916f05b20b349b18fbd1fae01f4833810f02220324062951f270a4e529b1c8b323661ad443c86850b0e49ecc27968f0f5a46226b2c8b1184635947c2930b17d6410c9b19022a50b1834c0057f1860e22e28e4ccc52221552e45988792a9646dc8e45411916a22cc7e28c9317ae32946198beb208655c2a38c6831fe9430e86188b52fa622e2861d0c311714f969f28f2ca187430c4598f5d28e2218c453845b0c6e161c885907b0a3e152c29c9635282222cc29c96350a96218c453845b0c6e1f3c35a95d32fe254eaa08c8a70822102c72095530d2a1c3c38a879b0f264874a0850c3860e22da9f2c8a708161044459845b27ca21546ce90c3238236942c7851720e64a14a49959ea18722cc27088a708b621546ce90c324423902a7ac4ed29e9383e45984e11d561eec70787db2b124dc471e91e8a04730ccab191452caa451c8a88f772a4a5c5c61d915b20463a54b248c5517e64824b9352f7961a5b12a38d215114e22ac45c9471116e04e48ef88b32186116ca4d8a3715863b541ac8b4d221619442a685392c6a4bdc2a684f51172229c31b91df2b62096cad094f91d223cd48ee55a1916e04e445c91df116614e4b1a854d0ca213d44538637306e56c47ae8a37227244cc8d8914517ae3b4c3e7835908b66144ace965526e656846118f771f0622dc11a8c55117260dc5eb91df19da2c3458b97252ae63ea27c1cd69295e54bc72294c324761bfc7b652f791524bdcbc18e451ad21b043f38f151f06549aad0c8a70f9e105c43c92070d0a574cad09446a8e3229c22d858729f943562c388b309c2229c22d86371e5a091412397831e3e4dfc86a5309914e116c79687cf1b3a102c9849470ab6322cc45388b12b06105c6c29206a4ff21c46b5c8751189371e3ee87c50f7560ee453844d1b5a60ea8c7cc33231d450643f878f2281457689082ef1ce54f16b7a93c4a31f463cab38c3aadef30cc8ad915718763e146109572aacf452cab396f6a79f29942628a62a10b1f5484295d2ac43518c70f8f772c4154ee78a953b1c89408e6198c27231e408aa0fd2eb3049387e5f597031c3d3a2e03c82af27755e06bc08e8aacd73c5c38a91212cd549be93784ad02155ca626292faa2a75e4c8a9908ca137356c7e9569796563b74b4b9630a7232f845f99390ab4f410cad34e1fa0865c5aa64d39b117151a69cd88b8ad9b324c6198f852d993ea66498c331f0a30ec7d44d69aa5e3e54a619072a7370f849cd51fba65a46cc72054e79e6a539a9cdc8a7273658048fd97d32e8547ee8fd8a4f1472229c89c8d6928d246c49cd8b0d2b9653b445481972992387c61188b103262d3489f83e31866426c7c28c552fa6448e66288b719da4454c224e1f9f3a22d48d988a727360f8c84d8e1f224252cc3a09768a99322dcb038fd6a7374e6ca649123116a22142a985592d7a1dc4a5a5123a2462f5c8fd8a4f1472229c89c8d6928d246c4c2894ed2e52308ca0f88b71152521c9e79573226645148a393731eee22c4a6491df19263314619825b1f0a455c61d8d65189a3154a1d916119da5b2a9cdc8ab0c6a138442a939aa79f22dc18a93ceae535324a0f88b7027247ec1ac932f29c65ca445391fb2246507c45b8e352d92532445a8ced0f9204e41ac94e322ba371c7ae870b07be57028aec8a905f228e489c8a4f114e35a4a3491b130a244cc8a294ed228e2f5c9b98bdf22ea) (ReplayFast.packedGroup 6 0x11a43298587116a356c45b83452186366409c8e731d7208b4a0294c324223de4ae18d651b524814c1996f522de539a9e4d8371155498645c9445116639cca3497f1218649849e488b118462f5c65288b50fce1ad478b935f116222ccc2c91e4a6bf3154391871d26be1ad43f38ac31dae2c348b1904317d622cc7e28c9322662d346198587200a55c476a96771472605c31b982ea7934984bf886530b0e22d46ad88b9288a22cc73987e70d6a5e5c78b87230e3e1c7478a969f2c6a21fc6a49722a3cb22d423486b50fce3c5c38f8d4923ca1c743299811280a13b42e594c31f3135264468d48a4c351a445b88b11172498486188ab27925fc423488b5288a22cc73986530fce5e5ca0285cb0b92469c446902729863e628d3c4690ca650142e485cb116a5e5c3f38d49204e530c7cc4d99868636629e4c37f04b64f246a291a72f95498645c94691162430c45b8bd7115651146118ac31dae44cc6768b4d1646414c8a18ed3198a498462a94532d9a22e418a86b50b0e2f5c4598ac311562d3475297d71c2e4abc76a83631c9228e4b5386370f9e5dac7c08f351c0d5b365268ecb23626144b2a93731eee5b34ab99725161a2c5a752cac31dae44cc8298b2322863b4c67691b130a259549b98f772d9a55ccb928b0d162d498612d926105a63a92be5c359027243b409897caa8d3511445997f1116a22dc45588b9218651a41a2984f1ce6566445991b30fce11a4455804710f21a143e486b529663d0c78b8741111e223436c87230db61c749c68fef24f6391473f84150c264052accd445115622dc86188b30d0a22d4a34822d2986613c09c8345242222e475c8e732fe21f9c23488b310f250c492d94fb0d6a1c4cacc921f0e3e41846a491e49acb1f9c234865330221ad478b584fa8d260dc4554e73a9365322869d4c3286151a6a2288b30d0a21e445a97f1116e22ac09c88b9218611a43e4946921a61f9c35a8e73111a613c739888d111e1f2486986b52fe21f9ca2288b3116a46cc45c94690d0a21e445b88ab2186530c19694311aca3c5c78a8fef082a377c723803f2a324052c27d4c324b650c4c27841520c2359478b871f1bbe391ca1295c123ca438a830c415111a223c3e484690d0a21e43d68ded288661648308df11bce42426efc8b9116e0c548618fd723561f9c234865308465ffc25194851be2578ac0bcac31daa3d74c0b8a389ce71f2486986b52fe211a43f38f25288a22cc45a91b328d21a1443c88b7115604e445c90c31ce645e490494c3062a50c4909984f1bbe40ec194937d1c8e46bc01f951902e24e5a9becda7116e0c5435a837f0f9222cc34288791fae46ac03f937d1f8e4c84bc04ddf916646cc3e487e708d21ad43e187411ce6482434288792a5e377ca4a976709b236dc768584facf240ecacc50d3917251a41bf87c9288a22cc3428879116a22dc455813906b2434c36086b90d7654bc9c6984f081e1d04886825b2e21434e45b835928d21f24a2288b30d0a21e4bf888b5115604e42c390d3111e2234a61925b25ae51144598685116a21e445b946911720dfc45597f121a6530ca18925b062e4cb432985870f9204e486182392f8a0cb483a8ef11fd201fc9dd8281264239a41bf807f27761f24990888d111e1f743cd96a52a1e39143c78ea1118a15d487d4e699cd21cfcad294c3111a223c2c388b706b211a445988790272582c8718df50bfe46dcb1f919129c64222ad2ce4108d222cc8f795ff2b4a520296bd6792f22177c211883b25ae437c830863320b1434e2c388b906fe1f2423488b30d0a430c45b8d4921a640f48ae9107283a39cc6e387e9238e3614a948e471b6e5fac3788fd7109a5dd403f88c522820a82a0ec8b706b222cc34288790272536411a8ea52cf23f5c169932100fe429aa34d44511661a1443c97f1116a22e46ad94692fe24cb4a2288b30d0a21e445a88b7115604e41ac941d0d821ae435d952f2ecd507645b83592fe24cb432988b51ab61f24a2288ab027259e4a0e888f111a4e4ca6188b70272430cb8e869528d95c764598f5d265a161c6ad846923de5c74b9a94c91c82482caff976ea83b4cb4234941d0e7e5b6aa34c7e70d6a530ca188f151e2e526ca3455a5a1425dbebb795a4a727161c3e488b30d0a21e47de9393202249ec7bf92ff1c8a4704397872d1b6e428431988c510fe3972b3cc8b30d0a21e4a978d6924f659e2a22c8b7060e22e26b2d49b29915fc6bf88c5515863b5c5278ecb236222a465288b5226622dc4558ced1172430c5a68c3320a635944588c231f0a51144598c931f8a3314a088cc515863b5c5278ecb236222ac67698372c022f5c6c698512caa4dcc7bb96cd2ae65c945868b16a82350449228b0d162e572cb2a96212e4a5b24889544591720c1c45b4d659aca22d4a22970111655116b7888b69acb2d345618ed7149e3b2c8d890c3117222dc4548d652fe22c34ae59655162e3314a2288b3116a5f448d98beb10f23f146499607248a414c62a9311194a33b43e490430d0a45447ae91bd302e39247eb51bd947253249a291bd115202041bf88b31eba596435a88b72c0e5e74a618fd71a963bc4a188e492f0247bc7209321291254fa8ded4f7237a5c0c8bb8be12295511645b830711713596bf88c5515863b5c8998a4f1d9646c48a290c311524c4465288b51156)) (q (ReplayFast.packedGroup 6 0x4ad695a81931ab65142bf7d1930d6a1f9c0c997f7256b22e412d858711664ad49bf8f7aa05b22e4b5d88b5116e0c1c6df88b104b63e1461188b3279239cc8da930917ae18d42c39053062a0c5c6768c331152293c988914f1cb62c34723913322c645148168a4f1cb644cc45c88b7060e22cc9e488b51ce65aec8da930911522c348b19145062e36fc4588315229e391c7c28c2317ae161c8298c332a6a5fbca1294871646614462a86c12292361c8918a3921ed40b65608ecb2c8a2c5c8a4902d0d6a33146c38a39268a5d84c228c5505a608f48f3502d862e22c418a914f00a60c1c459814f0472364c82e92e49eb722cc45a8f152d6258d49b496f51bf55aee9e488b711565aec0a788b9116a0c1c4598e73062a0c5c7ad8653205a0d148eb8fd9038e591c6be81852c6a487cc1b88aaa43f1f9cbaf921f038605b40b5951523361b047808ef11e2e499cc088e553029475e8168f5b279222dc45596bb117222d418388b31ce6475c438887524c240b4c1b88aaa4c35e5c930575faf7657d2930c7e7114e1f3c35a8f170db61c8493051d7916e4f2445c8f5b205a22d418388b3298639cc45596bb23ad487e4558345029e06b40cd902f1e024b6402190b502e23f8a8ebc8b323ae5e0c8db9217306e487c365975ea05b3d6c32988ab116e4f2445c88b5060e22cc739902d2a5a22dc45c83071166352472188711eb622d44558653205a3ca4bcb8e730d6a1f9c78b8f391e2a15bcb1a4f29916e0c1c45988791162096c4a4919d27920c5418b8fd91a925aec0a78e7329865bb49b58d5b1a76066c746975d2bea4da47948f791ae60a5c3f491532c7e4edc42694169c8740b47ad8653115622dc9e488b9116a0c1c4598e732986390c9e488ab205a071c45b88b9062a0c5c7ec830711663d6c32996bb0b0e053c45a8e7329865bb49b58d5b1a7609bc0cd92672bea42dc6e486010c0e582ca4487e71f4e45326e4c8b504de392432985871166480c26c8fb30fce1c8c79490831162372434295469c871f9c35a97f71e2e5ac4a96cd5b2a6a5ffab58c8b3236e5ac478a514d9e5222c2901c8b31a9243cc77f883921923de490187e922a542de45991b7242e43ccab2895f216e4534a96502d916e22e418388b3205a21c44a48f5b114e22ac72193c92d7622d431b87cf1a92194c2c38e730fce5e5c35a945921063ce497c884d2c1e1bb423b90fca05b3d6c45c88ab2792530c45b83071166475c45a96bb2f0646dc87984df1c8a218cae14e43916e0c1c45991d7116a4f24b5d9783236e229c3e786371a92161c73994c31c862524438902d116e0c549e483171cea0c1c45991d72d765e0c8db88a72ff618dc2c394c3029e0d6427a926f2a5e35a485892470cf643f420594c124e140b63f397970d6a3c5c39092f925f61b4436b90b09c870c5418b8e75060e22cc45397fb2f0622d4a61814f25d2390c816952f0d8249bc3f395611e2d49be0f188a705f2016483a819b27ae01f478f926e9eb74f2445b88ab2d76161c45a88b9060e22cc18a83172986053c45481e31cea3d6cbdd975d205e42a44538f1f0c6e3a2445386370f9e3c8cae986e720e6491a7adcac31dae44cc5278ecb2362451445c93c9115622dc18a88a9161a572c45a830711663f146498ced194a2f5c8a48f5b2bea5a8c88f94872d9253b462a946323913d6e5618ed7149e3b2c8d888b9279222dc58695cb060e22cc67694c3029e229c8c297fb1eb6467443c92e120760d648168beb198a56fcb979868a5c322dc45c830711663d6c4a488a70f9e4f242c388b51ce6530c97086212c1653fc35a8f8110c65f1a970c8b7298622d445c8307115622cc45397fb1eb6467443c8cc50f9e46145618ed7149e3b2c8d88b0d2b9633b435a8f81236e4b8445b830711664f2418a83171152461473a81e32d7622d4a61814f1d5213d4a848f791f324fe49c196f51aa64da43288f66a5c32facb978fe92dea218cad9572f91623e146198c2315863b5c89991b1228a2f5c8a4904322a23ddc8ab96c929da5c0cb974f5b914e22dc45c830711664f248c286370b0e22d40a792e9205a22e42c388a70c6e22dc18388b3279222ac97491852d7639cc7ad502d8f9e0c1c45994c3065e3e4c35a8f811c893d6e18388a70f9e22cc7ad86b51f02218ca9d4f5b914e1f3c18a8317115239d40f183072986053c7ad8ea900b201f471c907525be54bcb94902ca8cf1c444b687149b0f461422d885507961f3c6c3946725c239042059051301e5f02a1ec8a90fce50f2ab7d56f2819498697c92faaf77014c96c4e3f9c8e0f747948e3ea53b146494e54c980fa3aa28b8d171299153d6347871d1d395c665eb8beb20865c62ab7c2690e8655baa62c7c929894f2690a93c8a32722cc42a84e10b0e194c6ad87e72f2e1ad46a48e731e2e464c39187211e2a485ca7a88712f75598e5ef9662a79322dc45c830f279151a636786d52ab94f2645c93c9116e51a493088b1218651144598e732fe258346a5965929861f9c23488b50b0e194cbcb94050852172c2e495cd21ce22348134d4b9a9622e2b06c8ab306e49829e4c8b9116a5fc4a22946924c24f245a68ac31dae22dc4558139068a22c48618b0d22c66144b2a80472c1a49147c28c2311663f146498ca519da30cc6b28c55198a5884b9296c9162e3b2cba78a4c9acb) (q (ReplayFast.packedGroup 6 0x455c934915f249d35ee8b68cbd1af63b6a9fad16d28764fd476d4d7ba05244d29fad3f522694f4e64c93d2a2cf2fac8219150a5134a248b353cda79a459a9e9d3cd195d59ae61e8c4ea2b730ec8ad51439876313a899d133228544f689e9142a28b44cc8a2516d99da45b289bcced226d44d66769134a36b46d44594f939f2622ca9bfc36d26fd421684288a6a52b4a54b355781a7765e02b71c3172dc55896a619624b04f18d4c134d3b9a764f4a81cc7772071462e8c588aea7034e04454580b9b36602a9ccd399115d357632a8d5c9b47368c6bd4da19b423694c0650a1a14222baac5d58b1151443e88788a8a63f08e498f547f8e8251fa9a0d341116d4d1676e9344afe734ecbf951fd9c0247f299ed33d1c3d3b7676a8edcabd357a445b501ba036594291bd23725fd5cce76c9518acc72f5cb3153ada75a3b32af4d6bb2bd25ccca618ea322e21a1443c823506b25ebca978fcd09b24e6c45495fb307e38d4c1b88aab07f3eccc1f5733860e22e28b8c8b929860c3c45a95e910f23a8c34294312d7645c49cd88a90fd65ccc234925b2a02418499f56b18e465ac2af4c8b9062a3a8c18b88b104c241b49cd95e92d7648fc45455e9916a0c3c45c539b91725aec7519733273621e4af48685223e0c3c8b88fd72f3222d418394c328623c1c72481390fbe56b41ac94d90d6a54bcc1f55ad8d3221e4797903b2a5e542cad6983e9e0f0c3c45a86c1046a1f7c78b87231e0e3e82af4c8b9115621549cd868509c221e4a6183071f994e6eb998ea330b222c28dac7231fde5ac42088e88ae6722e4b9988a92d760c3c8b891b4ae675ccc751939b2bd25ebc1ac82352d7622e49718f9d11714b8e45a888525c653643e486b52cf15366a6c83171e154e6e45c973327365aec759949b0d0a3e7443c87390f9248f444293ed267e54042389635238237ea759ceb311695cce75196bb11625cccbe788a91f3e3e8c45c4f9fa2e246d2be7c2352f9e22e2b99d6bb2e661f7c45c949b1f3e5aeab99c8b9061e22d29cdcea32d761e8c45c87990f5a1ec49cd949b2e665b9c11a83592f9e22c49aa97af2fa25244b3c5733ad7622e4a4d93a2a73722e418788b4a937526c9cd4ea3916e3a8cb5d97331eba596c45c93c1279260a4aeb8ec52d765cccaeb8ee72c024f22762d57f1d893b9eb2d93a30d6a3b9cbb455d7ad765cccb2d8f5d278222e46a4888f2bae477c18796890fc619548768fe7204e10ac7d9920b298660acb50985f0dc25572876d6892d765cccaeb93a32792596c7ae93c111723a8ca438315062e3f5c8768e492e7222c2b44d6bb2e66575c9d193c92cb63d749e088b91d4622a4a438059062a0c5c7eb90ed27a2392445896890e724484b9e53c9ad765cccb2d8f5d278222e4b2e96e52d7a22148f78e41084e57fc72291b70d22616ab99c8b5061e22e287cc7cf2c9d575eaeb88b8aa031f7c35a95009d4722ac31a84e125ca3a8c28883c921f214ec2a1853d11725aec2c398432e65364e02c81510472364a8dac7e32dcd43fe26c90feabaf575c9cd56e7915211a4b7355e9860e22e2abdcb2320a655ea7edc8a70f963f6ab94c8a7078e5ca2b5dc8b72d760c3c45c4e258e223894af456bb916e22e4b5d91b5060e22cc27086350b0e4f2445a8e73062a0c5ca61902d2ebe11a432997b71fb25e5c9e488b7062a0c5c7ec83071166138431a8e73298638d442a98371f1222c48b9826f03365e84c2b806d1ab63de4846920d233a4f0c9b457978fce5e5cb03956b2ffe420c78b8e2d1ba23ffc3f384690ca6420c45a956b1e2e374445991e31c5a5014214979709c218d42c384a9253a47eca1e88b11af64f6c93f4fff9ffe22cc270863510f254f4bad4fff9162096c7ff88752b1e3ba47ad57b7aebe194c23488b711725aec18388b309c218d42c393c9116a39cca6188a72f6e22c43f393db116e22d445c83072d765d7c86a91929dd306b48178e8900823ba27ffc8b309c218d42c38fff248e400ab03c30711660c5418b9606a7870a5c9e1527f90b649fc45984e1215e3ffc429967d2d3d4f6e45c825b116a064c1bf936925d2400c2da85b10b6e128c7cc883d1fb94356b5d975f205a22dc45c88b52792053c18388b310aa530cbdb822506b2435485a575fa05a22dc45c830711665aec27086350b0e0c5418b93c91152581ca6188b5116e22e418396bb279222cc739902d11525d7c9ed5607ac0e453c81788b110f24642bdbc8a708b622cc270863510f254f43e584172f6e5d2a9edc8a708b622cc270863510aa36fc9ed8f2d27ca607cbb287cf0d6a5fec4588e0d08164784a7097d91c1d5d7eb5d88b711724f248168315062e22a473a97bb2ebe40bc8548f1f1e5940b645b88b9060e22ccb5d84e10c6a22d4a6193c910aa36fc458902d2fde22d445c85872d7622dc18388b3279239cc8da9309205a194c95a88b7060e36fc458825b27920c5418b8fd91166138431a919f08d24f2445b8315062e3f640a78307116639cca6196ed26d63ca469d819b2bea480a8cfd1930326467a95acdbf1162530c42a907309c218d495a88b7060e36fc45888b327920c5418b8635029e453c02c82391b26417497252b5a56a11a46ce86531166215427083c93012373c84487e90fba22cc6a4885509c218d492a83c90c4260246e785811f6e47e48e388712755) (ReplayFast.packedGroup 6 0x324cb498fd92cce51347e29031265e066c6ab91bb0fce5b4cbfb8c5505a651dcb7192eb02ee54bc7f056d3998a308caf48b4f2da642ac56188ab2496293476591b1115e071cc2a98512caa36348b38f77263e22c47c290932d92545470f966322b2309c891915f2dfe459475a5123986e5afc619527d8cba49f29f4cfd920614c7e45a9831116d42ae45b90ab263e0c1c6df531fabd222bc45b814f263e4fa40f18a4d206a448c458938b18aa096c7c28c232da6498c591905322662d3c70e8bd71da63314855909326f660c44598c93194a3f14270885528a60c54b338fd915822c348828f9b1d96458cae58b172caa5c949b995731eee493c61987e3085e2214b2d90871ada60f4279858b24f14c7e35a9093215657a445b9263224622c499788af029e38741ac819b033241d46b483631f2e027498f8361287219748d68f951166138472394c31e7e096c787867b1b4249628d6d1bb2d3e39144428e53235a3d92891c8b72156448c1838dbea24757a445788b7029e448c9f490351162096c35a90ab21261f9cbfb8f3f24c64dec71f5123a156448c4598fc51926387482195e92da622dc9318b2320a644cc5a78bd71da62fac8a88c231eee22c47c288af161a458cc2896552e3245640cd8199265e3b0435a90930fce5fdc0a78f9d194a3cfc66294c3062a0d847eb8f931fb24bac92397b1206a46ec8db8e452aba394cb2857b1915e06647ec932f1162096c79f8f8518465a4cb7d945d2f622b047448a391e3e3b54a149663184e5bfc8b0916522da3b6c89a9029197a5554a1d96af18aa30dc98582d318660a548685123a22a22da760d5e9115e22dc0a78ec127d240d436088b104b6498c855909326f622cc42a87e72fee38fec1e858b0b120c5418b8fd92cee38fac1ed1bb298660f2760c8b71d8244544594ec19c3a2154af48b4f116e498cb6988af161a458cc2896550332066c8ca8c550d8242ac84987e72fee22c47c28c231646414c8998bd71da6053ca6183071d820c3c83991231c8e491c619842f110a398cb2d96d91c8a4c1cc254e1dabd222dc457814f2156424c70e93e9206a078c0f281d728265fcc1838359044a60dc7eb88b32a5e42d492994c3013209bc2708341220a3e6c86688791ff65284aef95f11e3e48346e290c91ae63de44a09086a19b22c41708e6700da43348688f632e91504e85594132f3636faa09c8b726f622cc42a95e9115e22dc0a7941324a6387418a83171fb244140e588b104b64dec4598e7127d2075c0f290ab278646741b49427292a3c7c7b1931aa78757a445788b7029e504c70e93e9062a0c5c7ec9105039622dc18a83171fb222c412d81d703ca053c9e188b702ee42d419b824530b94f0e9f58fd700da4f0c7465253916e0cdc9295413a15622c470e95e9115e22dc12d937b11663f1464982e11f0a308c5f5814f27d2078c5269843194a498c66296d321262d3c3608231045a08ac62a94c3062e3f5c7ec96671c9201b45868e8d1582458c7bc8ecb30a2363458b965528264544b928f77267a493c6198699110a422c14c8d6d219a13cca514e1dabd222bc70e97f31f2d387684995e9115e22dc3f38e1d265e498c8558dbf0d6a22c4bfb82e126fe40d40d791bb298636fc458825b03360664780814f1e7e4e749758fe0a6ff530caf490ab115e22dc0a7819b033238746df88b104b6424c3f386b52fee3c0479f88b309c24cbcc2192631f26491c9bf97f7265e394c722865d23754dfe9ce8d3f013a4bacb49945d26fe3a2478f9824a73b066c7eb5301813a08e4a1c548d8fc65232731c42f110a398a9e1d3c31fd149668dd905d0fce57a49838e4108523d9492c8f1526024e74067929e9c7f1f9c9838e3f1c81364e2ef91bb24ee5132a63d34529ed42ae45a830f116d497e1b58fe8a63722c4733931b21995b4e76b8e5b1582492c5264e939d263b52731c4ed1cc64cbc6b64d57916e06640cd83151aad49e693c93072da55456457819b033222dc0a78f012a2a011c18a93e102ee5bea931c8af0326498a843d08724be42aa845c7eb08ce0f748454d7baaaa3f146bd56459c3e49a2849d0932bd222a492588ab2c8a36fc18388b6a7eb5c0c5ef96f717e6457cb249165231e4fd2b22c8b5061e22da849c8b72bd222bc454809303c649940cd814f2126591445481e30126531c0618d931fad591645b9645060e22cab22ca4f2bd222a49258ac11d9622dc457809324ca50a46118e5b2362053cb2294ed1c3e476ca318f7711623e148ac825b269e3f1445584e103c63d1c8298f1303362c8c997909328ba2c345a78855275a33141878ca52c260db49bf8c93297a58bc8325613abd222bc454924b116222dc0f18093029e424ca2e92651e8e3c4c0cd934f061e329466293ad115621545278ac11d9650a46118e5b23625914a768e1f23b6518c7bb8f8522b2096cb098fc520a62c8c5869311169e0c1c6499065226258bc51c8d4d01a26094bd8527990aa49e4b0583c325cd4d3e45b830f11694eb656093aca0cb22c47c28c2322ee2f848328c272dfe45848b2916d1db644d48148cbd2aaa50ecb578c5523020b4c8f3934f2bed5ec606a80d12f6240326bdd1651af557a645c95e911660c1c45b56519ec637fa749ce9323ed603689a8f52a0373b2c749901aa663455cb8b915f24d24594a1d9330a49f)))) (q (q (ReplayFast.packedGroup 6 0x488c455814104d260c445a82350d0a1f5420b95b51d0a4e3445491a3015a359c97582d10506547c7f455b59156050411a94ef2a5d4e36996868510f2403c8e0938d242e5574a36881b29ad481e0a088ad10f2229c20b9583062e0c54a198e0527fa1364903508784d260c445a823505de1a143ea841728c2116c22787b30f5e0b1c45788a9244e48a4a21828311564deca778fe9246a0504b3c96f51b2e379ca2553c7ad7e22a2a17c8b7285e22dc9e388a7210e1f3c45697592b6a22bc0a095d9062e0c54aa28f43115150beaa888b2ab6b22b445388b1116e4f1c747825b06fe4da4a6188b50c6e1f3c2c384f5230a4ba435a95db1f024d6291dd23b114d4f1e45b93c726f622ca9e3c6b5114e22b445888b7210e4f1c9bd8c9318462c8c51b913920a644cc5eb8b4f1da656d44548b0d22c66144b2a93731eee293c62a942f28c2116422a9265292e2c5cb928bdf2ae63ad48af8f85306222d46528fc5238233146bd924f287630ccb7f965b184e393c7f090dca85f229c45688b1116e421c9e3937b1926308c5918a372272414c8998bd7169e3b4cada88a9161a458cc28965526e63ddc45787cf18aa50bc6198f85306222d46528fc5198a493cab99725162e525c93294c9015238e2adac8a7210e1f3c2278f42a78f22b4453908708b618dc3e788b71162594cb6f95410a3a544445993c72b6a096ca0598311b2e1b0411c904b116a42a4453845b0c6e5b7cc1888b51b2e1f3ca8888b3278e1944bc1983b28e6530c6e391b71c7239248f7867b1c225574b12985b109a14dc43f92f91dc142a64548e392152392403e91ef1c2246849f9540b9162229c456908708b618dcb6f851d2b6a096c3e796530b0e47fc455951111664f1c45b8e012a823e8c96e88b509ea502c453908708b61f3c7a1540b9152359c17c94c32a6e502c8f7867b1c2246847f4925f26d20da492d906909ea19442c3905b11863de472c93dd11065e4a9f9cfe904fe4eea8d0c8a72dea5f6cc2d88611e1954de45387cf1c923d247eb805525bd56d6a0095b49abb457c6138d7b2dfe50ea843c8b7115a229c8438d5d115254dc45b91a1114e22b4bac8d5d1152421c45b82351162098495093f3232e5504948814125d60b446a253f3916222dc8438d5d11524fcc45388ad1ed622d47ae845b0c6e1f3ca7e85911f66596c97391ef07825264aff907f1bd2153c8db8555298654128d0d551116554dea9b97592aa222ca6a2d2dd2cfd4fce11a93f31a8a45e47bd827b2341357684388b7046a22c413088ad114e4dec4599759254235744579197028256ac96e8e5f05920ba416380b101663f5a72fc8c31faa397a6aec8b1116e098484392a1114e22b49bd88b32eb208d46ae91970282550496e837f2c66497cb5a4d5d915a229c6ae983b116e22c422d863726f622cc84382611ed622d411a96b32f1a55fc2c89519238219ec90e88b325ce22d290ec7cf05de0dfc90e92fd26d23ef48db943121e647f472285970d163cdcb1286c90dae151487a90eb0f3e3ed485356b5859259fa950c36906ee3fa2b3fce2f2cfe230a72fc2d10392397aae2c8a725fa571290ec8a70f9e0dfc97e9369242d48ee1e3923b243a4a82843c8b7046a22c413088ad114e4dec4599759210e22b445388b71162098411a937b306222d4b5a87cf089e5e0c0a092dd1afe229cb5a865d04c260c445a96bf1b2e0bbc9bd88b3046a161cb8a983b2c6646dca61969f2dea3fa49b4951b2aca3cd4a474d7fa9860c5c18a94331c0a52e46bf921905920b44a8f8fe926d24412843c8a92ca60504056929125ba359c97582d12a3e3fa41b488c320d30d548345653915e1944b295759aeb222aaa47d1fd2c495a7eb4f948f1ad144161b4921711860d54a974e1d8c6e116c7ae96e52dbe147c9734f49914e102c7a44da59b4a1cfca0556ff9f0a5bfa75acf8522b151ce43094729d5b49a4b578eaca24722dc0a08d6725ba547abdcc84d2f7154568d99752ab17229c454934d149a28dc58b901b2b155b4e8c796d29d5b45846bd525d915e39d492e54dba9b63ab2a3fcf7928fd59d62539674a5d70bac9755855949e44c2998c8b118463e1499854c99152078c05294c8a497458c8a24fe1adc645da975c2c9058d589e2bd9626aa2f2b54a8b5299946e4a6445356e395aa28dc4558ac32d1a5132b75ca372dd6229a99cd095286e415499c56d3a2c2495c6bdc8b5194a35ea7f6c8a91fda618cafc544dac5e4c9ca265299915229349a68f70a03f407c94c4d579e3a5d4aa8bc8ab158241aca8b5391a722309a818c86309ea3ceabf4c3df2fd15aa6b54912c9eab1a1442a8f54a83722d427a88630ca222e47f496f52fb61a54a0d94c32e8d513651b88a7289a58baa70c25929c1513694691312f1236bc8095693ac5e4c9c8985033a4d256dc70f55a797d6569a7fecffd1151438e27a886307c2197479d4d9387b23cea980d1f52d593fde1ec8ff6a92f44e4a4b5263a7be393a849ce7930a142aeb8c9268a63f1ad4a61931f2bd222bc85588ab026a424c45b9263061e0c1c18a831727d222d44598fd91c8e00fc98088791b261f9c8fd97f7236e438a6c9c8af1b264cbc81953e9862a0c5c9f488aeae771f9c227973aa63f1ad4a61931f1162096caf488af215622ac0e38135212622dc931830f060e0c5418b8ca51166) (ReplayFast.packedGroup 6 0x530c18a8feb24be50cc91a8e0503c248648db921721e654bc26f903b2d6a4942af3ccc5169e2f5c51b9139116e22b445388b3239e1eb4ac18b0d24963b4c8b195e72ac659549b98f85306230cc454934d149a22bc0a08b232e4a414c5ef9175286e455c842823525ba4e348e78b4f186622dcc1888ad114e22cc3d695831f0a2c346628b232bce5c948298a372272458cab1965517ae2f7c8ba924b1da64dcca1b9157210a22d43d188a9089e5e0c45781412b2e36f472b92eca71b3dc49c6917718465c2c81294c6ad6b4b74b5a94b8a98f309ca63508597ae2f7c45988a711524d3452696632ace4214a63cc371d5936f61348141046a0d64a2982ef25ba36f4a9794c3062a50cc1638343242e0b24a8f8fea9e6f3cdc457562b961a58aaaf7d6c520d657bc56194c6a10b28dc4538c271852308cafb8f5522ee2b0c8985403884e177ca01542f9e4e40d481851cf914e473ca17908526a62f5c4568beb208630ccb5d845b282a1ad43e78f45149e5dacb6f837f2a3a50bc5f5904317ae22b48e788a7210a4d4cb5d88b30d6a1f3c7a28a4f08b63e0461994152ed65b7c1bf88b71fd24674c1893f4adbf28dc89c94972362451456a88a708b6315431b98510b0e5b7c8ff9149116e331428e88ab1586454483b968d3062308ca4e88b5194a4dec7bb957b1166324ca928fc526615ed644284f50ca25ed2b2bc8630d32595c7ae976b239a39149fd94f50fee47043b0875d2a324dbc91c53fb90c61a64b2b91cd236e39149da875f29e93ab66498ead116542168428307116d421635a90851162229c8e793fb115a22cc45b98312ed61f3c7c0941b233a4fd278ccb0d2b954fd645a88630b0e13d4978918529864d62842c6b5115a473c453942f27f622dcb2988a7115a18dc20b88b3306222d47ae90850faa218cbb593f51e3222a4bd9941b05060a1c8d193d7047a3f5abd9d76b2535506ec188f7b28353c664538637089a60ec78c97b32c9d4fd6b8f88b2a39f473c18388b6a39f22b445388b32eb2473c35a88a70f9e3d1445488af27ea5b0c05480a52de622da9fad42f239e315464988b3169e2fac4568cc5161a4fd418788b6a7eb22d46528fc52e86410c5eb9053146e44e459191331da645448b198512caa549484a88a718664fd499897251eaa5b8458b4ebfa8ba22c4ac184172c721cfc73295f31d7d3cde73a81e32469473e45988ad114e5d64457942f115a473c45b81411e6e5b04b5888a89e6f22dc8e788b1161a579c51b913922c633146118c9311662d3ca17904317d622b45eb8b2320a644cc76991511eee3cdcc1888b69e6f6144b2a97191d6a5c94b318c272dfe45846bd974325815ac645888af1d1e22d413088a706fe45e4a619369062a50cc70287cf2bb21ad43f392192bb65ac4a0352c198663e1496055e7946e2c5cac595e7292d473ea1788b7239e50bc45996d31e6e5d0a8e7c8a711665b0445488af02821a1445688790faa60c48bc94c3062a22d4a1994311c0a576c22791cf2d593cde18788b6ada7229c4598f55115e22dc0a08cc5115a5b4c79b8e05016202cc7eb4f37916622bcc1888b5114e050445688790faa105c79b83c11cae481cb0c946527fa37d48fd56d3915e60c4619904317d62d3c5eb8a3722722b0c76a91b1228a3b4c8a8930f2caa549484a88ad20a62c8c0a08c93116622a45279619161a2c5cb71972522ee5b4a903c86307c222cc453844f0d6a1f9c8fd940923c63612b69cbdf2cc65bdcafb96d2a85f50bc45692072e42229c9ec8da51e4653241bf969a9e4752bc45a942f11661a14456887927b2481cb9088a70c6e1f5420b8f2308b6530c7ae83c729fa50c42c88f6b114e5c8439f95e49ed758dc9648e449b4b116ca7e95e50b2236929ecd511285e22b490393d9285e22cc45692072e42229c7b594c8a7b3229cb9088b7082e1f5431b845b2ba63c8c459868510f260c445a8f5d27b23994a6186c92c6e485a7b5c37f04d2357c45b8f6b29d622d4b1982832535481e4569207114e5d644598307116d481e45b942f299222bc45387d5028257649038317062a55147a188a8a6934cb443c88af114e105c9a4945d2c725dcc9fe8fdd09b24b22903c8af2a2222cc45b837f2412357c1349179062a50cc903828329715326a6495111165527651b9497114e5274b188a6514c6506425f964aa99322b4a1788a70faa105ca64873910f222dca30942f29921ce434288a7115a21e4bb19401116e105c9bd922326f61a1443c87d508b61ecc45792272b6a3734a619236a447488c45594af2ca622d40a0965b1c3a5afc4548ec72b6a39acbb354619d565004a30845b08b222bcbac81411c0a4ff426c92e7061e22d2a64d42f115a532484388b7114e60c445a96531c7218dcb908f5d2a824f6473286c11f664664a9b88a89c73229c456942f116e421ca6492231156594c0a08879082e38e4763945d1cd64ff426c86b527b138e645387d51e8622a2a64d08718aa30cc45b88ad285e21e45918a372272414c89988a7082e2f5ca30845b089e11644578b4f1152293c7699265292e5d648d8930f0282595458695ed1c0a4dcc58b96e327fa5c948bb84d917be5c2cc309175286e463c7c2937b22ae50ecc188c931cda33146bd5087916e50bc45688a7046a421c91188ab2ca60504a8892dd240e4e3645688a7210e)) (q (ReplayFast.packedGroup 6 0x4cbcb4a95c31bc5597e52788a700aa4b7c7a093e305f2579c7d18cc511623e146198bd7146e44e4586924b115a064c8b198512292414c5918c23216a35a40ad815702b22b0cb64965f15ce3cac5ef94ed22ea536c9b9933922ae3ab461b8c2721ba44bc22d8b4f1f763f82897ca4f115a579c0c9905316462c349978a37114e4bec6f193cf2e5244bc7b98ad4a73f4e7c7274de3a48e46e47bc8de31eb23bdaac5c1411172579c0cc819b20ea3e8c6528cc5116622c4aa48fc50326365c6498f8518662f5c51b9139161a492c456916330a245248298b2318464cbc45388a92b16113cbc1865d2af62cac8dd9373236e3ddca6183631fae5a7c723887f1106582c81d83592c4a4a6479a95b72ae6493c62a93351ef249f2b05c8b3115219748dd91b7089e54bc6b492172aba491c72288750cf646e4b1a84292e4639043ee84ab2c1614d48445549a95e22d299bc8a7089e4bec244848d266d4fd66198f8524d1355ea77952eb0c7194445498631aad506e51b88a7115229349a691309abb22c46118d5ca433229c1e392832d2a187497d500b90aa19ec80555e7abce22e2b54ca4f1152351cb5457ed9dba2caa969c44f25a65fb2b3ad6751151473e12d919d1fd63decb7a85870ca248c2af3d5e7060e22da7a4c8a70f9e0f1c7a4923aabcf22b4af388b3114e473c45b830f116a48643e7863712861ad491d825b2ed6506c8ce93f4a9bb218c78a91cd2a763914a6e870121d54ebe45a86512b3a22cc90c88a70f9e3c347ae8637082e5c8443c8685275e41c473295d324b642943648fc12a92391471582b12a664f14bc95219914e22c4b90929aaf5b60ecbd6579186b25e42786cf0d114d389e3d887a323993db645a91b727ce3db4b7a9482a45748ac7134f499e923ecaaf3c8b7060e579c45688a72eb222caaf3d5e7060e22daaf3c8b72bce22bc90c96c3015202947eb521991664864ba1830f116d3a0e4389722a4332d3c5eb8a37227222dcaf38b0d24963b4c456916330a259549b988a7115e050476388b31d7e414c5918c9318660c3c7c288b5194a3f1490c8a4f198a3a0ca4b8b172e4a2f7c8ba94372c72229c45688af116e05048e795e71d8e22cc75f8f8518662d3c5eb8a3722722c349258ed322c66144b2a93731d06525c58b972517be45d4a1b9157198a4864527830f20a62c8c0e4945d0f9e1ed43d8923b1f1e22b445988a70f9e22bc45b8141239e579c763945d0f6a1ec491d87ad1d7e072443c86852da658dc9754f8f984655cc7568c37184e598c86e92eb22ee3e3cb71563998aa493cab99025184645dcaf696e29d0722dc45795e724ca02a40528fd6a43322cc45388ad116e0c3c45a8fc5194a22bc0a095e71d8e3afc7c28c33169e2f5c51b9139161a492c769916330a259549b98c9328ba1f3c2279783243246dc7419497162e5c945ef9175286e3314b1c88ad116e229c459830f115e0504af38ec71d7e113cbc1945d0f9e48647418cc51f0a30cc5a78bd7146e44e4586924b1da6458cc28965526e6525c58b972517be45d4a1b915703924bacb3196d32ace308ca63563998aa493cab98c2310f258e4bb98685265a36148e092c92ff94bae056825b046a4bac11a814125ba0984c1888b526f6359c8918fe926d2530c8824e83915e22dcaf39265015202947eb55e7abce0c1c45b55e7916622b4af388b7061e530c45a88a90fc6229c22787cf0cba3a0c44296d71c3214fcb1a95c49abb3ad46ae55e7992622cc45388a9269a293445b8b4f115a2f5c51b91391866579c62a8cc5061e22d46528fc521a6096c7c2969306fe3dec58691632496562c76995632caa4dccb758b4f17ae28dc89c90d3116e5a4c586924b1da6458cac595632caa4dcc12d837f1fd6229c45688b3061e22d4a618f851f8a329466295e718aa30cc64988a9089e5e0c3e792b92696517490c91b7242e43cc42a84df158639149fb96c517be45d4a1b924f2ae6308ca7a874b1f0d5bae56a96eb2bde2f7c8ba9437249e559cb318e8b17ae28dc89c924b1da6458cac595632caa4dcc7c288b31f8a30cc64988a71152113c9a68a4d17be45d4a1b924f2ae640946118dbf05022b0c9dd912d1ef2592c9c484a5262e3da2b49d0d31f0a22cc45388ad116e0c3c45a8fc5194a3314af38c551866324c454934d149a2d3c5eb8a3722722c8c82991331da65a4c5a78bd7115a414c51b9139164644cc76990d31f0a22cc45388b7061e22d47e28ca5198a579c62a8c33192622a49a68a4d203646c478c965526e65dfcb928bdf22ea50dc92788ad169e22dc453830f149a28dc454934d203644e48d88f192caa414c59188b517ae2f7cab99175184640946df917715862c34898569395aa525c88796eb23623c64b92965517be4dcc8ba9437249e40948bb8b0d2d255dfe5868b16a1a722cc45388ad116e0c3c45a8fc5194a3314af38c551866324c454844f2f064d3452687cf169e2f5c51b913911623084ac184171b7e1a1443c87432bc62b0c76a8edd2362558c8a291492caa4dcc7bb90d32e4a0dfca6194311f86493cb8c977f114e113c9a4577f95aa5dfc6a394df27763de493e50d3916622c443c868518423f146198c9317ae55cc92790d31f85579e45988ad1152229c22797830f9e22bc45b8141239e1eb43d187b104d2560cc1888b52bce4824950837f22f2) (q (ReplayFast.packedGroup 6 0x598c5ef918f22c23314619905316464c0452796e322ee57dc92b830f1af55f4e62a943b2fa635ea96dc8b7061e22d27cecb4f115a579c45788b9032628dc89c8b0d22c66144b2a8f2d20862fac5eb924b1da64544a929095114e380c4598f552d925bdc649966317be463c8b08ac310f2105c3ea8cc51866414c591932f1f3a22d46bd92572bee1ad48bb8f812836078c056886325b64404a37909f2ab6583a701c8b7222a380c6198f2d20862fac5a78bd7146e44e445795e711722c349258ed322a222b40c9916330a25954a92909511623e148ab8c232e32331445b88b32f1622d4756883f186e309cb3194a52d91380e45c88b7060e30cc796904317d62d3c5eb8a37227222bcaf388b9161a492c7699151115a064c8b198512caa549484a88b11f0a455c61197191166331499788a71c063ab461b8c272cc61f3c35a96c90796190c79f900d09c2402caa48fab10023684b6a4e03861e22dab90d28d260143e635a90f8aa93215499787cf0d6a583c8004f2d91723cb4af388ad2a92229c4558643265e36ec4598307116d3cb645c91df1e59470e700910a9e5b3cb4aa488ad23865c844538637082e1f54af3932f1166116cae988791c053cb645c88b7060e470c45688a70c6e579c997845b1172552420b87d52ba65c8445988791e5a241ca57955f2fba59cc45a825b1cca511c1588e1b277651fc71d4f2daa9222cc34288ad10f2579c453841723863cb445c8637265e116c83d88b7111e22343ea95d320e25c848858d972e3e1474b389861288e58dc12d93af1c8a386c45b87b1295e08d49c788b51f7a523a9d7d4af29864eba796cf2d2a2222e2796c8ad114e552420b87d5238618dc22d95d320e23cb4af381b3265e22cc43c88b71172066c0cc8fa31e7a41d445a8d69032653ba8e1d5e7115e470c0c988b8a387470c45c95111f465d0c459500fa01e5d9a8e1d1c3255a229c9e78b4f115a28dc89c95e711722c348b198512caa55247d288b52a2236fcb648bd717be45d4591905322663b4c9b994372dee2b0c64988b3198a30cc20b87d5245a22a4527913122ee5c2c8c791611d7e530c5eb95e7117255244568fa5116a22bca888dbf2d922f7c5a78a3722722c348b198512caa45d48298ac3114e470c9e78b230faa105c9168a4f226245dc81288a922663b4c9b9943711663f1434288b7028206640cd907525ba324c6628ca518663e149278c552522355c22a8e849d7f22bc58688ad20a62c8c5a78bd7146e229c75f8d7b2876495c62a8e97015a3eec56a51c3a986552445688a7082e22bc45c9511116621e4af3932f23863f0c5a78a3722722c348b198512caa3e9445a8dbf2d922f5c5ef91751646414c8998ed326e650dcb7b86850332066c45b9075198a30cc73e9549115a229c20b88af1172544445988792bce4cbc8e18fc3169e28dc89c8b0d22c66144b2a8fa5116a36fcb648bd717be45d4591905322663b4c9b994371f8a1a1445b81410332066c83a92dd192633146528c331ebe22a4527979122ee40949278c551aae4a44aa5874108aa446a73ecc211cfa3ab47af8c37149e309cb0e9791958622cc51b88a72dc644c4bc8883d20254a4612d88b30d0a21e46df88af0282355c94880ad201e5d9c13e82c905a24a5ca36951f27793d7e45988b70cba3d7c8dd8fd7236e39147238d85259148b6453844f245961568fa9854ae8f22d427a88830cbe5d1a7d2cfa311715b1e20b887923865b1aaa4c8b72a923e94455921511593e967d29549117222bc45388ad2216500428f851d23de477c9f78fb311665e1418788b49f4b22e418388b9115a552445796bb114e579c22d94af194a22d44588f851866308c5a68bd7146e44e4a4b91b1228a3b4c12d8f192caa4dcc7bb91571f4a33144598c931f8a3d74c1696c92ae63ab49278c3718aa309c45688af2d76229c31b95e7265e116c83d87ad0f6252bc45a88b31eba0be45a6910b0a3e4374c238e91034602ac02a8f351b864ac286ecbd72bce22cc453845b115a52bc45a8f5d305a5b245ef90dd20a645dc56a8a3715865a34591944d0a3e194445388ad08b622cc7ae87cf2bce4cbcaca91ef1c76470498997ad06c6520c7b2544d949e2c34a264fa5abce22e4aa4932f115a22bc4538637115211347d296c918462d3445892bf23be1f3cbc68f85198a52bc45488a7089a22b497e983b11664c745eb8a3722725aeca4b91b1228a3b4c88795632caa4dcc7bb8c932ae630cc45a8ca5249e31543d688ad0a3a147c453959523de1a5471d554991725444459954911720c3cba1554991720c1c45388ad11665d640a08c93116622e4458825b2bce229c3e78f8518662f5c51b9139161a492c456819322c661448a490530332066c83a8b231846365caa48fc5198a4b747d18ca52b16530c1b183151fae39d4723805525be597c45988ad2bce4cbc453844f2f06197499b92fb10fe220c24485d7248e41cc428884d25f1597e527965f20760d641aa949729da4dcc7bb91571e82116c22a8b4f28524a5c5ef9573249e3ab462a8c3725221ebc61382d121ba399c8bb93bd273e5b8a7a0c8ad2bce06640cd90751fae0c5473a88a700aa4b7c1b182f91b2e050412d87cf25f63d043288f2b1efa4a5c0e49729097e399c9de96249e83066418a8e75033641d40a08fd71e820d8ca6188b30326) (ReplayFast.packedGroup 6 0x22bc0a088a7115a3b1ca2e88b1082e1f2c89d886325ea21e49fe84d92daa4394ae994c3062a0c5c1878e752b863c9ca378db72be5389618388b29fd722dc7f588a907c21f9c32e88a7089e4db445b913b10c638942dd9831298657527f5c30711655fa645588b71162380c0cd81991e0253bca864db79b6e5fa2bb8d13b10c62fac45388b7115a380c4558345146e44e45869163292e572c619837f2ee2096c7c295d908b618dc328858730363fb47f5913b303622b42c38651114e18dc22d825b06fe218c27a88b71c0622ac1a28141032655444598f5d26d24614a6192f11d1e40aa7f5cb4d22165954baa96f10a4214744598c931f8a46147f581952d92065cb818f0130164d048928315194a570c8238c5522be45948b68edb226a456caaa943b24d2387c61187cb082e21e4b364feb914e22dc45696f1116644ec43184f51c0622ac1a28feb1d1e4ba4a61902aaee322dcbb895d1060e22cabb8c8b7115622bcbb896c3014a02a47eb5771916e44ec43188a711524db432e83e10b7a389418388b2a0574d641ec96951fee15746c58dd3081640ac94a55d984b60dfc45388b7115e05040c995512bb222cc9b494c32ee25b0c05280a92de55dc689d886309ea229c454936d0cba1f9c2e585bd2e764bbcbb855d1915a161c458913b114e574443c92f52afa1d04ba94fed8ca2218c7f64e2591521f9c45388ad1162105c3e5913b10f23894b9d5047916e380c8bc97e6abcf359c82d4e939d264b3280ed01d25993c16782855c9e5b4af4a2dd45b2951602e6198f8521fd39863f08e60a6eb2c349ba5471916221e4a384f059b963c1269dc8af0336029479354b78fbe52da87fd043212957be5f5962d2bdd60be2c5982ea3f744ec4538417236621e48fd95f321fd3ac6b488eb09b5736ac722539197d64e42712c68f1c49568e2c595a2b01b456c89b980cabdf410ca8955a7a08659228accf8522b1455ea1d8e6d22ca45b48ab8edaaac74dd4b145157aaaa456c89a513b916a22e418788b6a6eb4dd48968be122753a4e89c8e93292d4076a3c8e5b203936e665f8db8a26f32f489b4f91997a3e428adccbd1b7145d65f09174a2db33148b65021998a40827bbcf7722b5425684a9156ab0f561c8ab5159ab0e456276ecedd2ac55636ac68c28ac93592461451b5a36a22b28bdd17b2b4d35466a895eeae775cec45457b58b0e5ed29add35b1159497e92f88b8a91b52344544d419a8234ea6cfcd9f3015354680d8d50aa47451c8b35755a27e459a799cae91a9a14d41be92ab29e23c6c17c93bd0e1d56ee45888792b754bd645888790e7e4bd2bb9c8a70f9622b420b93fd2ee6574c799501ba036525a772cee52c4e3912bddc0a92f75380e45b8e032eaa1a6445c95231b5a36a443184eb2c495d5645b88b9061e22d2a91c8b70d6a22b4a919755114e3cb470195e7222a22cc31b932f208e595c2088e891bde116cc105047861e22e2baac8b711720c3c45a4e03914e22b4701975911665d5445c4e03915a229c5eb95e71e5a548c45c8a3722725aeca4b8e03208e410c8d891452fbe45249b98beb2a4a425496896c92cc65bdc5ef95672e3e22cc18388b6ae3f30ccb8f8c23184e30dc45b91152e3e22c47c28c331f0233147564f81861e22da701c8b9115a548c45386372bce380c7c097d908b65674483981b2af2223445b90f91e5a1ad4453952308b61f3c456976b0c6e579c997929b1e1a48ec12d977729b943e688a88b2ab3b229ca918f81116e22e470197d92b3a0c1c459559d9e5a22b4a9186b5114e116c328959d239a1f6c78a84f50f9e218cbb5863725363524786923b21f2096c722884d0d1e5e4cbed90eb1ef25df27c0cf812bce22e47a581931c06229c45695230c6e3cb4af3932f08b641ecbbb8e269f0322ccb7888b69e973d2c45994d111713d2e45695231e96380c453976b25353d2e7a588b329a222e27a5cf4b1c063e0445695231c063d7445b84f5114e579c4318637265e57249ad8f49224a4d627c0d5230ca23cb445688a708b656747c04f4b91720c3c45b4f819c4e594a701c8b9116a0c3c45b55239172548c70184e9116e36b46d48f810d32218cb124f81917222dc18788b4aa4722e4a918307116d548e70195e7115a4cbc45388b32a461ad47c055238d6a308ca918f2d169e22b4af388af1172064c51b9139161a458cc2896552e32331445b8e03114e22cc649904317d62f5c9258ed322a2549484a8f4b1e2a06640cd87cf1cde3c84b64830f062a3f5cb3188b51aba39d4bfc92df232a31527c0c7d51f025b1aa91cf2d20862fac5a78bd7146e44e445795e711722c349258ed322a222b40c9916330a25954a9290951c06229c45995232e32324c8298b23265e369c6d7935b1f5e404c3218ac32d92598c6138eb52bee61548bb4eb59d6a5bfc8b088b7198a4604b57830f1af5615651b9855114d3d2e7018f4b114d4d6e208935a9c07579c45c88ad265e229c7018f552b3653444594f55916e22e418388a71c0622bc6628f2d20862fac5a78bd7146e44e4af388b9161a492c7699151115a064c8b198512caa549484a88b319263d54b648bdf2cc65bdc8c791612fa63e7479688a72bce22b445c88af03262d3c51b9139161a458cc28965520862fac5eb924b1da64544a9290951c0622cc6498f552d9222dc96d88632dee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9cb3a92472276105c8445795a27622cc7e28c93115a5dc4b5d8b4f146e44e4586916315863b54ae59655227e459c45588b7115e053c6198e03114e22c461088792f2a08b4118822b18aa40bc96990d930623294a6183171e6e22a4526934d0fce4d14a5496751c3e3ddc8ab9269188a3f0c3a49430af2b22b445988b110f2229c20b88b71c0622ac1a297712d7622bc0a7830f29864844ae19795265e066c7eb97bb008622a4b9d9015089e1f9cb3a97c8af2b22dc457814f1c0622ac1a2913b242222cca61830f2b8622b44588879114e105c9698315062e3cdc45487e72cea491c84450d9915a22c443c88a7082e1f2c45b8e031c424364bca94ad2ee542268fd86bf07ba422438984ab094a3f74aa595b309be38c4441887f2b023fca931d26922ad5dc645b9771060e22cabb8c8a7115a5dc43219263265e4d6c90a819b1ec22c8c45b8e032f164454a618fd71926492c80995772eb1404e89d90e31151492e6528a3722722c348b194972b96492c456905324865d848a388a72bda22c47c28c2322763f1461988b71c06459c43190e32b8645f44548a4f25965384b1a8c5520263dc48199156a4c75dc445b926329860c5418b837d2dea22b490a88a70c8622dc89d886321c64f7cb4588a91c921154205982f248e39d49b28f0524ea50ba9efd13b114e4f7c95191c10d2a393a931c8ad2ee2229caf688b104b6138432188b7060e4da49fe840b09c244ec45393df23823fa476c92629ec35dc445395ed1162096c45684e1242a190c1bf819326d24ff4208840b2276530c27a88b7114e218c93186951d1e3d846c99624aee322b445b913b1c06229c455834509ea5dc4112974d2dea0dfc1be950d08b619442c390173002176c885913b09ea5d341bf96f5115a54342c393dd1ef20df41bc8e03116e5dc411288ab2a8205047d6951106c64b7445994c32fb63f6c87397451e6a614ca6b82f91ace51aa885d6532216223444791df23fa530c45990e727ce3f249078ebb25f55436ba6837d06f20dfcb7a8e03116e5dc4112913b09ea22b445588af02823eb4a88950d06c64b7445994c32fb6439cba28f3529ae0be4abb8ec71fae07140e4807d28d653bc45854d7a27620fc45388a9089e1974a6b8fdd1c8a4d841ea87e9251e372c2ba920f25f55d3645b974d060e22caba6ce03116e5dc4112913b09ea229c45688ab068a5d343288587230a52bc7ed825b238622ac45b8e032ee20894ba68fdb04b655040a0950d30a64b741aa831525020be4abb8fd7205e01f4af35281a502229a8e1d6532386442c85a91fd29865f74ae1824b0f9e486472293871eda3d92beed281114d3f6e45685870ca244ec70188a7116221e47ed97dd1b66147c8858fad1d015d3670188b72ee2089445588af02825d34c29950d25ba0c5418b835524ba0be4abb8e751fae4a5c03e905aa4bb5d3445388b7115e380cbb888ab044a543412d9280ae9b22ac45b88af0282380cbb882251162543418a83172e9a4974a77574d9162229c45b88af1c065dc411288ab2a1a5d343a192818496093c940936caee344ec45388b7115a5dc4ae8845b0b0e3c9cb7a90171e0a0c1c4594f27916e3c9c89d95d11fda22b445397e904b628dc89c8b0d22c6525cae5924b20a65dc459192432ec2451c8b3886317d622dc56a8ac32d1a380c7e2918522aa229c8c2913b1fda194443184f5116e22ac701814125e206b40cd81991e024d0ca618fd72b86010c9f197051fc54bc64539185227622b47ae85870ca218dc22d886309ea22dc70188ab068a4da4978983129864d641ec8ff72d2a15746c58dd308163faca335155969a53dc88a97031926602ca618315062e0c3cae18ca522aa58bc8bb95ef27ea45848b2916d1db65f9c89a4f27a22a22ca782c651114e18dc89d886309ea3d74bed86950d1e5d4c923840b07b25a5478257e7a2b65554a1d8c55045a5f9a7f5c6952ea55746bf48a3722722c348b194972b96492c45690532ee22c8c9219761228e459c5f588b7169e53dcb81980b2ba20d8c7f5830711653fae89d84f510c65f6c3478fc51c0622dc45788ab1fd6538462a837d194a05047c288ad18663b1ca2e8315062e0c1c73a8c9322ae3c9c9348e1f184621e4b374feb916e44ec43188a71152113c32e87e71fd60df4b7a88a7298657527f5c307116557467018a3722722c348b194972b96492c45690532ee22c8c9219761228e459c5a794f72fd22facb81980b115622dc4578f8504b644ec61995d11166324c7e28feb29c23154b6a819b03323c049a1950d194a455c9348e1f29de308ab6ac8b7115a5fa445788ab028257446498e03146e44e45869163292e572c92590532ee22c8c9219761228e459c5a794f717d65c0cc05825b11663faca708c5522763f144318ec726d25174a618315062e0c3c73a8ca52b863c9cb378c231c3e4fd48ab566f915a44ec45387cb082e46ccb3793fd09b25b547208db72b9d3fae89d886309ea22a47f588a71152113c32e87e726c255b48fa913b10c613d445b88ad1c064bbc712932f0336066478093432986570c7cc93592e8e5cec43f857110ea4be2712c8a71152113c32e87e726da44ec43188b726d2530c18795d52b8616ecb9d4feb8cba0f842ae55d1860e22dabf4c8b72fd2574418388b2afd35dc445797e9116e3fac71288ab116e) (ReplayFast.packedGroup 6 0x2934765969711515e5645c88b7060e22dcbca830f2e8622ca952d17d2ae6498aa52c83f29495e56bca88b8a1ff2facb8190feaee35084bb8580d986e59aca1d8e6d28424a24b41980ca56f30cca9297171eee457c8b2916d1ea644d48ad9555287649a48a192b7254a30dc9c48f2d2c515aee8d99862aee34f4c8ad5795916e0c1c45688a72f2a190c45b97712d7622bc0a78e0311661384bdd934d03360664780941b2112016442a8f9727c60f3479850899c06422445b88ad2ee25aec457941b29c2315445397951166190c9a6932f1b76308c6198f85169e28dc89c8b0d22c65eec5608ed5227e572cb2a942928c645f489d8fc51926387c9fa9843194a455aa0dc8a72f2a22cc4568643269a4cbc6dd8c23186642247c297712d762d3c51b9139161a458cbdd8ac11daa44fcae596552852518c8be88af0326414c45b8e0303322c8c89d8fc51926506c8bb917525824154b8b93f53086329418a94cf306d4b0645697712d7622bc9a6819320a62d3c59197bb15822c34a0d9177114e5e544598643265e36ec6118c3321123e1451b913922c63b5489f95cb2caa50a4a31917d22763f146498e1f27224fd49609161279a610c652955522b63e4489a8edaa69b22b445b97712d7622bc0a7934d03c634ec93280a91fad4d3645388b72ee222b4b5d88af169e28dc89c8b0d22c65eec5608ed52b96595489f90891f0a5e54459913b1f8a324c6198e03115229349a6934520a657b4a7b8c2328c645f4c0590553086514c6528315299e31547c588ad298622ccbca88552f76422412d84e1114e190c89d837f26d257748578411236e0f147984f8b9646506c8bb91752e2e4fd48ab580b915a5dc4b5d8b4f146e44e458691632f762b0476a913f2b96595452688a711524d349a2905329ee518c61990891f0a22ccbca95ed184645f489d8fc51926387c9fa9161308632948b2980b116e22b4bb896bb115e44ec4599089114e053c45497952f76610c65295ed18462d3c51b9139161a458c5608ed52b965954526934d268a414ca7b8e1f27ea44fca318c331f0a45f47e28c93062a0c5c7c5580b9646506c8bb9391258255548ad8f91226a3b6a7c5cf8b306f31548ab57bb915a5dc4b5d97bb1c065dc4c1b9771115a5aecbca88a93016308c61990891f0a2d3c51b9139161a458c52688a7269a406c89f95cb2caa56cca14946322fa380c459913b116e22bc0cd81991e02530c1878ca50c864cbc9ad844f068a096c7e28c93029e387c3f3921127ea59d4ae19157248e391462a8e891ca60c547eb836128663c7ca0f55b3aee222b4b5d97951152602c6118b4f146e44e45869163149a229c9a6901b2b9659548448f85227622cc7e28c93116e30cc70190532b6608b41128c552eaa45f4c218ca52b2e5dc445696bb2bb24222acbcb23248653dc70f93f522ad56cebb88e03306e5dc445696bb2f2a22a4c058c23186642247c28b4f146e44e45869163149a229c9a6901b227e572cb2a905304b656cc591924329ee518c8be88b71c0622bc1878ca5116644ec0a7959730a63f146498e1f27ea494ca859157062a0c5c1ab8c55059e50cc98c951f1a9e397aad9ce03116622dca61830f114e22a422788ad06fe4da4aee84112a1640ec3f395c32cea491cad985bf2001602e45395ed11654226bca88ad227636fc4585795916e0c1c45697712d7622acbdd97711c0622acc1b8e03115a5dc4b5d8b4f146e44e4586916315863b5489f95cb2caa5e541bf90531646490ca7b94632112506c8bb9175301644ec4598fc519260df465288b72bde4fd4aea822d18aa455aaead089115a5e541bf90532ee25aec5a78b2315862c34a0d9177146e44e48b18ed52b96595492194f722ea57bc9fa88a90fce380c89f94633016229c227913b11663f14649837d194a5bd445588b7068a22bc0a794c32422575481a8363246a455c7648c54a11322acbb888ad2d765eec45697712d762d3c51b9139161a458c5618ed5227e572cb2a979506fe414c591924329ee518c1be88ab1c06506c8bb9837115a22cc4588c2122763f146498ca5116e5aec457814f1866380c70f93911eee30dcb359089045a31548ab5089914e22a422788ad116621e445b8e03068a530c9089088af7722dc18b8315115e380cbdd979eaf2b380c4559771306e22dc18388ad2ee25aec45588b71c0622bc89d979504b65dec118822b205e4da4a618317061e3cdc4318e03115a5dc4b5d8b4f146e44e4586916315863b54ae59655227e459c45388a9269a29349a294a917d65c0cc058ca5116e22bc0a78231045640bc969822d18aa3e1489d88b31f8a324c619908922ae308cb22577baf2a44ec4598fc5192622b4bb896bb169e28dc89c8b0d22c62b0c76a95cb2caa44fc8b38beb20a622ac45b8e03068a22bc0a788a7061e530c9088ca52b865dec0c996c903362c8cb81980b1fae391cbdd88a92836113c3f391772cea57bc92393f523f64584611916527224b04aaa91371db6456c89a577b916e22ac7018345115a5dc4b5d88af061e32940a7913b242222cca61979530a6096c7e28c93169e28dc89c8b0d22c62b0c76a95cb2caa44fc8b38beb114e4b4cacb9369062a0c5c79b88a9149a4d349a294a92e06602c8448c231c3e4fd4a858fe922ae0da462a977b059e50cc98c50899166570c45688a71152)) (q (ReplayFast.packedGroup 6 0x274b794d3fad0622dc7e18d3f2f7558f645487e72c7934fe8b988ab0282071c98f88b9032654d41bf967b2aa2366412d98312de64da44548369116a391c69e8d3f013a00fca618e132cce5aec0e1860712862234310888f03c207546e78f5d128622a4340895f0cf639046e58da7083a513c203879b1e7a3da26e7cdcf2436449c9ab90bf1aaa3ef47ea9323214a39641f18f6f0aee3bea6e7c8ab007e05040e3931f1b9e3ef494590bd224e43cc41e91b72b7258426e7d0731b9739141ea8efb1b96373c7618f2d1ae63a7a7e1d7bb1f8622e445b830f2e853f0e45c8fc32f765a14458868510f259aab47c8b10d0a1f2443c86b52d1d59ae45b91df29860c3ca1888b49f8722e4b4188b7263e5eecb4288b110f23f0c7fc8c3323b231548b39515061e22d2a8acf5d2a29459e45b904317d630844558141263e2b548298b23227a071c5eb8b4f1d8e424c76996c922ce5c6495e8f772c5230dcb35901119260c3c8abc8b5194a3f148ab5011860e22da6e6c6b511621a143e48dcd20224b3c80284152bc6379c8dc830f11695aee997861b22393fe635a88b10d0a1f24454865d0fce0f847fc91cd061e22d27e1d683116e477cbdd96851f864924303888d0c36188444796bb1156050498f81c701263caca438d9711621a143e4887923b23d747d997eb1f7a0c547eb902f1a823c7c77f8e89224e5dd4a819356ad770c3c45a4fc3916e4c7cbdd968511623f0c18796bb11693f0e5eb931f15aa414c591913d149a4074a3c930f22925a0c45588b70282477c6498c332d0a308445881c72f7631545a796551f863ef41878315062e4fa445a8ca52cce00fc7e296c9270a4ea49524fc3a3be5eecb4288b10d0a21e48ec8fc30d721aec7d198069f8722dc8ef8c3330625a1445897bb0d0a1f246e68fc310f25a3c39f931f15aa293480e9479261e59545eb9053164644f48a4968315865c6c64991d91842315445a8ca51f8a403c9528a3925195fae8ec8fb311621a143e488792d1e4044bf58e652eea36cc2ea855b102e2084aae5249915622dca43814127d14a3676594f6ad0b22e462a97bb2d065a14455928d116e59749248093278d4a3645b830f1f0a30cc8ef8c9317ae4c7c56a9053164644f45618ed7251a47dc966930f2292137c95d8db11b5222d4652941b2182181c30d975b25d2308cc1a91cf1171430641f8f85186622ac45b814123be324c5eb931f15aa414c591913d15863b5c94691f7259a4c3c8a484df2576530c18a831723a6599c6119835ad924a92b42c8b7061e5a129e3d3c730695a16a6197bb263e22d465284f52d0a43043109683115622dc45a8315062e385c93688a921824c7c310946511695a16ba188632d0a42b430386110c3618849418e45248e4d746f091b8a15b4c7c56a968315863b5c4319721259a4c3c5f5905316462f5c5a796552a4a42b495e94f7161a490a856d04317d62f5c98f8ad520a62c8c89e968315863b5c4319721259a4c3c8a491511f0a30ccbdd8fc5116e3154ac383071925385e98f88ab116e066c70b946511514306b4188ab116e050445a90c12d7e22a4a4393e8a1832f5c98f8ad520a62c8c89e8b4f1da65a0c45588b70282477c64988b52f763f146528c5518663e1418a831727d2599c7ec8239007e5b24849930521824a9461187c90d6a094cb3c54c598464a92a14d479169e50a29a8cb2315aa2b04bac9350a493071c0a0911d1e564922b41d6830ad25eecb1a88b5116e0c3c45c5683ad06531485688b9060e22da856c8b72f7642b445c8193116e1384b3d917329860c5418b8fd7233a3b649b28fd91c8e3e6caf9921aa15b22c46df98311169609e9f7908f25cd5316b4197bb116e215490b94c511614b2e42a8e4525960f24c1390ad0126517c454865d2919485e45c819310aa1384b3d8e8f2aa2530c18a8317233a22d490b8e231fb20f242b598272159512e3e4840f0eb53cb635a8f15239a1e4c3765683ad065eec45c8f2d2e8536be2138daf1b4e5afc27a965b110a5ed4454944b2806024cb89932f2be6425c99550ad90aa138488e92e5215a38047cd4f2d861e22daa14d4f7285244747964e1590f21f243428e149d9f22a49888a4f169e3b3a944c30711715a0e45c88b72d060c3c45a5683ad0622a452792891162308c9a68c33117222dcbdd8c55061e324c8358ca5263e2f5c59190531f0a2b5480e9479261e3f1489e9149116e506c9b992a522fa42ac98f93111172414c5918ad5062a0c5c8a7948715825d647968a392ef142ae8559156a8372c8cbb08b0d24855a0e45c88b72d064c7c8715683861e22d2727d1c11c9d424e5a79655161a424a84dd37322fa414c8ab92a524d253dcb8b909b169d4a269a688b91b7e600c45b4fcd90aa21e4270868529863f32ac6cc332b1a30dca10928922da3b6c89a915b2d06608c652534d916e0c1c45c5615a63e438aa11d0432a2549063e486b90cf25a3a803cf15200e49041ec9422a60b177c6cb8141038e4474795932f033606642eb9801237641d47bc96f511524c14b0a572195aa525ca3c91f714725c8452752a5a6e64a92931c8b3060e22e2ac3d5872a26498abddd7bb116d586e6198f852c355eee45983071171380e0aa8153229d3cb6a3c8ad511562b04835971b2c2d4c7e98f88b8af4b024ca2f97a511515a5e43196ac9d97) (q (ReplayFast.packedGroup 6 0x55cc7d18f7722ae450c61b96912c51459e931972311620c1c92088b310f236fc90b8c3318aa459c7fc5241ae4622c4459868510f259aa931c30f11694a26b9188b10f9222ac944926323b21a1442a9241206e1cfc727524191621f248ec88790d0a2154a529241206e393a944c30f1169485e7e19723242e22c2b91d723251222da9a8c8ab20d622a4527931126a15c8eb9188b3116e4aacba152178fbe1ad43e487390f815c8eb9188b32aa222dab91d723117142e643190b8ae474c7cb9188b7242e54d46cc8141038e096c884837f032645ccb7996831a7a02740e181e103aa22dc7f681a920ea4eec96e8e66a42f096c8849723116e530c0c9837f26d2554445584e110aa525433d885509c24da445b91732de6485c723809d02aa369c7cd95f31c15442645a88b725570c3c45c56fda62a0df412d8d472dfa588c95591090e3a53a271bca4f28f22b5471b97ed264e585a7b8cad52e363dc4be19788ae4722dcb91931f1f8643042c38651116e379cae4920115863b5c8298b2315aa13d48818dc7306252c498f85870ca257249008ac31dae22e412d905316462b5417c8b0d1cf26144bb09243292e51e48fb8a39149e2b9c5748d471a9a532c8c290490a6e3c6c9159182a963218cb908b0d259a4c3ca5858319b8e3f0c86085870ca222dc6f395c9240222e45eb98312a4a57ac5f596c9290e5214b795831916e60c46e3931122063f1498f8fc3218222dc6f38ad520a62c8c89e8f8518662f5c62a8ca5212a32948818fc521824c7c7ae8d491f86161c32888b71bce572445c8ad520a62c8c89e8f8518662f5c62a9473309258d461186b51ea228e48ef94971d26324c98792052292426a84aca4f28f24074987914926e6410c35a909528922fac88a8c93161a561c8ab9243257a4fd4adb97171ee2308c51c963b2a295c8ec1888b4ac8746ccb2157b990c61ad46a484f50b0e1944b7a97db202e6004918868f0bc2176c72291cd1f7220e4bdc5449916e521c45c944903363f5aa24c8b7290e22e4a4294489b8f440c860931f1eba35247e185870ca222dc6f395c9115251cc6ad9635277148165869242a77322a435a886330c61f9c1f08f1527721c6ab1ad6352b4648147d9887f1b8e5c8ac24d4730b0e4cb47d98dc72a52147ca3d984910ba39da881c8b7222a22ca860c8b7218222dc881978b1949440e6f388b7028222e48498bd72206071c8748ec72d9257ac98f92a51926608c7e28ad520a62c8c89e8b4f1da64dcc7c28c3318aa410cac392bd17d6521c9f450c1b06222d2874c8b730624c7c56a910315862934b8d88a91172424cc118b4f20a62c8c7e18bd718aa329487495eb29ee1ad47a890c114723b2a874cca5254a324c8818ac330463f145eb931f15aa414c591913d169e3b4c6f388b71172424c9b98f85186631548219587212a455c9fa90e92d233f0c45486b51ea228e498f946515aa2934b8d865d169e414c5918bd70f923d0c8d997a51bb650a4b4891bb161a5e248bb52a5916e0c1c45c5103b0463f1498f8bd715aa414c591913d169e3b4c45b88b921263e146198c552206445445b5103992636fc61191030126438c5279429254a0c3c6525103a1c622a2849d31f15aa424ac11c8b9116e0c1c4594de7a63e22ac45b8fc318aa22e46f398230c6a144488188a9149e4c44a8b88ab20d62b545608ed723ee2c8cbac8a392d1a585c829912b2b6e4b349878e51116e2f5c89e91491f0a30cc7e2978b194a531488a88b6a98b324c6df94c4aa2f0c3c45a582397ae4c7c56a9053164644f45608ed7115641ac8fb92cd261e45246f3975914725a34b0b8e5126e63e146198fc318aa2d3ca7b95eb3046379c7e2931f15aa2b0476b88ab20d647dc966930f2eb228e4b468b232c2e39445eb9053169e53dcaf5913d22924dcc7c28c331f863154586951722ee5a44a11915927ea50ec7368eb117ae2d3c98f8ad515823b5c455906b23ee4b349878de72eb228e4b468b232c2e394482994f72bd62c34a8b91772d22508c9fa913d22924dcc8ac8c55287639b47e28f852b1a58547674eb1992636fc9e68c2322da3ac4bb88f52b04722d4653982319262c34a8b91772d22508c8ac93f522be50ecaaa916922da3d4c89a8db92566508461b8eb11f9a308abb8cc372ee244d26f3c8b7222a22cab41cf8d013a5bca7e1cfc32d0622ac6f397bb116222dcb8494ab1f195eeeb4197bb1bce22ac45b923f1f85392e9738e4b1eba0c54b335739abf65ce2a60cf5d2982489291fc8b92a6a22a43f18e8f116a48fc0c9814122e65bcc18a83171c8e08e4b3393231eba0f8c973842b1fcd379eb4188ab1f86379cb4b8db11b5a22dc0a0931f1172064ca9a88a90fce218caf18f8d1c26250c31095af27015a5e45a9831116d578e04c809d2de534fe0c9837f2aa2096c9b494c321e5379e6f397bb2d0622ac7e188b71a7e578cb4b4de7916a22dc18788b8abc722c43e4887923a210543cd87ab2bc622e46f38df12a6a3da2b4bc8b7115622e4a9a88a92d2e22ac45b88b92a6a22a41bf88b10d0a1f2443c91d9263e477cb5d888d0c2218844478f5d1d7a530c18a83171fae496caa18ef100fe3c7c9dd92292bc639947df83db1df53af67d988b10f9222ac0a081c71c8e00fc11c94c3259239949918ebd1c8a0f8c7de95931e055aee45b8f8d0132) (ReplayFast.packedGroup 6 0x3f5c0368e8d2f7e3bb2c2dc42b25cd3f4645c91cb07c63f9c7e887730ee246dcc2d4e71adf622e4b919803116e39c47d681932c0656f4aa0825b2c0a0dfcb3d91732986472c92f96f306d23564c1c981d0dbe39eac1cc25b032622dc11281c730724b740e18249309a38ba878c8b92e46600c45b8fad2c065e648788fd69f5b4c7cb9196fb300640c445a88b72c06089445c86551ab613d47d6931f2062438c45a4fad9156071c0238fad1fc60c5418b96271c06589434a9862ab7b58144595603916a22dc98f96fb2062195423488b92e460f843f388632c0a22ccb0195bd116a580c98f886320620f846d196fb1e3a1f9c45c865508d2600c28886351ce2501445a942d2c0550167fe94050d7e554c6ea967b2a323bbaadec8ab038e011ca9a8fe31fa256f4b565603a63e218cb7d90312c060f8432a972330060b846ad8fed28ca438c27a936711561574b2381c7008e541c8245031a06222e418788b6a1e301549f55031adf65c8c45c88a92062600ca9390f11156144445a88b70ca213d445c952710c635bc9f58fd6a1e322dca438fd6a06322d4b7d90311eba58144595031a63e22a445b88b92df640c48789551285a22ca878c7df116a218cb2e96e52d7a13d487895532ea6109caa68daaa06322a445c88b7263e22d4c0197232df6549cb0288b3285a40c4328862123e60f8c9f58fd6a0635c8cb7d9803117222a4a9388b7263e22d43289031116a4c7c27a96fb0ca2161cb9198032c0a22cc45488b710c6071c02383450282572490094cd1fc635f47fb972b224e22d427a86510b0e22e4a938863012639343fb86952b8660cc9238d791dfa43f48a78f0127c218047e5572baea65cac89086b50f6e37648dc8f650bbe4732b95d31f116a218c27a96fb0ca23fdcb91980305c2071c4548093008e541c45b85872c0a22cc45c952704b6530c7eb97b92b865cacb5c5031915640c41f193eb1fad50b645c98032a4e096c98f88b510c6024cb7d9723032654d41bf94c326d2472c45584f52de60f8c288942d1ab2402479d907d26b2182c9928deb24ed581645c8307116d600e45c88b7061e22d443188b5263e5bec45b98031172581445595352e460d140238141038e41e489388b120323be4454865508d221e48d9956d303258f4ad786150c0247bc6ea859eac0b22dc45c830f2c0a22c46df88b4a03322ccb02c8b9060e22dac01d8032c0a22ac45890192659600e45b98031171406698f96fb0b0e4064a8a532d917222dc18388b2ac0b22dcb0288b911624cb4b0288b91d4e0c3cba14ea791720c3c458960510f222e498f96fb0ca2161cb9188b509ea3a9c303862128aa0894abb82f91f5a530c18b8fd72506363c778807d2dea416414d8f352c494cb6996830f11694cb6454932d10f222e498f96fb0ca2161cb918fed09ea3d748dd82252a223eb4a61947b1c8219f4a188ee50a2254f48314ee5868a011c0e3931f26ae3f8c8938ef91dc951564a188b110f219444319515250644343a094551baa59a4722868f25e638843c987971ead3a9e98f88b501265c8c02381c72df63a9cb918345008e5bec98f85110c024d5c89388792a2a44346ea93fc9d4f3d7427a86510b0e46cca8a8ea72782366c3a0945524023aac83b8fe30fa24312b02c8b9060e22cab7dd6fb116d5efebdf80deaa4f066ca424dd387c2197445a84f50d2a46ec2ae98331ba6549a701ce032c095bee35a96fb2e4622ac0a081c71afa0d14023971311620b8445c825b062a0c5c9f4966727d60d846b197a32ea237fab7dd71311625becb919551116622e40c98e7122e659eca618315062e5a0c9b28e7b1fb23e6c36f92e4adf75c4cb7d92cb060e22e2b02d605229d4b2e45c92cb11720c3c45988551926308c45888b929860c5418b90731fb236bc7c2931f294a5c8c82a9053164641ac5a788b918aa2b546198ee315825d6476b8a39287e3a4cb46930f1b1a585cb2a94f728c645f48ab92692e2e45d48719350a5970c3c45a4dafa94a5c8c6d796bf259622a48178d812c093b8e98f84f5044a071c0a093051f5a3b8c7958e4511520f5479d56fbadf6324c45990432e2622e462a830f17d6414c5918c23116222e45a7931f15aa22d4ba190e3186622a45278f850126396ca3c901d28523c646c6965522a2387c8be93f522ad5bee18388b8ae2722e4b8996fb1172498c6df96f911695bee4558f8d013202747eb5713a4c622cc342887911725c8c98f971324c622e46df96f911695c4e4558047068a05049ab93d5224e5c4c112830f116a3eb427a94c3062a0c5c9f48ef928625becb339577206a4cbc77288a8ae2722ac0a0972311661a1443c931f2e2622a432e83e10fce530c18a8317061e4fa4b3388b504624cbc7d694312fee46eca9d571391560d140a0804727aa4d5c0e38d7d2e263b1c0f3819903360c541878f011d5e5cc40958d91203d498e18388b89dc755dc7715723916e5c8c93188b323b24c7c8b388b12a2a22d418788b8a4c70c1c45c5167917222dcb9188b122ce498c0c98fc30d6a5e9488e88ab1b7e0c3c45a5167860e22da931c8b9116e5c8c45887c91f86498c1838dbf22ce4924454921728be3d0a90bd31f15aa5c8c4589263060e36fc5618c5517ae485c61088b322ce492452692892482324c5a79053164644f4769909326e630cc98294291fa6)))) (q (q (ReplayFast.packedGroup 6 0x5bc481888af2bd222cc7ae95512d5e44a4b8089431fe15c068189129211e5bc445788b32e0242027f8c8b323b23ecc43c86850f9202041bf886323663904723923307be3fc4ae091d12642503cbc055c1aa7646dc78a8e4505f21a3c87593b304de3f5ab78c30f11695546847808106fe40c4457979904b66164aa896f111661a1443c8f5d23663f5c7238e652b823904bbe82b12895554618788b4a11f1ad4458825b06fe44a4818908f2aa25c6488a908f11663f1481888af192644a4b57837f1162096caa8985918aa5e6461193112bd22d3481f8943161a530c18a83172f523f5c9e88ca51c8e00fcaba8ac3230e5cd281fd031115e57a4847904317d622cc7e28f5d192644a4b57837f1162096caa8985918aa3e146118c3326222b545a69081207e116c9e08a4f147246fc34a9479203a4ddc9cc8b0d0f3a572c6a891511eae595499e917d0e3a4fd48af943b279a45b476d913522b655549e98ca52c364c549c8962320895c66bcc94871fad461e56a8e791f0a30cca2e86371472461ca4b968d2b965954baa917d22be45948b68edb226a456caaa943b27ea387cb8c8d5125b203a4527557591661384a2b9575265e3b647f45551915e22ac31a90a1265e1644aa88fe91166367c27091c12e65423e18788b4ad5f5abc18388b2ad5f5abc84788b10e721a14a8787630ece02041bf877f0f9248a478f91d9206222bc7ae92e7296e51d47d98e4705f23c948bc91172aae0a9ab57c30f1169411656a8b4d225a485456154b7a96e4b9a847d08f206222bcaf4904530b25e64b5793ef290e3f5a9f7cf5d2cb64f046a48e61296e1ad43ef869927de3d5c7e086cf1fde44549d19826a11f44544595045861e22d29d1d3a307b214d42a286990fbe1ad428e851f27de4114a3a908f21964732c13c6b50fbe1a647ab871f10c652dc73088b31eba609c9f791cd294e52fc26f86d50d9e4a1c4389494a19746dc86552e79eba4b9ab57d031115e22ac28891290c6a161c8505161a2c25aba894d0310ca222bab57d1652d5e44a2999ce8f116d39864478e60acd750ec8b29129aaaa45b48945511b036093c125829aa253456c89a8edaa71722e4040837f27760a047f44db59b6a28e2a68c8af2bf240fa822d4b7238241127fec8a90caa3ff2818d031116e53449c588b1225222e4a8888b310f21a14b355129916e44a40a090310142534411a92dd271622c417788b904d25444a5c88b305b24ccc16688790d0a5a0499483151fae40bcbae807d1a82359c0f38f1f2a3e522c7e78ff50e720aec9dd5681a06222dca6888b92d024e2c894951111664764458868510f2028411a826929724ccc16c8141263e071c79592dd05de5bbc27a88a91f1a3d746a4947308d23ecca61925b207644a481894d1116e4e2c45c9511014208d413494b9059a0b64b40814125ba071c17796ef263e0dfc0c991972cfe070c70a8d5f03523654853503b9ab659e481d835528f6399471d92c92ad23cd4722966107aa5a549174f8da25240c4a6888b7271622c445c95111166028411a826929724cccb408141263e071c79596ef09ea3e3488e92d52d7e4c14a6193e906c6391c01f930307c650d46df87a90f3e1ebc7329679261a361481d96d09b7f534481888b7271622c489488b92a225bbcb408dbf116609a40a0931f0142071c79582ef09ea08d4ac1968f218e3ef46ba91fd29ca4f52a1ad031116e534445c9681271644a4a8888b323b222c434288792dde36fc0a0931f0142071c79594351d7944a645594d1206222dc9c588b12dde22e41838dbeaddf22d4b7788b8a9a3534489488b8a9a35344454905f280e22dc81888b3107e137c17995271162530c8e954d191725344818905f263e501c45b8e4b028202840e38f2b10c60f8427a855d1c1237e4ba188b3117222dca03931f1c96050481880a1038e3cac82f886307c25194b3284f50aba15c42b78e091bf21f9c69f86b51e5e3c5c91888230e3e21fc4418d6b21e55d0e45894c323a5417e82f91291171417e98f940710c613d445b8e4b028240c405081c71e5622cc82f9743117209a4b7482f321c654d435a9527116236fc43c86850f923734a3b858730023c54803904d1f7a4d5c9ea91271fee3be47224dcda63e22ccb7490e3280e22dc725903105e6549c4588dbf117254d40a080a1038e3cac8ec9515223a4cbc6e694ef2a5d60062ef9801264246e4b7a9698aa4f22e481880a12a4e5f9411e96f2add322ccb7488b7116221e47fc88b8accb4cbc30a9664add34c7c45483e1280e519443188b71c96050481880a1038e3cac3f386b51e5e4a4cb3b91cd2dd21a3c92384232b92376c7c691b8a1c722dc8188eb91171417e45b830f1171501e45a88b7061e22e2b74c8a907c21f9cb7494069c9722dc45588b91c96417c455931f1c96438c454903105e622dc45c80a12a4e5f9418b9194a0bf22c41838dbe9c9722e445b830f1169385645895fb116621e47ae965b08d21ce43e48e151c963ecc8f79679246640ec82f8f08a06322dc818830f117140c645c88b72062600cb7d9723116a580caa095bd1eba3eb40c998531f5a22d4b7d931f2e46600c81888b72b7a195423485112bc243c473887e31fa1614e45598532a6a0504746967b23960da4c1c4e8daa8222dc17081c7008e3a343f18e4727d60f8cc2d8fe69d1b) (q (ReplayFast.packedGroup 6 0x57a456a92150b0e462c96698512caa2fac82994f11fda4c44b298a391646534471b94f72e0642e47c2913d2a4630cc87f8a4f10c61ad482184f504b62b0c6a48fc52f720c3c6528df7208640c445795e929e2477c7f68beb21723e146199215158622ac8298b23169a3ae488a8bd719264af4a898b0d27ea3dc48b091772bee30da6fbcc551bee2b9c5748d471a9a15f42bb8f1b277a52d443f88832e0d57deafb95a6a9a3218c457865129a2568ca7d56fd9a8e5bf26fbca3917d637dc8bd95ef2c5a5922a78c30f11695bf635a8d4d2dfa0beca7850b9916e40c445791df217238a418388b29c5319442c384f51c525b94b5e8e612cba35247ae965b25ce5dd47d991ef278248ccbda86910ed23a7285cd0b9116d45ee51c8b0d22f542e618788b4ac935924c0651df916e40c44578587060e40c445795e923be22a485c98192bf65104836837f2ade40c445788b323be22a485c981928823d7483691d91f660dfc43c86851a921f2432a846928ae22ac11a82ef22f209a4a61831524b651f490994b905b246a444787a30f5a543c8c68ded24e643cc85085210a3e47bc96e96791c760d54b30556fa98655bc459868510f250c492d88af115211a47ae91d91f6655fc4478d490f921954b9e879b0e7e39948f792331fca0f6c8508f79258e409c77d93bb1c8a43cc7df9470ae7b22cc34288792862496c45788a908d23d748ec8fb32afe223c6a487c90caa543c8c68ded2e7a4484964851f246642848db90f2a59322a49648e411c76391479a92a907aa0a6c3c78f791d424232abfd57f2a515986b3092a8a35322cc43c868524b622bc7ae91d91f6635243e484690caa55fc8d490e122323994add93a70f8616643f49370a0db57ec12d9031115e22cc8ef88a921726064a208f5d06fe21e434287c90caa11a4a2b88ab061e530c18a831720da5c3c4478e47221a5cb431988b310f21a1492d8f5d1a921f24234910d2e7a44843ee8f6f118a43cc3ad82b11ae238cc9da572dae7a3ecc85091210a42147c8f78e3b1e6a4aa4b9682b120ea510cb9b84152e6259e2723c25b06fe1e6c7328e471fca46ac7bc8f7b05024eeab87c8af08d255fca948e651f664436886970f289557eec0c88b30d0a40c44578d492bd2477c454865508d242e4afd8739295e22d4ae394c11eba596c9739739223247bc1ed90a11df618cc81c94812a1d60661839031115e57a48ef88a90caa11a4a2b88b121722d344598c9306fe096cc0c91ed061e329418a831720da315456a8a4d203a51e44588b0d2b96595489f8fc51d1630cc7c28c2315865c6c45588a908d2195435a87e707c258f4c0d951110c65e04b2582b128b653d4a318edf22fa14848af916522da3b6c89a915b2aaa50ec9fa957317ae0d149ff51ed861e22d2c0cd031115e57a48ef9819116543ce2cd859921e5520618b831511521f8c81888af0caa11a4a2b88ab0f6208d490994811c9210ac7eb91ed2e7e3f9aa40c2d3206222bc32a91ef1c8252048508e4720ba51747755819915e22a432a84690d6a6064215830f116a218c97386990a3e54aa85cc30723be22a43f386b5206222bc23495e92172164418795db116a57e47fe50b99166477c4549031115e57a41f098190fce1ad4234865529860c3c45a90b92cee218c78b91e3297637f48f794691bba3754a6a8e88a3bf40c4457858723be6164b579031115e423c28888ab290e147428f88b32f323994c2391d923de510434a8e3aaf3322c48479031115e14444559859290e5e647eb5847b08e096c9c55859860e61628c5d4792316293ac2cd031115e423c28e851f2d5e22ccc2c8e650d0a21e46c4924d236647bc8ec944b04b60ac49d9524d861e22d2c2cd031115e22cc6a486b5211e5abc98895e9169a22c46119859249a250c44785ff1aa2218ca4b97552bf2375ca045755a49a40c44578b4d2bd24c44b57908f1162308cc2c888f0bfe354443188b31f8a2b545868e7918aa3e1412d8d4919261ad42888ac301020dfc6198a4f28f25c6cae596552eaa45f48af968d14723a3cb64945b26d22ba4a618535236a4a52747cf85186640c445795e915aa2c3473c8b4d2b965d548be915f2caa387c9fa943b279a45b476d913522b655547478ca4a92f218c4598fc515aa2c3473c8c551f0a352464986b50a222b0c0408c33237e47bca4b91bf23de218c6a486b506fe1f3c91c840b1f823a248908de51fde53cc94a8f350a8a0f64b1254979472525cae596552eaa45f48af968d0fce3e1c1f092932812513c3e28f4f2a761b3c84e8e8327e1354618788b4a49b40c445795e915aa5abc458908f0a3a49345868e7930b23154bcc8c23192622cc8218beb0a222b0c4559311169a35447e288631d1e329418a83171fae4f4401f918720f6116c23493c10f3a28e45278ecd27323844a4b8edd22a23cbcb2a92b707c64b645eb4d51861e22d2b46d68d04b6293c6a88e1f27ea50ec9e6916d1db644d48ad955527a63294b0d93912d523ccc896524d961a5abc458985918aa324c7c28c3318462fac82186b5206222bc92693a114724e648a8917d22be2d3498895e9211e14445618ad51d26293c76e96551d9a096c459851d06fe354470f93f528764ccc7e291bf279a4f0483798652762460c9c4912d2722586c9e9915b204244d476d5333a66622d2847c307211e) (ReplayFast.packedGroup 4 0x8f4ba98e491fad363662a90b918663e148218beb206222bcaf491df242a2b0c76b8b4d29e2218cb908d8d22a2096c6a489432f723a6c611917d22be2b5496698512caa3f1470f830f27ea3294b354e9b8f92545434288791d36103c3a0875b1ef23624b864d499a9240c445791df29e2161caf4918b1152534c234907b0c721944a398d5b2c6a3fb412d82ef046a4c2c04d809f1fad58d6b1a93b89a930c1c459518ba3160c1c459518ba06222bcaf491df0b0e462c8298b23169a3524a7b8b0d2485352681888af29e257a47ae8d491fda5f8c8ef84f504b619442c386b510c63a048c48a4f08d2356ca3987e707c258d478a871b0d1e520c72296950945462681888af2bd2477c85c94f11fda5f8c7408c331f0a48545618ed7169a161c8c58d8d15aa4b34c28965528c646247ae9643184645f4821965326224f2c6528fc518aa0be451c825b20a62c8cb1593f5301a50ecb148e6d22ca45b476d913522b65554649836d277e460ab15ca392e2e58ac8ba4e8190c63d7427a86511f625f6c38287030d2a3a048f793c11bb241ba8c1c25b23064e249ba53cb9a920be427a825b0ca2161c1be821127960a6c7bc91b927ba527c2ed8829104e2074441977521d6491c35a83d92d9e15742bc8fb89fdb3fb488a88b29fdb40c45a691df115e))) (q (ReplayFast.packedGroup 3 0x218c85c96f51f625f6c80b868f0e0a1c0c34a92470aba5d4c2bc8dd924d61f143df50b9a06222bcaf494f110c61ad476b97e318aa42e417c91df242a22aca438fc51eba35244a1825b1b32161c74d8c23161a530c1878fd71c925934ba98f35237e374c3cd8a4f2d9e36d485c8c331f0a40c45a691df115e57a456a8e7930a259548298b23227a451ca31917d22be410c9889215158622ac7b8917722ea5c5c9fa943b279a45b476d913522b655549e98ca52c365bf4ab14ed7a06222bca7895e923be48545618ed720a62c8c5a688632e423634aac94f69b1b363481888af2bd253c47ae8d4904b60b4c3d691e7237e) (q (ReplayFast.packedGroup 2 0x22dc6e983071165374e6e99031115e57a445891d92a2a51026e9cdd3206222bcaf491df29e24854c314dd3860e22cac31c8a90b0e1ad443198630fee0c3c6e95215860e40c490a88ab19263b5ca4397e32d9252147eb57e399263b5cbf19031115e53c4af48f5d1a92223c446894323be13d432885870d6a) (ReplayFast.packedGroup 0 0x45c88ad2f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000004000008008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
