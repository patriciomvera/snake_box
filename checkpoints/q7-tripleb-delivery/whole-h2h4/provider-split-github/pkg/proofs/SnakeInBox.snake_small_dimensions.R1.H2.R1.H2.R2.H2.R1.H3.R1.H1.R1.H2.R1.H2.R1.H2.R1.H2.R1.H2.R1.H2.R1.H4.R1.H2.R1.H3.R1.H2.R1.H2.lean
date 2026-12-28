import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf7de825a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2b3)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13466127c)) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x110619430)) (leaf 0x1622bc48831)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15b6af292)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1035ff3fc)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xba1542681d) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x146685286)) (leaf 0x1a233c6388f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1398c2)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x1508f0)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(start h 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 37 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 48 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 42 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xfe5f525e)) (leaf 0x15229c52889)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13be704de)) (leaf 0x1d633c658c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x117e2826c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1656c3584)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x109e0c416)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15069928c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12a64d276)) (leaf 0x1a631461883)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1816fb2a8)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 22 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 39 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 29 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 51 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 25 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 45 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 34 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 59 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xfb5ef3dc)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13866927e)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x114621440)) (leaf 0x1762d459893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x14b8e6)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x106605262)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x10615f) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1458da)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x125e44274)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x17a6ed2a4)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744d895) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 38 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 28 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 24 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 33 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x130830)) (leaf 0x1d22e454889)) (.fork (leaf 0xc21742d81d) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x141e7c284)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x13224444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11c63126e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14e8ec)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10d613266)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1a432825) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1488e0)) (leaf 0x1aa34c62895)) (.fork (leaf 0x14224446889) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13d8ca)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1568fc)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 41 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 26 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12e82c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2bb)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13f84e)) (leaf 0x1b234464889)) (.fork (leaf 0x1021e43a839) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x111e1c436)) (leaf 0x1822c456891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15e6b5294)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1318b2)) (leaf 0x1762bc5588b)) (.fork (leaf 0xbe16c2781f) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14968b288)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12363f272)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x176ee62a2)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(start h 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 27 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 49 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 43 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 32 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 56 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xff5f73ec)) (leaf 0x1722a452889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13ee76282)) (leaf 0x19a3144684d)) (.fork (leaf 0x14622c41803) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1378be)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d61bc3584b) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x168eca29a)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22644a889) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1338b6)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x15369f28e)) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12ce52278)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21d439855) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x184f022aa)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 40 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 52 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 60 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0xfcdf225c)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x1b21642a819) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13ae6e280)) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x115623444)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xd219c32849) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1626bd578)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x108e0a264)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xd619c32863) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14d693524)) (leaf 0x1a233c66851)) (.fork (leaf 0x15e27c4888f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13b8c6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17def42a6)) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2844e895) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 39 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 50 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 25 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 44 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1025fd3f8)) (leaf 0x15e2b45582b)) (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x143856)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x19226444809) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x11ee36270)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda1942682d) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x14f8ee)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x10e615428)) (leaf 0x1622bc56891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x149862)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a228448889) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13165b27a)) (leaf 0x1ca33462845)) (.fork (leaf 0x10c175) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1578fe)) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 31 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 26 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 36 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf8dea25a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe615429843) (leaf 0x2b7)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x134e6227c)) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43b869) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x110e1a432)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14a8e4)) (leaf 0x1b235c63897)) (.fork (leaf 0x16a2744a893) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x103e003fe)) (leaf 0x1762bc558a3)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1448d8)) (leaf 0x1a233c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12263d272)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x173ee02a0)) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(start h 3 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 27 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 32 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 55 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xfedf63ea)) (leaf 0x1722a453889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1418d2)) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x118e2a26c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1d61bc35863) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x165ec4586)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1422644a889) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10a60d418)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe619431823) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x14785e)) (leaf 0x1ae35469853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13c8c8)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x15587a)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 22 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 29 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 51 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 25 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xfbdf03de)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xc21642a849) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x140850)) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x114e22442)) (leaf 0x1722d4598a5)) (.fork (leaf 0xe21a433865) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x161ebc296)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2644b893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x107607262)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1021842f859) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14ce9228a)) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x126e46274)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021c437851) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x153876)) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d88d) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 50 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 44 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 33 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x101dfc260)) (leaf 0x15e2b45588b)) (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x142e7e284)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19224444809) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1388c0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x16ced229c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x10de14266)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea19422825) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1576a7290)) (leaf 0x1b235462895)) (.fork (leaf 0x1a224446889) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13065927a)) (leaf 0x1ca354668c5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0x188f0a2ac)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 41 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 26 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 47 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 36 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 61 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xfadee25c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2bf)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x137e6827e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x113e2026a)) (leaf 0x1622b448831)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15eeb6294)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x105e04262)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xfe17c2781f) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x149e8c288)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13a8c4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde19c2782f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x152874)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 21 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(start h 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 38 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 28 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 49 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 24 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 43 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xffdf83ee)) (leaf 0x1722c454889)) (.fork (leaf 0xc21742d855) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x142854)) (leaf 0x1da3344684d)) (.fork (leaf 0x14624c41803) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x11b62f26e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1696cb594)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22844c889) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x10ce12266)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1c61cc33863) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1546a128e)) (leaf 0x1b635c69893)) (.fork (leaf 0x14224447889) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12de54278)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1d439855) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x185703604)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d897) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 30 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 52 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(inc h 26 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 46 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 60 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12f82e)) (leaf 0x16a2b452825)) (.fork (leaf 0x1b616c2981b) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13b66f4dc)) (leaf 0x1d636c668cb)) (.fork (leaf 0x102a03) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1368bc)) (leaf 0x1722d452895)) (.fork (leaf 0x1d21a433865) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14c8e8)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13225c4a889) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10960b414)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xce19431843) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1468dc)) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4888f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12964b276)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x154878)) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744681d) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 39 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 25 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x102dfe3fa)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x145e84286)) (leaf 0x1de344678cb)) (.fork (leaf 0x11e23445883) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11fe38270)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1706d929e)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1348b8)) (leaf 0x1622bc56831)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15a6ad292)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x133e6027c)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18c7112ae)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 31 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 54 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 48 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 37 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 62 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xf85e925a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2b5)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1346614c0)) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110e1a268)) (leaf 0x1822c4568a9)) (.fork (leaf 0xde1a433847) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14a864)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x103e00260)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x144858)) (leaf 0x1de3446788f)) (.fork (leaf 0x13a2444688b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x121e3c272)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1736df2a0)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(start h 2 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 37 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 27 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xfedf625e)) (leaf 0x1622a453889)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x141852)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11862926c)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x165ec4298)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b22644b889) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10a60d264)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xe619431843) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x150e9a28c)) (leaf 0x1ae35469893)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13c848)) (leaf 0x1c631461883)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x181efc2a8)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 29 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 51 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 25 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 45 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 59 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xfbdf025c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1386694d0)) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x114e2226a)) (leaf 0x1762d459833)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1616bb296)) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744a815) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x106e06262)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14c69128a)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19a2744680d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x126645274)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021c437869) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17aeee2a4)) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2744d895) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 28 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 44 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 33 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 57 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1308b0)) (leaf 0x1762bc568ab)) (.fork (leaf 0xba16c2a84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14267d284)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15224444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x138840)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x16c6d129c)) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2744d893) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x10d613424)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ca1d434865) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x156ea6290)) (leaf 0x1ba3646a895)) (.fork (leaf 0x16224446889) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12fe5827a)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1887092ac)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 41 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 53 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 26 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 47 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 61 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12e8ac)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2bd)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13766727e)) (leaf 0x1d234464889)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1358ba)) (leaf 0x1e22c456891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15e6b5568)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744c895) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x105603262)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x14968b514)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a844)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1776e72a2)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(start h 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 38 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 49 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 43 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 56 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xffdf825e)) (leaf 0x1d22a452889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13f677282)) (leaf 0x1ba3344684d)) (.fork (leaf 0x18622c41803) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11ae2e26e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1696cb29a)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722844c889) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x10c611266)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x153ea028e)) (leaf 0x1b635c698c3)) (.fork (leaf 0x12223c46889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d653278)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1d439865) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1857032aa)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 22 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 40 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 30 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 52 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 26 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 46 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 35 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 60 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0xfcdf23e2)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13b66f280)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x13683c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd219c32829) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14c868)) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10960b264)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xe619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14685c)) (leaf 0x1a233c64851)) (.fork (leaf 0x19e27c4888f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x128e4a276)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e6f52a6)) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 21 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 39 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 25 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x102dfe260)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x145683286)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444809) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11f637270)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac678cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x16fed829e)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x134838)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1498e2)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13e84c)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x18bf102ae)) (leaf 0x1de33c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 42 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 31 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 54 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 62 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf95eb25a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe615429813) (leaf 0x2b9)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x134e624c2)) (leaf 0x1d232462889)) (.fork (leaf 0x1021e43a869) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11161b434)) (leaf 0x1622b454831)) (.fork (leaf 0xde19c31847) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15deb4294)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x131832)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x148e8a288)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122e3e272)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1518f2)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(start h 4 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 37 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 27 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 49 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 43 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xff5f725e)) (leaf 0x1622a452889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e675282)) (leaf 0x1a23346288d)) (.fork (leaf 0x12622c41803) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x13783e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1d61ec3786b) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x14d86a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1722644a889) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10ae0e41a)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xe61ac33863) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x1478de)) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e27c4780f) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12c651278)) (leaf 0x19a324628c3)) (.fork (leaf 0xf21d439865) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1558fa)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 40 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 35 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xfc5f13e0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1b21642a849) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1408d0)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f61ec3985b) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11562326a)) (leaf 0x16a2cc52895)) (.fork (leaf 0xf21a433865) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1626bd296)) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x132834)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1021842f851) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14d69328a)) (leaf 0x1a233c66891)) (.fork (leaf 0x19e2444788b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13b846)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xea1cc29833) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1538f6)) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2844e895) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 21 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 50 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 44 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1025fd260)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x142e7e4fa)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x15226444809) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x11e635270)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x14f86e)) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4e89b) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x10de14426)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x157ea8290)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16228448889) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x130e5a27a)) (leaf 0x1aa33462845)) (.fork (leaf 0x102175) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15787e)) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 41 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 31 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 26 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 47 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xfb5ef25c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x63e)) (leaf 0x2023fc7d8f7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x137e684ce)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11462126a)) (leaf 0x1762d4598a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x15eeb656a)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x105e04406)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x149e8c516)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x125643274)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x1528f4)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 21 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(finish h)⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 38 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 49 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 43 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 33 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1005f93f0)) (leaf 0x1d22c454889)) (.fork (leaf 0xc21742d84d) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1428d4)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x18628c41803) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11be3026e)) (leaf 0x1722d454839)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x14e86c)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x10ce12422)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xea1a432845) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x148860)) (leaf 0x1b635c69853)) (.fork (leaf 0x1a224447889) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13d84a)) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1cc32855) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15687c)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 30 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 26 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12f8ae)) (leaf 0x1ca2d452825)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13be70280)) (leaf 0x1d63346588b)) (.fork (leaf 0x1021f43a83d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11762726c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1d21a433849) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1656c3298)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x109e0c264)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xce19431823) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x14fe9828c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x129e4c276)) (leaf 0x2023045c8b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1548f8)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 39 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 25 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 45 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1035ff260)) (leaf 0x1762b45588b)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x145e84506)) (leaf 0x1a233c6588f)) (.fork (leaf 0x13623445883) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x139842)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21bc3382f) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x150870)) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62744d893) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x110619268)) (leaf 0x1622bc54831)) (.fork (leaf 0xde1a433863) (leaf 0xbe16c2784b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15aeae292)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x133e604be)) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1cc33837) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x18ff1862e)) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e899) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 42 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 27 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 48 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 37 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 63 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a25dccbb51682088c1db85ad07c12ede28784e90a612ed62d183c507c12ece30d83510be611625d8c1db03aa2baa5d7caf1174613ec2a74a4b8c4e09e413e8a4b05322bba5d6c61d01ca0b1459d4bab81ca0a225d4c48309122e5a5d3c17f0cee05e25d2c11f0c392e8e2ab855515e12e861338b9f85fe0b625cbc58f172d2e7611c8221173708241058aea97332e1c2be8b978b262bc25cac62105fe2e4e03a81509723188431482d9147a05425c7c0c101862bba5c6c60105c12e2e2b0856315d92e26310815b0cce055a5c3c6230af22b742be4b8585fe18825c1c207040a2baa5c0c9ff141d2cfe59f88c896ff2cfc4634b7d967e23125bdcb3f11852bfe57f87f896f32bfc3fb4b7795fe1fd25bacaff0fe52dce57f87f0963f2c7c3f54b71963e1fa25b7cb1f0fcd2db658f87e496d72c7c3f14b1196221f325b4cb110f952d9e58887c896cb2c443e34b6396221f125b0cb350f792d7e58e876696bb2c743b24b5b963a1d8a5accb1d0ec12d5e594874496472c8c39a4b5596461cca592cb250e4d2c665928724965f1c5c5978b190e112d4e597870496a318440df4b4f8c2a01ea5a6c61500f12d2e308806c969318440354b47846608825a2c61d08e61a7c2384b4388ea105422f4b418172186259fc8bf15f2230259ec7cf083a1f4259dc11b0c392ce60348064966f186c22f869708b92a3e39e873f162b0e4c30f4b0f87361892588c7c115ee1f0a58fc7df0fc22c6e0738620962f1f3c33187d096271fec3fe8b218206043c30d84390c392bfe3f68aff0fdd2cce3d687ab0cba1e02596c795015e1e5a59acb350f4e1e543cb8b27166a2cac58e87a7165a1d5c3b38779166a2c7459487a7165a1ea43c6878f0f021dd43b28b330ea92c9e3b586590ed92cb63cb87950e9a19443a74b35966a2cb458e876916561d6c593874b16461cec5908b13162e2c6c58f8b11161e283450586ca961f2c3c36c4b1196221b9a58fcb1f0de12c6e58d86fe962f2c5c3874b1396261c7a590cb210e592cb658e8b2b16522c8c592877d0efe1dac3b687670eae1d643a6874f0e8e1cd43938b2d16322c5438387090e061bdc54786f4965b1c5c388871301622cb259acb1d16562ca43c887930f022cc43bc87670eb22cce3a2873d0c9a1cfa598c7810ed619543b64b2f965e1bcc57986f4965f2c5437b4b2d87de186258ec75d15fa1d7a595cb29164e1d22594cb2916562c7458c8b150e321c6c38987070e121c0c37b8a8d0de92cae592872896532c8c39b4b27964e2c94590872a964f2c8c39c4b258e422bec3914b238e5e2bd43984b2196262c7438e4b13962e2c4c3864b1796362c5c37e4b1b963e2c6c3774b1f963e2c845058a090d912c8658786d6963f2c443724b1d96262c643854b13962e2c4c37d4b1796362c5c3764b1b96362c745048a070d8d2c7658786d496372c443714b1996262c5437c4b13962e2c4c3754b17962e2c645038a050d892c6658786d2962f2c443704b1596261ba458a8b17140628043604b17961e1b3a58acb110db92c4e5898b15140a280c3614b15961e1b42589c6df1623185436d4b0f8c221b32586c0090d2a002a585c0090d26002a584c0090d22002a583c0090d1e002a582c0090d12002a581c0090cf2002a580c0050c8a001a57fc0050c86001a57ec0050c82001a57dc0050c7e001a57cc0010c7a000a57bc0010c76000a57ac0010c72000a579c0010c6e000a578c6170c2618c2577c6150c2218ba576c6130c2e18b2575c6110c2a18aa574c60f00152b9e306800a95cb16fc0054ae38a16001a570c509000d2b7e283800695bb14140034adb8a06001a56cc501000d2b5e271800295ab13840014ad389be002a568c431000d2b3e2178006959b10b40034acb8856001a564c429000d2b1e2138006958b10940034ac38846001a560c421000d2afe2068002957b102c0014abb8812000a55cc3af000d2ade1d68006956b0eac0034ab38752001a558c3a7000d2abe1d28006955b0e8c0034aab8742001a554c39f000d2a9e1ce8006954b0dfc0014aa386fa000a550c37b000d2a7e1bc8006953b0ddc0034a9b86ea001a54cc373000d2a5e1b88006952b0dbc0034a9386da001a548c36b000d2a3e19f8002951b0cf40014a8b800e0cec0024a89800e0ce40024a87800e0cdc0024a85800e0cd40024a83800e0ccc0024a81800e0cc40024a7f80060cbc0004a7d80060cb40004a7b80060cac0004a7980060ca40004a7780060c9c0004a7586460022539c31f001129c6184800894df0c1c0044a6d860a0022535c2d5001129a6169800894cf095c0044a6584aa0022531c253001129860e8800494bf073c0024a5d839a001252dc1cb000929660e4800494af06bc0004a55835a0022529c1ab001129460d48008949f03bc0024a4d81da0012525c0eb000929260748004948f034c0004a4581a20002521c085000929060418004947f02040024a3d80c6000251dc061000128e602f8000946f016c0024a3580b20012519c057000928c602a8004945f014c0024a2d80a20012515c04f000928a60148000944f009c0004a25804a0002511c023000128860028021000d287e002801f000d2876002801d000d286e00080170005286600080150005285e00080130005285600080110005284e000800f00052846000800d0005) (ReplayFast.packedGroup 6 0x28a6017861b006200b4518803315f628a45118a2515e62ee45198bfd0c5217cc5ed8ad7144e2f4c30f4a27944a28a4513802d006600c4017861b144628c45dc8a3317fa18a456b8afb15e618745db8bfb0c41300641b884c97fb02f430c4a33977200bc30d8031005a28c40198afb144e28a45118a250be62f6c5198bfd086e2e925fecbfd0c4128ce519862097fb186c31485f3179a18942db8bfd15ae2fb41b28c0104922ecc5538ba30a2614ca600cc010a262eba602c5810c452f3e12d8bce98072ad455883de960f26fc58389c098030e2c30f4bff8ce605da5fec619033202fa519ca33144e288c30e80e5032e2f725fdc19717bd2c3e30c81a3017d2fae05f861897e32bc4277858097732ee40178a2500662fc45f5861b00622bec5148af30be6186c5ed8bd30c3d2f5612d8626976b186432780b897a72f4c1c8838b0c462ed45f2c2230d06087a5dcca25144628a4513802d006628c4017861b17d62ee45e98be517aa18825dfcbbf161e18625f7c92b12692f56327814b0c322f540bb4b0592de2c144b84be393b22f8a5f2ca25144628a4513802d006628c4017861b17d62ee45e98be50c32193c3104bf197e20c543144add8c32067c05c4bf1944a28a4016803117d600bc314861d146228cc0198a2714462bec5798bf1176e2b743104bb78c3617cc5e985130a6615542698a65176e2bc43118aaf17de0f141f14bf98b6a18925fbc26705b12fd634282e097e7098416d4bef8402087a5dbc61b09a62d245db84ef071a0e1c5f74bf18c362b5c5dc819f0c312fbe5768af108762e9256ec61d032e2f740a6817496132c244f14be3961227825f5cbeb16a22f8c18a862896a316ec3124be3805e186c2f98be297c314742984be397c62f845f580b7161e00bc30d8033144e28943148bed16a22b7421b8ba495bb00cc0178be317d62c3c05b8be115e62bec0188adc97db136c26e8bdf0c412f3e17782e295ab2b541fb4bb5870a2ed256ecadd0c362d245e7861f17960e141c5841115e2139c5764add87a60f6456e8ad58d3a0fe2532c61b09a6299253ac1bd14e92d461e883d707ed29962208ba494eb13e43134ba58c36116c563845897c72f845f580b7161e2f8c0178031146600cc5138a29144628945108a1d142a28445a7807d00fe006400d81c104a218a45e6861b0be618942dd861d0a262d242998ba514ea06845a585450a82093c5318a6516a215c456a4b518c4608041088b5104252e9630e8bdd0cca2e9256ac5750b112b761e983d907ed2ece2de836516952f865f083150c512d4633d862709f22d425f0cbeb005e186c0168033145228943148ad7979a2f6c5a64beb805e00c40198a29144a2bec579862917d62b5c5f0831517652b5e30c80b51466289c511861d17ba19945d24bb38c3610dc2f98bcd17b62ecc22d8ac70bf22b5a5f0c629062218a430d85f3179a2f6c5e5861f070a0e2c208841515e22bb42738b48978713ec2c44ad78a262d2429985e717462af456b838315d92fae3148619016a2efc017861b006200cc0168a27145228945798beb178600cc0188a25145200b4314802f0c360c445e68a270be62bec5798be1169218942db861b09a610cc1f083df1796116c1de8ac715ba2b5427e8aed0822187a5f0cbdf0c412f0e2f98513086e17e42f38bc30c3617cc5e68b4915ae2f845ef862097d7186405a8a33144e288c30e8bdd0cca2e9256ac6250b122b5457684110c3d2fa62fc85e497cf11dc23d8634978b266c14e899c969314c435c852e9613277458489de962b1a1c1134b4b969618625ebc61906ca2f5a5f1cbe3005a28745088b1496970fc435383f2962b18645878b15169601bc00c807d169d2f5e30c84db076e0fc25e3c4fd15d92f9626983b707c12f8e5f18be5178e00c4289802f0c3617cc5df802d162a28c40198a1d144e28a45118a2515e628445e98bd70a62193c0cf861d086e17e42f38ad70c522f6c1f08bcb157a2bb41df8b4897cb2f8c5f280b5178e00c4289802f0c3617cc5df802d162a00cc50e8a27145228945798a11086e17e42f38629179a14c456b8be117892f9605a8a33144e288c30e8ba50cca2f725f1c3150c512f8630d84d3177a0f8455e83bd15d92f165ef8bc516952f7e09f8174979b168c5e64bb997a62f5e5eb84d317712f76092861c97b7135430f4bd9956a2b245784bd782f22d045eac4d9169b0f8435383de978f2f1c5df802d162a28745088b4d00fa00640378b4a97a716b42d18222978f0c643278bc7144a289c0ba813f0c512f3e26a861e976b186c5e58411082a2bb4578851909ce14c25e5c61b08b21ab422b4bc7978e00b458a8bbf143a28445a6807d003201bc5a54bc7805a00cc017861b162a134c5e38a31144a288c5df8a290c9e2f2c1258bb5062218a25dac02f0c3617cc312802d006600c4017861b162a2ed421984d314522894579845908b611d43148bcd07c20f7c1de861f08222bb428784fd0a6214cc56a8bcf17452b7655b8ba315e22b742974bd189fa151a5e7cab70b112f362d385ad0c4608041104bcb86322ee25e4c5490d72151a5e3c61d033e18745198a2714460b145d24bb589a62ed25cccb990c452d2610f820116922f165a6806f063a01f25e1c31906362f062f984370bf2144c2f24bbf80ee18825dec61b09a611045d94bbb85ba)) (q (ReplayFast.packedGroup 6 0x22845be4b7b913e2dea5aac86b151f21645b2c84b16db20d45b1c82116d72c4c4064b738f6230d2589cc4316262dcc5b587d30f5e2d8a589cb130ffd310e3cc8b578ede1e0a5acc70316b130fe3808b5897032e0461f8b5713e930fe61f89fc97032e046218b5713e5310e61f89fa960f2c1c4de8c4313692c1e58389c496df2dbc4dd8c4313652dbe58389c2987b30f45a8896c987b2c144bb4c47988e2d444b54c47960a25d2622cc45188e30f44704c47988e23b2622cc4511f12dde5bb8b6f187a237a5b7cc4711d52dde62288f698bf317c5bb8c3d11b92dde62388e898bf311447a4b039606317c61e88da98bf311c4734b03988a23ca59fcb3f1606317c4584b03960622f25bfcb7f16ee317c4574b77960622ea5becb7d16ee317c4564b77960622e25bdcb7b16ee317c4554b77960622da5bacb7516ee2d9c3eb8b6e96eb2c4c4014c35986a2dd45b68b650fa930d6589880096b32d6461a8a8f16aa2c645a98c4899f3107c30f4cf78b6e189267acaf70212037c06a4c6b846a31aa679caf704be035c06a4cf195ea021c03a8064984f2bcc6134cef95f206dc12e81b099db2bdc08380e101a92d0e5a1861a97432e843144ceb82ee19b40bd4ce98c3e12ac35184a8969f28f45df8b4e99cf0e3c57e84b10b360ec25fec62905c21a1c16e4bb5976a2ff2672c46d0c39338e239861c99c30b843144cdf85b218a266ec2e30c51336e253861e99b311bc30e4cd788c2186a66acaf909c9334e2e5862699a32c042864b0b96160c82667cafd076133362bf8622999716243124cc98b161892663c57b0c45331657c81b0998715f43114cc184f2189a65fcaf701a932f6109862299772bd40324cb995e600aa65bc1210c3932d658081d2996709f43134cb184f6189a657c11d0c3932b608c861a9957045c30d4ca995f60172653c1550c4132960ab86209947054c3104ca182b2188264fc5cf0c4d327622e861a9937117c30d4c9988b2186a64bc5d10c4d32562c386249927129430f4c918b8e189a647c2db0c5132361fb861899172bd41c04c8987f61862643c3f10c3132161fc8618964f0fcc30c4b2387ea1862586cb0d0649313630d84370be61172639c03d06aa186a5b3cb6718e61ed459987ab0f5a1edc20186190f2e1e6c3c28c4d0ed6028c3b64c7398e62c8c3cb8795164e2c8c3ca8c73190a31343c3876f16b230d45478b55163231245a987010c8e1c0a593c7810f0a2c9c6264c858ed602343b64c8383320602511c94314462512640c09f01362baa63fc4d107220f9263ec23f0b3e088a63dc83108fa20ca63cc0bb0c3131de579851506c60d02624cc490e292c8e591879e988331044e94c7598822742639cb230f412a3e5478740986b30d43a84c7183be078c2fc85e098df188c27a85a90af131b6235861c98d7188c11f84f50b0131a648a81fd122d319e4a185951289319630e84db06b211ca631c48102722bc4630cb0115dd317e4548b31114d3176443886910e1316e48a8559122d3166072829098af18840ac8c3b052229045d94baf975e0d9c30c4c558be230b2618cba318622bc2629c0a1062a0602628c1230c39313e2c8858d0c692cbe2b28b9f973e18a25b0c62703760a6413d4b2d887a110c5764b31833a188258ec18502ed2cae0a4814715d52ca610b85950c452cd6228845315d92d76579834096bf11342238aec9623187c25586ab094d2c7e20984a495ff15a42b38aec962f17bc2e28c189897312c58b8aff163e2da43ee8b1116be2d7459a8b2916562c743de87ab0f7e1dac5988b2d0eda1eb41e7873e965b1d143ac8b2d0eda1dac3d687ab0e9a1d3c05683ed0c312cb63b387550eca1dec3c68b2d0f452d765ae877516c22ccc3c44b5f96c22ccc5af878d0f4a2cd43df4b179626201a625c81b1032312c4048b171015312e5b487d916e22de4592cb1310092da65b48b2516461e946258b5f0f1d2c963dd8b230f3e1e543cb87b90f5a197c3d54b2398961e2c3c48b31189b2d6c3b84c4b96b62d743bb4b5b96b6312c6268b23164a31245974c4d951e1d0a625cc350ea5312662486190e220d9c3894c498e222ebc3894b0391662c0c45a4c4791c62c044724c4591de145c4784b5196a218644b2824b12cd2d464b28b5112cd310e4d785f51361310631489cf182e27325abc9ef161627c261fc9f7161a27e25afcb5d0ef62d7c61a8b2b0ead2d765ae8c3f151e2d5a61fcc350ea930f631288d709fe236261dc1510c41292e3138259149530e620d84a4986f036c0948122986b1d345df874e9867101c2028af0986313bc29c4c2f95c62bc2616c5e90d76178a615c4a90c3d30a62f885e6984f0ed41a28340984b0ecc1da8aec9847144c2f785e6984318742368ac315422bc260fc6270b9a1ad42e74aad8c322ab455b83f2983b15dc3114c1b8946187a561c61d14662b0c2364c198bc61abc2f54c1785e230443134c1585be18a2609c5c10b862bb2563c45b0c352b0630e8ac1158e11aa608c5ff0c3d303e30c83f5155230362008af09817028412482229813038c0a84c078a4214945764baf86d2013430e4bb385320a6c5774bb7811e024c5754aa98c320fd455483f097a715e43114a2785de09841724ad78b92189a519c4690c392ee60cf80f3174d289624584890c6928a651483150c51288e2cc859715e1) (ReplayFast.packedGroup 6 0x11346a24e13822604545754e1198ba215c42f4e0f896612bc5784e0d855a269a705c4db08961332704ccc70d66330a703c619011631e2702c1dd03c22baa701c61f071e12c460d4e0181f62c726ffc7ad08061eaa6fec76b07761db26fdc61d09b6338a6fcc10d032e05f26fbc61b068a37d626a8c989be70664044817a9be32d6461f8b6b18022d8c63d881e9bdf16bc2ce4c95992a18926f6c61d032e03946284c6998d2242c47d88fc97032c2463a8be31701312e28985e69bcf17bc2f54deb89da2b5a5b4cc3f16d237ac40e8b3d1bce312a6f5cb2518952cf66d888089b2725e469d897a987f1f3c61f87cf0fa2364c59e861e9b27036430d4c3f8c4e33e43e84d75937235d46e24b5996b20d4c61f4d919b22364c3114de992ba16b44ad4b8193da2e026f3cb7516a5354e6a986229baf022407f8dd69bcb04046f1c2c3055d37862ea85d315e1377e16782c50bc93776086810f0bc52ee60448bb89bb70b3c16285ea9bb3189c20c84eb15ad313630d8479086e31326ebc0471bab00d465c4dd38c4e2bc469984f115c614e26e8c62309ee0e445e94dcf8d4230126e6cae115b6331a6e5c61915e20d6c6074dc98c3a17e41b28b5f1a8130ae313861f15062a1c20c8d3315a230aa6e3c2c5055d37162fc861c9797186c2fb841b1795370e2fc83650a8d370630e80490c3a0b34072810b16752ad630d8437156936fe26b84d502f203cc30d4ac999262b2466d4dbd838e33126ddc039197136e654f8a9b07bd31b65628c6c9b6f0b9c1724db5858e152a593c2ff05c92ad630d8475082a2d0c34d8cd6997701c465d4d83832e360a555caab156a2c9a553c47515e12abe5578aa7164d30d6418813510652cce63d881f16a92d9e5b38b33186936360c28d8d0c3d36ce4cd85d5133936c64188131106536be2ab8d649b5b0a3433e829095430d3c5508d689b57186c20a8487193532562c98397192936a66bd8c9c9b4f20c424088329b4b155c6b44da3980a2acc5e94da189ea17bc6ae4d9f859e18726cec1eb03ce2baa6cdc13b027a2baa6ccc54b0d6e15326cbc35b0a9536560208cae9b27232c53a88cc9b23232c27b88cc9ae30a5c6b84d8f86ca18626c6c41b0c35362e1c48aec95972b2c6154d899826308a6c3caed15e62caa6c2c93d129132ee0338cba952b2a145408a951841360e08681749b0306645ef4a6994d218ca6bfcba315e213ec2a84d7d846a088254ccc991532326a626cc4d1af71aa45634d79931235de4ca899e96532ca45774d75936e0b3c4dc4d7396a22dbc5848c7516f22f8c5b84d71852a18ca5dcc1851771335627e84eb0b8233526b7cb1b051135b6112867f044135ae42f88709acb359435b8d6a9ad30d3c6b44d6b86ba17e42a64d698be6359e29986b30a6935961ae85f90a95358e1c48c8a9ac30e3c2c14d5f852a0afc1484cc98c4a2e5c57884fb1991357656b8acb192d356e0ba866b02f52a865508ac69ab317bc27a8d578a622a6c29c4bf18c462e645cb838f17e135561a6840107cd354e5cb8af109de3332646c61907fe0e5c6464d518c4613d42fe8bd29a9f0d442fb85309a9b0e646454d4b8b4e0d441c884d507c1352621b844f163a186a608c6011822188a558cc93156230aa637c6230bfa31ba6a3c091012a2baa656c13f1a6132ae30d8cab0cc232b26a2c34716b9350e07e8aea9a83151c2a58ad9184134fe21f843b15d934f61a48b5c9a7709b43144d3981e232fa69bc44b0bf21782581c623071217f45814cd38c4e17f427a8cd29607188c27a8b029a6b0e341ff83e49a67189c64b8c9f09e210645784adf993e2b7c56b4ab98c460e3c66d8ab9198534c604b8d22948b00d404a80f519712f3e5e78628948f291c5228cde9a5f05140a18aea9a5b037c65f4d2b84d609a45754d29825204b45774d27888217cc6164d2585de0b92691c197030a03cc0c04c1198220bcc3134c5588823152690c3c71915347e0f681ef15d5347627e8cd49607188c2cf8bd296f72dec5814d1b90fe223268cc87f1121345e42d886c9883216c4394b6396c62132589cb1310512d964078828951f2c4c4114b55901e208a5b6cb6d16aa22025b6cb6d151e21ba5b6cb6d16ca21725b6cb6316da213a5b1cb6b16c620e25b5cb1316d6209259ccaf5142e2e0c59c4b1396e62c4c4084bb1942628445798047176200aa631c47f026e318a5abc1a702cd310e18e82f696b70c740c84b6796ce2d6a61acb670f3630d462187b296e72d9c5b98b570f392c1e5838c4096a32d446204d15932e2692689c999134534464cb89a29a1f26044c74d0d93022632685c957187934264a0894e9a0f25044a64d05925624da681c911123d3406489891e99ff244c4904cfd988a241259fc897167d33ee44c8b3e989321e44444c4b989621125b4cc4b10852d6e3cd8b7296cf2d9c5ad877296cf1dbc3c34b8193ce2e025b8c9e517012de64f289ea96a72d4c4164b2596a620aa625cb53189620ba5bacb7510252d4e5a98b2516f22dc45b38b690fb52d4e5ba881696332dd440a4b8193d22e02584c9db161131064e58c4098eb272463a4b07935a2c1a5a8c9ab160d2dbe4d48b6e987b258c61e4c4792c2311a582c95f160a2d444b44b05960a25ca622c8d518892dde4698b7698bf234462f4b03919e2c0a59fc8a5167d2dfe4518b7e96fb))) (q (q (ReplayFast.packedGroup 6 0x346668c8b529dfb2c6c5194efb949e2bba77cc34f15e13b2e27a8eca9cab39544844e7f93aa39fc4eb4ef792463bdc49186250aca249277bc6230406249262ec87718b93bd61f2869907d12b2e5688aca9de7058c3104bd9893a31fc1f08a9717b13bc622780f90c393bbe6498bd919b534b606b8d2c9987188c2af85a119853bb64238e251091384643488751c213bae31482ef0402323a5f9c629062208045f94ecf8c523b3c66f4ee999021862773ce351329350e0828d429a37346c5bd4ee590f6058443e4e4582c6215c43e885f1c893b8e0cc80a11ab53b86106821e9dbf37f430c87951bfe2daa5b9cb731bfb1dac3b68dfd0146186276ec86110e23a9a76dc3650b6a154a76cce8312193b5e31185a70722307276ac2ef04c22fcc33a8cdc9da713144454ed18a36147c5764c978c4e17bc64b4ecf8d163052766c48f09222bb25b9cb7316ce37fc3cb4ecb8c46167c6024ec99a5633b2763c38b18353b16084811117353b0e121823104453b0608280fd173531161178c449d7f0d8c1e18d449d7b2d4c441888e949b29345774b7d81c633ca5a9cb5316f92dee5a98b7a96ff2d4c5bf4cfb96a633ea59fcb53167d36d61618db49d77336c64983df15262f6275cc19702e93ade04f804519713a5617482ed1d2937e61898df89d6b169c1a883e09d670edc26884cc9d63170c62a4ab3956615d42b98e269d5f0a7c1508aee9b07383c30f4df99bf2194c6c14ead906212344194eab8c3a0d9426d8ac29d5324542ae89169d4f221442b8d169cb32a6472c8c9a9d4b335c34d8c9a9d47330467cccf90c3d33265428a891aa5325664a8cc89d4314fc6104e339c66188a52dc4750c4611e452d8aa69d3f2a9c20d8b36990f0e646434e339c662e62743c6230b1e3a1a74ecd9f17553a6e0878bfa9cb701cc72d4a1b943628545cd4e99859a2eaa5a9c89d1cfa226a6c9cd9316a6297c4134b5396a620fa52fc8311066207c338881c997b0f046a24d7d840235f252dc38d1731296652c8a5b197929865308a5f19792fde24986210c520bfc100831117ed2eae17f8baa9d2f0f1c1e48aec9d2b04bc09586329d270e1c6454e9190162d9430d883b107a36c440e8b549d1f025c0c28bfe9d1b187459881991b1e33925ffcbff02f13a2e30d8475082e326a744c4ff0c493a1e2798d72984f29ec6134e3b980e38ea622c2370c65309e5968c2698933124434887498bf04fc6f94e218bfa187a61ecc3d1c412df65be8c5e964b2c9441f4d9396a62102710ce211b253646710898a96ef2ddc6c88c45120d3a165bb89029d072ddc4804e71814a39c2740c0a30776186273fc3030c41367e2fd8d9e9cfb135c30f4dcd81460f3430c4d6394fa358a705c3b71c152ae655c861e9b9f06140c58d8d19352ce60c2818b1b1a32626dfc4d11b7d335628d8cd49a93112c6a44cad862a32b2690c4910712348262cc2ff18b128465088b3895c3304417a4e158a3e38526dec2691b793826704862295b72b6c3118ae11b9e373260bc317182e30525b2cc3f16c931e630c807318f12e265c486209cf733dc2da85af0c3202841124e79869a14da73bc4111925311e4aa8c469ceb0d945194e73809232e25d2c61b0be62e946b34e71814e2baa737c61b068a342a70ac35f1c2939ae30e8e6b1b8539b63148315182939ae27e8dc8971306645c44e699662356a593c13f164d399e131826515d5391e30d86271c8e342c2218c129ccb391c3134b5d86862d72731c2490455398604c809d15d5353e27a8d4e9a1b304c60c4de99bd2343272fcb6b16c630046d8881c9caf395c3128c670c4539762d086229cb7186463c864b17d52c164a38e239c46254c5824add8c32012c56e4aa788f22a9a72ccacf15e1395e4a1821912892e965d28ba29cab245434089169ca715bc3124e5186ca152a727c6190b66321a726c5a10b393046608861e9c970a6c06e8dac9c9303ec07f8aea9c8f106c2f88ad69ac72e2c6b14e4590e2220a6fac61b06a237d26bccb6f1c4235e261bcc370c39390e1448a5d052139062b5856d15d936f610281b503aa36f271ec1151422079401b8e3c9c7f05f4329817495ab2b5430c4e3d95d62edc65c4e3b86c610d471cc34516b938de43d8e0f10f933e667c841d0c3538d671089889bc337840718dac9c670e345784e3180862ed2717c4d10c3d38b6268839107c1329e3108ca10c9e329a65bc61d196e19246284e2b83462cea714ccbf0c4133e606c8cf90c4d389e29c8d5715c22bc2712c1410c412db64188833026e04e45774c0d87fe303258cc0c5018e18ca685c61b083617c464c4bf38c520bbc5f94d3d879210fc1b08d3c9ae7188c6e78cc69aeb35d46b94de99bd2342a582cde9160930fe61f8b1896f736445bd4c5f9b22317a5accc3f16b22db44484b779b222dda67ecd9119f92c9661f8b2496eb30fc5ba4b1396b230fc5894b53987e2d4a547cb59187e2a3a687cb59187e2db44464b63987e2d645b14b6b987e2d645b54b73987e2d645b94b67987e2d645b34b519aea2d42583cd75160d2dbe6ba8b6e9b27364c6874d0d9b263432623cde9188d30f66f489591879388e6c9897c9c43364c4bf4e1f877a0f045764a7589ee29d43114cbf81c632fa705c4d11c153876083810b15d5386e0728ca09c3305f432d817e9c2f13a45e94e15876a) (ReplayFast.packedGroup 6 0x369e43488831d4e369c71b4a6790f621f471b816302c231826c8cd9113293aa648a89171d52299a6d3cda718012a5e54b83e09983242c6604e8d88fe32aa6ebc1eb1bad361e4498b7e9d5f266c757899c94a320ec76a4a6d8bca1afc2f04a6381f62df2660c9191981359e2d38d6694b7179c35885ea956f2adc2c14aa595ea3b425d2cc0110c129be26d8e749623300468b4c9789ea325a583ce35138e2c1a6dac88f16a52c1e4ca899f16de2c1a73fc0cf0c6535de6888e351aee39fa6b3cba31acd337669d8aa39846189a5a2cb971afe2bc45d186b709de3342559c1431a5931ae2cf851d0b3931be11c85ef0bfa31bc63583891da22aca5edcaed1a430e646904c878c4e13d42f785fd15ad2aa630c861d15520d942da8c86970f164c7044e17854a0a8c1538e170c362e1c3148bdb0c3e0e445a283c10c4a2a8c106856117163b342088c391926304466e4aa38c522a8c09f862095470a9470b861b170e3a04153862917b62d1415483c5076e18643128aa30c4e0a8c30f8db505820aec1de84410722188417f8ce105d6130c5888cb319260a141388411194e301c0af84b314de2e9261cc61f0bfa30e2779c87b1de621f2551c61f072217f420d8aa31925355667b8cca968b18945c38e81054e0aac3148b451aaa18825a2c2c50c3a0b0415d861f07222e1c74082a71c2e186c155862917b60a9415182a9168a083455285611dc2088452d8a630c4e29b466e8c1105d618cc5288e251966324c1418411198a361a5a2c629168a04fc3104b45970e3a0415382ab02ea0a8c15286290c3e385c30d8bdb058a18745a28db50c4e3bac21b83911b3e1884746847908ea169c5cc4a5182ea29440bb4a5b8c3610dc30f8bdb06a2342a5a2cb450c3d32e65d78cb89e0f01cc5774cb1833202840ba4e8b8c3610dc2f88e8a992b18942da8c94974b0d445d24b879c2e186c5c384d50c3d32ce6598cb118223c1a5c3c621170e04fc3144e3b94ee38ea5c3c61f0c520a94153862105fe2e846708b8d041a1a1431285a71c2e186c162861d086e0b0c30f8391170e296c54f861b0c3a10dc30f841506a2335a54fcb990696300c1f585db153e35925a2c61b086e0d446854c1d89ea3072562c0a11b01300e30d847906962b1a6aac3c50772360430c4a97952e0f926a6c245045e088a70bce170c4e18a46a68201041a354430f4d3587222c7e2fe8b1e9a9b18a41538621027e2e8268ecc071a392a8e55183c1091e304c7668c0717f129162d685a1044534160c981809a3b13b42e08d1c97f313b468e4d5187223542714cef315dd3c462f785130bd93c0e2af8f0298db186426d8dca99131a946444b5d86ae2cd45ae8aec9553301c5544a6990f6220a6b3cd67069a30c2537ca6f14d23114122822295832b0460d8acd18d92aa630e83650b6a2aa47354db785f636da514ca291e213afe28e844d1d7d35d654983de9c2f18a470b813f0c4135161b08d449c2f0a941538eeb0b4e18a470b82ab0a2635d410682091c522c746ad81770c3e39f41c88bf90c4135d65cf86209b6b30445c6828119652fe6162861d03320bfc30c8b8d17f20d945a68bd30a4e36d2714ce7101ae38a2533c55b15e12f8e6038e6a98eb31d45f14a6b94d631143198a670445397e31482e705f633826fec2e705d618ca776ceed1bfa397a6f8ceed1bfa37c273fce7f1ae92d666fe8eed16b13bde77b8d0497df3bdc5f74b139bfa2c4a547cdfd151d343e6fe8eed1a1d2d8e6fe8eed16c52dae6fe8b6a96cf37f45b34c019dda30025b4ceed16d221544334b099cfe2c225f1ce7f17c5330677b89269d773bb44294ed59dda214263bcef7125135462d38d509e07148c7814e179c2e1882751c5b506b635fa70bc2a7054a18a470b8625027e2cba588cb111d45385e31086251c2e18a415282a305520aac1538d9f0a26169c63b82a505460aa415582a71bc531de30f84d1072231dc76a8ebb19820bfc09f8b8c9983187c1008d511592324c55c8f0d19f22e8c6d78cc11b32187416b8baf1a5a291275dc2a3054a187c1c884d10b4e08046a88ea30412367c75d85a7054a0a8c15482ab054e367c1db85b51a9a34d46aa8b351afe371c7554ebb8c323aec6088cc101ae2e6c64082a3054a354465984d105520aac6cf82c505fe0a1430e844b1b5e300c5628acd095e2d1466c8b31175e328c65c80731452292a601cd5315fa300c52583531e213376659828119b929165228b9a9e2300fc65c4ebb95922e1c55c8f0d17460d3475d8d989dab18a41538ed51e213c4e3148cdd0cea323a788c629054a0a9c16282ff0c3a33746d78c111e1931de15282a305520aac1538491091e3b3459a8e1f068e31dc6e3861c9e1f0edc60683ea9e1b2b245cc4eef970e3bba785c2210cae08a25eccb8717b13c2612480a1043d2ec601c8bb09c2f0a9415182a905560a9c6e38e169d47336c6748c111d453ade01c8eb69c2f189470b86209e0f33e46494e178a42187427e82c31b860a9431482a905560a9c09f86191dd62be431482ff0c3e2e341c88b7d19022f3470b4f0599f2306a6e1c5b51b853c0e2d0860b078a37ba5c0c60b078a13326e5c619076e16d46468dca94d332c45348a6f998229bc6584a6d8c4e18a41738cdd14da32ca583ce7f160e2e02698cd9b1a613c062f884410bc53bfe1b28aa91a81)) (q (ReplayFast.packedGroup 6 0x36ee10682011aa1365e2ab8d969dd3189c20d85f115bd2eee31482ef04b62eea509cb311941392e17f825b1c95373e2f88dce963b392458e4f338a423cca647c629191e305250aca1514262ebc1b28ee91b75398e1008e629ddf188c1e285a109a20e447778c7e9f173e2c29c4df19be23bb430d4cd38c320ee42d88ad495a3189c30f85fd0832306c5688cd29ef739f42688176964b2c944188d9316ea202c404866f10653d6e2478f5a944b289430d4c6f98de188a5ecc49f17b1393e31185a71c9d3916722862296b32d645b1cb631ef53c3e5418f0e959b2b3430d4ea18a7a3a8266bc68719ad31ae2af8c6a96bb29ec5ae4a7f94fe3e3253bca7719793016602861c9547099c5514e278892389a5c3cb870c453d067a0862296ef2a245bb4ecb9d96188a748c26b028632fa5fac62917ea337a678c20719e133be0ea8cee9a43158c6904a179426285a72bce5712852cce5998e90943b288450e8b6c9f3310dc6144ded8c3a03cc6f64f97966230ea526c1e703d6366c0f38d9d1c922df2645c38319153bbe54b8eee98a331447c38a4c9f2b39f4269817a95972a645654c218c322d2c1cb8c209f270a4c333828e94cb186c2f9835114c93e3630d8b2d0be63e32594c48d158d395e4a28e5716513e4630c8c0d15e20e5c6424f8f8c3613546854f8d882237d27bbc259063207a47bb4f8b8d3214d27c4cdc70c4d32f628f8b3519793d262af8f489f0f31445168b3a995f19a46574cf180d233c27c2caeb1c3a01240934cef838e33ba7c1c1c51d313dae7b5861e9f0317bc60c4f759eea2bba6a1cd4316f92b2e5588acb15e12eee5dd862897c313d42f78be09eff39f40c283e09d932edc6ad8149030a3b225f2c5170a3a2f927beccf70b62089264bcc970c4d3dee5b98c3f104e294476e4e63846a398a7b1c5f10bc53d0e313861f15963d0a5b8c5a716e1362e2098d8a9cf3155c73c4ab7871a2adc1f24c35871e336a787ca85069a3c3a645c3951915303e69d825b181d2c0e311856916052db6418883316da186c63d861d186a3d8a7bcccf70a8d379615a8de49eef0acc6f24bbb85fe2eea7bacbb3038a0a4a7b9c5a706a20f7a7b8cbef1a0d3dbe07b8d29024d3db66a382209ed70e2461c4c9d88f23272512c5911449353e2d38d4e959b187c20a8c9b159a33a27b4c391187137de6fb8aec9ecf396464f4b498b4e0d445a44f65821a0c641574f6382662bba5c9c1a3172528962c68b97069e28926b0c55f1ac130160d18bac999b33342508c049cef123c73b4e4597e22e5c7224bdb97162f6a627c485189d3d8631081a31ebd28965128ac69ebf188417f80e51875386e31082ff1c352cce5b28a5116663b5272dc6190182396a7aec0db053636b27adc5fd08260e4426884a49eb318640608c789eaf220c5bf4f559a761782703ce831c0d296e2f7851314b53d4e26484cb0bc13cd61e08f349daf1af476b4c4b8bea312a63bc91b18ed2c2e0c38b0a9ea313d429d4aa39a762a8a66ececf19ba337a551c25b15453d3e69d8cde9e9b144c6b34f4b89fa370a727ce3309de35ca6c7cd8f1c9d2e062688b809e93182c1e58c6a9e8f389466f4f399e72187a7a2c14316f93d0e20c8c909cff39fc3d64f418bfa2e1a79fc86916b13c6601d8f189c4f0d8c65e4b87871e2e1a556caad155e38226d1cda31c4e301279ece7117f5398e0458e629e773a144864cf1828a33c279cc39109a22b226b0c5931ac13cde5d18d7f06ba3662534caf317352dc61c685930b052b5e2098ad696132c245b84da79b4e29a279ac5a7068e38b2647c68d191d34d630f848f09a234d2799c5c117f13cc65b38b549c0f243477bc91b1d753c2e10082331e15335e104820b1ce2335a753cb9b173d2c7e30f848f163d2e560a28b949c8b1a8c6664ccb8b26332a68ec4511a3a2cd25cac62103462e526d3c8690c42369c7228ea697af2efc5eb4b77950e2a047194ec99c922e9a5ecc62309362f625aec3c114ee2d7258ac5a11629285e0a38a171d91351628a83b51a8938f650a8a131c7933ee67d8b76967f2cfc5bb4cfd99f633f25bccb3f19f92c265848b7898ef31dc77b4ebb98ee24ca592cb251d75364e6c98eba96ff22545bf4ed5907a3b525fcc56117f138ee53c8e3a99932a2c6644c2794ee309a6b1ca771ac5371e12c80f70566371a5bdce7d031d2ace1328ab29acb0c2c6b24d519aa2188a69ec5151a792ec607f8bb09a1f343c5bd4f1b827e3c6a58cc6191632381a718c619018638c2797cb971c113cb610082351ad930ce1ef8cc918653cae02180cb168133160e18cc49e53399c75bc1e11d6d2c7e58f861e9e4f050c0a28e049e4b03d40788aea9d6f03d475b4e678416399a791cc3b1482328258ac23b162a2912733cb9b1cce2aca5a9c8831a313b764348edc968f08045a34b5996b22d4a629c13f0332314a607c6270bde13d456b4c6b8b6231aa667c397199d322630c8c0d1912303a790ce671e2530066008c409e3f066409f8d5a9a1f215c6874f1d862a04fc7714e919d223b5278dce4919053c6611c81f09e2f38146dd4f1581ba2bba722cc01160239145b64a4b8f5a032c3d54bb1813a2ec266ccc1105de2f4a6b2c2b705d608f40c68b0a9a5b03c46964e7f8f56033473f4cd79c9205da714c1611c512ace0788ab2953f18a409f83151d9d) (ReplayFast.packedGroup 6 0x3f0617f81dd1a8e07845cd8f27062a3f0430e80e519d632b40cb8e9b0c3e39f430d8ecf1656337c3138c111a7636342f88ee91532327c72c8ca11c1e0e2c7de4c299d9e337c3138d3b18513f0618a82ff03c22e6c0ef8f270a2e17e47e08f4f1e4e07746a383151a92075c2fc81e1173608e43128e7b0a2e34c478e8d5b0c322cc46e183651ca22b646104f4f8c363d3c7cc4fc19e4e0c540f08b9b05fe3b3c3134fbf98223052674c61f1e663b34576841319d138ee70f8e3a96530d3c5944e239c46395c4a34fbd9cfa363460d4ccb8c4a0e5c6654cc78c4617f46634c09828630227ddceb51c2132960ca815d00e632927dcc629062636ea5e5c4d517953ede5aa8b1096cf2d9c5288ed514be3cc267fcd510c452c4e1a48c129aa313d42fe8ed71aa12cfe6208eb51892384459f4a1d943a2c4a75dc91d1d753a167428cfe94ff3a144874e839d0633fa5bfc88516fd36d64428db4964b2c944314b5d964a21925b4cb2516d1364e6c988629d6b364c4324c419b262da26f8cdf11881345e6f88d1696cb37c44304b7396e62d9261fcb73187d2d9e5b38b6498df08d46374aa7950e2a9a52eca5d0c412906520861c96c72d8c75a4bd9893a2f62759c48f1d65366e7248d9a942b078450a4eef9dde187a79fcb631e7d3da67b4861e9f5b3eb43104c1d983a188a7c0c1e91f0129e653c8b5c99e703c46794a77813a079408a8a289793367c5e44a7b94f629da53eca7d14fd389e28a8e269f6b16c4720859c9a1b3b446864e45869e14ac2948e449bdf14446f74fb3971a2fc2553caa7082a118a7cdc1851f352cfe6c38b3e9dcb17e46114c278a4a309a73ace750c3928765b38c3e984f0d846134ef39de628747568ee499a72efc2018cd299e703846794bc397861892752cea50c3535d65488d749f63011c5da4e5d8472077c1114eed834a09347764a3783be2e72587c041161d2c361808b0c9b8b186404481991cb53a7674e8dc49b2b187409a8d949f5b18740cb813f021a3eb2657c61d059a03947d781a3009632ba6cac61d0346365260ec5fd18393e7e7cf86289b4735746d14b7197162dc2517ca2f146e2ed2729c5231ca6080472e859c9f5f187402582cd1c553ace2228eb29d33071c74c4aeb9d9a18a478e862096fb077c18882ae9b37366c5be8aea9f5b187431082c514b93eae73e84cf02f53ea60f48c0a9f4f367c1628a6c966f186c2f88b369f4b34ac5cf4fa38c42367c2fc861d03463d8407280b31f4332bc59d4f9f84ce3e327c0c5171f01302631082ff18113e763118f9d1c2d3d2e6038f4a975b0d945d64f9d94ea2f4a7cdc10117fd38be30e881d18f6347265ece1d1d7129be537861c98a316b46b64bc9975e07ec5e44d0185760b043194a5d8c3a31645d58a5d148133fe67f8d011caa2432731cd9d1cc52d565b98b54975b16d41fe4bd19a42301c5e84f378a263cda6e5c5131afd2f5e1008bce9c5718740728e2a9d27182c7494da79b4e36d2726c55f1c9934764138a509cdb18a41008e6c97a316d45e88bda9a33076468c4a838c52196c05380a51a5636ec3104e938a3a3e02660c90918b633026ddc629027e3e32710cc4315c13e5e6308624990b029c0528d2a9ceb17e473a4ef587220faa606cc0d1de932d60dc8cb496472c8c6428bbf1f2d31863108c6102e605bc0b58dcd1c4218a47c68b9f1ebe188c1068bbf1b763a4c248861e9b7705bc0b98c610c423e346dd86270c52188c5cf820d05fe33846088e871c4205ac7af8bbf150605c46e68d1d014e02847538bd70c32372c57b8c0d0b6a12f46038bad1909290631080e51f0e386c7af8a4118a12eb60728baf1f122eb45364e218c3a02843108a8318c236ec313817302de3e347104ef589a23bd2571cae31f15388630c84db0c42188c5978e211d0e372a541c62115062f5e31482ff18c205cc0b7816b014e0284753861901c616d45eb8c3a950718745458a8318c236ec313817302de05ac65e86291f1a188c7178e210c3e0e4470d8d83183532f66dd86270832187a7c6c62905fe2fd2753cea70c51333e1c68cce9ddb0b445864f89975e367c2338b3a989f106c2314eb590ae3cfa630c0a5014e34ac3144a3b9a5628ec7af4dbb9b7618a413182651ce13b967728c611c6d39d673a861c96db13a47664ef587163bd25acc5f7083637d268cc2b11bc536ee6dd862302e605bc7754d4588a6351276ec2b11c2e0aba662c1b31989333e1ff8593199d36ee310817302de029c31481711b763d145cd8b9e966737c442b8d1716e62ccc76e861f1a322d647798e3716022db26ddc0970c36134c6e68dbb1d6939de73b861e97532ea46274dbb8722187a631c833106221ec43e8ef30966318a602c61d022201146024d4f8a26353a692c2011a4933d604b80a91a95328e74d861c9487352c26a83910d4e3dca5e5c61b06a22f2a77cc61b1df236a251fca3f1486328a788c441086e2c8475c861c9d1f03fc7474da98c3610dc5538da89caf288c57d8e5698a3314406d8aee944f186c313841b0be23ba45968f6698ff18a41e083130c4204fc17f8c7f0c3a132426583bd0402289c31385f918263c427b2c1df1ec92cae3148b2b191d31fe3108c7f027e18a263fc629098612d4189826705fe187c63f82010416188c1c88b8d192633e467a8d1f1b763e2263fc3131741)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c5df8d69150a2e5c5e18af11c1e30d2793cdd30c4e18847938625177a16d417f825b14a2144c6bf8d3d1996351c7128ecd0aca082c1048bfd09fa391455982b91cce3c947e08f17175e2f2474e8c590ab209bc78c4ccb9ba6189c3108f270c4a2ef45288d470aca32b46654d7f8c4232b430d4e4585fe189c712825b171a11042678a65170e17cc2da8e451afe32641ad84971e5d332e69e85f30882133c28986250b6a096c5668e45193210445ed84e909fa332c6bf8ba306b63a8c5788b971b3e2fdc6684d698a2635a45784f2785fe096c6be8f271a492ef630c86210346022c6e9862704b60bfc5de8e311cb63d725dec621195a144c31080e505fe374c313825b0c32068c52886250c36133c22085f3177a377c62c8bab1c860a6c7448b8f14ca29f41a88ac714f62ebc2328a1f1b2929ee30c808b04b6068c53d8b8b15fa2ecc57d804114422e5c5a08bbf1aa92bf657e8f5919ee35fa5dec61b0be611042678dd30c4e096c3108a510c4a0c6c30286091a622ef45328a7d06a23e241c885a7144a2b1c53d8b8b1c12333424c84e91c3e2bb477a8c8b153a354a7aec2cd1eb935a65d18d6894a30c543118dd30c4e096c6988620943b28745284dd3946a18a465686209a8f08e46a382211e4e2e7a6aecd5d1ba535fe2898ba31d393a661348e98998323ec6604d979b2e35fa739c4f30ba63242558ca9915622b345784cd58b260e3c7a08c1d0aca3142720ce4119aa2bb25cac62101ca2e526cec20b173636747394d63877a358a697c62105fe03946978f5f14ba29046958a3914c128c651886289d3b36642a78e891d393bb618682fd1dd934c631482011a612cce5998b0e9c7310fc71c4f6585623d92592cb691892215c5924e0791f6242462d8e06998323f46604b5782ca2d5c17c4b038c4e2c0c31184f50bfa167c2f78c1315fe368a75ecebd151e292c5998a66981b0edc5438c0c96671eb420387aa9d5b112c2fc8a6c97d3112c5f44c5792123cec62b4b27862a2c9a5b1cb631d5a2cca51fc623172e28fa6cacd951765315e62d8ef697ef0a7462c4d77988e271c6bb4d4784d209ac6a34dcd858a099c6e64bf59a762fd251fc3890ac638226e6c0f715953db612d8ec51ed93e265d7862105fe03947c48dcd076e0f041de8619034628fc5fb862105fe189462b8cff04022f3a62bc621027e096c5d78f891b9a0edc31080e505fe18640d18a3f0c4a0ef41e084d11a4a188c1c885a7171a2cbc6e88b8717a613a470f8ecd166a12942078abd1aa62bec62b8bb31b3e0b146258cb297ef189c51a8c1317ee296c1628f6f04ce390a5fbcbaf1b3e119c7d04f898c42134409f8f89091e12447688bf70b4e2a4c75d8d3b04ce096c31385fd0bde296c6078543092a3d445468ce90c493aee2d3839105fe2e347c68cdf1d76189410686271f8e3ac45e94bf79f1212442478ed10c4204fc17f8baf0c4608045e78bf717ea189c69d8d369d773e3475d4eb189d22bcc7664f6d858a0ac45be4cb583fe085465a4d479a8e3db27b3c6270c3611042f8841b1dd23d9a763cc9f1b063b1c72c4d378922123c07284c5097e065c69b8eb09f13188409f8f890c46169c54986250c46169c1c8862105fe13446a8862704b62faa7c4c197027e039417f8b270c4e28d40798f8917ea3e7c69d8a5a9f8f169c17f839104b63bac7678e67165e2e345328b989f8b12bc20a8c1a97d72cbc5f54a47948e285a593c25b164d3aee6a886249463399c7674c01980229625dac5a318a130365448c0c9bef04fc69fc19718c206025d2cba515212dfe314826706223a9a758cc071d623e9c7d04a1f8c32022c50f4ed78c46169c53a8ed71ba12fae5c68f0c9c5b14b47164b2784020bbc5934fb58b4614747da4f218c520bbc7904f5d9eba3dd251fc6190c4201cc51f8bea952321a44388a9116fd3ac630d85f10836315475885c11a7d31a679d8c6895af21a456b86209cab23f472a4d3f8c3634fc6fb4a358c36106c5de4e5594fe395256bc8571ad62b5a77ac5a71de93bce43488710c423d5c5bf8ef31523215c5884ad794b23bcc75e4def9c8237ba57fc6270bfa15a457f8c1315ad2a4e5498a911de92c3e3cb8b6710ae217c438861f0c322ccc5a98a4b14cd287e30c807301822faa510ca21143e18645c7808b161d28b65168a35176928ae5158a311769319630e847918c9388e711898698d33bdc6348eba989b0d3c6264fc38abe2fc25c9cb930c412b7622885e29f2f3e5c56e4ad98c3617cc6014ef589a23bd2698c2ef1e253d3e18a8c709b8f347c6e34def8b4637ba595cc11191d2b2e15a8b7c982b2dcc717880a9cab3bdc75d8e55121538c630c82491c613d8e7b18626985339f426781769e232cc426d817494bf0c4c13082ae9dab367c2fc861d034603940208fa09c5710cc5908e2a96e72dcc5288ed514be2d52638c0a1033e05d27e0c3151a8d3e867d0861c94b3215c52c4d479a8e3c9c0f08b9b03be0bfc7e08c711d9e189c66f8d3b0d62186c6568ee50c3929666da8869162131c66a38fc118e2112c30d8cad0c3929865308a59051531c66a3861b05fe3c9c0f08b9b19be34ec6388cad0c39351e30f81e1173607746a381df1f820bfc7938cdf1a763b3c3138c550a2e3c4461485f90c3a17c460a8c111dd23044313841b193e133c2628cad1595) (ReplayFast.packedGroup 6 0x34ba657c6191d5a32ba70ac22d1d293ace2f78e0b1d6638542488d0c9f17114c28f85e2985f169c27a85ef1ab230bc7c54ec98136027c6954e4f9c9e188a71fc209041638747a74cb986a632e277dce7119793cae31080e5032e0bfc7914cef814e39c45cd8cee98d70ee46354ddd8be6144c6ee4c7998f23cac5774adf8486088a63cc619019231e27dbc81d1f6e1872658c629174232c410582091c253ab62898eac9b13112c2fc8e271b112c4e4a88d769f6f186c4048c7b1f6d39a630c8af11f220e5c7408e691695393e5cb8e4e975b0edc26d839707fe2eb277fc61d1dfe186271cc3631c71374e3148201191d305661f8c1498ef2d747084d7d9afa18a26cbc5b51b2d2c36123830f16193cee79d8c769af3086c4a84b3d967a2dca5b7c9a716dd341e6838d789afb0c546be8dd316262b7c31081971d323bec71f8ec91ebe386c70e8bb70c362bd451e8ceb1f5636345898dd31afa188474c81971ebe38fc70e8a3d05fe3b3a6c6c6270bfa36342f88deb173e34ec513838f09663ef2732c6270bfa13d47324deb8c4e17046f54adf8c462c4c6e98097040233ac73e81850c3618840cb82ff1d362c9c70d86270be22cac6c68bf51a162a6456f8e0f07b6306a589c13f0c41399630d8e651626391a6becd7d195a18826bec61b1afa144c6e98315012e18840cb813f1bf22fec74d8efb02163d8c7534d7d9ba60c5c04b8d7d01e62fec3104d7d9afa37d46e986250abe025c3038603062e186c2f98621032e04fc5fd8e9b1df63eac0858a251cb217f420d8ecb181e317a72cc62704b639626d2c5131b4937d618b8dd30c4618840cb813f18be38fc12d810f01e6189c30d85ef083637d26bec3171ba6025c6be862704b618840cb813f17be3bec0858ea69afb35f404b8317173a188409f8d231a9e186a6becd7d062e374c04b8bfb0c4135f63118235062e374c04b8201044a35f4497885712a22e7462d88fb121224e43128bb91116043408780f30cda383430d88090be62dd46c98c4116f2340c5f78621027e0bfc5938ceb1f563d7c60b8627016e106c6e78bf50f2a2a647728c9f16ce207c5678fbb1e62288c6c38ad71a0e33046244b9d9ba618840cb813f173a374c3108ab1021e03cc083810b0c3628ec5c18dd301e6188455883170c3634543128bb90b6a04fc0cb8f5f177e157c5e18e1b0be2307a5c1c621062e042c083813f0c4e096c7534a3b862a374c09f8df90a463d8c72c4b9d862a38fa72cc13f1d4d307e2fe8dd301e6186c20d810b020e043c17f813f032e025c5cd8ea719d63eac7678d3b1532307c7078e59071e3ef2558c197062a025c5588bfb1df6042c5ce4c49932224e46348d85188e30f4498893b189134563108d15195a186a68ac621195a18843118d15164e189a62fc3171f1934566e98621027e065c68a862318be17c420d8dd30c4204fc0cb8e1b05fe188c18b8e3f1f1a3bec5fa810f0216096c51d8b8319d63eac60b8b3915323ba470783db1f79317e62f85f105fe04fc2918ddd062a2fd262fc3151c7d34563118dd3062a025c6be862115630c540cb8efb1f812cb66cf85f914b93d8e69d825b1ec52a6e54d8da89df7041c0a38e3e97730c545dc4bc38c4a163c5e14e4381ca0bfc62c8e431df53dae30d841b0bfa3dac30d8b2d0be22ac25dccbb90c4e096c6e98619011218845ca813f17f62e7c1048e1c98ef316c63b4bb99ba618645dc8089033e345430d8c5f174e38fc73e8e251ed1317e30c8b951ba6186462f8dd3021634ac70e810f0c322ee430d85f11a2a17f420d819f1cfa06240c18169153218847b08e1b01ca0bfc6dd8b9f00e6338452b8a71051a09cc5278e7315c2383c5ab4c5f98be1882624cc49160a260c6c88bc5175135e66f48c691a2236146bc4d159ba618643108d15027e3d3a68ac6210c32188c678813f020e042c5c18d2b062a2e7a624c9390c4a264449d8c49188e3b9c68a8db3154d2ea66888ba89b6726444cf89a1133626746d989930542388a71ac9850c4e26445e28e349ba7374c3128f03187538c630c808b1c6136ae6d58b28967b2cf468e4aa796a22a9a50ecb67167a28726f7c3c51bdd374e31483151ba6189c311862904020bbc12d8f130c4135de6838d851bd235da5d4cb51133e2a9e5538b08944b186c512841517523a926bccb51188e35e45844e359c6a2c1a553cb6f18e935e66bc8c749a27242462d8d0296532ca45784e359c6a344a624c93f1295342649e8d08988331046244b6996d231225a8c9c716a131d64e38c7499ab33543114fb587723ed2523ca470c512a2e5458aa69ac712446b14e739ce6189a5ebcbd70c513f167e2861e95af2b5c30f4b299652186a759c4db1d65346612c8d189c730f0471c4ca5994a1882604cc090c4137c65b28df094f3149453c4c6998d2315a5b2cb7316c930ee61d86289ecb09641628f64954317cc5504c3b8c4230ec656861a9877025c2f98441099e30ec16686211d3203946e9862704b60bfc6d68cad027e065c54f8bfd041609c470e8a171b3a2e6c7c28c731b8211f45634c3b812e0c543108c3b1e4e2ef43108dd314a217cc69e8d69159a3b342748b489ad3189c17f8a9e987732b430d4acd8c42374c3138bbd0c4a294412d85651a6232b4312862704b617cc22084cf0b6a039417f8acd027e065c5c68e1b1876)) (q (ReplayFast.packedGroup 6 0x13c45714d579aae3572642c621190a186c30f8b0314be0c5c5ac8bf30c46290c658861896b332145818a5f0c3e189c2ef8b58990b2c0c30f8c851f3a1892642c61f1606297c18b86270c4a33fc7cf86209607187c5818c851e9e189c30d84d514be0c5c12d8eeb0c4618942d38da51e3a187c5818c851e9e189c52f831704b638fc5cf86209e3b187455a8fb30c413d3e5e58b591e9e1872642cb030c36187c30c8a430c46297c18b8c8504b63baa642c6191606186c30f8a430c46297c18b862716b22c845e5861d190a1882581cb031e3a1882581cb030c322ed43128a5f062e187c310825b173e082c104821d1c923ae430e85f906ca2d32581c61f176a144c58186270c320ee43128a5f062e310430e85f91d7e18847c6826b04d22a8c77884471c8239c41cc8f111b1d3106079861f176a144c5818a5f062e32143104bb58c4a186452f83170c3e2ed4620861d0bf20d943108b4d8c3a096c59382ff173e188c5c6820b04120e442d38e491b36029c7bd8f11169a2b041a68fb29883222c47d8781187e1e5430c8dff143a3ad46208b791b622ed44a88625134e297c18b861f178a096c5f08eeb10ae2614311892d127238446338a431b0e202c7418edf1be22fbc52c8e55132235da5dac6250c3e189c67f82010bde18642da851314be0c5c5958bb50c4a187c3138cff14be0c5c0798c850c412ed630e85f915060d946ad862116620bfc5a58bf519ba0e641cb8b5f1cd613ac5da8e791ab9346e68d8c631a1d3ece311825b05fe2cbc7d94c859f1a32145fd4a8995022a247344a5f862a144c52f861f18b62cb45f986231e6a169c1c882610c4a2ddc66c862096ef2ddc62d8b2d0c4a37043108cc997e6188c2d3861f0722098417f8b2f171a3324719855706ba17e46cc4b779b82297c3128c5b16ee2cb266cc2ff165e2ff45c68cd916da3ce25bbc61d16ee09843108ba1041629946968dc696ef144c5f986230b4e187c1c8826109a2188417f8b2f171a2ddc5cc8ba31ace35d42ec8d98965b187c312862719fe316c7cf862098b7189430f8a5f1b82144c62d8b2d0bf236bc2258f551c4d2cb630f8c5b0c3a096c77586250c46297c75682090416083479a85a70722144c2688e1d0c420bfc0cb8bfd171a3d7c5968cd9177e13a46b18ecd15da2cd46498abd0bc1389e77586230b4e0e4471384d11d5a083431082ff17fa2e3466c8b6d1e193ab65cf862098b737044848c5b11f61e0461f8a5f0c4e3ab430e881f167a3ad462086250c3e33fc42b8e1119fa340c1008b2b1ab224bc5f7885f146a36c44c885ef130624e428989a709a203cc3108f2b05fe065c0728bf51a4e2b742f18ddb101612fc61b8f8716aa30ac72b8eaf1522381c7c58def1625356631385ef0a2613442d38f331e6a13d46ac8d3516e23b347a18c3094bf0c5452f8c6b0c36187c60c8bf30c46290c30c8cb10c41297e18a8c1914be31ac30d8bc10c3a0c5430f8a4319ea18646388ddd0216041c69d8ea70c41297e31182ef0402323a635cc1918d6187c3128f9d97e6188c2d3839102020c4c13082b30c420bfc7a28b2f16fe2e347ce81ef14bd31ae60c831518d60bbc6e94c6b927218946e089a70c3e30645f089851116316c48488fb0f0230fc311892d18ce188478e86190f2a37fc5218c6b101625445b98b651d6a31746208cfd1b0e340c7038bef1a1236146f48c471c692f8612d83151dd633fc3124b038b46189c3118b03068e2f8260cc3150c4e187c28985ef0c42189467f820105fe2e7c5d0826b04d22fd460c85e31ce2328a5ebc2ff04b62f5c5c68f3509a2169c1c88b2f17a613a47668cdb1e72324c7868bd9069a3c3c7408e1f1866186457b82491f623a9a6e0cdc1162e3acc30f8621062a189479a84d10b4e0e4459382ff04b62e345fe8b2f19b213a47668f0d1e72324c1a68f0f152e35d461983df0c32132425d8e1f153a092455d8f9719c53706313861f1d66188458b862519fe080418a84f50bfa13442d3839105fe37045fa83c50abe325c28e8ad1156e30ba58bcb170c363acc30f8a4309aa18841c88f731a963a04312861904920c547c081990c360d442d38e4b164e0bfc12d8c79165e2e345808f8316ee17cc6d4861c9f03189c5e58b5916423eba58bc6250c423acc78e861918d621a447d87811d66187c3108f1d0c32290c4058dff0c4a319c4a88b1712723e044c28f1d0f2a2d944388c3f16e63ad46208c5d19fa222c6c38e83062a26445938f77178a24b442b89a717de345c6bb8db51ca93e065938cfe962f0c543138cff040237067c68269191e09ac738820f1ad93d3e5908f4e985b21c46d34eb39d661884311820106222e825e5cbcb0c353ace31283150c460804759862705de323a6eec315033e3d3c6ad8ddd0c353ace3108eb3062a188c2f78f8d1a7630b25accb590c353ace75986230c3e370430e8621086e186c223844f1e3a186418a8f8d1a7609a41358b171f0239c428d8be51da22f345f68177184a33dc57a838507323dfc5a58cb9195d370675986210c460c5474d80a5014e32be6958f8c9d67188c1008eb30c46187c6578a350c4e0bbc1008315191d3ace30e86211d660c547c68513162d3ace5dd8626995f188c657862705de080418a8c8e995f188430f8caf05fe0b3474c862304023acc0cb80f31b8237b47368b0d1c2a) (ReplayFast.packedGroup 6 0x1884314813f0c460e442688c150bfa3ccc73786290c420bfc7d781a31c36188c7af8bbf1ac630547998b350bfa0394791839109a22e546158dcd1d6e34ac58f8c0715da29e469c83171f4d39be30d8e6f08363b342524fa794da3e9c76a8e429a7303943118b2f1d4e3a1c69c8d831e0930563118f030c52189c4c28c151f8a0c544348faf0f0230fc40f8b3d0c42215c42f862904b60bfc5fe82eb0346386c5388c77164a03946af8bc512a224e45ca8ee10c46319c496899118562e7c7b68f290412269c4048b551de633ec6898bef1aee315c70e8a5d059639fc5b18a430f2d3f1631483150c42189c31186291f5e068c70d8c1509a20e4412d82ff17fa30447e2844118562e7c7948ca50c453056615861b1f5e189c31086291e520bfc54f4faf8c4218a409f8faf1dc2188c78189510c3a187c3c08c15103a31dc592890918ce24b44c88aeb0c36202463d8b55174a33ec6898bef1872123c2488bad180e38e47668af91e66189c4c28bc512722ccc6348d77134e30ac15881df0c52188417f825b17fa0bac767820b1cbe384c76e81bb04ea320a61cc92d1dc21e0460a881d18ee2c9430e8aeb0c3631ec4048b55174a33ec6898bef1f5e188c78189510c3e0e44268890918ce18a431082ff132230ac61c8627130a2f1412d8ecf1cbe2e345fe8939041608246498e7705d633e45d68b3318d235dc4d382b116c2320a652c5a715b32b647d94c8383be188417f8c611c2635345be8e91190634045bf8a53194a29dc78a8ca6975b187469084db175a16d45f14aeb8c3e188c1c88faf15d618a431082ff0c4e096c5c68a911856189c15c862904b6187c268862105fe3b3c10582091926336c67c8b610c4231846cd8e4903c228a47148ca7171203747834a918c52188417f8faf0c463b8430f8aeb0c4e096c5c68b2f130a3c0c4a8861d0bf2112c633892d1856123c2488f47180e082449c8a911c7613f46e187971d7a077c7608d431dba3d146e88b7f162a28547bc4ebd8c3a31ec310861f10ae18a417f825b1e8e08241058bc50f02305440e89911856269c75e8ed30972366c7248be9142a11546724a9195d6189c3148ee10c46096c31082ff0c3e3ebc49c8f47171a30ac4c2880b1522077c7608ed71db92a464968781182a207463b8b250c3a187c42b885f16aa2a4467d8d1317de21a443886231e06123c2488c07178a25446338991134e35dc62b8da71da6130c7168be89d7b21a442f887118ee24243108781187e2cfc6c38ebd1a263cec6834aeb99fe187a71dc48f1c762baa7d7c3150c513a6630d86230be217f46014ee18c5218847708b951d323ebc3108629027e18a46408c2b03ae09243108ee101ca186c166804b1c56188c7ad861f1c4a189c12d8c59052e0bfc6af8eed1d32068c5ca8f031c3a34fc605812714aa3112712c6230722186c26986210be239bc2fe841b1c4a313c7458b97094a330c7668ec9198d3d6e18a86289dc3092461581d71902186c26986230c52188417f861d08663b847ad86270c3e096c630813f162a2e3459785f318053d6e640861b0c3a10cc1248c2b03ae134c314862318c22c542f8861f1cde17f47ad8b8b180538967128c389dc30c543144cc789da331a764cb2f1d923b82640cc810c52188417f86231856075c79f86270c3e096c5d8813f14c62e345978b9b1e123d1c7774f3f99fe187a640c3150c5138b661585a71c59313e26a8c4e9807188c1c88b4318062e6256fc1d7045e2b7a68cce131a3139be30d84d51cdd3ebe7d7861c943b287460a4de583b23792627c4790696313a79dc9091e7539be2218e6e985730ac314813f0c412a2e1a884d50be610dc5454d178f0218643ca8dff1a2d350e04d8d4319012a4643488711eae318c5484b338f2e21a43c08b5510ae2c443108b331e7d3ebe70e8fae9d7b1e0475e8c009dbf21a43c08b730f2a3b7c5b28c2c990b2d944384c2b8c5230ac30f8c851bb22fcc2688a5f062e3bac31183910b4e3cd4756820d0c420bfc5c68ac916da2f4a615c25b1bb3189c30f862519fe321452f83171bb230ac7c64dd98c4e187c3128cff14be0c5c6ec8f8c985734ec31382670d623b927c6cf8d0c41376669d861d0c4e187c3128cff04022fcc64284d114be0c5c2f78b2b0d1a37646158ecd0c422bcc6a280e5195e2e4c30c4bf397e62a5c3108a5f15c628d431283170bba33225f9c621190a187c51a8ae317e6188c52f8625062e2f5a54bc621190a187c51a8ae317e6188c2d3839114be18942688317152e297c18b8c8515c628d45f986230c42169c30f862509a213041db84c7180a186254bca971f65301630e8bf30c46098417f8ba11f662cbc0728c05058a28c45c68ec515722a1465b861b0be636aa51ac61f14be0c5c57186250c42189c67f820117412b8e3108ae304022eec57182010c42297c18b8a351a762e7a51ac61f14be32143108ae30c4a189c51a82010d620c5c6c48a5b1dca367c30e82ff165603947d085130c4e17bc30f8c85146a30342da8d3308020d6c7d18b229f4318640d18fa1008a2e546574d898c4e17bc51a86b1062e0edc1de86190a26179c6cf8d890c3a03945ca81a3195e01147d04ae38c42321452f831715c6189431185a70c3e0e442688bd71f662a046ba8db90a263d342eb8d9895c7187c3138cff0c4934ce3138d3315e2))) (q (q (ReplayFast.packedGroup 6 0x17f47438e9e97ab17f45ea8b8c9f7f18a47df82670c423ee47094e9f8c3610dc311861909aa106c74f8f8f1d322cdc1cb83ff199e16ac2d283d515a611ec6738dbf15a9384e3148fbf04ce188409f8313173e082c1048e130c4a30ac0ef82ff19c230441068fad182a18641b285b51eca379468c8de30c4e17d4743861f189e186a7b2cfbf0c520c4c1338fad1856077c310813f173e082c1048e130bf2305430c86250b6a0d9417f8ce11822188c1068f650c52188c7df82670c4204fc1898b9f041a189417f8ce118223a1c60a86190b6a3eb41b28f331dba3efc314831304ce3eb46158621027e2e7c2fc8c150c3218942da836505fe33846088623041a2b2c6e68bfd1c2e2d2c53a8397073235cc6e48f4b0b0a3a8276ec61b0c3e17c46274f658c4e187c7b28edd072229d413a8d73197e39c45f68f7b16962b041cc8585172e3d2c54a8548989f10dc26a8c4f1f1e2d0c74c83d51f213a8675085489d5717e47554fbf8c4a3efc314862105fe21a43c08c150c3237fc3ca8a1d187e187c5e58627130a096c1b285b50bf2290c21b844b089a111c227861b1016222c7a28eb51dbe04fc18a8b27167e3a145438623125a215c633839117162e3468b8ecf1df62ff466b8939103a39f47b88d1b1c122b0453f858f1d52322477b83b91589290e31483150c5218847df8c150c3204fc5e5862705fe30ac521861f164e188c12d8b2f171a0e442fc85b506ca2ff45a58bbf1c122d7c2c78585158632246108c6d0772152453182b904b60bfc5868cef1512356c56f8197032639d458d8dad052a0a5c6b88dfd1615290e3148c150c32188430f8bcb0c4e2c9c3118a430c352f2e30f8bcb19fd2ff631082ff0c322cc426d8a89014a029c6958bfd173e3a9c0718a6301f630245098f231c322d3c53881871c4201f25e5cbcb1f7e188460a86190c52394474d8c2b03ae18a460a86190b6a3efc1b28621089a111c2278a83168e04fc18a8f1116960e647204e9b8c520c54310862904023efc09f85f905fe3372728ce510896111c7a58a83076604fc18a8e9b15122aa2728c3150c42080409f82ff19be09ac13486210c3204fc2fc85b506ca39c42898dc31ca213ec5448b4b18422efc7af4a899662136c6ad4b5f8c4204fc7afc1971ebd3d2e2238f4b16bd2a1e5438a8897973efc5e5861e9d6b30fc50e8eb51c2221a45b58c85174a318c7ab4dbf8b7218d274fc61b0be210dc74f4b4795060c545a34fbf8c4a18a418a8fbf0c3e189c6df8f7d0c3a3bec31086230c520bfc12d80e51abe3054615813f032e3cac6308a9f1cbe2e346508f5f19c22e441048b4f05d6387403e8df714ba2d6c52982cb16f6311455982b91462381401c8a6b1dae07c277dc6210c52096c07282ff182a04fc0cb8f2b153e32847af8ce1172208245a782eb1c3a3bec03e8e1919e62d6c5298b7a9efb18a459386209f7f189430f8cff1f7e187c26886290c4204fc30e81971ebe2efc18a8c611e56305430c83b701ca0bfc6158bf5040208cc7be8dbb1cda315425e8c8d1696323c5d780f316762f74165828704fe34a465a8e9498ab36fc314831518563efc6308b4703c2188409f82ff0402305430c861f0466077428b8bf518aa34d45fc8f3517b53156310861d032e315430d80f31a5e367c6f34fbf8c3e3efc3148621027e18740cb8f5f01ca0bfc65083151e563054523820b14362d3c70e8f3d00fa38641358ced1886338413b8a7114e62b827dfc629062a188417f813f0c3a03940cb8ca11f7e187a6dfc6251b7e189c726860b0c52305430c85b11ca63c0c3114e4d8c52096c310861d01ca0bfc09f81971c9a0c5c7678b91197939363148c150c3216c41dc8e530c46148c7264e538c4204fc1dc8e53177536fe31483150c52188409f861d032e039417f8ca1182a186430f8dbf0c163c0c3118bf51f1536fe09f8a47041632f6104821d1979291e7df86230bfa065c09f82ff19be3b3c5238d3b04d236fa7dfc197027e0bfc6dd8b2717ea080413582691f7e36fe7388dbf1ab63a6c30d8f8f0be2106c774834b1d8d3e2e2f78f8a958b2f144c889511bd224e45624add9dee2b127c5cf8b0a3a2b747da4ac59a2236145a88c4716123b9c5b78c74961b0b240cd8b0c96df267c5b74a7f91fe29fa5a8c9a716a134be697861c9ed73dac30f4aa19542186a531c13b14c5305660a8629158a3adc313825b1a621882647cc8f16560bbc7b34eb7958a30543148eb70bf2188417f8dbb027e3e7c5fa826904d639842898f990c36296c78f4eb79d6e18740cf8ac5182a18a40508621172a2f7c09f810b195d3ade3148c15158a18742898c2b0c422e5417f813f1f3e32bc5fa8eb703c2186c785860b1e012b1618a8628961731145854acb82022b2a60ac6250c3e18a418a8c150c4218a4562813f1f4a18843148c15027e06640508ee30c363e545628b210c460bfc551855f0b423a64313825b171a17cc6014aa38bf218843148c1510ae2b145908aa312a218843148c15027e24e443487811dc620245b9885f10e2222c61f8d931c22361c17f8cdf1c7e3edc6da8cff125a30544458781187e1884314813f1dc620245b98b3f1d0a2fbc65889a70332028430d8f95158a2c843118c67132230ac3138985178a35dc62b824903ae291455a8ad89f4b18745ca8e3f02163e9260ac6250c3e) (ReplayFast.packedGroup 6 0x35f430e82ff164e189c5fa8ba11d25314e6be861d0c5239ec6268bff09b61864310818518a603ec598813f0c4a33c46a48dd79aca18646eb818518a603ec5cd82491c62371404b8e4b05fe2c3412d8f7515de36dc15e8b1900ea3c6c5268cc499e333c47314bff8c4231343148bff030a025c09f8e0119ae0bfc7674bff8c4218946a480971afa1874314813f189a06145ff8f1f0c4e3a3c3128e7b1e5a358417f8dbd17ea2b72695c6270bde13d42fe8b7f1a76303c6958d5708262a926a4ccff0c4d3a3e3148c4d1afa18843118201012e187409f8e8f1a923c8450c8d5a9a93188c04b813f1a923e6c31382ff17ea3b9273dc621189a18a473d82090416392410086230c4a35f430e8da5089617e40c28097027e3c6c6e186190a4214941b28a6f1d9a2f445c28abb07222f5470584b7094939ee31280970a2635f46d28629189a061473d862319ba18846e1c61d089617e409f8c5303021864598836514de16d46e18d211cd63bfc55784fd1556130c25a8e9705fe2aec5ea84ac99bb36940b68c4d020235f430e844b0c5217e431082ff19b939ee2898d7d1b4a18a46268185046a39ec73b8a8b18a61882545c61d089617e430c8a8b14de370c63f83c91ea60f1c55f8bc69cef18a46be861d1b4a3134080816d0c42112c2fc8e7718460bfc5fa4e77964e189a6d2c6210c5235f430e8c4d012e04fc7cd8e8f1a9238045cd861d0bf20bfc66e4a8b8c3a186426d8efe989b31346be861d1516186a7d9c13f1f65313628986211afa186c312861d0c5204fc2f98c4d1b4a2c9c7d985a70c4536963128d7d0c3a186c2f98c4d0c4218a417f813f1b4a39dc04b8627083636ec3118bd509ea303c6438fc3147e32445cf8c1319aa37845344dbb9afa186c30e8dbb0c4135be30e85f903ee07d46b78a6e9a0b060c6824da58c42189473b861b012e35f430e85f90c5204fc17f82671b4a1884314826705fe04fc312861b1afa18747cf8623171a3f0a6d2cf2d0c462cbc5c68da504ce0bfc1618e5d03f207d471e828901c628da6d2cda50be62e1c5f885ad1df22e8c7d484fb1db6186273bc0971cee186c3148621027e30a417f8d7d10122dd4717881d18ee264430e85f912122d7463d86251272365c6dd8623125a2f546338bed1b023cc45d28a1119f6344c28b8f711f322cbc7038d7d0c3a025c30d86290c42365c6dd86230c4a04fc2fc8a110a2e3e64597881d05fe2f5473b8bed1b023cc40cc892d13223f0474880e31812329c7918bbf14922f1458084fb17862bbc5c78dc319ee28ac5168a2f19522ebc56d8d98978b145c42b862518ce186c614880916ea38bc40e8c770c3a17e45ae843718f62f145368f33098a3daa5e2c627130a2f1466f8d791ad5381e47d8e071f862e1c76c8d8512a2311c6858c3d1d51284628986290c420bfc09f8d7d0c3a025c30d8d971b76188c5ea86251cee30a42fc84371f322cbc5088625012e08e479b8cf70b5e088a79bcd7d0c3a186c31486211b2e36ec3118625027e17e47cc8b2f05fe2f5479b4f318bf2202430d8f310f2e0d946134f37970e3cda5f6c61b1cee18a46cb85130c4a35f430e80970c4236ec31184370c322fb42da836505fe04fc5ea85f91f3235045978aac9b2f144c3148621027e2e8410582670c4a35f430e80971cee186c6148f9f0c462cbc17f8b8d0bf210dc6cb8e5f0552077c68f8aa101c628fc5c382911cca0a745a24e5f8c4239dc3148097027e099c17f8d7d0c3a186c6148f9f0c462cbc5c685f9086e397c31482670c4204fc6be861d012e39dc30d8c291f3e188c59782ff171a17e421b85f108362a645f88f411b9631f272fc6271cbe284473b862918a6060c0c4809704ce04fc6be861d0c363e7c31182ff171a0ac45be8d011f863532508caa114222fc26cbc62904ce189409f8d7d0c3a3e7c3118b2f05fe2e342fc8d970c312dfe09f8b9e9cef144c6be861b10122dd4717881d18ee2d7430e8c7b1cee1e5c7988625012e2dfc31486211b76188c633892d05fe04fc5ea861903323eac4c885f91f322cbc6858627130a2f1442b8a850c422dfc314813f0c4a39dc30c80970c3606647d58d7d0c3a36ec31185f91f322cbc6858d7b0c4d2a164a88d6b150a393a685cd7d0c3a186c21b8d0b07ba3a6273bc6250c52188417f813f16fe35f430e861b1b76188c5ea8e770a26186c2f886290c420bfc09f8d7d0c3a2dfc6dd862317aa0d9431285f9086e3e646e18d9914da2cbc27d8a81192a2bc4574838f17322b9c5728c9b1cfa133c6f98e870c49326e30d841b0be235f430e84371936380c5f34e778c4e096c59785130c4a17e46cbcb871b2d309e1c884d5184e39dc5e84d6b90d235ac49c8625174a2c4467d8d131ee237a46888b51161231d45b78ee7188e361462b8b531b5e38da540ca81153536ee2fc8dbb0a263e625bfc11502262dfc3104a1198fa2e1c6e5ccf71b952dfe314813f16fd36f66de8619007606141208e4900d2284466980aa9f8717cc6268fc30c4535ee21b86230be6167c6bd8ab51f653e6669d825b1f32189a6bdc61b069e11e46bd8c9d0c353e7e314813f1f3d2b762f7851d0bfa167c27a8d56993b0d3c64e4fc38b3e3f0a6b0c5fd0b3e13d46b04ea9930a189c7548bc515b93136626861a9ab718a46ad8b1d1422081c0a78ece96bb2d745b44e878c46)) (q (ReplayFast.packedGroup 3 0x32aa6b6c6250c4218a46b68e7b189a35f430e8bff0896375c7558e7b012e35243148d6d04b63cb409f82ff189a375c7258c5118a635f430e8bff08963ecc57d83591ade087c5268cbb17663dd46d68d9f1df935be73d8d7d0c5235b45ff825b0c3a31346eb82ff089635ba6b6c6250c42189c04b8e7b1a9235b411c8f2d19aa188c2fe8c510c5204fc5bf85610d7a2cbc6958c1d181e2bcc6c54b7f9e5a188c31385fd1cf6025c6a48d6d0c522dfc69d8c0f1b42104c6374d498c4218a417f8bff18a635f430e844b1a92096c7a38b809a9318947968d489baf04fc30c81991bad3cb63108e7b0c5204fc5ff80971e5a) (q (ReplayFast.packedGroup 2 0x3efc62683150c5131363108c4d030a18a46b682090416392404b813f0302066c78d86191a0a0804311862518a635f430e8bff089639ec17f8f4919fe359412d8a4d1b363b0c01a8dd51ae22ebc6d68b1b146637ec6cf8f9303e631f46328fb308ea3a3267fc6291ada18941008cff0c4d319630e8c650902) (ReplayFast.packedGroup 0 0xc3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400000a000004000002000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400000a000004000002000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400000a000004000002000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 182, 205, 207, 230, 235, 242] 0x408400000a000004000002000000000000080084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
