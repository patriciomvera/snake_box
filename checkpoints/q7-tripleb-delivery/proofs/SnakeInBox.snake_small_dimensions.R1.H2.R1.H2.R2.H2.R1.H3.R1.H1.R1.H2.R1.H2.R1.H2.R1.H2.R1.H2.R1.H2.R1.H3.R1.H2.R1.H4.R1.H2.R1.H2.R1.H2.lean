import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe35bf24e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12b826)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd7da8248)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd0d9a244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e80c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf7de825a)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bd))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10e615428)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744681d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb024a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x20220438841) (leaf 0x10c611266)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394568a5)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11161b268)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc4782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762744d81b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1318b2)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12e82c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c4e89b)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19226444809) (leaf 0x110619268)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf55e3258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2944a835) (leaf 0x2b5))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x10d613424)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x132834)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc758723e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x13583a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2344580d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd8daa248)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x103e003fe)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xf8dea25a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1348b8)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10ce12422)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x107607262)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba372)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x111e1c268)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf25dd256)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x10ae0e41a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x103145) (leaf 0x11a804)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16629451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xfadee25c)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x110e1a268)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2444788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c738c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x122814)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe3fa)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x15229c52889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b9))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10de14426)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x101147) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124818)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1558fa))) (.fork (.fork (leaf 0x104a07) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x113e2026a)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf37c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb155b2b4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd159b244)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bf))) (.fork (.fork (leaf 0x15224444809) (leaf 0x134838)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1308b0)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625449883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb035e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10ce12266)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10d18f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f88e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x17a2b45288d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3945a8a5)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x11161b434)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac668cb)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x10316d) (leaf 0xf1ddc256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2022043f871) (leaf 0x10ae0e264)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x102145) (leaf 0xb355f2bc)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868))) (.fork (.fork (leaf 0x10616f) (leaf 0x12e8ac)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x110619430)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcf597242)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe260)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1131a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10de14266)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a))) (.fork (.fork (leaf 0x102a03) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758730c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xca58d240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x20238440861)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c336)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x131832)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x10fe18268)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2d452895) (leaf 0x2b3))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x10d613266)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10760740c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 24 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c828)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1722d459895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x20220438861) (leaf 0x1338b6)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb4561234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04406)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b924c)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f636c5d89b)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x110e1a432)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x122894)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x13a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xf75e725a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10e615266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104147) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124898)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x10e1b1) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10960b264)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10615f) (leaf 0xe2dbe37a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394668c5)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x113e2043e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e967ab8ac09f473d8c5524f5d9eba2a527d0cf5d15253d7e7af8a869ea73d7c5424f6994ee3da47a98a689f3f3da45324f9d92a610c27cdc94f08293e664a8823a9f2f25341144f95929a089a7c9c94d02413e464a8808c9f1f24147c6c67b10813e2e16a82c29f13154c2cd4f878b3e15142be4f858a2a145c4b74f838cce21444154f818cce214434a4f7f81e6255a7becc391e6630ea7bdc71b0e3a25ba7bcc7a505c60b1a7bbc16712b53dd603a806e9ee7206440d8f269ee325642be89d50af53d3e54e8a9f1e9311cc23a895d010625827a5cb231e622c927accb4116863d562ab813712b53d4659889a116653d365a78f3916a13d6e254895e9edb2c3c5868ae113362b8a7b3caf701b22be27b7cf6f16122bdc57c8f611ede3d947ab8b091ece2adc5638ad91ede3d5c7b18b091ece2c2c5778af115c22b8c56a8ac51eda2ad27b0cacb13322b327b3caf915ee2ab44c88aae9edf3dbc7b38f5715923d9455d8f6115563d7454d8f5b1e9a3d447aa8f591e963d246f18de114553d267a48a389e973d2c5234f599eb229427aacf5514bd3d467a88a6e9e9b3d3453f4f5b9eb62a327b3cf571eca3d8c7ae8f5f15ba2b7c5658acd158e2adc55c8aad155e2a9c54a8a871ece3d4c7a78a6714d2298c52b8e7714a93d9e53b8a7114e603847b34f6f9eae3d947b18af315ea2b845718f6b15b22b1c55c8f6d954a2a744c68a9e9ed72b8c5708acb132a2b327b4cf6914a63cb452a4f699e9e295a7b3c4ed12ad3d5e55e8f37157d3d967b18f6115513d8e7b18f651eae3d4c7a78a7914f629cc5338a6914c6295c73a8a549ecb3d7c5444f639eba2a5a7b0cf611ebe3d6c5454f619eba2a627afca811e6a2a0a7aeca8f1e5e2a427adcf4d1eae29f27a6cf511e9a29b27a8cf551ea229727aacf591eaa293a7accf591eb637846ef8a289eb73d2451b4f599e9629127abcf4d1ea629aa7a6cf511e9a296a7a8cf551ea229327aacf551eae377c6ee8a269eaf3d2451a4f559e96290a7a9cf4d1e9e29627a6cf511e9a292a7a8cf511ea637746ed8a249ea73d245194f519e9629027a7cf4d14923d3c7a88dd91bae28827a8cf49145d3d3e7a58a3c9e9b3d347a78ddb1bb2288a7a7cf4914613d3651f8f4b92a228ea7a4c94d14593d1e00489d300153d1600489d100153d0e00489cf00153d0600489cd00153cfe00489c700153cf600489b700153cee002897f000d3ce6002897d000d3cde002897b000d3cd60028979000d3cce000897700053cc6000897500053cbe000897300053cb6000897100053cae4a9894f12d53ca64a8894d12d13c9e4a7895312cd3c964a6895112c93c8e005894b00113c86005894900113c7e005894700113c76005894500113c6e005894300113c66005894100113c5e005893f00113c56005893d00113c4e49c800a9e2324dc0054f0f926a002a786c93300153c2e497800a9e1324b40054f07921e002a782c90d00153c0e485800a9e0323240054eff918e002a77ec8c500153bee461800a9df31fdc0054ef78d26001a77ac691000d3bce34780069de31a340034eef8d16001a776c689000d3bae34380069dd31a140034ee78d06001a772c681000d3b8e32c80029dc3195c0014edf8caa000a76ec65300053b6e32880029db319340054ed78c96002a76ac64900153b4e323800a9da315bc0034ecf8ada001a766c56b000d3b2e2b480069d93159c0034ec78aca001a762c563000d3b0e2b080069d83157c0034ebf8aba001a75ec53500053aee29980029d7314c40014eb78a5e000a75ac52d00053ace29580029d6312440034eaf891e001a756c48d000d3aae24580069d5312240034ea7890e001a752c485000d3a8e24180069d4312040034e9f88b6000a74ec45900053a6e22b80029d3311540014e9788a6000a74ac45100053a4e22780029d23112c0034e8f8892001a746c447000d3a2e22280069d13110c0034e878882001a742c43f000d3a0e21e80069d0310ec0034e7f8872001a73ec3f5000539ee1f980029cf30fc40014e7787de000a73ac3ed000539ce00383eb000939c600383e9000939be00383e7000939b600383e5000939ae00383e3000939a600383e10009399e00183dd0001399600183db0001398e00183d90001398600183d70001397e00183d50001397600183d30001396e00483d10015396600483cf0015395e00483cd0015395600483cb0015394e1e380089ca30f140044e4f87860022726c3bf0011392e1d380089c930e940044e4786da0022722c3030011390e18080089c8309240024e3f848e001271ec245000938ee12180049c7309040024e378436000271ac219000138ce10b80009c6308540004e2f827a0012716c13b000938ae09c80049c53044c0004e2782220002712c09d0009388e04d80049c4302640024e1f812e001270ec0950009386e04980049c3302440024e1780da000270ac06b0001384e03480009c23019c0004e0f80c60012706c0610009382e02f80049c1301740024e07805e0002702c02d0001380e01580009c0300a40004dff804e00026fec025000137ee0028023000d37e60028021000d37de002801f000d37d6002801d000d37ce002801b000d37c60008017000537be0008015000537b60008013000537ae0008011000537a6000800f0005379e000800d0005) (ReplayFast.packedGroup 6 0x25744b0900520e9410e4ac9045208541d61c88380a11742ec4b1803512b200dc01c80331c0637fc796908b20ea00e401b8dff1c0600cc4aa8963006a25641da905911223cb44af895912aa187426b9063093e411283ac8910d3622cc43c887720ea24a44af507592b222444aa9059213a3b7c83a895ea117255c3f690bb12c603a401a8959006e00cc4aa8e0d007238047018dfd1bfe3cd4796895b20da404c13e90150cf641247ce843307be16fc8458f55208d422e83c869b20b2257c8458ed8a177383401a8e01006637fc6fe803912ae022c07480371c063cb485d8959215e1fb44ac89551e6a428c84790b50fda133425d87cd0fae0bd41dc895f211a180c31785cb212241bc33a86970eee42dc85350b5912225644af861d0fda418c2bc909d1d8e415c82a866f1e56117c822508f92b2255479a8891211e42d44af50bb92ae022c074803512b200cc4aa895f217600cc01a895912be25546f390391c1a38046fe8f2d209a2244828504d92b641b4809835f1eaa0d5c82650bb91221a6c84350b9920a406480f8ead1e5542de385905ca16b25643f68891213a255479a861d20c615e4763905720aa19bc795845f20a1415e7569056a11f1fb426682f7211e257a859cf2b20121a5c32e86daa11f1f0c4ac908f0af1417e79687ed006600e401a8959076a25546f382f50772257c81c889112b2257c30e8f351be6418c2bc85a11d8e169482f50b192b60d7480950af91221a6c83988b3215b21e450f8876a0e7256c83690131eaa269445a9072a15715e4854c5a10b4a25ba853c70313be1c02847c5a50b421f343e887d90fae2584161905d051e423c3be879712de245c31b90a5917e24ea851c95b20da404c1af8f5506ae3e3c8208a1d0e76428633d8776a13f1b9437886d8a13b1b5c50486d49e8736cc7a18db4a137255481690830fb242664e282c8a06340c44aa5097806600d44af909592b2255430e84990c7a425431e908ca12b258c1db8604a1273afc7608574a0f7224434d907aa113255c2159088a12317342e58f26a09b3cb46f3904ca0df1cec837508f8b4a167c82e901f1e55423630289fb0c15422e38588970db142264ab8635093213da843cf2d1bce247c81c8f7310e9419e8338954a10b1fcc23f89552066420e4aa861d0932135a840c95f0c3a18d424c89290c0941de4ac889120ee0edc351895f20ea21ea83fc4a109ad41f634d8959112225544ad9079041e257c30e902d206e24a43028875093e3dcc75b89631e4e271476f82c90fb21b5a83dc921101a21f283cc69b1122256c809906d116a3d544d2907312c641de1db8876a0eb25644aa861d206e135c75b849f1e4d3b664ac889112aa187481b84d50af23b1c76c85bca0e720347c750598f864162838cf271d6615da818c95f0c3a40c2837c7391e4d41b60b8895aa0d73abc7648f2aa0d31c24385896ea0cf135c4f484d49f3319fc7cc50658fb21f0c16250638aee2562830ceb71e4d3c1e75890091e563bbc36a505f92c61f343eb905d20be19d43378f271e56172c75b86030c12237446a84b90c6e1d844b78f070925417e3bb87391e4e172c30485870b0a412282ec8fd120625ba82dc6750df141663e887d912c20a2c16150579dde3caa82ac77f142a1de2829cef71e554146459869b123e3dcc43f504f97c607945f250338cf640ca826d0392081412e09a835702e5412637d8a090df140b64aa861d205940ee33588e3104d411e1ab835f011600cc4aa8f2d1bce411c1da903b12bd411e33d803512b200dc01989551c1600e47018dfd1bfe3cb44af861d205a40c417c903309ae127c823803312aa00d481b504793e241127eccfd912c141162a08f270d2e198436b50438aee2562820d00b1f1d40fe7708f26a07b2244459869b10ed40ee4b18f8f201640e639d849f0b9a117281bc9590c3a40aa81ac37f12c540ce3e887d912c240141615031a05a25547bf82c509321f6426b502f8d2e197c36b502d92aa1f0c25384d6a057256420688910aed40a6128824b1e49409e79590090cde1c02812c08108ee2582811c95b026a0d5c7bb502192b2102c2d1857ea03f1ddc774877ca03b3cc42e4853f0a6d406e4ad85550b2940663bf8a070ef9405e48287230eed4046808864ea02b22ec45e901382d6256a808c5eb201f17a4804500d8dfa2814380500b902a205c79350098e1a1c1c79550078d6a22b437c5005851e0a2c3bb9003920a258a800cee310023c9a7ffc40b0e1a1b6a7fec4db12a93fee1838ff9873e0dea7fbc7db0fc625ba7f8c7871fe13fd616e82c31fe70a5414b8f249fb33f643ab8ff18f163caa7f7c4df12a93fb61cf8feb811207427f4c555102e14da7f3c95b0b3a27d42cb4fe581f603f47944fe38bba26d42f34fe18cd221444144fdf8e421c947934fdd83b2269c0ea4fdb85ba25527ecc9610ea63bbc3ab4fd7851a0a247924fd584aa3e2a7e9c29305223c927e8c28105063ca27e7cdd51bc93df67be8c449f9b3df46214fcb9efa31027e4cf7d187d3f1e7be8c3c9e9b3d345ad4fc59e9a2d627e1cf4d16ad3f067a68b549f7f3d345a94f599eb22d327decf5916953eee7ac8b489f733d645a34fb79eb22d127a5cf4b165d3ed67a58b2c9f673d2c5954fb19e962ca27d7cf4b164d3eb67b78b1e9f573d5c5634fa99eae2b127d3cf571585)) (q (ReplayFast.packedGroup 6 0x40c401a80370066382c70680391c02380c6fe8dff1e5a40144ad90eb12b2255479a90cb12be25544ac895b21d643b479a84992066081c846503392aa25644ad90eb21da43bc3f8906d202640547aa827d206643247548891213e19ec82450cb92c6224482c90cb026a05b41ab836512be40dc8608eb6a19725544ac895b21da1fc486589a302da257c45e827d21923aa477190aea19725544ac90ed0fe241b4809895f202a3d5413e90c91d523b8c86550059bfe38040198955006a25644ad90ed1bfa382c81890eb1c1a00e47018f2d217e258c877895b21d6419c4af895b12aa1f4484b89610fda19ec80290410406268c4ab816d093222f413e90e91fdd42be84e89592196424c85b8f2b215e19748384ee38cf643a2865d0c112b242dc7959019215e432c7718576a11719ec482908aa0671f0c8209032a1df256c09a906d040e257c24c908ca1db18744af50eb92ae080c07c50e989ca4122820d06d202a3d54820847d01f2255a873c61d12bd41ce79586650eb540c681880351bfe00cc01c90bb12b200dc79a8e03112241cc4af502fa13a25642368665205e3cac2cf857aa05f4274236902ea16b255c4c780f2a05f119c81786651e4e14e4795507392aa41944ac861d20e63b644b090b521cb0b144e082c0a06340c44af50e3811611fc4ab50e1999a3382856c8b30d3642b283ecd331e7e34d2862c8b310fd43566d790d4a06337fc6fe8e03006600e4705803512b242ec818895520ca420c4c78956a1bf00d47068e011bfa437c862895f12b224a4448895b20f21a6c43b88b5039605b284dc959213641f44ab50d79fe21dea862cdff1c0600cc01b90bb006a43144b18e0b007237f479a90d712be43664ac889112aa419434d86d90e0e187486090731e56258475490d9094e136286fd0c512c60ed46fe8e03217643144b1803512b200dc0198e0b007237fc79a889121ae2554832896312b2257c30e907312c24364253869909b21b6475487071db23caa86ec30706f5436e4e183829dbf19dc76f8846a1b30a2c160507392b2187484e866508da41ca86bc959217e40c44c78956a12b421c8498846a1473b1442550c59bfe37f470590bb218a1fac85150739db23caa851c03512b2428c01989551e5a37fc6fe8e011c1a382c85d90732189428e01989551e5a37fc6fe8e011c1a382c01a90bb218a428c4ac509fa13a427c84a8f91210e3caa862c957131e03ca867c7330e7a0b0285dc03512b200cc4aa90bb0fe2433c84090c4a197431c86588469e873d0c6dc50d59e8636da867d0bb0fe2431401a803312aa38347008dfd219e258c4ac83b512be187424c89290c0a434483c50d3909e21344b750d18c7a257a867c03312aa42ec01a89591c1a38046fe8f2d20e642ec3f8803512b200cc4aa8e0d1c0237f479690a2a19b240447d896ea10b1a9436b50c58066255485d847f01d643148425061870a26c41bd4ee39dc64182861d0c309f9432e7788ef50da943264aa861d09321362863cee51dce1b52862d08912bd430e4ed84fea183256430e8ed89ca7402434d86d89db325642bc8ec70aed421e8438958a12b19c47788f91908628744235085a10a42ec075847f006a00dc01989551c1a00e47008e031bfa37fc6f98de71f22023c00c82ff06d6425476c896320b2394a847c9590a7215da85bcead216d394e4ac88910fe21a6c36c8e5312be2564448861d093218f481b84fd0af23b1c8474e5392b641b48098e5304fa22d44d282fd1cb20da276cd095217600d44ac803312aa38347008dfd1e5a41ce448869b20e6257c821c61d093218f448f88750c1a17347b950959c06380401b803512b237fc6fe8e0d0066255485d909512c6224482c908500723cb48218ed8a16f42dc79550438fe211fc4af81cd038a410a849d09312b13b667018e01006e00d44ac8dff1bfa38340198955217611fc84a8963112241643f8908500723cb4836895f038e073c82150959e5a1fc4851c47f2146257c30e84990c7a4232850c9052141421685d908501d611fc3f8803312aa42244af50bfa17e2552826c49508b9421601a8959210a42ec0198e0d1c0237f4826895f212a41e2843cecf1d9615d2826d0bb006a256401989550072380c6ff904d217600d44ac9085112211fc01989550d36421c4af50bd8a8e3caa84bc7d90f860b0a816c955205a420c3ec82c2a10b42ec23f8e0d1c0237f479687f1210a0ed44b19097214542164af90bb006a256401980391c0637fc8169084a09b258c85fd0592106257a845d06f0eed42ee01a80370066255401c8e031bfe3cd47968957011642ec4b1908b217e413485e895f12b222cc76c50bfa11642ec4b1895701d2022c01a8959006e00cc4aa8e0d007238047018dfd1bfe3cb48369013039e071c85f89630fda0ed44b1895912aa3cb444890592086257a85fc8b1217e3b644af50bf92b2224482c895f0c3a40dc2bc8ec71d6d42f682c895f12b2224430e90370af23b1c4598eb6a09b258c1da896312aa41644af905792b222444aa861d20c615e476389550fda427482b90af208940e61c88193070142de82b8ef30da942d6253869909b21b64847cea9201142be22f8e971e5619bc3bf4ed9912224a434d88769d6f1a6c84e86d910f2402475b8edf08be3c9a823c5c10a6d410e4ac861d0cf6258c821846508ce) (ReplayFast.packedGroup 6 0x125424b8f26a22f1a6c4448878a22b256c459901b222a19dc8895115a19a1be2889d01b1e4d44464ad859722063a44795510f90562804416510d92ae3a9c75884f8a21744042f59068a2131d444b051078bb62572882c18912d9440e4ad90811d82165a880c5ed0be2402287fc38112c543f64ab84af21f718d427b50f992c6241440688d4a1eb20144038f26a11f15e44ac50a191f2239c4ae839312c543664ab84fb20f242fe2838f2aa0cb063c0c88f24a083238c3fe88dea00b0cf41a0896c9f2319ec3c0504585ba0b7c859c4dd12a93b7e4ac814512b204740ba815ea147064403750cd8d5a1acc79350c9814a255a84ac42f00b6256a83dc31306223c9282fc33f068625b2877c7f112ad410e4b0875714021d6283cc95709f63a8c27b508d8ea62582829c78120a61dda85dc1df1e513dfe45d90809c171484291896ea03f214c427884d10a23cac28d851d12dd41de6b588551ad9426e4b08f2b08c63fc43ac50d192ba06cc4c581b6a10316544ad50df97c607a45f250938a4e14a44b7503188ce135a706c5b90b6e25ba701c95f0b96180a700ce011c0637f46ff8f2d1e6a00cc01c8e0d006e00d44aa89592062424c86f908112c60edc4ac8963076a22444aa895f0c3a126486090370c06181475a90d12026067c458887710f61a8c40989c521e23c9c84d90771fde3a6c74f85c30fe21f44282895d12c23cac1c8901f07420dfa86fd09312c640c401a803312aa3cb486f8e0b076e258c1da89591122257c30e8639206e18143048eb5093e3c9c35188b310ed382e4ab8e0b1bfa37fc7bf90bb01f1437e7058dfd1bfe256c86f90eaa1171a847935093806a256401989552126422c4af861d2119422e8499031006a00cc7068e011bfa3cb484589591122255483c869b2086257a845d093211640c401a8959006e00cc4aa8e0d00723cd47008e031bfa37fc7968deb12be187424c892521de417c83d90951142225c4aa8697102a19dc86487d90f861b3c164873d0cb5432686490cd21463b7a84ad0910c0541ee4aa895912be1874877905f124a126483d89550932256430e88150cee425485985051fde3ab4822507ba122180a849cdff1bfa382c84590f712ae263c079508b806a2564448908aa147428c42050518c3a180a845c035006625544ac908b0c3a257a845d08b20a200cc8468954a10f1e6c3ca8f2aa11b257c24c86352119422e01a895900662554845861d12bd422e828908b206200cc70680351c0237f401c9087212625544ac90ef20f6417c33d8f90a0bb151c418505f92b640541af8f07934605b2845c03312aa00dc818803512b200e479a8f2d211618744af507b915a41ea845c95f124a25544af849921164244301508b92aa126473390b312aa14143f88fef1d42422a828cdff1bfa00e470580350066255485d90eb12b62564828859f12be18742bc5051806e00d44ac8f2d1bfe37f479a80391c1600cc4aa9031217643ac4ad90ad12ae03e4105895f0c3a24948288579211a18242d085a521221a5c17c86750e72429c38490091e0e40c401989550fae12ec82f905d20093c1e783904109a940167538780a06337fc7018033007200dc01a89591bfa382c818900521ee41944b190bf1e6a43644af50e99022203c793502f88da258285cc6a30dad419683290b8a0cf2e5c5d64eb797c6078c5f25065806600e46ff8dfd1c1640c480290f71c06255401b9065006a256475b90671e6a3cb4448902f12c2439476c90e89dbf14148668f2b201219c436e8ef1109542e601a8959112242e2866c5090a16433285cce0d006a38047058dff1bfa00cc01c90311e5a380c01b9005217243dc4aa89591d6e43bc843909320ca419c84e8edf21423a4c8478f26a143433c3f590a0a17337fc6fe8e0b2062401487b8e03006600dc01a895900723cd44aa90651d6e419c85b8905219e42e44f38ea121ea1e0285cc7eb2171411648287390cf2415e3c089e70ef543de07b8956a00b00d401b803300723cd47018dff1e5a401487b50cb8c16257a820d0b7213a1fb432e90411d423caa783d09d1e0e1fb486550f792b2258c448895520b2439c831895f21ee415c7499044a1ef255426b849f208943d68638f2aa1e71d6c4b050f19d2a3ad479350718cf622ec82450cb8cba432c8204edf915a3b7a874c9550d32126c36c84d90a0a4022820c6751dba1dfa783c955216e3c1c26a50af92aa3abc75584d49dc7256c83689a52025427e4228a051091394e2a08536a05b155442050339d423aa427e505185ea255a876cd951e82365a802cdff0066255401a89591d6e401481880371c1600e47018dfd1e5a43b479a905112be25644aa889112b23b642bc85a10b4a10ac3f88635093240cc795866f205a22fc72987cd0fae425c82e896f0e7a427a828c95512b2255c07c820b12be423424f889120a143b6876895e9d6f18744af509f8f261e02816c42b0fe218d424c902d20673a847548502a14b1504793502d9e564024337869b0e0943b6802803512b200cc4aa80391e6a380c6ff861d21da1fc4841902d0c6a12643e687d10fae3fbc4b085090a0a0a3c4488ed90af23cac2d2866f20ba1e043c9896f1e8e245c85250ed806600d48028e0b1bfe37f48188f2d12ae03e4105895912aa1874846849f11224142865cea31e55414e7539052a00b))) (q (q (ReplayFast.packedGroup 6 0x3dfa88fcf2d223d394e7988e52a03f3cbc8515041a082258a705c84d109e382c80f52699e7e1e743fc52678fc21fb43f590c9059140c64aa849f20614136797904c9f0f3e1c4ac52659f5a1902931c90512c624240ce837a9f033cec7c04fe99e623fa27fdcffb12c549862d58183161e2c34289850d22fe04344aa4f4786b23d1c17983b30791497e4aa84d913c63fba92ec95d0bca27942f1525b92b2056c4cf815ca4b3258c1c189c506fd42d685a90f6a06740cc4ab52579e6e027a92ac59712b5494e1c18962a4a30dec4b1524f870a258a926c5e112b9492e2ef895ca4933cf432752478b32256a922c59b12b5490e2bf8958a4830aa44b0523f9e66196a7a0cf41119548f679d86949e8b3d141e0523b819e255291cc4d712a948de26a8954a46b13644aa52338c0e257a918c60312bd48be79b8492a45b1d644b0522b8eaa2582914cf5512a61562913cf33043948963ab8960a4473cd422652219e7e1fe290fc1b312b948767988114a43706c44ae52198556258290bc2af12c1485679f8304a4270ab44b052119e7215c2907cf2f00dd48360648954a417034c4aa520981962552903c0cd12a948160688954a4073cb4018520182da256a8ffcf39027d47f67a0836ea3f705a44ad51f982c225628fbc15b12b147d679a8064a3e7055c4ac51f182ba25628f7c15f12b147b67988536a3d73cf410951e9835e25728f3c1b912b947960db895ca3c706d44ae51e18af625628efc57512b147762be8958a3b715dc4ac51d99e8a24c28ebc8d912c5475646e8962a3a73d1c49d51d191aa258a8e7c60912bd47362ee895ca397237c4b151c991b6258a8e3c8d712c547160788956a3870df44b151c189fa255a8dfcf2f08b946f62808956a37713dc4ab51b989fe255a8dbc4f912ad46d6305895ea36713ec4ab51b18c0a257a8d6c60112bd46be7a383c8a2af0c7c190896c9ec322748508826a31f011c20989589f673ecc8c78b1716322c3c5868f6d1ec2463c58b8f6d161a2c3c58c850d15f22bf4573915715963d6c5664f6192aa040c57b8afd15ce455c7aecacb015a2b328c7d18f1eba2be457b8f611eba2bdc8d7918f235a455c5748acf1f4a44f48a28fa11ea6454c7cf8a61130a298a8d7cf5d15ee463c4aa8ae315ce46b48ab4f6195c22b9c7b09156a35b2b2c0538acca35733e48438cfaa353180c4af4e0392be187470151a782b225628d2c25d04c63c928d1c0b1015e3c928d0c9550c2e11c47fe519f85c61eec16250178cf6405a8cec95b029604bc7bb504b92b604a40ba906c9c132e442d38b929c1f383c704904aa33703d44ab51999e5a1a7421483f69f13256c2cf8f88a32f1e743cf896ea32b22bc8c9c87b141621ca8a9d15314e93d767ae8b00a28f451c6d45191a28e369a8c7cf5d160545168a28aa0a27b44f4558518d92c219ac3e98752a3172584171866b0eb546266c688b11b1d461e65482851955461667c878d19f5460e04487e512ad460636f86dd113a10444ac804712a945fe2d881871e5645f679d8f28a2f7307c7d68c1ca2f32fcc5e78bd6a2ef32a43878caaa2eb0b044c982caa2e718d43005171895e1802713ce291c4e3dda8b7cff3070d425684a842d12ad45b623787d3225f40248978f2aa2d705bc4ad5169858e26e416051679166433443951658f121e144b751638e461c9c7fccff912c545864aa80d31306033a8afc1db03ad457616782ef0595456e1ae8145067545663548f6988061b5a7d6c95f1f5a083c31c895a9f5b18f44ab5061a0c2258a7b3c95b115e406a7b5c95d1f5643427abc9591f5607c40ac4f65832625727b1ce871d1e1b527b7c2b10f1a25827d4cf2d07ed3eae08f854d12b13d2e34d88890dbd3d664ae85e513e617827a6c5430bb93d4639687291e4d45568aa8f511e9a3d647da8b3f1e963eac7d48f6f1ec63d947ab8b1f161a2c845658f6b1ece2b345658b0f161a2a7454f80b3096a25527b3caa515723d9c5668acb161e2c345568aaf01ae138c4ab4f67958e2ad45628adb15de3d9c5824fa99f522b547d68f6d15d53eae7d68f6d1f562bbc5838f6f16413d465ae8b66a2ab2dec5bc915516d23d445b551559f6a2cec7de8fc51ebf2d745b24fb59f6a3d7c7ae8b0722aa3eac5784f5f963a3d745808af715f22c6c587899d16193d768aa8aed15d63dac8abcfa715a145567d38fa915ad3e9e7d3915522ae3d747af91531ed1455e8a28aa2a2ab44f45595153a2a6255c538842d14e5454e538909514e545466158f3d1859453e6328f3b18cd4536639869f18e9452e8a589571a4e0be4694514b9a4e1fc469451499b0e227c6c251479b4a42846d14fa39b8a3d146e34f4f9b9a3d1c6e74fab9f522b6c7d5913d1eca2ada7d4cfa91e9e45147d14f4fa27a2ad28a2ca9d228a2a747a7895500fe2a7a8a2c95d153e3d3c8128954a287315c33e8c58a2832574472913f8a96177289ecaad21c62aba89dcb0d161e149428f8f2aa273328c65b8cb9195232ac64e89bf192944de37686e7109544d61ff84d6a26719a43ad5131880e15fa897c6650dbd44b63e787c912dd44ae85088cd070944a638186fd1dd6108479551238e22448a893c87b141a21d2892c5e312b940be4aa82df05aa40bc7fe51238e2e3caa890c88b10f1447e24b83ff07ed44762738ffca2373d5487181d0a233) (ReplayFast.packedGroup 6 0x19bc3c0536592aa102436c933b1d1e2784859536388ca46fa9b0c8271d9620ba9afc40b0db23a44847535d87fa3ea29add1bd13ce46ca9acc88926af19ac745c6d71d161b7a839c9611fb23fc42379072a6ab102428390b2a6a73fc4795866524594d4644487fb26694d3e4ab850508f647029a6c39123854d2e4b0866b11ee42329a4c40d113a1b5a9a3c47d237d4d161a7833aa68725543e8840d267d4d06283906aa67f2554238862324714cf6335854b1ec14cee7478e8b24694ce68e68eab22494cde4aa850508d63ff299ad2fd260540be4b088f723193f6e7ed82dd0a0a40ba999c61521954cc605480ab1e494cbe30a860ca65b22f41ae86f8a6573ea47935329833a066c96b4f6591c6258c85088f71eca43fa993c199032e4b5a992c4011f514c8e0a38f24a643255470592fd080e497a98fc96f21a62254415531d8c6218ec869531ba0f246cc74792fca6331be437e8ee722214c5e2018fa8a62b046c989c13124394c4608d930f82824872986cea51d5e4702985c8f70cd620a2968c9610cd64b42984c95508da14147fe5307895e25543df846d0a0a18747fe53059e5640243388702a60720bc41686670a923caa778c82d1de2209a980c7ff10023c9a97fc661247d4196792906524e14bf642888531e554bee4ad92f320453d267a48954a5f33eb4919501392b205e4021925a9e0f256c7839012a5ef222c43f52f584aa02ac96e52f383fe08144b652f18446489a977c03b0156050c90152ed92c60e440cc90fea07340e44b152eba4a24ba60ce819b1e494b9e0cd812f24394b96187830d1e494b8e8f989a9234d4b860ba81791e514b7e4ac81f10236469a96ec03d029a480a96dc4ab237d4b6617587d312c14b5e13282671e494b56404880b1e4d4b4e33a923ea5a325843dd908ca59f01ec91d52cd9a9a3582965cd4d1ab945166a18d1f22894b2667e8d0ea58f335467752c599aa33a2961ccaf19894b066428c98a29f321464f5151a2a2453a93ccbe917f94a065f48c02a4ef49dc5e94fc9977e2f4a7e3cbbf17b13ebe7d78baca2a7454c5c44fc396de2e2293fd15317054a165b78b82a5134a1c9448cfea50f4a0c9438ceaa5074a0c9428cd6a50745ec9418cc6a2f7450c8bd8cb0a28745348a18c9aa29b453493f8fc31f8e313a8a6d14d190d49fe93f8fc92502305293fd27d24fe2ffa93ed27b24fa2faa93dd27724f62f5293bd27724f22f0293bcfaf24ee2eba7d7cfb71f5e2e627dbd1531f6e2e127bacf2f1bda3f4c7ba51539f7e454c5b850299bd2379c7968055205200c28bfc5ab030645fa823c8011e6215542a19046a57f1fd421b52bd9182156a95dc92b0869451e10881229f470ef411f5149877a06327d3c3bb04553ed67da8fa6a27b3ed457e913d22922c527dfcfb51f7e3e8c57f50eda1da451a945d28b228d4ae66b48d78a56f35a46bb52b59ace35da959cd491ab14ac66a48d56a55f345c7a952ad99ee342a955ccf51a154aa667b8d08a54f33d468452a5999a338a951cca519754a866538cbaa53f329c65e529d9f6232427becc091ef94a6e6058f7ca5332f7c5fa529797c22fda94acbb517954a4e5db8bcca2ab45545d25291a2aa2e8a7d3cafd1f7d3ed67da8fa715a53ed65678ae89f9f36f47e74fb39b763f3a7decdbd1b813f166dd8dc0a51f4a3c5c64f5fa51e2e2a8aad28f22aa2e3a7e0cfc116e54a3e9478f5f1f8a3ef47d98fb516794a3e7e08b76a51b3f045ba4fcf9b7e3f3a7a1cdb11e85451e6d09146a323367c8c850ed9b0643b2945cd8121d93e7e6bf8f9ea29735f47cf4f539a4a3d4a7d0cd231f4141f6690907d229634b283ed07d1a714a26673928799a64a166619283995a45ee64b9143a29a320a7d8cc551f613ee66298fb89f7731447dd514f989a3f0a8a6cfc7229a453c625914318b5453e8a78c68a29b453463b4f7d98363df27e6cc191f993f2e60b8fcaa2a3304c7e44fc7a5023f1c8a88c1122f630828a8d151185d4a065fd927f97ce49f65e8927b977a49e65d59277972a3ebe5c08fb7a2a62db27dfcb132279454e8a491531f7e3edc59a8b111f5d454e5ae8b5ea2932bec7d1cacf15c93e965318fa49e9f29847d24fcf9f9e3d3c7d18dca9e9f3d3c6e94fcf9f9e45247d18dc8a2933d3c6e850eda1da364c8a48d8aa1db43b46cd4f9f9f3e36448a48d889f3f43b46cc4f539ea6452c6984f53a0fa34f27d0cfa1229634ba7d0d07d1a7545168a2914b1a55451683e8d369f633ec48a2914318c545168a78c709f63453463f4fb99f723ec48a18c609f63453c6374fb9a29a31f27ddcfbb1f72450c62f4fb9a29e31b27ddd14d18f53f0e7e18fbb228631727ddd14f18d53f0e8a68c789efb3df47e1917b18513f0e8a88c369f9b3f347e1917b184d3f0e8a88c349f973f2c7e1917b18493f0e8a88c329f933f247e1917b18453f0e8a88c309f833f047e18fb316723eea7e0cb5d16c544f689e8fc11f723ec459b513d96ba2d827d2cfa5227a45147d08f531f3e454a7d5c54f1f56257293ac40f231e2552808cf3d202149ce79e860f20213e461d08f90a1473cbc04490a2a4e33cc40a5812f0229462e16c918aa1df3cbc039806ea2e3257c31a9170a4df49bc17c90eea4df1e84163513192b2168c898526d9e5e0284044806ea4d72564445854d0af93dfe029895b085e)) (q (ReplayFast.packedGroup 6 0x41c2a5ac1d7131e074aa59c95b2402261c8b554b192ba046c0f8921aa94b529499c54af912221faa56c889260545068a0895ca957080c7bb54a98ffa241447054a79f5647c2a52c6150c3647da8a0c5c52281528e1da8fd4a94345dc6594ef38dbe3a2c7798f2aa93f2e445c98183030e3ca285fc505217d38be90d8e2f23c5527621591b2a93703fc080896ca9330464093921ca5db25642a5888b23b5525e4b1949706264bb483d549792c60e44929924f032e3f4a976cfd325d952567da8fbf28362bda7ebcfd72721524e2568427262d4fde4ad88bb20364fdc82454918cc23d82a47c3912481523605289551eb646d2a45c7cd0fae25ba8a2c8a90e164efaa05c961281648aa957c95f094e248c8d45383893246d27e0d3e116fe256c4ac8b6b27b63f045c38b9aa31346249c153b9a7724aba7a7cf4f2772451283ed3b920f94a369f0928ca2a34eec8a8514da7c24eec7d2914d193d3eee9dd8fbaa4fb4f847d2927d18053ee69dd8fb8a53b4eec94e4f5fa7c23d7aa44d3e11f81454e7d293e122a54a3e9f0928ea5073e949dd93e1250633a28a1d3e127763e948a15277a7c23e9493b527ba7c23e9493d52879f4a4eec9f09286a2f73e949f093bb22f6331293fcfa527c249faa43cfa527c249f45fe4fafa7c23e947d74fb7a7c23e947db4fbfa7c23e947df4fb5a7c23e947da5295a5224a52949d29125254a2e8c4928aa1db46248764f9fa3123e7a8a5d18922954ace7a792b2a5633d3c9584fa1a7723e827a9d3b91a323d4aa42cf4f1a89520e7a78d46a903127c2518f26a8ff1f5c8ec547d87460d4c17b8209076646baa3dc95501fa01049054f73893e128c7b95479826648728b9d17312bd51de09a81d6a8eb125c992547397e245e475b8bb9178551c6440888712dd51964ab8e6d083e4362898c9592262101c2d19464a8df17cc2f78f2aa8db3cac97e8671108d51ae02a8f24a40b48144c0923aa78719dc9e15469a45627f491253f191c64fc2a33c959248651964f8908ea8c747ec4d5906ca8c321b4918545f885622ec37c5025a04a01fc4ae545d84a6095c792545b961e14345864f5d95962b347ae849d12a951667d5854b23cd515e3fe92fd1059515683b8d72a8a719a4795545192b20ffca27c62323b550766b5941d1ad951367d293e11f6e419c7d78e0916fd512e0f89208a8931f843db544780fa01fc846520792aa481c4c59204a88b10641fd8fa8a887257403c81df23cd510609a916aa87f461c64e8c81191150f67a1919121aa509aa1dc7ed24de0b2c05492d6a8730edc8d6509fa13e19ec86988b7108150de34b869d1e4d50d6165937d04b64cc2a19c69b10f150c6444887ca85f187430a895522ab01f44ae54258cc6209aa16c7ed0fc24392948d3e1252250b45be942b284a4552a16cf5f22a950ae9ed8b689e9f34fc4098d40a7c32cc47d58b329f4b3e949f0895508223d3a9dccd1d1a364ee4a14c7d912a9509e6e18fcea84b3f049475353a6a62582a11c355067550867048b6aa83f012c7009202a83b218442f8f2aa8372c3c0818b0c9dd73bac424541980a61f9c4ab541785b20b32a0acef31dce1de2772c05528253bbe7778ee50f01504e01d9202a8233a0c74691b6a81f470474091baa6073cac98186671dea1b7a9aac9550a0e10249aa89e124695036284850b12dd4d569aa8954a817278c879540992ae3cac21090d8a80f256c459842b263150164ae8e6b1cde15249818ed12249500e1ab833aa803256444e854b20c54ffe459842b0df13bb636c8eed0dad3b268e68ec924994ff611b9226a7f73bcc773877aa7f300fc90153f78cee3c9a775ceeb10814fd6288850f12dd4fce8048f2b0cce1b7a9f8c7fd23ad4ec69d886dea7df24149eb4f8792b2167c2a28f8713b2490a9cfc085273d4fb62cf8f2aa72b1ddc9ca87811d4e3caa9f5c54b10614fa67548ea1236d4f9e6af8d6ea7cb2e440c08b92a27b38245bf92849edb2e6c5ce93db16d24a127dacfb51eda44f277fceff12dd4f8e44486db13ae3d2a9f0cf4f231e3e929efcc8919394f765c885b517254f6e5c8817d17254f66746908ea6eb1c349ba53d79fe2415c80c867308f63caa9eac78b08f61df29e9cd4f1abd4f467e28fb2a79f2e442d88b92a79b1c349bc53cb90324f0a9e4d0f31d5a42329e3c803278b19ac4449360a787197c91f53c184c2096c79253bf8dfa280c37f50ad912242b29decb910b562e4a9ddcc470cda31229dccd1b25b234729dbc7811d4e1dda9dac66b10614ece5f185ef17c94ec64ec86dca75f15244298824a75b19ac7a553ab88d23c9a9d4cb0f161a04340878f28a74f47b479353a59d9644929d1c46924554e866788d04a73f01c4907539d9cda39a47429110a7370bd44ab539980ae4bba9cbc239244d4e5633787811de61c0a9c9d0091e5619bc381539185b20b0a9c7c5431e4d4e368ed8e8923b94e2e44e8ffea713358c6b9538785ea45d29c2c67b115a1c0a7b7cf6f1e514e0e945914b1e8646447e290d51f654e067428e8f236d4dfe33a8661100a48fa9bec2c713760b0a9bdcbc317ad4dd69ba8a0326f54de62059378a6f7108c45986fea6f322449bbc6d913fa1b6a9bac42311661bf29b9c469237d4dc62159070a6df3a9c7c8536da0123cac3338f4aa6d711bc3ae536988063c9a9b3cff11e56) (q (ReplayFast.packedGroup 6 0x3f369478fcca5374a3c94d4f7da51e3df28a1d28f228545ee947917aabcf18d492a55e592be247c70152b99ab63ec46b192b9231241dc6b955e38162014c90155e187423e32aefc9630d6622cc3f58ff924a20e8433d8e1908fa43348748555108157761c4838d2add576e1c68f44abb304d418e55d7881a2562aeac96311d21c8c8eb55d392b610ac84055d19d5a1d2c3a48ef2ab9f1094ac9551192b6108ca88546fa8de078c4ae55bb92b6154c2d49244ab83570450b95baab9b2e442dd8b92a7674ecc75b895cab97256c21586352205572665487191955571e5f68bef1d6e2ee47e454fda71a53f48ee55c58f163a843bf55c3871e3d12ae0c74d0e962092adfc6b12b7b10a437c55bb8e9a1d2c41355b99082285c42155b78f163a843be55b5a0ee35baad9c8e3295156c692195af93b247729a9ce6d1ce24d4a9b3d3d526cd56b6308861f12dd5696ad28960ab573cec79555a986aa0c72ad3c47d23753f664b08fd908da5582ad2d4cd1fb1558e4b087872ac5568e97e8673109556860f081db12d9567e3a3951e9be337c46f58ff2ab3b3d540eb559b83ba04b4a5a559992c61cf48e8559792be247ca77555592aa55544ea9308a51f303caa18c0ca5674acc9479595170d4a3e9478b9eab2b2e445c98b7f135e2df2ac9c4a3264956461da958f85164e42ac6c54b0cd6562e4128a17104d5626429896125fa11b47ec55878a26146479555858932255aac1c18f061651e2ac0c959231e07c48fc557f8466489a711c07b241a388c90950dd8b8a171c4b1839f05160ed486e52ed92b21854976557d8d4a1fecabdc8af111221faabcc9631fa64d32772c1491dc95356a6a8f74aaef20a44ff882caaeb256c0a28f76aae706542e3895caae312ac2568f26aadf05ec0bb896ca4af200c84888e09c331ddc50887789c4b1fb43f082ca9c3b38747128e1924ad55b65cd8e092ad72dac7e1895917362e749ed8b7d2509556e126955aaad30cfc9a24fd58e7a3f52ab3d485230a3402aafc959080e557aab2c9590b3e151c8ee55638cd2502aab0cff11e5619cc3c0555f9d06519aaaed44525f9556e16a82caaab3104436b55578cc24d22aaad55512a9546eaa5951aaaab11b428290b2a8a7238c97e94572982151ca2955539ade3e7aaa8c3951e894a5e94b8bcf17b5553e4728826aa9b1eec39587b6aa9748d47549238aa930edc4b14f05904e3c144154fbba142238c47b94e512b93d764ab8af71eba3ed2a41ce8f1d0a46e298ec957263a4c6a7a9cf5329054ac67a992b09f973f2c7dd4f5f9ebe2e7a959d28f1741520ea4192b29f63520c6aa4fb99f724eec7d88c92aa8f3ee464755459f7232327d0cd151f41550eaa181f512ba18ac0fe8954aa872564313895d03f218b44aa55199cd65462a8ecdef2a3954a63e89528a9ef3994a7b538392be18d49c154659cd65192772c0a31dc9512e200895508061014a258958a7871a5c9e153cb8d464f2a9bfc6a326fd550624c86310a1246ca999d33312bd54fe2e1846925b54c560a09314a5bb096496e4f759bce3dd2a93c25d2a4d51d63549474aa0b014ca82511f884a447aa9ec40323314c4e1859312a8d351a44b05463a8c6256aa9dc3b72142233c87f4f958cda3e52a9cc66d129a08927e1d28d1f854b3e9678954aa6f255c043919aaa6b1ae435b8f26a39724148e54eed91223bb2a99c66b11121b5aa98c7eb12ad472647491c8aa5f17148e3552d92c641ec8e1552988e254a2a95c4090db954a633588f70eb94fc64b18723120a4fc2a93c30927f954966898fa0aa4710ac840552192b622bc881551f8e4a11f480c551da5ca4ff2a8dceed1e55546697e85491051545e4ac83ff25d954562a191eca8eb1094a3a5513884a4c92a7bce610e4219e4a7b4f8f901a22b47c7504d88ce4132a88c5a3248d543e47a91d8aa1b0fe47d4550b85ea0b32a84d27523b53d6e0568f5b12a9541e3359348a1ef255c8cd898721ed4ee69dc92b0aa0b028c0a19412aa073edc7d7906727b62df2a7dd4fb230a258270dc7bf12c1386670c8e1b23c53e5e3368f96aa031fec45692f6a0fb3404a42d4851a2241f2710c8591ad9389670f8e2523c5387670e8e2123c553fe4aa8ffd13aa42ca9f6c5a327d953f67678f2aa9f733e415a8cfa9bef37e46fb8b0f161a4ea4083895528b6255aa2ad0bf0a05509e6a58d4f1aca4ae49458f43284e43548c89455229553e647891d8a9ef43d4331923ea9eb3a0c79554f3995226fc65552c9a5923d3a845c6a721153db69468b7f170e3db44ad54f18f7e1eda803c67b200d53be4af91ad13d6473aa76c1030a3e25527c6c8ad1f1948169028954a9d7152c4458826a09f2f5c5f6544f92b21034a27549592aa2b8ca4a50dfa1be413c4b650bb83ba42eaa74c28b07220e1aa73c547104d53964b1839f03264962a71c7310e6a3c9aa70c8e528ad430e8618956a083241482054df844609daa6ec42929b70ffc7d454d98236058aa6bcbe328de2f92a6ac0a101463c92a69d4831aa553461ae8f76a99f186444c91d8a99b11b479554cb896612c4793531382964c4aa64cfab1049531e7aa921ca98b212c4fa8844a987013c85a54c191c61ff4a5d54bf8c3a185c4ac811b12b93d2630b8471247140968128f48a97b171447488e0a97720a44f8882ea97319e491f54b78fc2) (ReplayFast.packedGroup 6 0x5194795847b269e46f43b584252c622102a32c95728ca107c3b691bcacf7257c1978331065a258cb4f82992d4e55cc92891c31d3e59ec197832d12c65a7c14c96a72d3a55cc196832f12c60a649288f5b115a11b4b58569d865e0cb4ab9934d12c65a7c14c96a72d3a4942b3dc95d08e217047ef90cd0e3e19ecb4e967b054659f44ab56b18ff63a7c39083a10cf63e344258eb925fa3f7c86696a4ad3b1fec74f829906620cbc38f8a11074219ec7c68eb91fbe4334b3d89572cfa1f643359108ad4f55cc7fc569f865e0cb4ab9969f08e225749a69563115a3a5423696a72d3a1fec4ad967913c656947ad96aaad5f42fca32841f2d5b279c8de56ab911219acb31960729ee543420d8f26ad3b258cab9832d06660cbc456835512be3fe414a931912ae02c48d1811b27c14c664ad842b0c6a1fac84093191d724332b53c32f065a55ccb4f847112ba4d344f18e9512c63d6c1928331066622b4a0196a7052e0a54b4e87fb1e5a222433593c32cc63c9ab4ecff302365a72b54c295052e3fcc08d9064ad4f258cab992512b131fecac483a11f1a3ae486694f71e4e5a9620e950daa1a3c9a947ccf12d32341466c928eabbf19ecaef966cad47255c3f5895b085646ec74d93d1a19a4f42b50c11b24393e964b183151f4a418408d8ff29f4b258c18b8315243a3e92b4fd573065a0cbc4af87d1111219acb31908d0eba4d344ae85c32c0e53dc3fd878b2c064cd4ac983f91d0a1b82b4ec32d20c95a6e94490b31cfe3a2492a52899d023a3492a53e192c63feca3c8ff29f4b3fcc83055898cf60e84ac4884aa69b258c145934ca7774ddc204912e9e9f3cdc79553d192b610ac3f59079280d4f2e391867927955a1e70096869e8316bc7a04ee99dd2211a86ac6ff13ba1c0a77fc7151e553be677c8efea3233e7c87691911e8643549e855b59ab6357cada528f99da549468094d3290a358c6a78d731abe43b46b78f431f3e4f44a81d19121a95866406890511c14ae6aa19230ac9f593c95c5641ac825864a81564dac9a5864b20928f1e9e4eec7d293e12512343aa13d64f284d5136b20961928994626b279188a5875934961514dac825864947914ca4fb5864b20927ca54b593495250e1ac9a43828a9d61922a54a0eb2696192c824a3c9415277ac32590493b527bac32590493d5287ac9a5904b0c928f250d49feb0c927ea90f5864b2094869f5f5864b208fae9f6f58647db4fb5ac323ed2833d64120cd4a56b209294a52359049488bb517993d0eb278f42a1ab593c86a5699ac9a3322b4bd64117655a56b208bb0ad2759346655691923e22b4401888910fd5a3e444891f10061a6c862568d923e172c2e690cd10fd4d2e3e8934aaccf1abcb33568b924e129c91856898fd6109c37c4eeb8812100479590e91dd5403e33d884aa217442c8079068ad0f0124901568592c6493c4d991c2ad07242470c568192ae0bd416054758c2e1704b01948128ea100499284e112ae48e484a810305ea029485a567fa1424732b3ec2c3132e0b2ab3dc4270fd64cb2b3cc55310a65042b3bd0291fe559d6ab991a8a05300fc0589028ace700fcaf1567192ae1fac996842128123fc42779018aa6f08040829536acdf3eac883566d8fd64ffab35c125243959a68d182c0accf1efc49384a72891599649384a70c1950264ab84990fd64d3ca04517b8c2e1efc253906aa2875904b26961922864b0ca79917aa87b593c876943cacc73ad475e8826acc3580c99954c99f5620a450c94c8acbf134436b515591c623948aa8960acbb150caa7565bac82586493f906728563ebab2cc95b085622cc92a565788324d72940d2811f95595684a8f76aca74284335882eabff19acaff5651822e4872a79d4f31929593e6d589091b59593665f964d197e1c9c660564d92c20a3c6605293ac822ecc949517997ba45e2b25c46b2c93590c7f753a592c6247c40691d49fdf3ff44eb8feea7373d6c24c939b21c93b4676893a4ac8f3d8c7478a0b0db941ae2ea91a124723a1c8355645876e48c2b21d1cd20d64932b20cba72ae62ea2a39cbcf17b651cab1fd1b309863ea2af4cd5f1a0257a2b1ec2dd2c4558ee8d18956ac73534c6b156378d561ac4793563590a220ba991c149264558263399608ac6749e48a856319d723c9ab17c85129753b9e7738ef5298958b65f181e717c958ae4ae8bbb1d6e2f0c82756299dd23bdca62544392ba07c4a215627859226f4163562585ea0294162562385ea029416455fd894e57f2b10cf2729c648fab0fd0cd277d587614c82c0ac371f0c3ec82caa92b58644ab8af728b63eda7dfd6191f7e5252b0ccacb1eb62b32ae3cbc517ae571aab9d57312bd585e21587eb0e095856aa28ca0ac2725843e884712211584631b896eac1f19cca628e711cda4bf2b06d49b2169582e16c80a5058d582674f8e9b0ef5581e35186a91e4d5816444882eac0717042e18f26ac0325848848a1324553efe7df8fb528b62be2affc9610f7643caafec61d236157ee812807d245550464238a0710913d9e4ab895b083e3d9c7f38f2708fa5042afccfab104d57de0a5814d1fe557d617782d3058957ce0a481471fe557c64b1830729c957be4af8617235157b64af85c5235157ae7e58bed180157a6a428d4ea42f3eac8d34e1fa482387c90b4fcba51e3f2a8a8d28f22a1))))) (q (q (q (ReplayFast.packedGroup 6 0x4682ac4c9630fd619ecb3395730586470c92887d921420e847b69588aadb255c7d296a92ce6578c20887d12d4d5ac614c8325065a0cc4199832f280622b4b3396b114220b0c23687d90cd64422b53c8890cd61a6c36b4fa58cf6599cab9896305820b0c8e192510fda1f6485083a12b123a6c70c532d86620ccc4388865265a4254a63d3f924064b9e20892db8fa219ac36b4f6d88fa3862b3dd67b1eda257c96d880311c61cf448f890511c14b6e96d895712be02c40528f6d2cf63d6c1968333115a258c14582991fe64b9ca638f5b2cf64b6c4ab80a525ce256c45687fb06660cb40588f6d12c63fcc0cb96a11eaa0cbc7d294112d4e2eec57c8fb5251a2df45c3956d2d2a2f0c570967910a244ec93f948d1f8e2fe495992932d2e2f2494b8f7d22f230147e68fb91ab641dc8c2828b199e33946ce82bf1a1a352c75b8dff1eb659ec96d8957014a4b9c4ad88ad0ff60ccc19680b11eda258c7f981972d423d541978fa528225a9cb3c811b12be0a6414582b72ad24284478951324a6550c95c81c11232586490f4dff97da32546008fcb2a8e2f3c6508fc9253e49e48708dfea98f257423888f70c2e3fbcab191cd2c863eac7468e81248e066ca634dffa2a25ae6953928f27724ad2b0cce0b204a3fbab53c95f08e2185caf78fef1232244c705556986b20cb4199832f066255a4427884d12be256c19288ad2d4e550c0f581f3257246d448c89130c5e382c4b78fef1e7e4094ad0896d0716487ab53c84f109a21444af895b2b865a9c48c89131c1658642fa862f1fde25bc8128f3f2b42479ab0cc95f236a420492286131d0625bc3e595a4ad4f257c8d491ad0c42184c31b896f22ca3cfc3e595a1208640948f352e79eda258c96d895701623fcc4af967b065a0ccc97392db12ae02c47b689631fe6257c0cb96a6a5cf257423888f70c2e47347d592e6a5b73db4b3d92db0e7a238c4af891f2c314b6e7b6967b064a0ccc4b1828b05324b6c4ae88f72ac65ae430b895ead73257447b84711eb63d648e693411f56152cb5c8feeaa27428447b92530382479296dcf6d12c60a64b3d8f5b064a0ccc4af92db2a26258c0c996a6aa27256c8b9938310e221b4aa1861d2a2653dc7938f310aaa3fcc6ff91eca5b7119c23e92da9bff37fc90b56a79eda258c14c828b065a0c941988333065e500cb5383a1140e1fec92c90a12d52558c058866b0d36581442996709edb59ec7ad8f6d12ba3bdc4af891f0c2e48c293bc95f123e57ba77bcf6d2cf63bdcb3d8f6d12b649dc192832d06620ccc19794030ff6258c4ae88f708e23d6c456819b12be185c8da8f591d9247347d5854b2d723fbc9a189572346489c33e8ed3109621448bd4ef792ba23dc2388f5b065a0cc4197895f2bde185c493886510da4e0c7ac91cd12ae0294b3e87d92d0a41ac151866922123bdc417517ba2f6596a769c5431da6185c78892650c864af4914941110a2382c3ea906aa6872574283850526a15ae605c96b8a4ef0cb4197896324a20c94196833106660cbca0188ad0ff60e8433d884b10a2257447b84711eb6257c30b96671eb2473493b91b50cf60e843f592311c3221c4277932ca4ef255c052965bacfa1f648354f6d92be3db4b3d891f2b654686444869b10fd577e0cb96a0ab671c8cad94f6d92be3db45be895b065e0cb483083151ab636744b190770ff659ec7ad8d4b06620ccc4568ce5230a59e41d0867b1f1a599c4258f551a1a2f3c42881931d6e44ecb18934d015e0294058967d199e2fe457087d91f7e4a349598b8725265a5cab692992d2a3df45e49473180a3f347dc96a11e4a489c13d8c952bbe2be493f94ef1232244c70591a1177658ac6008fcb2a8e328494f90e1254e4ee495a965b251d53be42685550cf646a4a7786210c2618dc2c590d322ca1f747c886f90d663f7ab2dd15124f23f24a46d06728425902b5bc7ef23a53db67b6832f065a418418a89630ff659ec7ad88ad074219ec7c6884b0b1e1634b5b895712be52348d686210c2621c448c90d30fba4cb27b6d6b715f23ed47b6969512ae2fe4197895f014a2dfc1ae832d20c20c546ad896320ee1fec7ad8d4b115a33948c283a10cf6212c42888532276599c68693db1ebe4a4cb4b8bc9252e3df4570965b178a45e46028fcd1f7232546ce8963179e064c75b95c7269a30046678fcb2a8e328494f90e1254e4ee495a928f22a249e47e4927717764d0c5b556678e3e599ab5dc7d120124eb2b5cc0b7234d4a3e64a8c8b22723274b4994a119ba4a3ab5bc35d065e0cb4830831512c61fec45683a10cf61fac4258e1910a2214c23d8f2b08424122b3dd67b12bd594609296509ecf256c4ab841f2d5a3d9ab5ac66b2119515e7358e6f0a92515ab59c6692c6948fe3318677247d5a76b3c969faac65692b48c6632119543620d950cacf759ec2e585cd219a5a42ae9c5ab0b623caab51c9572d463ae4ae955838236560ab3dc95f115a0ccc196957312c60cbcb3d90a124a623dc4ae91c3052a0e7c3fd83a12d4e256cb3c867b1f1a212c7aa88512d3e58c64ab863528115a9e3fd829505320cb4456867b1f1a212c7aa885110a64c448d1895f0d3659c2b4fd6a1234559ee4af967b12b60cbc19689632d3e0a64b53957312c60a643fd92511d3e0e847c68eb9219a3f7c2149592a8cb3a7c4ab8635217e) (ReplayFast.packedGroup 6 0x129c24f89eb0ff60b0416187ed1c863934979895d08e247342a196a8a7c3256c4af96852142258c251849f13d643d49f0906112ba11c48e68543290243347a0cfdf2ad94f8624f84a321ea0e7caf085552d53520486694f6a5e70c94196833106660cbca01867b06b65a144b1906103260e2c1d095e11c323d5487192f2a1bf437c4af5293a6b24d4286fc96321be0a2c14c929326962572949cd4b2cf6258c6ce8fa521be4a4c14c828b115a5aa43fd967927c2188430987d1111219ac34d91a112323d04821846d099240243705589a24648829f0c8ad2d52352cb3d89631b3a3e9486f92930ff659e414c828b235221c448c891310ca53dc9f0862f0fa219ac7a0904321e6119cac48f2708524c929f0cfa523695aa6b3d896321be599c6a58d9d1f4a4a4cb54819305320a2c196833106660cbc456835527c23eecab195590c42184c3e888890cd61a6c9ba94c72816569484a87850f12440c8a29610aab30cbc45683332cf6258c86f8d4b1b3a3e94949828b05320cb47dd956303264f841aa8331235246d4a3088711232244c432862f298e42549df87d10cd64dd4b02906910b65692b54c32d06620ccc19788ad2d5255643fd867b265a4682949cb7f12b64f6c7af969725260c94196833106660cbca01867b20ee0d7464a8d5b2cce34348c2828b199e33945e78eb72d522fe494c8f7d2ab241ac873861716d63f045dd9695178e51ccb158c0518023f347e58fb92a8e328494f90e1254e4ee495a928f22a249e47e48f5d20cd41ae99692309ebb4a147ae8fbf2a0a2b82aacc7ed0fd60b144ab87d92ce6578c444866b0d36556286fd0df20d625742388fa50c2e3d64724967b1d3e0cc41979675236a5a2c4388919122618bc16087ed270a44048349384a1bf41ac5dc929512ba11c47d288f70c2e47342a58b6b29124accb4b8bc7252e3f04b4a8bc322f24a6c5e78bd717f246d46028fcd1f722fe4197832d2d0a0c94198833312b6500c83b8d5b27b60d6c1a88b7f2cf63a7c64a8d9d1a9622b48c296670cf6343416082c30fda390c1518e4d199e437c5f68c011f96551c650929f21c253bc7ae8fb51c9e2be2a77d28520ce3f2493c9151191644e4b498cdd25524ee495a8ce5251d5a2e30b968a9c9f13cc824506b9c92064c4b14e49865a0cbc8e192511c924284b3d8fa51d3e258c19888ad1ff61fec33d966707420b04161884b0fda1f6472182a31c9a21444298e1920d61fecaf0867b0742386487188ad10963d5472792f312b61554a7788710df2108c2148fdf2d3941ae4ae84710c2e3d648e6906b1d4a207c411869b05ba44bc38693e2a5e70d44979960fab42076274fc331065e09f4b3382c0ab131fec2aa9411104247b2a46d27f29193a767f8846d20855a0624c84a72d013e967d28e9d115a257c25185ff21ea468291fce9d0946170487a9603219a55b27d2c9631f4a257491f828b05324d2a91fd23f1f4a2574ac4895b2ae6258cb3d832d06620cbc45692511d3e257c3fd88ad065e0cc4238967b0b82170cb0787d10cd6581ca5c94749d3f55cc92887fb12c63a7c6ff895ea47f3e944ae8963247e0a2c14c934aa47f55cc1978ffa9f4b22b44b18fa506660cb4ac4832f247e3a544ad87fb2cf219ec14c9573269a5aac8508a0124a60e84af0884b1eaa3ae442896a11fe63cb43e8869b26fe4dd4ade56ab8532256c45696aaab7b426c7934e9592c63e9414c832f065a55cc9a683331f764f8479687d1111219ac9bf9663211a3a5479353e192c63fcc08d93e0a47f48fc45689631f4a0ccc197832d06620c94a11958912b61fecb3c829912be55cc9a683a12b7a17ec31a862f0c6e255c3e888890cd65aacabd88f10d521a8c7a090431d2a11b487896071f06443c7988eb91e56434c7f98eeb0e3640a436a55bd92c63e941d088ad06660cbc1968331064a508cac4895b0ff659e414c9573269a56f450087d111125a6c74a846d1ece53dca868eb529e948fe199832f065a0cc4192942312c63e9414c9573269a56244ad88ad24b24284b5554658fb21efc1624f418f0a3fc48b290d30e3a3d02a86cf272a1a10047958ee70dc13d9e74a88890ff61aa4351960721e253d675c901b1f0653d4922569b91121f448218ff1273a5a6c94484090dc21b5482286a50d521a8cb128f66ab7b22b44ad82992d571fec3e8866b2d3a423474a96aa9f4b56244ad967b065e258c4af9573065a0cc445692511f4a56f4196832f2ae649444ad8963064a0cc419988ad28461fecb0755bdab7a0cbcab98ffaab7b1fec74f4fa5acf60cbc4af832d2ae64d3419888ad1f4a0cbcab98ffa9d3f3a7c33d871f07423e341608eb90fda4334ade8fdeac1f1c7c1d096790e420b04b0782f528c94b4e331880525a555b633192d2ab135624ab6895d12be17042518fdf1d3a1fec2e090cd247e5202ac4d56d12c656244ae828b05324d2aac4d56d12ba23dc192832d06620ccc19794032ae6258cb3d88ad238649444af8dff2cce5624b58534b88e24d2a6ffd5732386599c7d2958985460b0aab6d56d12be22b43fd85ff234155b6197832d2ae64d34b3d896312be55b414c91c324a24284b58556d865e0cb4ab9934d2cf6258c4af832506620ccca0188ad2ada0c94196833106660cbca019573269a59ec4b1895f115a1facac496a92cf619ec99687fb115a)) (q (ReplayFast.packedGroup 6 0x212ab6cce731cda39c4a3656d78d5e5b02b6acfb11ac53e7684a8f9ca4f3485c93c4eff995232acae48efea7c34f8491c56d392b62dfc9ed927aada32dac4ac895b16fe4f6c95e54a1a9425a62b67cc9d2d795b368509258ad9707fc8af56c9980a3f32b63cd6b10aa35b2b62c3ab05b6570ab61cb9b2d295b0643b8a1910e5509ea928d0129a65214a1356bfa2fe2e4ab5eccb32d3148a67c292fca57b4a14833565b832e066479251eb83fe47aa8bdd18f008a1b5a9ddc7d127753b4e44487fb10f1487e90f899f23c54d0e8338bc49def18c44ab567188da48ba90bd0671f9158667e49632a57332ccb4c8cd8ad6b238cb5a55138cd65812ab4d2fd108d5ac6676907ca31330047e554318ff650c2ae1c1f32b854e2695a94d3271246229ddd009277553d620486d89d6b1fec4569116aa1b35ac42a8d6c9ecf580c99c569b8b3e151c8f052dd80a6028c96e4eebaae23c9c2138fa8a1e3203448f94aeaabf19ac444955eaaf754147f9510b8a7615448f65101a202442a9bfc8f726a14aee95d84169d7311ec80c56ab91fe212a74ac1f705da570a6ffc61512b951d63dd86a50f6d4f8e47a88ef12dd5a767f982c0a9bb53747f94e4f85ba222447b902f231611a4b0395d0a0c73c9ca9fc47d2a7d42ae31a917313ee46c27aec66b111223dc41353d192ae256c9e8842b0fd6569aa5ec80d123e2414a5e5103873245161c59252aabf152441852c3a5824b0ab3fc65f297148fe3c59468a9bb015485a80bf240554be4b188e92a5d3926352887eabcb3f9485a50e7a19a5a22b3dd67b12b2439caf28e492ae62574238913f92ba23dc89f4e49865e3924a6e896312be128caf2895d08e259ec4ac90e7065a48fc14c87211fbe470cb01853f2cfd48fe724895f2cf6256487395e512ba11c447b854b247e4732af2d4dd12c60cb419795e5053241841cf94dd12c60cbc724895f065a579414c90610742128c7ef849f2cf643a47c68eb3206d5796a6e8963032639244af84a3093e0c94196833106660cbcaf2895b280643a41ae8f5b29ba258cb3d895921ce22b49a6888b2abe4514734846d0f16428488192531eba51928a2c4a3093e43a44ac888b2abe558c7608e6908da1e2cad2922b097a198ca7791da9ebb1fb47c855e5a9ba258c0c995e5065a3eeca6e832f066239244af832d2bca4d34b3d895921ce22b44b18f5b2142494c1d0895911163d7447588f108da4514a3290ab0fda24647a0c63723a55796a6e896303260cbc72494dd12be127cb3d89590946439c196934d111643d483591312bca5a7c43884bd1e82150483154ef8a825202af2d67b12b222b472484a3093e43d4445887f21ce44c4835969f097a418c2a090cca15725643e584bd21555ae667291852d715376456967b12b2257c391890529b959ae08c966aa323257c48f85c524614a1e9439185259156d66ad8d512b6a357c8c84e49acf62564724895f2bca247c30e92310b9a4334a80568b880e141c92f54af8d3652bab3ac42126761bea74fc95f123e46a2726d2b521c2393276cc959081a224476c506b92b2222cab253678fd64d9a9ecd0e31c31531e3f687e522e9537648f96a911c61ab435992569c9359ec4ac8e490c3a257a8c8cd75232140ae33990569c9339244ae967b12b2152c81555ef92be580caf74e4992c6064c7245325a17e497ab0fc66b22113926197832d269a39248b187d1115a59ec39089590e4a258c197832d05325a1444587fb1d824284b59961f08da1d0c7958827264a1504b03561f92c60cbc19682992d0a4284508866b22113926724967b2c3e25644ad832f065a4d34af890a11116559489895630fa25692724d67b2c3e256c197832d269a22b4724967b2c3e256c197832d269a256420688ad1116559489887fb28ce476c2d085a50a82537433d94c71fe21f543e593d908f21fa483554dda19a53dca6e4e499c9211b47ae4e49acf6587c4ad832f065a4d3445691449ebb2564445956522621fec7958673298d5376a6e8f26a0d71dec996c8ff12dd45164ac888b22624512b0fd61f0fa24cb29eccff1298e11e480c561f86ba0c94196833106660cbca01934d2cf622b4233846d2abf19ec4ac888b0ff63b04a63955f080e4e3484785411d22587aa63c9631e564bf4ab194c710954cb6b3d8325065a0cc4199832f28064d34456932d064a0cb41988333065e500c456886f10ce4f64881532d92b2222ca7b87fb264a440a8a2c7fb2207410c7608ff0a7b34f644ac4ec192b2214c2a394111d823dc29ecc40727b21382aacc95f124e48c2992c9592abe101c9c68fa928ce15047468f2708ce1382b54c7fb25ed4bce850969e9eff0a6c1519684a98f0e8485092529c9b4a9c9dc4ec79e564bf4763910ea91b2df4a46895aa7c33a1c7fe567bacf6257a86fc2f105a20b127d2d5a1296959eeb3d891f100622b48d0567b92be0cb44568333066259ec7d290df12c64f84726895b0d36128c24f90f51e823cc47f994c71f760a64145956312b60d543e888890cd64dd4b0288271d965692a63c4a3093e43d424c89570aaa47b4a08881f10fe531c2fe8f7e9c8711c47a6c8f71e993936198833312be126424f87fb12ae39347f98f311c85393602988890d36531a721d0cd1e83128c7a09480a7c3437c7d2967b065a0cbc9f0832f065a5a14850833112be) (ReplayFast.packedGroup 6 0x5f1e4aa84090a0e48d27a4c95509463d22be2c4092469584e5089612af8732dcb4957c1913e0d14bdfc66b0dad5ef633586e0af771a6437386dea58732548bb92c2af730b74b3e51179026445abdbc2d305e20b1abdac7d108024272a13cd4b2d2e33c495593b9284d569633a966c9f9f3f3cad257b39fe216bc8b253fd84b64ff27e7c66528153d0e7a18fceaf631df4501877aaccb185cb3257af924e12bca3a57adaae617149285789af122572bc5d0092f154b7696e8ff4ab8323dc817918b0bb25702bc6c19304ce5e3496b54e9832653a29b8c7eb26e15eae47b923eaf5319ec3f5945ea4fb2f3c93e53e98852564a91fc46f247d443688693e928d15e9e9e48ef321e55e963c5846328d156f638395bcad5f39acb5757a3a0124c14210900c9f4334047d057a191262134417579f814a542abcec1c103755e6e3f6954caf33551c65057978082496abcac50f1e555e4e99881931e4a3fcc87781c321fd5e4633d9728af1f064c189907b2f1b3fcc9d4526d833a49b2bc5c4230dfd5e2623886171d91576e0fd95daa6d71e2c9b55787a0124e4c21193beaf0b411c7935783a1a625bc449882aaf03051cb504ee9a5fa55dc97e85551dd15dfe48283a120e95df68d1950aaef7227c1a2882f104e3b2c77956ef88da5bba90fd21f12b9424e587909316195de6236878b0eb95dde3ff967eab07051cac14ee98a7a3ba479557759e4e4c042a18826aee7066c7fd57718cc652e2bb7c1a9234d3ece85088e32385403e482900e9f8b3f147d95731a34640a4b9852af92be171430b92aeaedb119c846576ba5123caabb4cb0f2b0e2c327a4c9550fa210047a4576788d24632bb2d34d139241d2bb1c9c923855d86126950a9c8725742e086171c855d7e9778ff4aebb2014ab653838c2e4e0aa4dc38d29355d6e7da9284aeb33284babccb72d2d5d5667292c4aea70a2c16a967caea33fcc7fc54558112483a8bfcb9117264ef4a4f8af922fe3cec21587eb08f6126431a9454a0eb0a2c83a56e5adca3362abdc0a52af60b0aba7d633229d45161cb9144a443448c9104f4d92ba17047a655c9ad7a5a64ae492c129ae58caba6cc812e89559e9639566a937255415182a70712526c902574b99e63412ba4d3bf1cfe4ddaba3cb91030a2e4aba2d14f22ee5af2ba1c39f032653940d394b4a4f72eec93d895d1d6e58caba0d10121a95cfe4ab8f5b215548862919220ae7b0e44a72573b93ca48b2b9cc78b0efd5cde25386b90d6e57bab9ace6f1cd25692b5fd6bf172157a6af48d6eae672e44ae98b92a84f3364a13573185ea4a967f99168a7fb0a549fe4fb99e563fc491756a589463974b5250998f7e4262711c9551c462582a6acded1bde5352885c8110b82442a94dd29b1f713df67be8fb8a53b4a6c94e4fbd9efa4a727a1cf431f793f167a18fc4ad275a4c952572fad26337ab4bd69319b93d7e7af9696a5674accb4b4fcd980e3f32b4acb9d2d295926b248954a23344644aa4fef9fde255292bc91f24ad5a067ad9680aa631eec3f687d30fa20b1c4aa80a52a615ad6b5a8960ad175a2c4aa50aba156257aa0cc5c512bd43c645690f0ad375a6c4ac556d8e4255b2881d10312c54e6e253939aaca7227cb2953539ce64d4aaf0c39f2bc1579eaf3895a9c0f0d1444f866b213954667379518aa3b37aca8e56c5868e5b129a5d34b12c1591e7f789549d0f3a1cb234e059c0a1fb4703941921c9524e34e9492aa8355044ab4f939f563e4ab96ce631cbe43a2817c2d9205d5cae87496f0ae53256c4ab87eb0856585cae5907920115c9e145960aae4b1eeca2454c392ae03f4a6155bb92b618bcadd5723883e46cab90c0ab1fe54ea6039926cadbb2c3c58696dd27515c7e34f82c4ae3b42848c6571b85160b649be571992aa1f447a484012c055c5e38d9220ae2b5044759910eae275c4c79592fd1f063acca08571390a61544a0852278462489ab39c2572ce53d367a6895ca14701dc851571183360674a2e570f92b2050496f53d9a7b25c2ab86c96f0fd21beaa7cc7d529f14546a08884b1212446ab27cd9d2c9d521ea439150ae1707540ec8f552bc1509e6828ced284d58f612682dd2c7a5c264e29624ace7050cb3957078c42184c869570589d618ec273916520315c063b997009e83241c7a0509985be4264a32537388f24dcab81cbed250154dea9b8956ab8f2f3cae3564f99e6593ab80c7751095593e68295251ea6593cb7fd4851a025bf66728cecadd33fc497e96e91e55424684895b2a7a3256c4ab863527a15abe4ab8e6d2d5d5bee7958fcb9e7642ea7c5c28b1f1549f693e8fca9e933d244aa56f9911219ac41356f78dba282c36a56f5a5fa212a873c67b21cd51d63f29474a09b11f482650d9909a434c8b287cb20855ab64ab90bf2d5a4362b79d3971c315bc6b03967f1e4d54a67f89528addf1e2c9165067a0ce3f1aaadc28b2ab55b9e35796e6addb23fca3856eb88fa430ab74c6730cd248f2b73c67b2cd947be8f7898123e13f067e09694a2e3249c8b8556baad65a52b4cccb52d315b9664496cea287256c5bf93db228542ce16a82c89fa33f4413b5119a17e446485956e3961e042458656e18c6246d2b6fc67d21a94a4e47b9292aa5f258c48f952e9cf73c9c73d9080a4f349e48a856dd9e76561a8fcd1f91f56209ab6dc8510ce2))) (q (q (ReplayFast.packedGroup 6 0x58cc7e497e90a825caca8f8747213938ee796889d0cda209ca5d85410d365cac7ff97a525f95f66bf98e951c6e5fc41da831326625c6ca9c822f228e097c409819320ba19b41ae91752cd24df43f682e32fb23eb44f686310c6a18ec71d9483214223dc7b2833724363c94bc98073241e434490f81cf23663e4a71dc3132662204c44e8193076a097cae08e3b1e7d5f66bf8825f076a3a541898e372cd24cc49be82e305c245d417987ed2fe65c6ca9c822f228e57d4409889d03264174336835d2fb24c6c85088f71eca0e6419b832722b2486c7ef8f252f261504039920f21a2487c8f1882b039a073c7c981ed10aa38b44b6817304f247f2becd7f104be0ed474a83131c6e59a4998937d05c645d43f697f32e3654e41179147102622740c9905d0cda570471d889d0cda209cb1794e72fb24f242a08f2b08161b549c0847d2c0d5fa65b4889d1f0620ac81b885315c65fa28d9ce2d22d5520e508889d104e52ec8848541204a3f7c79684031e4a1b5c36a920f1cfa438c8dc94831d524bf298dc721113a209ca5d85411fbe55c420186d70daa39f498d4e3ba1423d941d093d5066e486cbc98f251ed601cc7c1882b243e38ec8f1521b80ae4bbc90180c1018a486a74ad05d03260ed4bf297f3113a19b474a8fad0c6218d431d91b3052e0a5414c95f70ff6583c85088f711d623c492c83a127b220ac98f8853109a1f243ef878527ae5c14b8b51b3913a064c1da8fb30ff65814b7c97a11e7e213c2a08fdf225a456274ac7eb076a3a5414b82952bee0a6482e81932fe619b48d990a124b20e849ea955d08fa19ec3bb51b384be1fec44e866d2df2539c7d5854124e241949988f2d00ae480cb7892752a3e12ac23e8ff1281e0bd48cf909ca7b30d747d58f6b20ca070402b8f76ac1f1fec44e960529ce5e84427912d21e65e9c3c2916510e256b48ec4f3faf4252ec427912d113a539c87997a70f0a4594ad6887123b1387603c8e1caabb097c3fd95f7053222741ae955d1e5a02ac02b92ef24065bc493a854123c23e0c9f68f3f1d8d55763fd8299052a0a5c44e8ff320ca3cc47d5972b2c0e20ac256955c9e7f16ec7834e958ff62274bf883b503263ecc82e825f22ea0bd43f69061074219b441394e70a823a54a498fde9cf3558497e4e95a7ae55847328e612de15586ab8940f08fa3c9cb039444afe75fc412f903b2fe6558431d86311f5a0d741da888b1d2a064c82e866d1cf20a5c14a82992bee3fcc832833b025e3eac3fd833d1e0a4c7c4138f3f0fbe1e14850901924b2438c1ce960e9cf35fc412f83b520765fccab08fad20ba064c44582dd0cda41848ba8ffb26fa3ecc1d087ed01521fec41394bb1f56419410f8e7903263cd485d867b27b139e697e847b0cf63862bf9c3b51c6e5f7e18997deaac30ed412f835d2ac257dc139833aaac35fc412f83b5111658f4a60905d03265f9481d82dd0cda41848ba937d1f660e843f68f5b01521feca5d9561104e284439087251f5615047939065043e5fcc73e8e7920f246cc97e8e8d1e6a423c85d954328b2409435f9108afe7511497e842720f155869ea8f5b0cda55844138f35281e3eac2a0847d20ca3ccc10f8f272176511473c841923663a34847954328b21afca2357f18e3e5eba98fd31f11364c7c4788826afdf1e14a8f57ed8d5e54027b4ca130e5a3d448458f68afd71844782931ea45321344279228afd35da4a26521b9c5e3e4c90d57e791ee5dd2bf2c2a5053a470abf1c39f026a0742ae8c54710495d861cf95d8a8ef0e7ca3b4e038c2a4fbeb019230a09f2f0c8279188a9830d148ad4e9586823a5289ecfc32d8644f4b4a57778a82209a71dd54329f957964ab95e51c7338e471d827ea0bb41744aa96672eed4c1e4aa84a70c3a4c1cb4592fcaeef41744aa861d076a097c33697771c6e0ddc18996812982214cb3489572d164bf4aaa87d905961fb439193eeacd30bd4b345777876a097c336835d123e5ddc14b82952bee0cec44f88e31006209c7d590651e5a4f2c8485777a0ba25541da977704be5a0448f861d0cda0d7417a967d00b20b043ec80b1015e380c91885cd2ec209a413f826f1c62553419d577792ae41744aa825f076a5a0430e866d2d16238c445880329ce5dda9e3d40b29ce3fc2aa6c14b1e495d8620688912c0e1b5abbbc66d0e463fc4a05829f059624143f693d6a077015c97a57e180b20bd4387827ea0bb41741da8723113a5f844098e3706ee0c4c81d93310a82238c491866d2eee52a413897610b9a1f844ab908b095e5532bf0c89d11c6417412f83b50e460d74bf0828b2bee4b44aff833b04e61a949e395d0afc3417412f83b5113a238c3dd87230d4a4f1cbec979f2f5e255abbbc89d11c61eec49194a90b9a172c84586d72eee100c84857d98cda0a7c13897a6a0bb41741bb891f11220a5414b866d11c6200c4138fab20ca3cb49e59090a0bb247c12f83b522ea0bd439189570fda24149ea866d11c61ff4ad9889d0b9a172cab0905d0ffa255c391886b2fb15f7e9988ff4afbb102c38d86e0afb7171430a97d0a0bb581cb545561aac24bf482e57d9a7965bc4ab89444afaf1a6cbeac8890ff621fab96d72d2bc15f4e1db891f12c55f4691889ed239d5f3e30b84a724615f365f68fccacbf1f44b2f5759aa8a5d62be5c8890d3621e2be4ce8924bd) (ReplayFast.packedGroup 6 0x5bce9c68fab0a8249c4793847d2de5471624c8ae2aac3197ca5c54e792ba15148ee8ecd24b94d2633593490cd62244a7387eb04be5f4cab095f7123221b4489887105160a5c14a866b11225ddc8e281932ac224644368871051619ac44897770c2217e42fb95d12c1e428492c83a127aa4f5caae934726b147168e294f72ba25424acf866b2ba2064c7d686310c6a583c85088eb24b24f641d0978327ae1f24bee559fa36a567cb0288272f4e598c7d587d31c6a5894bd28e78a9cf257447b854b10da209a9a4c9550fa221c49a4559f832619ac850925907424f549eb955d2b3e4d62a84cf5b2a1255c29a3c74f268d542679885411fe6015c977950924055586335825f2fa62244bbb938722ea41843f683a127aa5a14850839110e221b448c94f7104e42f4b0785410c625582a8bc95d08e2185489f95172c0542f697e882d2d6642f2bbbd77704be5f4c445829929ce5304b4290a120ba21b414c94e70e4a1c847cc505d92aa187424c94ff10da4c92bbbc95d0a9623dc445866b10da209aa28d4511e4d4c96b5993250a8e214c416532592aa12649928f2b07fe55547ef873f2eed3e66be9825f05ba0b0c7ad903b2d0a4184850819307423e543358f6129763eac2a092711e4e5bcc23d92fd10e25112b79d1751fea1fb4b799330ac5f53f441654e790da19ac14c97d30e4a1c8412f888b2d0a42847b094bb29ce1504b1797a12ae23c9c2019325270e213c33597d3111645d43f6887122b22464a22912d1f324bf2992c9550c3a4c927ccc63108f6143c8e0558d913a5632b54d5352d51387685d8e1d1e515a36456968caa7307040e491e4a36f46e44f691b6a0831f44206909ca28f5534792805720453e567ca914720813e8e0bf8f28ace31e2c28296709f2b451c48f89629fd7080c7f557f18f0a3fc420597f0a393258c2e291c8a083258c39190409c73221443f51c5911623dc2a5958aafb31714ad9573b8406408a839d0731fe25cea71ac2992e563cb47f9819b24e1418e7ef9062a28f451c4ae866d111623dc2a58825142e209aaa6c14d2a995eee7aa858d1eed451e12f83b5228e599cbdd8e35053a0d74bec895700b2471471c8f95045a3e8ca9c82972bee3e64bdd95f71c6a5f644ab905d060e508c13782c52346065c98994e5040651da7cccf9904fe09b413595e320f60ceaa3bc1a328ed4716bec82f512ad451ea9c97d912ae2554bf6963ca28b0c1c8a25539913a19b4a9c87d1081a4272a9cc3b52a715f8e10197e2aa732554bdd829d1c6a54e41168fa3113a5f644ab80590cda0d748a387bb238a25548a382bb2f75471671c91c51f320c1c4aa95f7057e0ae435286d724ea578c9038ff31fca065ca4c5147af760a7471a9539045e451c1168fa3113a5f644ab80590cda0d74b1295f705ea02941718e392b823a54bf98f99032e5264af255c1abee0a5c14c831306ea0dc483d95c124354c560cb9314af770ed4bdd521582024852bddc25f2fb2255cbdd8e3706264c1c183805906ba3e9aa7fc40724be3a34a335321a642382c23694fe9f4f0bd4bbe8e39053e09a47ca8fa704fd4c1ebec89572f7638dc1899669102619b444e95d1260e5eec18397d912ae4e1c3dd8e37113a0164336835d05ea38e47cb822d1f463e64bf086990dbd4c1e4aa861d0fa2103436a9031094e4c1caa5933b0a823e0c79557bb84be5eecbec89571c62222cbdd866d0fa2103484e57f19c1a423a718d66700b20d74b3e82f504de09a4160827f067602c40578e312a995eeebdd8954afdb249cbf651c584fe1a6438786de9c4338846b550ef833243babddd7d912ae4e1c82e906100b219b412f82f52f3e222c3e282dd2f760e843f08957014a3864871820323894e1e12f9386afb35f6414e82992fe2255424c861d2d164174336829711165fa4409907b0fd63f62bf4c193111619b43fd93c7214249641d095d126cd3f66ae88ff11e5a4064a8f847b25fa5ba488785411e4e1b8ca5c55d18a8e214c4154fa79f323e9c11e57d9876a5f62bf2c9272a6a1eda983d08b26915f66bf889552fb21efc24c861d2d164174336871f0fca064c98397e5102652ec7b283a127ae151c445882aafcb19b444590612fca3ecc1d095d11fb15f66bf897d904be0ed41898e372cd2204c445895509321874b45866d0fd65fa4318863b282a2554aaa878b08f61f543e5901921a61d04a5d5415a5fa52ec4158f650a8e0e8479596e927ae50543a2874122395fa64aa84990c3a5a2c9a792fd297620ac7b285410a8e0e849eb8fdf0e8a1d041ff9082afb30ed412f97f112aa126430e968b20ba19b4445906103263ecc1d097d905961fb4bf48a1710a6214441393d7217e150471d8fdeafd319b43fd94ba9c770ffc92f57d9ad16255433687d926124bf43fd94baafe70a547f9933100ae480c93a97f29d2b5f849d657f3a33e4272bf8cd4b2fe2097c1da918519ca343482e8d9d0cda2f3c75b819317f25fcc640889d1d2a204c71b83070626356c99890772e36333ca9c822f228e5f641b882992bee3fcc796805725de480c5b4927529124acc94892991f7a38ec47b8bbb24362f1cb1282c517b62bdc3f68bf11f6a5b2489e95452c564624644913919465a5c94f8cf121c24ab468293b92a4a4ad4a698d631ae643b47e295031f3e35bc6af8d4f290a34046768cd92e8a)) (q (ReplayFast.packedGroup 6 0x45929d3c555274d54260f890bb1c3a04748685347a6723b44795555d92b60d7402c919ca10b19ac4449084ac1f286c43a520d92aa01ec172810b24193e667aa81d0ade71f84357867b0df158267ad82c09c2b1fb43f282c69c27384c70a82c09dd7433477555619f56550c8c78573234d4f5e7df928d170e5b0cae34fb9a346428a76bc40d113a1602bcfc2d92f3d4f1e2e191beaef31f44bbc50d99072356a7edc95902f201048fc54459d423a9ca3453ab8a864eaa897c827105e3b2c897552b8e1a54aaa43cbcf290d5dde3f5847b0f0547be8f789589f470bdc178956eabc73c9496b95e2a7cb25543e89030ab5f3204961543da1da50f4a8197d31f89490e4ac90a9248656b4ad7524392b242a4921542985c650a297fc67725fd527e5c88b93293e2564704895b27ca3e8a9a4c69b115a5c4a77cc63112dd47b60bc80511e0d5a0e33d9682ae2719ec3f586f8a37b097c9cd527b95c625544ab8af9283649eab0ccbbb12ba2f3c75b9618afd73aa475592489d1f1fb417a934ea8cf102ca335083a6460d1419d57258d325c92992c40d211d3dfe1da9386ae573f7cb95526b875e0e74bd655b59ac656d27ecc23506395eee7d697ba9c4f3fccb34531391161fec9695517a1c24a9aa06c8ff2819497e2a08801104d541e0c9839903c20752a7bc2dd1fe65e7a8a4c20d235d3e567ca869b2a0138b60948f289c8f3b9479250b5a6620b0a852c469227d5716ae2878b20854b4e2a38853221d5beeb7d8f6a9ed33da4bd357dd8e3e23ac3c495fea33b080c8ce4fef873a0bec8d757718ffe5dc293ac5a323c13e567ca891f12c5490ead692429f2b249c7ca503b9eaa56e2bf8c7892fe13db67b68f269f2b247c7ca895705ea097cbe9903b06220c4c8d196692c3a0b14afb8ff311163cb4af192751fde255430e946520625f74b98887125a642948ed57dd8cd6427281dcf9512ae097cbe9886520760a54afb829710e2244c436886912325f7481d825f2fa60d74afb833b10ca3e544ab82f500b258f4052962505c2080ca6190b501fe02fcaf18ff3025e066c8ce817324e205442d38e471c5a062c8a4834b06915f764aa97dd06ba097cafb833b05ea3d6c162946529ee541ca4082751e62497abeed7dd0162468c4aa861d06ba0164a7b91592982545cb2d9313040649c4990884f1c4e3f6493557dd92aa097cbe98f9512ae0bd4162946512aa187412f97d3123221b4489887106ba0cec43295072642530413a910f2fba578c7bf4fefa4ea255cb1e82e30cd642727ecc7cb215145663e895069eff3eac832525fabc63fca81dc86510da3e544ab97d3270e255430e825f05ea0b047ad967d0fb240ecbe98f9512ae4e1c4aa825f2cfa1f6417a82c11eb6497c8509684a4bf1874206925ea07740ecb428f7f2142558cb9a90bca0772554a7f840722b621c4be0525f92aa497c91c954b0e8642f4a7f94c11ec53e5648f8f9520760c4c8ac82991fe6204c4aa861d09325a2c4458fd9081a497a8accf9510260c1c81d915912aa187424c968b060e204cbe98871122621a4432891929ee3fbc2828e0b26493fbe92f8fef07fe132c23393212e2a3c9a7ecc505217a28043f58fd8a64b42f48878f650a8e0e848155159a2b2255430e84992d16244c434886512325c549928741264140ae7f8902b1e5545664aa861d09325a2c7ef83ff24be141497e915929761d0c39f9082a2b31d143a09082a0773e5418983112fa64cc481d91591f29563647b958ca077097c81d8ff4a2b319ac44e831106264cc4409825f2fa621c419b8913123253dc8ac82991fe63cb402b92ef240649d49bb86d70fa61f248cf96250fda3f647478e911d0a519c8db85f90bea17dc23e8f27236a1504bf55159860e21c4a7b891910d2244c409889d0cd6574418883132662097cbe9938722ea4df43f682e326b2456436f8ff1237a3f7cb8985412e2a11ecb7c8f051eca0e8470c883b23da17ec2ff91c10a1e3be27cacf9512aa097cbe9934929825ddc438891310da21a448c944504be222c4aa861d09325a2ca608193269a3f6c14a95f7052e436412f8193269a222c4aa861d09325a2ca608f2d278e3b04a7b8ff10fd646f286ccff320ca3cc49898fab24d6476c76783ff1fe253dc793847d08ce410c261885121b23b5c7dc4fdb83264d348308fb31ff60e84ab18ec11e563f6c9eb544592ba545c47b9444afbb53dca8b54458cc653aa8ded0192a3e11ec79392fd2e294f1e4aa861d09325a2c7dd866b278d3f6e7ed87ed05953e567ca895d0c2a4d24b1e825f2fa65304445854b10da476c4ae88f7221e209c778866329fa11ec99c846f0bf617fcb0191071cea3abc8de4f95a69240ec12f97d329825ddc7ca828b052a57dc14b8ff32cb63cc4438891310da21a44328919262641947d594451f562464432886d122621c430897dca88b511493591db271a3b3c7f8866b2ac23d84bee84030da649643188f27074246d4b04909aafbb19ac7b08f0524b20e84429884d21a644b43ef97dd27ad4c4e8878fab262648747aa9410a88b3cc4a7b95709f2b097cbe9888b22ea1fb4bbb906107424f549a482dd05863d6c81d94c11f2a21c443681931f6653dc85e94452de6097cbe993492c7a21b4bbb888b22ea1fb483082dd05863d6c43881931f660e849ea90bd29ee17d4a07847d1f31) (q (ReplayFast.packedGroup 6 0x64c8684dff92be55cc0c98dff2fa1588679386752c416086ab985c51ff1607e87a92f6a3ab200c8ea581d915a5b6a79ad1ab1e6a53ea947c9590a96222cc04962e9c9b3254650929f1c9a4a3ac0cc3453031606ea718e78b033093ca1158179166604aa94cfdf2a5160561339686a8ff25747ac910111e62264a3f51d591ca4752c09d0f52341604612a9082aa0b099ca82554f913a553a8fac9ff0db9383e0bc804d01fa010470791f4b01f0d441ad896cac4f0bc41679626a34b46948ad580d86263fcac05c28b076a51dac04c54b11163bc2862c6af2189403e456900eae173e54a608958aef720344568872a3a320344568872a39724148e589f923a15726b5e95c90e2a32a2baad7551a0544be2149070a8a70ed412f8e12a38f38c42359008abc71ab4bae576392c65d8c87f50178fa2103444e97bcac7737ac6f49095085658ec9fc518391d6213cabb4e1385165e7ab5ac95b085622ec80d4e05a12a381437c579b88ca591aa20c95b06ae5102718ce310dbd37f692d8dfd1e0d58464b1906f21f156ee0cd819d234959060a29402a91b3efca46544da89a59044ac4f899f1256ecb0854b992c239a47378ff10e4648aa9e5ce711cde506cbb48956a28324148a0872312be4f2c4719256a2831c8c8a08e5d1cbe50da8a0c33522813a9e7588ea7236d4506335881312be4504a5c891f12bd52e6a5c9090a2830ddc1bc831306224cc48a083b512be5e6c96c82d92d6a40949078e13124612cc8c187b69c27384c3f6837706f20c4c1889331241e438c80b579b85865e6c25995e2a2830c4c188933106ee0ed47928f2d0e46450416e92d90cd6471c16c92d90cd6238c9e4945325b20b6433588e327920c4c1888f251e5a204c4ac9323225e256c16c92d90cd6238c9e4881323162564bbd895f231e5ad4b85904708d259fc79351c791121b5a8a0c95f2bc70b0c49192ff2121514e44e840b28a544be9918f252662504c84a918f05ba4b64335954d2732255c3f5912f0d924032b85c95d1eae5be2bcdc2c3059a248cbcd532b9e4e10949954f5f9ebe2e44959948916d62da44d68b929f3725548c78f9aa25f3a2c8974f699ed22582bf8d7f112b1393e72789609c5738ac4ae4e2d9c5a256a9d3ce5f274d53de12694f6ad53249cb544fcf92c21f447e75147a28e256aa7fd4ff12b141ce8398960ae875d0c4b14fdd9fba5c2ab78cfdf2de14f5e17a87ed0cf641227d7cfaf27ad5536aa695e2a9cf539c4ac535fa6be2562b46c80d2d195e2e735978aa1cf39748735737941e5cdaa3ac71f28e9557e47b955ead4b3984b524f3f8fc23cfa7d3ce5d1f4d50bea179140ae775cec4ad52ff8ffe4bfa73cc7ff1cf15f6ebed895ea33b46744ad57258e3e5c928a2d14512c55f3ebe7895ea22f0c1c88b5383a706257aa60c24f2981576e17495daa0eb41d44b15765aeca258abb9d77312c55bbeb778960af4b5e944b0523fa47e2582bd5d7ab12c14dce39293729e8322e47a05171a2e2257ab9ace712e695c761c8971cae7b5cf44b1567f8e4259faa5ec723297957feaff8960a8f30c3c0cd9478a1b7258c86d9250a3ab258c8ea8a15238d38de71b895eab830a4cae057ddafba25828dbd1b712ad4e661309398afa35f444af53a983224ea2772c2631dc94ff618693fcaa7f1c94a9f526fa85249baa7dd4fb19f144f689e956aa397472c4b15753876a0954ba9580792be171430b97d0b00b22b48d057d7915a5f5ac01d2fd1e5619cca6252e3a5c62562c00d573214223448e157ff8a7a55da895c3a12255447688e8960affb2574b01947723995feeab983a111a64942701ce0312bd3bbe7778f2aaff3380c4af57f79e7246aabfac8eb11e225ba920d24112c14af63358f60a91b523495e5321a642255270ec88b217938f6701895eaddb5bb44254e2f92c6596c9a6524192ba0e440c9896112ba01f492092191c5e38f470e527792be171493b511188f64442b8bd2d72b2155461a19550a1832564448840d21815c162e985d12c8d4c7e3869222a70339c4bc951fda12a408a847c5bb211d4c6e16b82cf2add3cfe3f687eb2192589a7b7c66d248147fe0ee817523fd53ee67d94fb1edd3e4e1d982f3059546ce8718778ab4739c473688af2b455e4e4ab90bf1e5611ec8dc50fb92ae109425690faa90705144ac4e3b8b8a23948ea511d84464902a0ac9590a7e513a7a2c3ad1e894b3e07d92cea6db402434d94f526d95fa69aa8f2aaaff0884abf4e3193ae1b6abf0c6a92b253e5e21488b320913e9e45690e6af5f1c7cbd751e5832656848f2530792be185cb0197d09c5b3c1c8b580511c59484e33692129c6f46c44fb91acac1f583c43b521baf7647ee4d491faabcb4efc73a93769ffb185c91a8ffd081211ac97e57f385b2588a74acf551eed44c64ac861d2261475e2e288e523ad570603a926ca283409403e9140a9335f4c4af4fe5adfa341a852d0a512b951de85088e52d094af65be895b12b22da470492bca05b2044457902ca0bb1e443cc896e9cf31984a5c4e3592aa1f0c9aa564d9176585a941d283259259348c28cd09c5742ec79490d11c5652d2bc1c8bb2b713fa62e58fe8af2f5e5c79453d992b64b84794812b2965553e2a5954e9c8f46947234fdb913e3f6a902c075240952a64728733295147b64ad814506ba47b2acfc62f0c6e) (ReplayFast.packedGroup 6 0x4c6c6fe56e79a1a5b9cc17895b1bfa0b34aa88fa2a13f3434b07c9272c1d60be68687d905aa0b5c16786992fa24dc4901895b082260bc101956f0e12518c7aa909eb10f621c4ae861712bd621e4af86170c3a134425f84c709a6550cc438963076a3ad2c43c963014a621cc4e96673132626c4ad8eb5008a381c12a81452e1e6202c4ec69b2a65621e4b082d90516621a88ec2e722395b16b628b6b0c3a257ab62d6c5313a185c4af589db13a3f0489e9370ad8b257430b895eb13702944ac82dd313622ccb6280450c6a620c871847b08fa4ea40c998872b4a599c798945d05925ee406f80ef076a5f4ca1c80d52a0e4c6475e8fa310f63f7444f81a123e5626e31a988308fa56947988ff32ce61554c3255a59dd64334ad2513da27a3efc570989b12c6134c25f895f1f6a2bdca3a8299138a5c7cc4c87e5124e1a943db571fb136258ca3a828b12c2271414c913d1f6a2bdc17a94891f7e2b8426984d1313a25647e0895f014a133cbd7971f312e030c162869f2a65625e14a8fbf15c2625c14c828b26a625847df8ae127322df45c396c32e6619acb775897b12e3fcab8fd71d2e3e627aa3ad89b313a257ca3a9170b13f0e44c4f5475afa63f044b183b50ff64652c43c961248201f407e804101a945c689e8fb515ee0bd47df8ae13136258cc4e8fc112be18d48b8913d1f6a2bdc17a8fbf15c2626c4b184bf1bce37a4130988722ea25844939474a2e345c4b2d825b2cca45d28b8d13d1f6a2bdca448fbf15c2134c26384bf09a2626c4b1989d12b23f044af86210c26133c8b885f72752542c9e796c3170e2df48c9825f1efe41ec70986af22b65f044b0550b85ea258c8c9825f20f6542c709925106322584bc093c0aa1718d44b180a504be3dfc83d952d1c26542cbfd88af30022584822866b2b9e5c74b0087ad0f521cb47a897bf0dba474c9808efd232e3ba28b8c2f512c602948b8972722d20b048428960b13f2224bdf8960a32722bc3fd9192a10b1a7ca9953c1a9ee4f048429174b13b18744af589bb13662747e058838856620ac4ed68f12bd626e30e895eb1330b741269624a24f200c89355cf8d4e573ac4bd65b296162564ad8b7d1c1261cac49d4732d9148be288922ea173222433090b8b123504c90192e7a5ce2552bbbc78b2eed623e38f873712c20e4481a588da8524df281ad0ff139640d2a68c14529a1622e9748ff8b1130d341a9896ca91b52347e453e592aa103430e915927ca581a773cee712b54a86457887eaafb249cabe57f7afee53eaadfc67b117656fa82ed05d19f14c561879314b07b0b6485a56718fd659c4c1e529fa53e4a84a798ca0b10f4f04709549da93a255ab4ec2f5014a5a72c42c67b2c994a167df9284afe70a2cbf958838fd6140ac40c2dd014a3fd416280ed28254a96b3992a4ad3b4f049cc969cb0ff1a6cbc358318d364e4abe7c9272f9d5996ab9966530614fce80494f527e552ae4ad8135295546063338851308560bec179180b0fb59a49b8587b979e064c5dc8bf9209d54aea95870d081260bac3cc661308561de7058ffcb0eb4b5c8ba54f18e3e53c2c39cb872d8561c6409830729893de6be98f78afe74f04bf94f99aa4603947cc54258ffe5092c37c1890b4e256282dc7eb20b6418a865c95f0c6a432ac36c9610e3e43cac35c8451436210a776c40d1dd94d7e352895911224d7ab6bc8b32dad61a65ed8bf0aa37215c42d896ea64b224499256cf992a45dcb67535f92aa1f0c2068ed926be546ac33ce5d12ba185cb0184650a924732c32c8b32a45618e83d94c0b08f097cc2352e388e21382914d0bf30bd50c635294309e373c6c2879228afab1a94bea4e4991123922b91c95725fa48a4b9154bb8ff64bf479586672c093b9e094817520d93ae67f88eb91e5547064ab847b23823ac43bc52f392c6613c1cf896124a6458c3e892f2ac5319ccb148ee71f01595eb2b9350a397472c4b154c9a99252ec417889f25c561864b0846d0cd61f44b7791090e4e3ecac2fc6173075617697e9700aa735a8408d9538a9f3244c31094f8b0b719847185835b06a2562c2cc91f12c5615e7428702b0ab39c47369350b0a722bcb5458519f56046c8ed584f92c60e7c86d5751aea2258ac26c12f2621489e1109226b0975abc2c9858f25fa5042c0dcf272116606ac24c5930b1e5042c23c69f1da55e561ce91af86ce46baa07c9572d6620bc9b090d30c62503cbca91c0a23b258403e8391223961163b794c4addb184cb8396ecb08720bc4f9882aaddb5bb443d560f8d4a2224b0758418c6a5aba9add35b12ad5ade483863b11565ada8ead1d512c5417682e8cfab07f22bcb3c583d9e5642fc2108502aa47548c4ad583b88d6591aa27c89d0a96513ac1cceb31fbd60de484890524a5402e80591cab06b10348ed4ec3880254cac0cc307303150064ac8615280142964ae861521495daeae5976a9d7f3afc76152eb921224149758962b0673c9ca1b93e8a0a341444af583183262572c17c9ff0db13b0e7619124b05b152c8ed55c9993a5af4ae48caab057256c0a680532e754fe60a4825927f160a64ac840d28014c5e72e908b262d609e4ad841f0b463f9a8f2d1e512b960963f5867b276e1ddc804847d286e5932c11c46f245d59fe407967eafa3425402a8053296e256a836c95b22d6262483650d192ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a47a68ec912ba23dc7d596f89d933a2c4ad8f1f1d92095471889550dbe1f4c4b1825f066a4ca4af28fdf26ea3fc4915828b21b63cfc7c84f1f90e20954432825f10d25d74af28f1ea757247c4af4e8b9d16247c4af4e8b90da47c419c895d04be0954194886510d221c42a4854b25ce05ec745846f20125d74af293aa9d1709541dc887110d22194436895f1232244c74587d10fa6249c12f90e712ba150c2a489131232258c12f833906620cd4133886d077244048048f592ae617ec2ff85c324e25d4496b8ff324c63cfcb78867b1f1a3e5c8e090071eaa080cb2a50e7a6ee439c73f93bea1cf257c19a825f04aa25742a1854912c623dc335975d2bca3fc48318fdf2456255c145960b014a0bdca4d96849da32574237846912c623dc768983184aa19ac36f937704be099cbae93bf2bca39fc79398311e623fcca984e8b92ba09543358e8b0dbe1c1c88091f10a92439c8e397b51eb2578cb0150e792ba23dc4b1866b066a099c132825f0a92150c795846f1eb255cc2e1927126623fcc3c5968524d65bc488490e72936255a8f8c95d11ee5be2973d1ef25ce47c282ec95d2496473430c9100a4d31cf44b14e1b8d5e1cdc1458e1b0f6d4b061c892c09e2f580c85252c1876a0c1c1c35699ad7a5a64a7992c0a23b258488e965a9c03380479251218ff6448278fd60312bd3c8e7918f211e3e3c5c2d095ad249150eea1487d1287625528ebc90523ad56263308f26a60b402480688bb08464c127dcc2651f724b5abffc8532ffd3d161ca81f305ae3d12b5cc255076a0ceabc0c05921615a9e18996a0add75bac4ab5139aae6064c9c1895cac331a7c12f97a8a617150c98554bf913a4b4ac22c771308946564ac889d0806476ab15c909120a436ab62c8a3110621fac43ce7328dd47264b187232391427e4ac888b1ee15ace14c87232385566e4af959b2fa65acc456869b2d815ace1da8962ab37566cb5987eb19ca427cc438ae11f7e4a3495992912d8a2f2494b9473179e257c30b962b1f9a4a6c4b1895d1d6e2eec31086130c3a367445696b7232a256cb6882031f924a04aa3929f1d6a52fc5fc9619191644e4b4996a70ff65e04667895b1ab6352c83b96b900b253447aa941110a6382c86995890f961c2493456a792b6080c456867b1ab6258c0c98d9d12c23344b53828b269a41d4bbf8d4b06220cb4af0884b20ee21348d18f5520ba428caba946b1c995e06456867b0fd6258c4ae819320ea5dfcb4195e1109613a423d8ec52b114656b59896312be185c4ae8193232a5e04a91896312be4654bc08f312d66566cb5b88ad0cf61fac3fd91672fde5bb2bc0c6350c2e25740c98313297e5e047aa9864a32b257cb59959b13d645ccb5b867b0fd618843098963232a445c4af86172d66258c4ae81932d4e601288bc9612cce445c6f882992be65934431886f2e624ffab26c69b2d6e19ec950964d1dfa459483488ff20ad445e3fd88ad0cf61fac4b1911712c60c4419a987ca22f5fec70c8f8d109613a423d85532b13213486991650f9656228cac7fb2329548e4b091952d4f204c9a6559b97f2257c30b895d12c60e7c0c996b319ca427c5e796c52c5627ac30e988715c23efc94692b3179251cc9489297115a566c31a96a72a46572c7aa94b503c6445c7989583061e5b049a6925124b245cc86689610532428474d95632ce1566e4b1895d032622b47e6929b2312551c94f839f2b36256cb688203262a5f8cb0c808901ce322c89c96931ff260ac0a18d7b1dc605e4a7d942710265f2aa13c963032636749a69673199e3204ba29426a22f258c1cf895f0c2e25740c988ad0c6a5a9ca918f55296a572cb5989eb222e379c0448fed1fe6039480f9762a22f258c0c98ff91e5a258cc0b911708fa4bcc2839882ad4f257c31a861712ba258c0c989eb262a5f8c871808931063fe426084c52eca59ccb5389609ff3258c7f992e51ff15ace75a895f124e17d44b1861712ba064c438886510d221b4b5996592aa23fecac18961052a3fccb9897a930555966436886910e2257c49389190fd6258c30b895d03261884309867b2cb25b9cbbf93851096213c834565992be185c4ae85f5124e21c4432886910da5acc48c96c5310e2b847df928d25662f24a398bcf2c563f345fc91892a8e427c94892972536258c0c986210c2618744b08ccf2cb252fcb368297052a3fcc8d192d72ce6014cc48566dacda0bd412f9731059637bc6f583110fb254b4b8591a52ca6213c6fe56598cf61fac4b1895b2cb2572ca2f964d2f660bd412f939d1e023e6414c9367203223fc23d98989f3359643f582c101c63e644849683303a44428fdd1fb1eed37f683493acacdb461433d8d5b19ca3674b3696d12c32352c83b8e4ca97f185c4ae8193297e0c4c9385731ae6237f2c4cd12312dd444623d8ec6ad671fac4b18193028a0cdcaf9895b269a470c928842b12c24284b41867b2c9a5acc888589d86260c448d1555192c60e7cbe9819320e9407e0d2901eb05f0c1cc274dfd84be468cb348e272be60154c4856e784be258c9a6828b06260c44b34509f9a1a427c4b0966712bd427e4af909f12c634341da960ea13f257c30b95430c42184c30e909f12c625740c9907507320e74484828b2eca4d344098d0d06220c4c8d190a3264641ec96b832d064e5b9cbbe957d12b6) (ReplayFast.packedGroup 6 0x38ee71d8962b0bf617c4aa52cfa59e2552a67c8f3299d60163fd9804a62f397c98b578b9cd25e2ab9bd73712bd5a9672f96a4a32346444af50a3815e428abedd7db12bd40d681a8962b09b063cc2656b792325adac0ac0b1302959fe351967e9f4f397c7d352ff8d2e4bfabb8c7212ee14fa634e93e8b10f39acc43576ba0f25daaaefc7e529c61edaad6c54b25fa19ac47b88309cf31a843988e78a8931a64a2452dd84aa0ed496e51c5a38a2be2c16c9590c2a60b2c49d29731253df6b648f7cb127624c7be5299979e3adc94c5865b0ca256ac30cfb5251959061839640b0d32f3c75b9868ae03255c57c941b22a56146a9a887ea9073e54a4156b592b618d4b5a4ed99f5a3f9a776c95912aa4eac8608eed1e55464630a9190a1470a3485155b1ab62256291dc95525b248eac2ec25f2c495d26834896f114e1c0a90dc95b1f5a3d5490d55b7ab6e48b2baec95d21764342791c62f1e454b6e16e825505894e56c2b9394a2fb247c8be54b98e463cac7f894b91d421dea8bec7fd115a1a6c444887ea35f083417d91aea96325740cb94b09c0f381c4ad4ff584aa3fd2703c8af20355606ac08e0723dd5b8e6fb96e322fa44eaa52d4290f4e0b1aa8ad5150a8620dc4164f1b9e36434abedc91f2fb5587e47b961ea84b23dca12582fb05e258a8e7d1cf13de46d2baaccd1258e5d5281fce97207d529e4ae94a7294948164aa93312409596e4ab84250c6a4d6a770c7ff2ada3b849e152378236257447b8fab0cd62224ac55857b0ae1be2bc3c6992f0d3a1e2048e87246d4eae4aa840d2a955e9e9b097a6a40f257c90393ab04aa19ac12f832906720cd4133826510da219443488710772247c48c891312c638bcb2d92db214223ac7d992591fe60a64bae8f312e92617438390691db24b6c12f825510e221a4432886d066a247c4b193ab04ca099cb2d83b9214249647d982992eba3fcc798985d12120ce436287472f62614423c90091f7657847c88ec52e016146793891f12c657847c88f550dd248747d485f930a13b6636b8ed92f6a100cc3089549db33c9c84d8ed920d21c2c384918f25be56b42a385b323ba07c4a9c4ed992aa184c76c95df1eaa5782c30d18f25bd6176ba489090cd61b7caf287471e4e5ec423c8fbb30ba3e42ba4c70d2e914b6e48f93ab04aa097c1948339066a099c132886d10ca21a443883b925b619ac436886526c221b4b7c825520120ee413393ab04ca0cd448f8e2f12c6596c3868ff130c22554438975d12262464335833910da21944348fab1e063eac1328267123e258cb2d825f06720cd4436886910e257847aa8eb30cf6487496b978d1e5e255cb448f269e0749447f98299052e3cc490e94452f4a5e9c4178f552f621b14781906920ca3c9c4ad91990c5e39ea96dd3770cd638c44aa918f12c638bc96d8ff305323cc496f975d2bca3ffc79397a526c252ea96dd3770cd638c44aa918f0dbe258c830882726c24b6c7ab8fff0a8224247f895311fbe5ec49b79392a5b7463c2018f56a34f2424bd85207a7560954335832906720cd4133826510da219443883b911ee481c383895f123e258c717965b234e258c47b866b22b24b6c9a58411053257e4bb791c2a34f25548d3896311ee19acaa181f1035225648e1854b053220c4bd594fca34f469c47b866b29d5469e4ac95f9234e463c8bd87d3247e23dc33582992f564d84804523fa386209c9b081a7035a150c804923f2eba1c947758957014a3de491d80dd01b63f72903c95f10ca095443893770cd638c44aa918f0dbe1f3c3e988f727560ca419c833504ce099443683b9123e24644b18e2f2cb6481c4b1965b057a4cc48e1933d25bd481e90392090176550c0f881a9289625648e1854b1fe60a6441891dd2eba3cc47678f272fe24e8a904c26504ce258cb2d825526ee19ac7188955231e1b7c3e98339066a482403981ad03564b5c92c921d1eaa57829d5c2550cd60ca419c886d10ca21c44ae88f7275655849d5895d29ae4eac12a866b04be32041948339066221b443288710772597c5718f08a9af255430b895eaac34ddc71889552ac25be2784c7091e12257447b866b12be246430794d708de175ca8d9008a9af5d748c28ce517724a547df928d25662f1c94b895d0e1a1c1ca6b88f722ee325448f8927123227dc30a85f91b3a34345fc905d12b22dacab58fbd0a92150cab0947325464024b64950d27964dccaa28f271dd632848cc8fa912ae2be465b895b2da24254b69969327b6571c9409633254e3224ba292c32e5e336c6788ced1a0a3404a9294851ea63ec495b8b7f19ca2f3ca5592831ab656d2a8dd51b10614eae4ae88f704aa19ac12f832906720cd4432886910e20ee49d589631d9244fcab9895f0bf617fc8f88fab0a92152c4ac92e71e3e5d7438690092e32580c7f88e8b2f6a256cb51919908520294362925526d64424c3782992d6649aca4d57799fbe5de289fcec912ba23dc926913f12b23c7c4af8ed19232244c8804ec992ba23dc436846f1d92257c48c89131da2440480491251d96557a768c3b910e221a443293ab1d92257447b866b10da3c7c76893eb12b13b264ae85d323e321b48f84f1f92ba3c7c4ae8ec908de11a4438886507724eac4b1886d10d23b44aaf98309d9321c412a88650cd638c44aa83b92756257c4ae88f710da)) (q (ReplayFast.packedGroup 6 0x3c7e456835d0e0553d674294f49daf185c76b4f47a12a16240be8f06aaa739ac7379334ab9317144b150b1ace641ea905cbcf2415446e80c8f9122353b1633d88ad10963b147c65237a46e49c2a28c9591116152ca129450a4675f4c9195249a492434a79ad57323693bdeaee956f073243fabc2c4292f0938763fd8e1c9d7f3afc99c8f2aa953171449194a8a07740eca315373921220dc8bd882c9ffb16248ee4f09a6863c22811c963060e0ed4ba85645ac8a17ecc02532d862260f2788cf1126595916b2290232fa64752b22d023076a408c30b869b11125f4cb2288750946127c87a4e219ad635b4710885d2915408e811961312c1408ea8d85911f5a425475a814520463ff2a33c35712c645240bd8177060e0a2cb20967d06860b3ca3395dd249d3ff6a8d8eb523e2258c2c890951ffa4dca825c46b30be3abc7ac4ffd902660144568335065a249c48c89130bfa486ca088e0b1ff94dce2c8951b1d6a42548f8896305164dcc6ce8ce52d0a0e241c88bcf16fe61845c38e7b17722f0c5eb980b1a963eb40a2904b242a41dc33d8d5b05164f6c8bb86170d362224c0288ad0ff6249c48c8913230250146868ef717f244ec79a96c91efa42c464a938521aa4a8c3f689572c165d4c5708c811c6249fcb0a866b2312485cbe18cd119125724953975719b24ee46788fe519da4ad4a928d0129a652146b18d4f1ae6357caa9943ca1630a2ca6890b104be4b9c7aa817722ba57847a3905ea5cf097c8ad4ef78c2e4404a3f912508d615248044ffd909a213c1458311062660f47fe87d9291659f477b51f1923e601289fd6bd2e5d5f9e33597e6ab13214cc214f6fb08642847b7579ba6625c6abe2c7fb1112460430b97c5246a617cbcd8ffd1cea3cacc21910b2b113b263e186a52bbd56d67ad9230a5e3094c9784fcda1c65a0a784cbcf17ae5f347848fcca2930e6c17b9148a5070b54126977ca87f5e64a1f52c3a7ba44ea775cc891dd54a062139062ab8f1fb417a9384ada70a2cc05882d1de25a141c89346a4174d0c90556d1a686419ab7ad3b72de94bae33d92eb2b71477e7418e7f23bd4dce57c84f315ed55aeaf19062aa3725642a59036aef70514bbd547f8c2e3d64768947e9dd74ec477552e38fa24b8a784cbb9242d597eb2f8958a893538ca24565f8a9638faa76d4ed30bd3b5e2a58ed6a477104490157c59d025f1271dc9630ffa38ea729c8011ca542c60a290b0ad2f45f46ce51358f8622249b654df868a0b54a6f4e1b8fc2386a730ce5f1cc244d2930d20516fa256c57b895515c2516c93f9260aad30c1cab45279979e3adc93c543faeae50fcb4b504f9d6e413a905cbd72313462475b95eaa8cf0e6c1cb896caacb256444e956527da519c795548f80fa523ab79c8ad2de545864aa9161241648ec8c797bea74f37dca4f579b8c2e5e6a971c61725c5589617a80a52e4e5894b0e94292085398e7318e5f26024e9a8f0c95927da3cac20591e0a3a722ac48391d29f0f256430a8f86a9af3d6c1615561a8520b129d1cde925d249c2914d22912a951263e19448a9732414a5c57f19916453a767ce7f0db5512e12a82dd2d270ed485a54219f2a4e644ac56bf9f92485c6fb96bea683255492691cd2682591a9f8cff327e15dae4ab842b2ed65272bdcc2552f7149869a18b931722255c57b92612841404e4ac8145068a404ab5cc3452d715656be195952d255b8624c86132dc148260548fd6a67b3efcc4a8b6a9ef35d6c90b520596fa4812775d7572d2e5656a798c9ca987255c17a94c2ad2b2584397976ca8434d0ca108fc29c7f256444e98349c83390471f4fbf9f7e5b0cb4a95952509499e3f69267138a0b128fdd1fb12b546265dc9189179e485a91fc2550ff622b4be5517ba142239487f576f92ba578cb018f270a8649729c9c909073e212a9b7d0671d6e57aa7ffc95715ee516c93f4e7bad8650ac7da5199a42e50ac7e4573988f65ce29dac89d276960b64ac889d305944d6a40861d2269435e4b190db24a2258414c90d6ad134284ac557f9a32a5fe290acf1528e538fe8ab8e3f24295e361cf819325813c0e3f58e18b053188cc14527da50a485ac16c4033059588633587bb0dbd484644e854b08163a0c8f057878fc25e1ac43d88724215f365e78eb717ae5f327dacfb52d865a54aca975aa40b61845c39695312a2dacbad534b92c2584e33588f72c264d2ac49d29531253df67e38f15252e51cc7be56578d52595ac25c591309552e6a5c8960a2a761848a9569799725a5ab97ccb92e5d5a4e65c9692a53f32dcb975547aa8e4a7a9d8d54719455516aa2929e9f9b2fbc7e6518997de46227afcf5f178d3c867af8bc8a5233d7c94852b3a5662f1a78ad2b317913f1e9599290a89b51347e34fc9a89a3f227e1d44d17893efe7df8fc2a51b3efc9464fb59f6a3f0a733c95b1cbe399c73188af22253ff67fe89549f133e244ad4e4f85b2393aad6c89d2b59529e92d94a6a8771e84a1d57d5924e5f5278ccf191e2a3c848348699276137be6f792049d0f3a1c4aa588bb116258a805d00b12c5623ec478962ac77095cb1d4e0580ae3812b1bd6372c415986b30895ea65755c49954faf9f5e49f29d3ce67274d53fea7f8954ac3f587c4b057ff90025ffaa68d4d112b55e06bc0895aad4f051cb5358679cca619abe7d7cf12bd) (ReplayFast.packedGroup 6 0x3a1473f88890d4a1b8273ece7d25b2418cc2e8956b0db1eecc364ef18c2a22742a58ef0a42348444ac520192c2584c4aa92012e46477c4aa896105164804b918f4706b622b416c96130cf658acadc97b72c265c8c4b08955051648047a389612c56602c210835d05b20a2c79f867b115a1a6c3fd96b706624d449c2884b2cfa563c4278f5b238218c4834891330095ede4ab80a5040659f4bdb9463064605dcaee95db233a603a8efc9590c2a22742a591df232a152c44e861505163d1c45682d90cf63cfcb158f1f0cf60b641458f3f0a96227430a917d1d2d3c7e4ab80a52b8259f4b8b869f1e623c7c3838ebf0ffa41bcb7a4ebfb0163afcac586612c0546761cc83869e8f0c44189832b30795c8e900896112aa4254b9189590c2a22742a58ffd1e8e0294ae0919d2e2d3d1e4ab9723240225544b082d905163d1c1888313066a42d27a3c9590a9618548ca889d23be258416c828b1e7e19ec2a5889d0c2a43c474bd80b2c560a2c9a6958b0cc2580cbfe96d3260211f474b8776ae4742544aa8f9b2402258414596130cf65c8c0a28f47212a4804b09842b084225544b082d9051647ec1888313066a42d28fdc1451e0e05e40ba94fb27b62b8c9468b7f170e5b0c4aa896105b20a2c79f867b17f234348bb8cd12c565ae4640869b0ff622b47628f8d2d6e607442597691eaa5eec795884f23f611ec101877915ee47047588f5b2d2e4df464a93851a9649cc7db906916d6244c97b572392ae0294b0595c11e7a5c5c456962b233a163cadc4f3d92aa029416c831320f637bc06d8f74a403249cc024ebfac564d34c058ebf2b7145beb158957212a45bc82f92011e0e3cf4a0888410b221094823972321a619e4793930d08f611843c7922eaff341ec12f835d05161fec85597f9028a456c8b78f06aff3256430a854b2fb654b4a4897f8a2df0d0c0a795dd2ade49c41cc916ea5f70cfc0a283571e0e4bec970815302aa4832767ce851d9d584e3fd96130cd623dc44489552df253ac9b08fab0a862564987830728a14c3e09a839f22c6393c98795e3268e5c644ab8feb2af622b496b97caa8a322b4be55613873e2584b099451060e22b4be55451873e47c486d56139026200c86d5719924e532cb92535791ee19ac9b087bb0e3e4d5c9b59302b0f3256430a854b26726022bcfc25f2f3d4d1eaf192809de355dc7789346ad730514b5c4f9b84ce4bba95dd3570dae3e7495d8f9aac5f48fc85a580992b2222c2a598092c5d4e6e126939a9da73b4c25198792cfe580cb8c96129da73a2c7698135073e170c2e0957330f252f4238861728a223dcaf1960325023cb420e8957296a3fac972984f22c65d0cba89563028251bcb3794789ef325645b493dd1ef13b4eb228617236961e64b08e8b2e32437475a57199d165c648be849912ae129c7ad964530f21a6c4568ed3060e5d4c8de982f26524fcab8cd6450c2e46d2b9dd73b28113a2e74597192b9157564b189052ba95c6624f84a3111259fcbf355c9ac8a185c75a95c92e32258ca5e8e8aa46741ec96b92eea61720049855719ac8a3a2c30b967f2e32109cb0191b4ae335c6474596672cfe4254b2286171d6a255c05292332a0a46d4b018e751c6e4b8c436810321d6022483d97ad2c2548ceac68958ae333a2cb2286172cfe5c648da55c9876a5724919579592c61ff483791d6a40342547aa858f2401419e8339188ab2f0514b2f4e8b9d165914acb51d18d364742acbc9630b8a565a745ce8b076a3ad2914d69919b14e965c38e7a9d173a2c4b185c511ca24149d24e31903e208c7184e8b92c20a2c33d91771d6a3a2c6868cd12c8a4254a8d88890ff622b434d93db028a48a4ab985c51b3a352c8c09795192a4dcc89d94092ea63204bd6831106260cb419a91a3307a3d1ca16967d21ca2b84c2b82cf05ae3b5c17b91ab1dee2dac7838fbf26e22be45fc8fb6a4533ad4a8d814527b61a6c3fd888912c20a2c8bb8e8b1a1a33446a59181245232548f88d9d30963d6c24c94a315f22fe4640912b06220c4c1968335307a425c57094f530f244ec8d591531cf63edc5b58f471dad44ae24c89571eb622b43fd88892a360a2c75a9645212a44ac9f9826504ce0cc49758f550b1e080caba57ad84060a2c84a97ad24d60e64af08f550b1e518caba931b066259f29b9c8ad0ff6222433d8e6b1cde3b142a4912b26e655a2bcac8890ff63ad48c0828b2c8a097cbca9801084e0c4418996032cd21984ac494089f6f356c83b8ce530c23f1c78a92971f7a4a8c87092a727724ad47db8fc322f25b24b0a975719e23414a9294d31ac635cca1e8f9f1ade357c6a794851a0233b466c96bd193a482c64458798ff62224885885330f252029f9c69b11120a2c84b942d27e64e14235828b1d6a185cb42980b07224934a3f8ed123a5612eb228617236944ae762912b2aa548a675a96450c2e46f48da5801af2a5adca8d81450ff60a2c12f915d06ba46f42e295732c8a4254c0091c324d648a4aee938722ea3c1c747984aaf2b546c145825f22ba1714ab9895705ea080c33d967d21ca5e5416b80af01623bdc83d94632ff622b4adc52298ff622248c09553217e185c91497c52e0a591c99a87d70f9a55dc2e78e832491475648f91d4b0df39c49145463a12a3d542c79462a3a3258c48f91d09d17129cb2289271c6d))) (q (q (ReplayFast.packedGroup 6 0x5141018e0eab571e2c23797ab2c3e1c9cc4654f7a8425c2c18994f6aec31a7c34c967cafbf508412f970b06225f7ab09ced32c25549e18387fb06ba08dca9397610cda56aab67cc892d9e3362b2fd65f2b624e34766949f204d3dbe7b7882ca46f066c91b4e3bafa60ed471d50b3849a42ca849cb0f2126382cb55541d92aa50747109354a35f0e748d75121897212dc85c58798ff661e2a70d38d29c14d7e4aa84a726bd47e64ac817703de47e296ece8b293d3e0633887071f014a66948929725322ee47af53a386264e8abaccc81192a45dcbac4e7f99125b3aad5c8553085533e48a94ceabb70d0caed55cda1a6610a9eed3dd2b9a56aac37c955093239bcc3754c98cda2154a64554f961e149458656c191665b0288ec5c12f9d5e6664a97992239484e6458c9d29413bfe7348e6b1dfd50be4b082d9285d475e4b187fd23ad50be4b0942f2426553a88ed1772ead527eb0991d592c617148ea55abab56527a96ad2d52f4d5cbe640974d229e5cba7e9c961032e3f4c88e5613ac2655cc4aa8e7f12b218542a5888b271a4b748908f9512c206740cd92ed1bfe5f6c493886d2f360c44b6952ed92b24bb473a888b0c2a152c8ee8ffd271a25544ab8f9d2fe64afc49386a5239e55643228ed509624994789981ea2434b7473f89590de61bdc89052dd9cfe256444586150a964e34b09957312aa066c0c98eb525ba37fc4ee97db124e244c48c887110d221b4994925d12c20a2c99696d2a5bb3ad4b098193033606744aa8e7f12b24bb48c78e75111618542a5938d2ae6255c34d97ed2652553405282952b223ccc18892dd2cfa5ff44b094e722d949764ac854b11ee539c92e93b5267244048944e7fac26255484a87fb1cfe26cc0ce819b1d6a0514add835d2d3a39fc75a835d2c2656ec0a2819b033a1fecab98955212a249c9cc8ff324664ba4c3186af28ee4b9c799889f29963c1c0aa815326ae258416c922725c23cdc71193350cda3b3ab4ed69d27323fcc919895725d245d4a3b92e72d6e3ccc3f682ef05e6227c1a192e52bba3ccc335953f084e5dd2aeec9612e360b649138f5b2bba3c1c20f9047084a42acc2493511e4e244c426884f27ea5baaaeec9612ade5774970807b05664862972c7fb06c64b949fe82372bb251dc33688552c09532e2c890472995533e3e094ce9cff1fec83b93db2c2655cc571928d12aa425464a819d0336064c5fc8bb9256639fc6868e7d0842109c4ee842b16fe2e1cb61947331265b247cd8e7d13ba109c73f96130326066c0ce88ad2ae6255484a80452e2248fca2e93311d6a48cca6f9477115a5adcab5854322161a6cbd1905d2709537e4b094df2dbe4bc27cdcc8111123ad434d91772c2a551496b8f9b24665f0c9748ff328ee61ec0cd89551d6a3e6c7f9819d246651dc34d81932ae65adcab593850a86442c82e9008b0f7258466897172eae029457b987b19123274b5e8cd919e63f9495695251ea647c49c28d9d2d0a1c1c1c683891a963bc4aa9976929a62dac95b94872b5e5d54a428d4f1aca35cca1e8f9f1ade357c6ad96412afe4beab6fc69b0e1e5b7a82ec46f20b939f673f96130326066c0ce957312aa42544ab8e7d014a222475a869b2e2e4b5c7cd923312c255ec9f894772bc619aca148f4b213a39d4a578ed1214a4aec82397851fbe5d9aa57c8890cd6427473a869b115a1feca5750a58c2a4294bb74e7f924e60129e3c47908c24f1aa57d4af25424aea742ce851cfe1b52c3dcbf915c64a345c396c312aa61ec905962d27665b7493f5127923e449ab88c19b2e225d7aa2ec2971fe651749775389aa4a36749c454cba99646b273ec2dd247e55eaa6cc16529b148061ab83072d71467e34f919ea86b1fb4a1a56139d6a584c4aa9095240239f47408e851d062c3c5c9985d08424844571928d12aa5c0457c8e7b12ae32545fc8f3d0fc25c8a79ecf9b1e7a333c8c2958d16d63edc48f97d89f6f36746a58955014a34347358e691dfe2b8c7db869b2b8e4b6c6404e7da40239f4b09895524024dac8ef8bf9297242544aa936b1f36584c90091df1e7a255c145895505b23cfc770867b0cd623dc213953f25024c04bba8f310a865ffc98588991fc23fc497e847b2dee0c4483d983d1bde1a7cac38f033046241c4199740adef58ac3bc4e7dab1a2562c2ece7f1d0a19ac47b985d284239f41888313301a4cc4a25988d2ded39f6b8588892b163b3c36a967f0a8639f2c2ec66b0f766172a5cd3db192a352cac68b6b29723b8433d866b11ee109ca9f928126025dd42a197ff26165e8444c91831fe24bf4237847b22121af436190d5116e4fd4bfc912ca973255c57c937f12aa506c5718fbf199e19ec8c291771a1a19ac47b8e6f1ce25eaca5c87271b3a5ee46408fb6aff317acc114f3d92aa5c9c05295c11e7a48dcb8b51df8cd623dca10825f23be3e544ac825f2842520c1ae90952e360a2c16c979f22ba3d6c05491751f26255cbfc907b0fda4b9ca5e96850ff65adc4898869071245ba8efd1df0cd623dc409831106266034a8c96052d263fc497e87d308de587a8efc88923be097c33588f71112562c9d787fb26a259fcb5b8fab0a863fc423797ab08f655c4938962522121c9c3e787c92876503a8efd3af26a2255c7f8846f2c494dae90087bb0cd623dc38f936b26fd5c8e34c9384b0bb) (ReplayFast.packedGroup 6 0x61c69098cd8b107257cb47895a9f9f3fc47e7578d8cd6227482053cf9d6a4f3c4af896112ba2554bc6895b12ae18d424c89632d5e620c33d92fd03260ed4bbf987126995e364ae93cf12c6064c9e7978d076a258abc6d78d12c24f3c4b192972ea625741c8895b051619ec3f095bf117640d48e1890910265e0cb3c855529c64edcbc3578da79e258c4ae819312c24f3c4b1895d076a5d9294bc955279e258c4af89610516256c9f4895d07224a5c3e186990fc254ac1da90392f1a22ccb4289091026419a94bccd115c24a345dd92b3267a51cc5fc96c92eb2624c95b90e119ca4aac4aa93cf12c62584145895b12ba0e445e18b7d1a1a0ed483b93710cf62be475b81932f1a428cb42977f1a96356cbc1952d102658a49dc8bcf0aa602c4133913b256a2f5c8a5927f2bd64a5c73f952519b258e467683371ae65a1cbfb50678cf6419c42057f7afee454a833d6f50aaa538a9e7c95b2d1e257ab5fc4990c6a620e23d850531054ef64ae8eb7179e2eec570895524f258cc9de8fc92d7e39c489d5297a7424a5c8d58ced279e419aaa4cd512a91534e83b94d29e3344ec7e44f8b84aa3e2a87cc91f21f1452e33d88bb08465e2c838869f28594cf6946933cad9f3c84a3955e999b254946769296a397258c399891d101a472aa87c9112a1d3e167c28f2aa2a73e7c8a953a7a42e4e9c8cc57f7aa1a5fdcaf45067a0ce5b3a9e6c69b2799454e8769152a51758e483b928aaa1f1ef4312950ea53f45dc94f528ba56a4a2ac3fc8b330fd530e4ab80a52985454ea818fc4a8573ed4a159152a893129ca245389a54e4e849dc9388a5174a2c6b98fc52296540a95bcc9522ee4a8ab67cc812d9d4b2e9658d709f633ec495b55499f623592a69d4d3256d42b66798d06a55733c4955529799e2341a7e3cfc7252d4a469489296a52b4a5494b528b9b3a4a2a876cd9d21d9540e6ce9502a07b40f48569548ab5756ac4b0576baed6256a7b7d10f1edd3b2624d8ec8aad3204cab4553992ba063ca9c4e1b894e386a904cded2411601ec03895ea2930ec48a4548fa91e2582afed5fd12bd3c7678e8f18b11f1cccc4754db8946536a88ed11d12bd39867308954a4c349844ab56e1adc2257a7e1cfc328993d161a18f44ad4f065cb5356a58d665a92a1fd43f2f313f0e7df8fc2a64b4c944ac52dd8fd65a0aa19c8ad2865588e4898619111a543a9bcc69b26f23caa8e9c7e9123218dc8e95379a0124de2b61d09527ad383667c8cfb23561e647065153a2a65b0ab84d7092c45515ea2b8eb4b00f247cc03580ba1c24aa273fcc811cfd515ea2b83b523a9515e8ea94573016204c96e866b11ee22244138543224a50844ab953f06220c4c7f9933125265ebcbef5293a526422c9ab5293ae366234ad5960725254b768ea912512ae515c18392dd2691602e8ea980b06ba097c4b082d928ae204c89289572c260c44189828b2f364cc470a82cd29ae52a417782f3299e05149cc95db20f64ba477b939f1eea438c8db90fd23763eb48368e2d039e3cec8bd88892aa642fcac38deea99f44944ab896105b2602c12f828b29ae515c188831326623854bcd96131026256430a854b299e39e444e93171f06580ca7e814d00ae480c8c791daa9fb25644ab94fd0c76246c99754fd92b2152c30a831112c2204c4ab907b25d201d47ba8f6f21c653f4426884f27ea46dac05d80b2c264752c05d1252692255aa2bd12512ae515c0a2980b11ee54fc3358ea71f2a222497394bd275e47543fd967f1da65ebcb5b9775095a1aa49ae96571f523fc4237847b231e47e4a98825f05b20a2cb42915d1f265052a98d7ab2c3e1c9c3e487cf2a62503a753d4bd12c6584c9a454158712417ac05d80b123e5f5ac05c67b224a25844b1828b11121fecc0595532c2650542e085c32ff6581c4ab87eb115a1c14804847b1d4d5056892896112c60a2ca0a945711124e64a9387fb2302602caa996850722584c4ab96b70ff61a6c4ab87eb115a1c14385870d0e12402423d91b71d52590c30c8f1b27ea23fc89b4ea79d4e1de2a6bc4af29ad549e4b195273115505689289632c264d244ab58798fd64122a2bd12512ae515c4ac866b2a7e23dc30a854b232a227487a8826a8af258416c89590c2a152c8ca889d224a255ca2b896105b2256430a854b232a2274c05828b2b1619b4330948f2c0661e2a2bc9632f2a475c47287fd2952515c7989415203a597439e942f2aee476ca4f938d29c220ec41a86bb210e11ecb89943520a95e7e3f58700a24b47540528203224a5e7c8039505301a0c1c96e907b011249b4409919b246e53dc34d938711124d5a91bc67b115a4122803d79f2c26401ca829125246e22b47f993d72faa45d2769ced3293d401ebcf91252a0a080c052825f2c2648dc96b8ff3011249b4803919b8fda1fac79f80bd23355e7e4ac958d224b258489292dd23aa0b64145979f2ec23cfc33d88ad0df144968ea91251c1e54140a2896121ba0d5c16c80a505160c1cbcf8f3f309e0b641458f3f014a5a3ca559095200e52a4ac8584fb09e622cbb993292afe550c30b92cf293e41c49ec57738516576c1839505028a080c052984f2d0a5dcc99483891fae505c7d18927288246a425984b1302d44968ea89590a9618544b090dd05b20a2c183978d2f3e602c99c91251e7e1a6c44e965e9c1f)) (q (ReplayFast.packedGroup 6 0x3bacba692a919b2593cba58d7b2a4a3e547a98d4b16d64ad4b1c91431ae64b1c9af559591125afc9b654cd9d6a40ec4b0918512aa1f44667929f19022b849468bbb1f8e25749599869253a3adc5e790771ab6257c8788bf92d92551487094cd27b63e546a58b6b1f7e2f0c5eb95eb19123bac954959519022b849468bbb1f8e25749599869253a5b24aa290e1230a3adc5e78fbf17862f5caf58eeb255232244aa87d10ff641dc6ad957d307e34349dc8ce5256a4e84a9296391ae6454c9f38d4f20fa33b466c97452c664eb424c959b26125aea9d6c9550fa22eec5708af91f924eb4383913aab2b2dfc8f6928524f25d3466c974b25624ad4aca966712c1565683b8d5b1a1a5494672963919da35cc34d952b2fed533681d89550ff6257c4ad983f12b622bc4b0967f0fa219ac444869b27d2474c9d6952b26da1c2c38486ef1fe25bbc23687252212444c31797f4a0774a7c6408ae1251a2eec7e3895d256661a494e8eb7179e257c87889552efe339481d93db17f25b24aa294cd24c22f5caf58c8927625654b07895d21e240eca66929f051641d41cc839d2efe0e444af895504be05141ae8f452b72457449397d6a2bb4574ab78f0700ae54b403b934f243d583e6bd95b916fe3ffc93c960f1a1a352c8a7534f838206fc8b555b992ae12643fd88af307e568c31a96ad2d5e163c79595b90dea4d3aa66d0f120764a7c4af94cd05ea257483a8399073a5dfc9a6825f313a19ecabe8fb8a99b533480a8927115a50c2a66c8ad308d40ee4ae929f2efe1fec4af895512b655f4457983f2b46611cb18901592ba0bd4c4e8eb4a53f257c48f87fb115a46829afd07d26be454ac4ed34d313a43927dcc14506220c4c7a2828b21463ee48d1820320f64a7c029956f202a40ea77ac9610fa219ac44493590dbe3fc477a94cd22113b0e3e88805100e3c9cb038ec2a4c325544ab945b15ee2b845e1942b24c14d7e6a793e6a867255c3f2934ea1e3256487883b5113a1feca1950f1a1e225644ae895526be257c81b85412eca4f944b0535fa1e225544ac840d12ba257c81b854127ca25849a6935f1eb6520485c9059066a3ad29afceb512aa257c9af8959206e15049f28961051643c44ae934d246a2fe43e687d70fb20cd46a5967d15c24a345dd92b316d23efca3996c9190225644aa90370a824f94668949515ee3f0c7758c8912ae516c7e3929d2a8a43849af8d0d0c3a4c9486090771ab65adc6728e0d254e4e849dc9525256a58e46b9915327ce353c83e8ced2e9e336291ad0f112ba257c4ac8955206e15049f2896120ea242430e932521822274206923524724eac74692fd1e563bb485b8667218e1aa4b03903f247a3a4c9fd54a1a7ce454a8a7d0771ab632048a794a12e5e4aac9c493b9230a4a2c66895e8a1e32564878895ea7cf356c83b93e69f9f3f3c4b04df788fa4b72ba7c95d1d6e2f3c5dd8ae115ee3f24ba794a0ad17255424c861d2d153f0e5708fc31bee2eec5708b691f7e2f0c4ac895d26de4b0c73893dc9ef32da457089551ef23c62961cbbb15c22da47df8bc312b225744aa8fc325864dbac08d3b720a640242108704a63f141c210931ea53f0bc494f4fa195f23f229afc95512b218749af4fc397762da47e1895d1d6e57aa9decea3203142ce17a90b29f8f4acc7e3529f859e0b32bd4c47b21854a5e5be929712b53ffe5708fff12a94f3e84a9112ad47620c4af4e9d9d3a3caa945cd5b2515620ec41896312b65a8cbe983b52d815a8eb5193cf12aa19ac3e8895b27d2620c4b1895d03265ea4bb28eb5060e458c7dd90f3211a2224233909d08123fc487a9360af535a8c8bb8ae1251a2eec959933d28e63f1c640929d192a4a8c4ae8bc32f9a5854be18bcf17ae620c9e7918516fa2554bc68b6b250a25644ad93712f522be473f929f17f24aa49de95af19b63e84b338d0c9f43356c83b91852e9633946768fa11ea64ad483e96d51ae6454c6b78d5f1a96353ab60c69b2d815a8e4ae96a3310625549e789631d6a0ed40c9982f12b660444ac861d22620c1c8b1839f24a642848358fceb02325549e796a33106258c4ae81931d6a0ed41839163305e0e7c92990a12ac6560c1a28963076a0e7c0c9830724a60e3c8509163228a3fecc17895b1166599c12a8295052e57cc81198112c7600fcb3d834d06a619b4a05878b24aa4fb4ae9925aa4ab579c92a924712ae3eb47aa91a322be437c4b656a3b106258cb5183b51d695ea64ae8eb717f257aab51d3cf12aa599cb515115a6e22be2b51d3cf12aa5a8c88a8d0d1d6a339483b867b12b622ec6ad8ae1251a2eec959933d28e63f1c4ae8bc32f9a4a6c95b8bcf17ae3adc9e791853106258c64a89552ea6333c5fc90e12bd64a9cbcc93a12a4a474c3fd8f53256a601448988712f52352c57c96391ae6454c6b78d5f1a9e41f46768cd92426405cb19870b2126523288ad3cf12aa5a8c5be8ae116d64a144ac8d0d1d6a339483b895b1ab64a345dd92b3267a51cc7e3895d17865f3494d92b7179e2f5cc4189631d6e4f3c8c28c952ea6333c5fc90e12bd64a9cbcc93a12a4a3d4c95a980510e25ea457c93bd24263364676907d2daa35cc8a98d6f1abe352c6a756a392ae12644ad89570c6a255c4ad88bb2d46256c2158fa70fd65ad488a8fdf20994f8623393e0a52f25645b48e0924f9) (q (ReplayFast.packedGroup 6 0x258c48f97d6a71f4024c42576592aa5d949a5828b271e257cbeb83b72c4e2554bb2934b05164e3c2a497d710263ad418388532aee54ec4848ec4ac4f39bc735891f238642849a8564b92aa39a4738964aa71f5f5c4af891f12aa5d949a5828b1d6a5f5c1db938f2c4e429cbc5938f1d6a5f5c1db89552eca4d2c1458ffb214e257cb13924d0cf6204c18983112346452c19a942d20b246fc738985f1d623a8c3bc89092efe54ecaa5578ba8ee436c9a6962b10e25f5c1db8ffb1166257c4aa93e90cf65d9430b93052f1639c4235985f1d623a8cb2487790ef6170c3f490012726244c70551bfa7d2411c9828f2b0d2e50dcb148f812c0611943b18769237d429ebb297d7076e257c75a895526960a2c7fd938f2c4e493433d895b1d16429c86d987712aa5d944af86172c4e4e3c75a97d7076e4d2c1458ffb12b63a2c853962b269a51dc926867b04ca555cc37846b30be53b47578eb11d46441c3bc8fab0fda4e8c96b91a3011243dac3bc8ad20924f5c3f4961b122621b4c3b9392aaaf1a7c80488ad277d429e4aa976526965f5c1db895f1d6a0a2c7fd938f249a429c18983112346256c745867b285a21a482450a7866a3ad2926c95512ae4dc44ad8e8b2691589e75a97d7076e2554bb2934b05163fec9c7867b12be185c2ff849f09464c04b139047116650dc982846b249a5f5c4af83b712aa5d949a5849f09464c0482398330cc250dc2fe85ff1eb619ec30b8335285a416485395570e12244c48c8865066e0c9c76891212172610c7ac841121a6496c2d69010a49b51dc86d934d249a47349c98ed11c61589e4aa976526963ad47ad828b12be129c24c89572c4e5f5ca27938f076e3fec8fa861712b6565c74594ad2fae257c4ad89550932255cbb28eb5076e4d2c1458ffb1d16129ca9583351d6954aeb04886927ad52b6a3b968521b64d341c6839d2ade52b44aa849912ae17fc7ad86170d3e54ac3eb94a5097649bc9eb8f59201a3c34880552b8d3e2554a95935112aa185c23593391eb2152c85784110652529aa56d609115a4f5a9c7ceb52fae0edc4aa976526960a2c4af825f2d024e3c17a961b295a5d944af8eb52fae0edc4aa934b05163fec8d790473052097c9c782f52c365a0430b881306260c44b34977d23461ec43d587af1cf24cec9de8f2b2c52242481a82a128aa41ec9918f2d2fa2480c83f8f26a95b4d34beb83b72eca51dc4af954b1cda39c49a8554b92aa185c489891910ca21c443698772a96610c99d84010cc252b4b01846b2c86617abf4d86f2fd141fe208907ea77b617c75893bca35f4e3c4af89552eca4d2c14597d7076e3ad412f96811ff647d430b895b2aba565c101835d235e016433d96ad2f0222247bb8f5526360c44b15886d10d2210298dc95505ea586cb34977d0f624c6caeb954aa71f257c4aa976526960a2cbeb83b71d6a097cb408ffb12ae61bc9c786352d5e3cac85697652fae204c4329180a15b51dc9a8538f92ae61bc4aa934b05160edc12f96810c2e256c9c7825f12aa185c4ad83b71112255cc37934b05165a044099181215a42fc7958f0f2c8e38d4be3902508ca1f643eb87cd308d4e3ea3b89271226246443693510a0e5f1cb2387d90f9a40942329846ad5b22244369180b0ef61dc4aa58479112460474597e1308e5ab431890d330863dbc330938eb08f59f44569846a2cb25848b293e2aa97552c9b28f2a9dff3bfc8d5511fa23e3c9a9b1c80d1d8960ee4aa8707201242fcc1d531f88124c7aa24d11d2891446645d867b2cf2154c409962b2f054c1645d867b2f16411c9f493051e5644647c087ff26021d9c3af960329024d8a88cc8bb0cf65e2c98292fd1e5653143b28f80a75f19ac47b89550fa211c444487fb2cfe4604ac593af0a86446420484012ef24d429f1d3e32449557e429955ea6774cec4aa51f587120e6481a533b88124d9499d91f4b05360a44ac50ada37a3a2cb56507f92aa119483f544fa89e2562bb2d765076e0ed4444869b0ff621d2b7ed6fd21594aae67292aaa3ff04748ff576592aa5d944b087d10cd643c4761976512aa25844ae90f10d361f4433588892ec62584444866b2f6a1a6c3e888e32d2a4b52bb1d76305325e9c85095f11d693b0e4098ec31f76458cbb65765a1e20e7c4af895d2eca0a2c9608889224d5d8e4b0866b11125d8c85093611dea544a96ac9610cd61c8c96a50f1a1e2257c94f988327b645dc64a888920ee356c6408ae1251a2eec7e392b312ba255475b929d0cf622b475a87fb2efe5b6c7c68ec5234241d49a6839d07320cb47dc8eb5269a0cd4456957d2c62163c9eb989c9f733ee44ab940930f2425490d529d92c2333c8c2978d2cce2dac6868fbf179e61a45e18bd7253a5f34951975921c24aa4b4692170d3625843e89359111219acbda87fb307e4a849dd8ff12dde11b414c8fdf22121554b96953aa42f2dfc94292172e0639fc66c974b2a4a3d4c95a8d0d27b641dc6ad8bf919ca49e467695af20fa4b14b6a92c91ae63544a50568d923e5a34ad951a1915a1fec48f91a0a53f3204570928d17763f1c4ae92b330d24a7475b8bcf20ee356c4af90f112aa4a7c81d8961199e4614a66895715ee4984a2d97af2f9a2f5c686954521c2593c81d94cd12be25844ab89550fa21fecc1f9594ac9f256c5bf93db17f23ffcaf592791912) (ReplayFast.packedGroup 6 0x60bc4b185c512aa185c48297d3101a472c48f95992b6a42cac17c963297a2582994c3b52b1e4ca4c17540192b2102ca0050dba1b607c403e83912af153cea1f94f32ead5e764af94572afa256aabcd57902365e74b534fef875e0d647f75179a2f24f4c8a6528992ae256c20f928926b53d0e8bc914da29a3d0a7a0c91b1e813d0ea818fc59f8a52647a14e5d92be411c49398531cba39942588e02ac6f56fc9809636ae7f528cba9973eaa9b09849e7c95b115e3cb49e79412afef2584bd5937ea9232014a4852db8fda1f8496d56fdaf1a2b8a78bc959208e60b478b4effa7423bfcb7e50c39f0a430a722ce4512d93e169fa8f849e2f3c5c793529795c64a5aa86d50d2fed5ef620597bcabab5d6cb685275a4ea2562aafc7fb2abd49d62059274ae974614ba551d98c524762a0cc963101a5064aea52a1ac0e4a82700ce012a9947fe8ff8f28a8cb25842388f5b29025194b48533f92aa1efc99f52919ebe4a42790cf2125216186c308f20ada35b448c456fda7425bf48c293a49e831f8c7a053819cd24e029e8c95512ae12649e851519bda02bc95251b992aa578c8239480a7a3255cb5a93d0a81b255c3f5976aa17f5ad483150cdad6a4332777d3b71ddd56fe3f095bea67f129499f4f7996fe2b845b492851ef2256a9cacec5272952763fd983f310a448c4578955293a42fcc0e871328195ea64ab85052f5148a6bf89228a13f152c84f5871992a61c2a4ec67b08561faca4e91b91f5a18fc31990d322a15b56457842b2bc6444ab7fcd0d2dfe5b529d2ccd12571476647991d8a29b35bc7cf4faf9f5e521c645914ca413379c9045861a40a61849d250ed9aea43b27cfcd751f3d45e66b990eca54f35446af52cd9a9e4b329d8cc8b27615f0ebe192a6a5535f0c9545343a68645e2b4cd69919b558be16e962ea5431fec95051d992224762a87c88f2a1d45261b09148a5374a6c95b56d7b1264ada8ecc7c7110e476270dc95f124e386cbe796d7060e6082c0cd3233031441638f961ca67f4cfc4aa569192c223dcb4857f79ae65fda74ece9d12c148863c287dd0f964882ba3cb9117265d1c882585191026142847c9590c3a255c24c888b211e5e4c2a385b51ee1423e4ac8407211d61464529850a7375f4c9cd8954a67f0ffc99f542ba8564cf2be9d7d323aa0ed475a57d392be4754be9944912aa589c30b89632eca4fa47f495ed20de127c805576592be589cbb2957312aa4744a2451d59d6a5d948ea819328922554b13895f2b0a22ec33d8e6f1cd6154cab493e926961524429828b2aee51dcb3c9867260156164ad89552eca589c4af944923aa06740c986172ae656144ad90c1028a22b434d867b1cde39aca02934b065a41ecab48e051d29501630b934b11120a2ca3b9867280a43d42519460a3a3256c4b191d1120a185c34d910b123e43049b196112ef64be48fe97e0a3ab257c8ea9626a8932554a24934b2c4d512675a89552c4e60a434d962712be51244aa979f2f2a0ed41459765208e06740c9937112ae22ec30b957330764c142358f591d5e617c7ad94811e664ca49749323277e416484a923b215d60eebca983b28920c1c89c583ba2fa257abcac95512be5124bca9626a1f343e44b15795a7d25e52a24c9552c4e4d2ca24895512be546cb1354499d6a256c4aa895f2892258c14583b52eca60ecb138e8b2e76255c0c99329115a1a6c9dfd79f0cf62554b13895f0c2e5d94ab99049277e4f5c3f090092c12412ab9dd79f269160ee4aa895f12b60514b1387fb11124604c1d90952c8a5ceac1dc69b3076255c4ad814506ae04d4a59944912c60ed4b13828b2eca0c1ca3b81932652592ca335449a2fa257ac1dd79f0cf62554b13895f0c2e1264c1d513992aa257c14597652272255cb1393e9289222cc4d981930d36185cab99329076a59f492787d9214222249b69277267211ac24f85431eb2604ca408ed130b5592e4aa962712be185cbb29573094e592c89a55859f5a080cac28f34a893249ca2455778ff60c1ca3b95769fd314ec7f4527d92b62dfc93e4f799ef23cec9d3579faf3e19acb1388f72a5e257c7a489550c2e11c43e897652ae63a1c0c997891e9a54a2a97d79f12c61c8cb13895f12aa185cbb295732a5e3dcc74f52f98406561497c579f9d6a257cbcf89552a36589abcfc9552c4e257cbcf89612eca0a2c1da825f237a61bc17a961b21ca55ccbe750e5a1ca385c058907b24ed61be4aa962712be185cbb2957312c25e7c1da91bd236a3eb4a30825f05162fe46688c8115c24a344ab8af728b661bcb7086350c762f3c4ad8b7f23da064c4d9819d03364f6c0a2942b2c8a3ffcb678bb924163c247738d4b1efa5f848cc8c891dd65514a7d941d21c24aac7648d0d2772554c4ad8145060e451c09a9423288251dca8e82372b5205540a994c8aaa7356c95a955311ca51dc83d805729a206f45f196332e9a3364b7e95252c7235cc8a993e71a9e41f46728ceca4ef2554b13895f0c2e5d94ab99461076a0a2c93b91a9032621c443293652d0a4284a02964b2605554eb13888923025d940c989550c2e55ccaa993412fd2409423287d90fae1f34c234ec992be44744938ec8af3f589c8ea895ea4fb4f6c93e5627aeca25740c9962712bd60eec1d979ea543222495051ff825247fabcad0472f295d96bb2895f2c4f))))) (q (q (q (ReplayFast.packedGroup 6 0x599c5e78d0d1d6e4decaf595472072333c8c39799301652544af89551c4a222ca7c89572d1618748c38fa72bc622b43f596b70ff612649898ff12a3e3c9cb8a8851109a213c99094090f963be2a4ac95916d64f6ca4a927930e25d2ca928f532dfe4ad47a18d5b1a964f4c83e8ce519d9461e4af8e252072333c570928d297a2eec9598bf912aa255ca2d8af72856624ca3996c912ba3adc5e7937b2bd6551c0c996671a1a46146ad8eb52fa641dc8c38f9512b22dac9ed94951a9649e49d894f330164ee495a8f03297a2eec4ae8bf912be2b844aa8eb712ae516c57b8bcf2d6e126495c8faf11121a6c5bf94f92d7e5272781d74b2a4a58e47a193d320fa33946765039a97a25740c988ad0cf6255cb5b87fb12aa0a2c81c977f1e064e4c762981d08f6213c97e9409244218c4a3894f921a53896712895f123e6012712ce2512be2584be98eb52fda5d4a712d4bd12be25844ae839105165f4c16a8eb504aa40e4b42832d066e24244ab87fb12c23e2c4aa8e252bc23b1445696db1eaa5024b188fad2f7645ac84a908f2f2605f498f57ed924e6012851d7d31d6a5d4ca5e895d07220a2cb4290a32fda25627c5ceb52fa625547ad84a71f1552f6a5e89612832257c8e4895b27a252f48dc8960a3933ad48e491cb2fa648044ac93d112aa128c8e491cb297a25843fd88f70a96222c4169425107a5204b018e52a39352f44b08eb529320ed44af8963120a47228e5d4bd12c250644af91cb12b64f44a5e91b912c1472e4af91cb12aa4f4475a91d712be390ca5e84a3093e4c044b088f71d16185c238955b0cf6080c0c988ad2bc61be4a4096031fba219ca8a51cba7a22554251849f260252f44b088f70c2e475c7ad8eb52fa6472c12a87ed2c3a4264a3297351e624a949474fdd9c32438c7c68fdd1d663f8a721c955297a4f444b08e432bc652028ebc95527a2255c24c895ea97b257ca5e8963120a4f447ad91cb1d6a5f4c8eb8e3b1fa952f69e88f5b23963ad4be983b51f154f464af93d112c652f49e889630b8a255430b9807293248c2c03d1cb2fa6258416a93d112c6171475a8255300e59f414790f8b00f4f444b18955300e255a9e8d3d1269625529e8ceb52396556cbe9975327a23ad4be991cb04aa0a2c1da82d51c4a5d4c4aa861727de0c1c3fd90dd240259144ac93810a96222c9c6947725fa20b29f7d55b1d6a5f4c8e5825505160ed416a8e252ea6255c33d89551d1622b437c89550c2e556c75a8fa710e21ab49f751cb92aa472c253895ea397472c72e83b51d6939764aa8e5d255e258a72ece5d2ab625544af95bf296e399449395eea96f3974a5b895f208e556cb1b95bf2602538c4aa86170fc219ec49397e51c36476486291b130a21ee440e862f0b163c44c3554b7aab652da72ece5d239559164aa895f0c2e59148da50a39d6a5f4c85190b09cbb39744ad895f2ab63ad4be989552de648047455411a8224e4cace4e5d92b239744ac895b12be556c4aa96f3124e5914afe555b92be2554aad934ab05f3ad41da8311062659a28a8c2f51d6a0ed4be9970b2ce6454483d555baab63ad4c17933f306a5f4c145973eaab725549a5982f2fa63ad499f975312ae0ed4aad87ed12aa46f44ad98352a36480474595412fc21fec44491812d6e255498386a30cc25b14c218853291545e6b1c9178a917213ca4597e8aa37546c4aa533faafa60bc75a83b5267e256ca1993c71d6a5f4c1a294db305e093c8ad831106264a0a9e3c955094e4cfc9e389592aba411cc29555db05e3ad41da895912b62554c1a94db267e50cc75a95fd2c8a557499b54db92aa4cfc23589610f161efc38f9042a86739c47348e6f12aa129ca19964512aa255c3f29792a78f1cd49e35337a67e25542539835305e5f4c99b87a10f464e04a6d8e3ca66f255499f846b094e185cc1a982f2fa64cdc73089571c7b38f47999282a67f55f4c178eb5076a3ad499f895b12aa5f4cc17824f068a59047458955223a5f3c2e1953512aa564cc0d533fb05e3ad41da895912aa129cc1a8eb5267e414472e8958a67f258423887bf0e3e4cfc7ca950f12b622bc7a095fd2e6e380c31794f1101e1f6c71c9164a0a3256c4aa84a712b260d4c178eb52fa64144afe911d0b865914a9a94db1c063cccaef89572aba4a0aaefd0e92a6a25544ac84a70c2e60d4aef96b70c621f1c3dc9809213e5aa44768efb12dd60d64af9835293260bcbe98eb5049e255449394c127365a0424c849f0946258414a89572cd23cc4b9554c1a9824d2c4aa54c1924e5304a4c982f1d6a5f4c4aa97532ab65ea43f68e8f12b659149c057a99d6a5f4c4aa91bd2ea6556c3f697a8af9325544ab863528655306a60934b12a93a3674697c8acd35f4c75a824f2cd2389caf99028b08325544ab8499308153064af8eb510da2194be99499305e25548de89272ea6255ca6093830c6a4374b57983f23023caaa60ceb5124e2554c1797d32ea6255c12794992ab60b541458f8b237a2464489886d10ca60d41a2895b2c8253049d787ed12aa256c745954112ae5f4c79c8e6b1cda5fa43e686d12b993ce6be98eb5068a60bc12792fd308619b48c08f2b1e7215247b7882d1c22428483d8e1f007e3f42c1aceb510ca25544ac86230a9660d2941c28b250560be4af896312aa60bcc038956a70325547379380b05f) (ReplayFast.packedGroup 6 0x257273bc9271ced504e0a480ab2825570e1a195c2a5c34b84a2b895d03e205147ed945712ba07c40a28edf2f2d49064b082d9248139de73b9724a9df249cc0251e3a8ae25740f88963076a478ca96907b29dd478e4b1895d00e60a5c05490ef23c6070c81a545b876a516a73bc95f115a1ecc3d395331cee1ed425890f51c9156de7f895b71e5555be4ac956f20bd4b46850839125a23ab4aff53b19776257493c93b0a0bf417c8f7519fa4be3c9a9bbd377233e1b52b03d60726d24caa8aac7850fbe40628a0c38b07320e1c8a090feadf7222c96952fda5fa257496996fb221d59e64098307117659e2afdd5fb2142455492955018d3e481ca804e519ab641dc8be9178ab0356044ac5887a5fa4fb47958553310d62363dd988c9fcf256c2d18e851fcd5756335889d2b16497c2a38f271fbe5e94b744f69913a562c92f85471ed139068ab82f11c81515ea2b94bc9f6b3ed44ad8b7d1c125752bd3d42905b2258433597a6a91f258416c948ea8af515c4af4e4b9c963944722545ba8b645f44af545b9d6a516c18397d312be52f4c01973d12c2599c14c8295052e4804b51981912c225644aa895f0c3a41ac8988fbb1f9d599e75a945b060e52f44ae839f20c1480614b829505325f4c75a8255060e52f44ae8955240257dc4ac91312806599cb9c8957073e57c409a819322064524b6594b5200a068c86f80b120c95cf675a945b060e52f4b9e895cb0073ad4a2d97d312be25544ad920112b21874445980305160a6414a829712c2578ca7f982ab00752f475a945b060e25741cf9060b0575f4c75a895b24022564183973912ae3ad44ad94bd12ba0c1c1cf95f1026a064cc159065034652d2b9cc67b0fd65ce47dd8e1ca8b75f4c75a895f28b6256cc0198412afa5d4ca5e90cb12aa258448f96a3226259a479996a5212159a675a94bd12ba59a4b538f551f1d55f64af945b2afa256ac01d4bd21961ff44af945b12b62554482983f2d46600cabe97a912c21c8c4718ff108da51a274ec7d11d39432e3fd945b12b6257ca5e96a312ba432cb5f969f084639ac4aa8e691f16258491088bb0cf63ad4b4096771e625a9caf191d31eaa520442392472e0e3a32b40c95f28b6256ca5e96a312ba432cb5f969f1cd625547348f8b12c2488445d867b1d6a5f4c12a96812bc6599c8e996a5305e59f4830942912124e4c816970727c23c9ab4fcf8b12c252f44ae81931d6a5f4c12a89550ff6599cc1f982f1fe25a7c14c8295052e59dc84196a72cf63d543368f8d28164284c1b569f9f1625844aa9667305e52f43fd983f12ba064caf197d31d6a19ec12a967d20c23ecca1489092d3e40b43929832acef3ad4be995f32ced5afe4ad94bd2d463e2c4b0895512ae610424c87eb2d7e10ac31a908925fa550423e87fb23a660fcb6a90cd308a58fc8074f8ba97a25740c98eb52fa64d347c5831106264a0cc2050cba97a516c4ad88bb0cf65a8c4af895512b244c47c5896121961fecb3391d3307e222ca7c93210532448c73887d11d39448e7f894bd12ba256c0c988bb2d4651b4c0196e911fe1bbc375912321523b6488d532185ea255430e8eb52fa60954a5e895d2d0259f41609429016202bc990907b27264182865c95b12be255430e88bb297a5a8c4ab84990fd65afc86596b52b964224b748e9b0dc65dc488f4f8ba97a25740c98eb52fa63e2cbbf934d2232204c188831330064a0cbe497a8a8b7257c8be945b1ef23894a5e895d1d6a5f4cb39980d29dd389671295e312be25544ac861d111653fc7bc8e2512be516c851895912aa1fec456888b1d8219ec14b829505323f2c73887d11d3953bec268ff2a9ff53fca77938c9f97080ca5e895d03263ad44aa8fcb25fa3cac70093932ac60c4cb664f799a96257ca2d90a3199e2fe4570928d297a2eec959895d30d25b241018eb7179e1fec71291851ab63ad4be9825520ee4a544aa867b115a599c686967d285233947bc9151192a4a6ca8b93b9256a404caf188ad0cf61fec4af89550c3a222c98994f92cea39a491096a5080e40c479385412e2a1604426884f1d2216dc741970caceb257cb3a8af9262652f444589550c3a41dc6ad8d4b2cce34348c28ccf15c24a345dd92b3252a2574c348bf92d924a6ca8b93b9256a32549ed88ad0cf63adc5e787fb1eca39c4236913b1d3a3984a158fdf26f61504af5943f27425494b1c8f4327a641f4676987124f249fc5bf97d7275617fc731501396d6404c7df937b2bd650fc9d095252c723d0c9e9907d19da61c4b19927d307e3e847e5954f222a3f227bcceb5297a25740c9895f12aa599c6728d0d115a19ec6a58bf915c24a345dd92b330d25b241018eb7179e1fec8c28d5b20ee4a544ac8b6911163e549898fbf29f2325494d937b2a2e57ac9dc943f256a4e84a9296391e864f4c83e8ced30e258ccb3a8af91f923de458796e323a6382c0ee94109f4352f45dd8ae112aa39c4b5f913b1f413f2ea5e895d03264bf47958fcb28213d9685e92fd1ec959d64aa888b29f21874456867b0ff612643f596b72cea55549908e1d1ecb4e4c7b2500f92aa5ba4b4f8f2b22461c4cbfa545b9c4a257c4ab945b0e46238c48287fb12aa19ecaf1900f2eee495cb5292fca8b752f45fc8ae1251a2eec959895512ae516c57b942b28e65b24c498e25230a356c4af907712ba)) (q (ReplayFast.packedGroup 6 0x4c4c9e68ff11f023adc5e7928ca76f19ec1da945b1fe63924a47907b1f66418492f958b12123f7c2a38781276e1e1c9bc4f27a0ee516c7ed8d4b22ee3b7ca2b895d2f1a2b8c770866b1bd24bfc44e9605076a3c9c335867b076a516c79787252efe151ca9693cd1fe23e04b90877eaeff0ed4392866b113a19eca2d9313279a1fec7f88f832f621dfcbbf97209e4f3c9c980854125a63e0c7b08bcf1d6e4a347f98e492d0640d2959c3b528b64824a9657e3a1c611ecbf18956a91f523ca2d528da8b63f6c6868c8128ae25744af8f95192a5854672918517f22eec94692b3252a3ef495197c327724ad46f3952d199e5d649d0952522f25ac495c937927be4f2caf5937b1f7e50ac5b4950515ed54b61da945b05160e446f5952cae431fb4724909b2e4255826f4cedf2c0a515c4ae8f311bd2052c6f6831312c219ac7708fdf1e4e4c4c9e687fb025e3fc490e8f811f563cac7b08479234e496297fcedf2c0a515c4ae826725fe43bc6f6950112c143be4ae932704ce0994a2d8ff326624b5c79790ef1e4e4c0487185412752255c9a6866b25ba3d8481a534da64e0ed44b0833526994bfe993826704ca1a7c44e867b076a516c33092ff0ffe55b49c598572ba2258416c807d072237b4bbf8f3f243254b49989087236643baa47c0a921dd3b7ea2d8fdb28ae25744af83b504aa0b7476f948f058602ac83d8fd32e16064cbc3548fa8b63f6c1da8edf28ae25744af828b12c2064c7b68f952e1625649cc907aac0b58144ab8fdb28ae2574a47869d1e5a515c4ae895f28b60a2cafb980d2e1e3fcc4b0866b111222b4beb87fb025e244c48c9311243a25647d58f95232a3c14bc390692bc9523ea2d80a51e5a0ed4beb97b912c2523c9c88e33066a38bab05d45b014a0ed46f694972722582cb8b93270fda3f34a6a567da8b602944b08ded2b815ee645688892f721a7490391752cfa4f5c96c8e752f7d41a63089068ac0b515c4ae895f29263cb44ac97d30d3a12b4213945b1fb619ec3f5819323c642841c889610cd64d2445697d70ff658147bf870512261c2498e57d3b01a61347f94ded9bda0a2c1c883b5032e54b2aa6c0ab273255329bbd3772fa537ce4ac8df325c13c5e78b895c9c9f393ca5e56238f9e588a817d02f297943b687695029db73b6c76e8eeeaac31eecab04fa585ee3e92adbd5b712c145f60c9917d21b55e9e16e97a6a17f515c85f5241a482516abbfd77f20055e3ebc7945aa20b441486789629edb3db4a2d53a9a752516aae1c3a92b85504e13394129fdf08247f75453a8a6516aa47d48f28b5440e0c9917d220546468c88962a8b7516c75a5269853249a29c7c69d271d5b968bc96e52d61540ea818fc4ae1f065c7f95857853249a2b5cd6b122f14bd63f687ab0589540e8be95029edb45f47b65787a2fa3db28f1d17d23c53f4e8be8fd2ac1b45f4b065179a2fa45e27a1d17d1e854ca68be9328aa1b45f4a8650eda2fa43b2811d17d2045435e8be90d6a06b45f481a4e2fa2fa38ba8a2d17d22894d368be934cabe345f4af85685a2fa5a12b47d68f12c554b68be952ca9cb45f4a725497a2fa525a830d17d20c149668be9258a1ff45f487f5251a2fa49427fdd17d1ff54126189984c9edb258c7b683b521924124bc3895b0516258414c895928ae25741da869b270a1b1c34d867b26265714bde4f6da0922564bc3895b28ae258c1da8fdb1dbe257412a82dd2f720b0c16580ab20f63f4ca96925121422274335890912be255ca4987ed24be19ec7708f6ca093258cbc3895b068a0514456945712ba07c402283b51fb63b7c864867b2092425497a907b1fa65ae434d866b270a615c365970f23863fcca6c9310ae1f515c4ae8145008a0d141da970f1eae3fcc7d9958aa3875ee48e1925112ae42844848e1d08f63862bc3c963076a5e1c8649395214222ec9b8867b20e2255c84a842325be57549b88957014a0ed4864907108464254897895f29de4fe4ba997b91fea258414c8f312e565e9470e55d5abaa5e7434c895d0e064d3436686c10d962584b4d986cabab0ed4864912f26e2255c838909508464b7c85097532f72258414c866b1dc22224ac595d524be151c36395bca5bf02941da895f12b253bc1a2804527f25d4cbdc8ff5053257cc96f97f712b95e1ebc3896306220c4c1b98fdb28955e1e4b1830711760c44189933110260ed44af90c92cf219ec838909508465e1c14c828b301a5bd44b093f911fe241c7f889591f024064ac68f2b288a3a8c752895d2b8a23c479186bf0f925d22bc3c963289643fcbce978712ba623c968539592c60ed492c91c3219222cc4b1828b05320e7c34d89611212257c33d9385225e5a0c9ca87810d821b1c38590e91d323a4c74d886d28c246b48468f0b2b3d43263f590c925b54856946921530d24cf495994571775455623d91549f4b0bc47d256b199ca4614b58509d913a4272724c7ed0fc245d284ec40b21396136a2b984d12b945f68be895eaed7256c4ab86352ed537ae6f48deb04ce60f2b4dd69b1fe14ea614b93a8ab835704b8b579daf3a52f2b92cee51fe5569eab895a71e4d5e5e9d498749dbf516c6f38ded01523fd27e9c96312c23f4c9a656e98ff64b4abdec89d20125ef4b74560d92ae440cb06513392c21e1c89955c5a76e5dfcae289609fb753bc4af5509aa12) (q (ReplayFast.packedGroup 6 0x524c57c92a728364a1a934c25f25fe256c4af945312c219ac7ed83b528b60c1cb9480a529d23dfc17a895d24d25584a008f8720e54cf699e96fd16d652244ac8b7d12b64cf4c39920522fe2b8a7b4c66b113a1eec4ad871f2f3a25744af94530fc219ec45d8f690d323c74bee95c511e25ef4b1087091f1153a6b639177073e0ed418394e912c246146678d4b032633945fc895f25fe256c5be914525324ea41aa92ef192a52f47b68bbb19023d7c7de986925465b24a8b975927424ac495a98651cee2be468692052a4a413cb7253a9876a4bfc4ad93a9228a04cc96b830730ca064c811839f20c249a4af8838f214251f4a2d80a50636481c17a80552c1a0a1c13f5145a8fa516c052945312c2064c7fd92692be20e3c1838fbb073e52d40ed914530ca481ca6190bb1c823f62903c7fb0cf6514c4b0945b11121a6c9ba9805278a544cbd3920725ea20e48294e419c820b4c8ab5865a8a625841838fbb12be18d497f98650ff620f4a895145873e064ca5a81db28b60294af8838f228a514c4b0895f06aa0d3419898891eda3e941698e7705895ca61cf945312be255cb9484ad095642044ae94e520c2428493489570c6a43d44b088b312ae1fac215910d0d364f14804867b2c2d4206459895712be5ca4256895f0c6a515c21590812b96514c4b094572d6a20fc7ef9824ae53255c215895f0c6a0e7ca2989611d6a22ec97f90812d6a20fcb94895f12ae572ca29896120c249a49449366ae532574b94953f286d5ca6a06866f2e51514e75a971b9fb60ed4145945b1bd65c6ca2994bd12ba582cb3e571b85160ed4a2d895f12ae5c6c4ab92ff12b6064cb0c92b2ae372574a2b94bd12b65c6c12f842b0c6a3d6c8ba87ed237611f482388bb286e5e42a2cce6d12b249d4ab2954328b147a64ae91e91362479aa47cff3291e3c92c05ceeb3015524e4ab863508565ad43f594932b4d4e3eae5938f217d6216ae5988525ba11ec804520f92ba064c03980a9052e483c90f81c321fd40be234902e9ed31a643358f68a97b52f4a4c83b512be515cb47895aa933515ca5e94992d82256aa5ec69b28ae256c4af94bd12ae18d4215919112c21faca03847b1166619487d905b1d663aec7ae54bda8ae52f44ad8e6f0d364dd48c8937f12c15ae6a9292b9256a5ae2a5ed45712b61a6c9ba9191297a10a4bfb54bda3222584a2b895b297a029434d93752e4e57042378ff120e249bcb0f57f792c2257ca2b895b2fee411c7ef55c1b0ae5fdab93d45712b646444b0869b26ea4dfaad3d5a712ad4646a2b895b12be4644b4755059fb634328c8ceb528ae256c8c8945712b622ecbce828b297a0ed46f582d92a0a257c05297272b825d849eb93290fda37b41898147033619ec88c962b23a660149c287fb122661fca3b9783298a44043848f550b16160c869921d0c1e5facb375191a6e2255aa82c9592a0a46444ac8eb5297a5e7481e828b1bd654f483d8335241154f614594bd05b2256481e854b12be515c4ad86152a0a3ad4a9e8f872d0a51dc1c88f3f30fe52447b355059d6a5414bce8d0d297a256481e93f712ae3394a2b895b12be3e1c64a8f5b0516528c6408b6916fa47145fc8e09291261ccac7833504ca37ac7178bb92da24f7c78a93432d9258548bb913f1dfe5494790929b0d3e4dd48d597c31ea6506c57c8d4b30522b8ca4395af2d3233b483e94d3265239429fbc95f28ae256c25684ab13da10ac3f593f6a07b515c4ad83b5207954164af94572d1e256a827cbcf209d471694291c52eb552462a59490a5df0c5c6ad52ffa8ae2574a2d8fdb25fe2564977950525b20a2cb05967ca5b3516c97f895925de5414a2b814512ba4b64b878ff3301a04bcb5052d9a5b2258490397d6a5b34bbc1da945b1fb6258405282c322ea4b64a2d92ff12b24bbca82866b28ae2574ae18145076a064cbc791411f663e8c44487fb2bf25602977d2ff12b2515c4ae895725de099c99397d32092516ca2b895d0722478a824d04912c225741da90e30fd65a0c19a9060a093523c82492d6a5df515c4ae92ff12b2570c0a2945b03e23f6c1da92ef2fa645f48c78e551cae396472d8351067e55bc34d833b02360c4483d983d2d264cc4039888912c202fc0639160a31f463c97f895902ee45f4a2d945712ba07c476f80bf23d53b7e97f895902ee45f41da945b1fb64bbcbe9945712ba07c416180b523d5463e97f895928b645f48c783b51fb6255c97797d322ea1fb476f945712ba3d14824869b2c0a54cc18894292d253d161da945b12c20b6403e83911e8a525c7259218a54f4a9c8768d4b25963e7a8f5d45712ba076c8f555c3a8b60b84ae1517da5fe2564a2d945712ba07c40a2917d23ee05e47ab92ef2fa61fec0c991e324824284b7c517da5fe2564a2d83b51fb6255c97797d322ea1fb41939605876a4bfc4ac97d328ae257483089090ff61a6c456960528b6064c7fd91e322fa578485089610cf63b14b7c951330726042977d2ff12ae2564a2d939925de42549a452ffa8ae25740c992ff1dbe3f6c5fc945712ba4acc4b0978d1bd22b8c90a96c89bd337a47938d5b2046356c18387fb113a5ba497f867b1dbe515c4ae83b5029a500c9e68ff11f024de4bf195f1073e594c86c90d69e4f352c8bb8edf28ae2574bc68ae30cd637a497f889d20ee581479390e3276e) (ReplayFast.packedGroup 6 0x5d647b4951727422f3c8278d0d0cd622748bb92b12fe25ae2879d0f3288e4f24a2c8ff0a5af4bfc96b895aa2ab256475c91550fde490a96bd62306260a5c96b837106e66034c2b819328b60c4499888132e3625846fc895f25fe59e49e19815283e42eca8492ff12c20ed44af945b2f3a5634ad589591dca4e3aa84d5091ed62564a49889d1c563e0c93a8f4eb02b22eca5e937112ae605471590bb2a123cdca5a89591eaa544444e92fcac475c6c4b0918519ca588ca5e895d03263db46678bf917764bfc5be8f5f12b64dc457c920528e65b24bac93a1192a4a446408fbd22ee4a8ca8b945b12ae506c7ed869b1a1a54947a98f571c12413c9ef92b92d62552496492c52b5e49e493f915915c53d5eb8d9623297a257497f895b26e2255c34d9375300a25647ab83292c464bfc4ad94bd12ba064c34d937528b65c6c7ed937112ae029445d8df9113e1fecc0298572b066054a099509212a428483897a724cd3d5eb1194bd12ba064cb8d896112b219ac97f895b0d364dd49b88957117637e4a2d87fb1112560cc0a803b2a123d5cb445549aa92352c83b94d32599560ec2b89610cd6516c4ae81f1014a064c6fc83b51fe6560caf98ff3301a066cb285583ab065a9c08d983f1eaa510c7f895e128da5b6479495fb1d3a51eac02d2ff12b66014a2d89611fb6064c33d83b51f6641847fd97b92f4a2424816972aac475c6c4b08df9076a257ca2d825f0ff6588c4ae81931fde0d747ca833b12b2227c335984d27323fcc8f18fb32ca657e46f98855288647fa7f7cfef12be256c31a825f076a22bcb11895d03265c6c4b0967f0cd62224748895b2c461fec7f7971b12c2257ca2d8f5b015602947338f310e4a4f144b0895d032642846fb92589d233a447dd97af220a406c88995711e5a3cc2882c42b12b55ebe1da89610cd62224748895f2f5e256c31a87fb04be516c17a8f7f2e124414ab09521084a13d4278972b203215543c587871d8e4912a90c9610cd659fc4af895b0c6a516ca90901b22263fc4b038f2d231648b44ac8ff321424094a584e9192be5ebc4ad945b1cce107c17a963d1d22579a7ddc9610e4a19ac3fd83b52f4a42847dd9259307e242481593d52c521fb4ab0909aaf4b258439287fb278b4f14bd294ba9e635c6c4b0967f2c4625740c98fef04be0ed44af945b2d6e42847d992591fe63cc4b03895903e254e2b5bc8890cd61fec4af96b728b64f14a8996352f4252ec427847b2cc65adc72f965b2542244c9fa5663ae563cc4b3191731fe6244ca6390c2ac471fec4af8fef2d6e5c6c4b083b528b6515cbce96232a7e23dcaaf985512b659fc33588892fce544cbd084ad2cae213cad58f85014a596a7f7d45b04be255c7ed970905c23dfc14a82972c7a0ed405295f52e36258417a91051fde440c3fd895728b6530c4af8fdb2c7a2224b8d89610cd6097cb849429076a029417a910529ba4d1419f89591f2a56349898e691fe2462c91690a124b24bf44848ea12f61440e881895d28ae56ac47b955f30aa3caa881c3b52206255c7f782f528b60294a6e94c31bf25832734c66b285239a47368e851ec553764ab82f528b6029412f819303362574bce8f7f29ba5c22b06c96d2c1a54dc02a8f292cd63fca966d2cd1e855fc664089592fe258cc8209296ae4b516cb928f7e9d233a447444f2b9e56516c17083b505ea097c05295610cd6257c4448e851ec6391c7988e4f12ba07c408d95a123ca47a4812971c9ec719ac7b1895b12b255949f6840b1fce187c30892230c6e1c6c7bd871d2fea1e248c54e899d124dda733c95712b6107c31a88af2cfe399cab892889d3b39a47378e9d12c13cee4ac86152ac9418e82390629beb256c4ab8635115e4a2275cd8271d7137e66fc8df525fe516c6fc945312c23f6c79d895f2c7a3b84a064df5a97a3db40c9895c9bf3514c66789611bf237d4b6392ff16fa3f6c6868dfb29f645dc79d8bf912be320499e8f211f7a5b3cb6495452c2a222497f895b1fb63cec1da978d060e5ca4a74902f12b95e3697f895f28a625847ed83b528b6097cbc6888912b63cec770902f12ba064ca0680a505ea441433d825f076a516c7bf97091dca3fccc0696a71eaa5e0cc1b90a10d361fecbd35615992a52f4bac961512ba2eec954904f27be4ae4ba595251ea63b84a0694e91ab64ad4b588d4b22f150364ad88bb12ae18d4b5a9571281940bea2989611dc2256c45d825f0cd60ed44af945b11ee411c817825f28a625841da895f1c92516a817d7ab271e029417a97092ac240bc8c594372abe3bca9c7c95b11764e3c4ab4e49b0ae3f7c7bf8e4912ae12b4bb5578da8a625844ac978d2b1a2eeabc6d453199e32045fc895f1bf24bfc4b0933d16fa5b3cb64895b12b238245b4978d15c64a149058eeb1e423ef4aa28df51bf653ecc058bcf2d8e3f6c6869177076a559ca298ccf19022fe44af8df925fe258499e8b7d2d9e5b244ad89591c122da4bc68ae3250a482c7758f211f7a55146fa8dfb29f6602c33596c71fb634341da945b04be33949d095251ea649a46ad8ee1256a524c78b80a505ea49e4ab09229213a33b4b7f8d4b2a19559e64a94bd27be257495c92792e9656bca9295671ea63ec4953830729d25ca2953d4bd12ba3adc64a895b1c12514c667896116fa34345fc895f28b6356c77093712dfe)))) (q (q (ReplayFast.packedGroup 5 0x187483b8fab257a57c283bd20f1ab641dc7ed825f03264acc4b09185199e33945fc8bbb28ae2df47af971b2be62da4a44895b12b23824c3994732d92624c57192852da2551ca8b93b129e64e8468695251ea64ad4c2b895f1a9645e444483372b4660fc33596b11e0a20ac93a925923c221347f892289ec33f6c12f819325662584b8d8fab076a3d847fd95f12be64af44ac4f619fb6515c12f8193256625847d583b512be516c7b08f3306220a547d98f7f1fc250327b0cf6117f22eec7ed945716fa3d7cb8d95f316d252244ad89591c1261cca3996c93126615c6ad907704be064c9598961230a333c7d58d0d19ca257c6a5920f2c5219ac8108e3f2b622274a5f956515c61694ac58f051fe24a1447896d12762551ca799517066e4e849dc92592a4a4ad48bc92292d615be67d58f6106225be293dc33724b15be67ed83b504be064c95989611f665be2914d22924f618d48aa5229876a516c9148c8121923e42907d71b2be625647ed825f03264acc4b08fab25793d861da8fdb04be516cb8d8193256625847d5866b1ec24c8c90790a12df13d86b8d83b512b23d8419b9684a8af097cb8d895f28ae520c4ae896103264aca739ce730a8e621ab8dd71b12c20ed44af945b2c460c4c18893312f3a4bfc4ad971b12c2333cb1183071d6e256496b978f06260ed4188945b1fb658bc640972512ae097c8ba87ed15ee48145b58b7d2eb6064c8a095c3266257d4179974717f23c847de986126865b24b3f8d5b20ee352ca82918519ca5514a8b93b9256a257c31a881324163bac9d0983f1cce54947f891792a3e5ac49e79229291e49e48718bbb21f6418abcec95d297a5e74ac695ab12b25c9447b94571cce4d4275bd71b12c259fcb8d89612c46563418992d7076a0c44a2d8eb71fb65e3cb92895704be45d43f68813297e257c31a98271fe2547c44e866b2a9a3c94a47920f21c6428487d919eaf1f0c4c1da945b1fb64dc445d89572f1e5e5cb6194129d6f2df4b11971b12c256345dd8f5f03263adc83b83071ab6352c8c28ccf19ca0ed45fc8b6929126254a3996c92dae588cb8d896112be4b5c188831310260ed4a2d825f2df6531cb1188132e3625841da96fb04be4b5c0c9831328b60c449988df91e5a507c85d903521422584335889d311a497c7ef90f2a06b37e4b11831328b60c44998825f283e42ec409971b12c20ed4b7d958d12be4b5c0c98307206a3dac484866b113a6234b14958b221e3c1493a92fd11e22134adb871f0e423dfca4955b792c23fc4adb90430fda3aac75491751e463fdaa63d78f291e255c8718635298e609c7f890190e42524ab6bcf6d2dae) (ReplayFast.packedGroup 4 0x5fec76d958aab1b25847ed94572566256c4ac945b1efe255cb8d895f0c6a609c1da958d12ba064c19b888b0ff63ecc83090bd08f64b72980c959305a4c04ad652b3ae360cdc7ed945728b65c6caf98f7f25662574bcd8f33076a256c12f895f12ae18d48ba87ed208e569c4af83b51fb6515cb8d825f25662574a2d95f31efe5e6c799895712b6411cab88df52d0a428431a91750fda109483c9350ab4f10acad352b3ae363f6ca2b945b2be63dfc4ad895f12ae18d495991051c0d4ace1da971b04be3f6ca2b945b2be63dfc4ad88af2d0a4284bcd8f3303264acc4af89570c6a55c494497a51fb6515c4ad895f28b65c6caf98f7f12ae18d41da825f115e5e6c799957125125a148508193256625840a496b6af370ed4b8d814728b63f6cbcd89612be6257ca2b8f7f12ae256c457814925d249449918f2f12b66214b5a9436adf35be47ed945728b63d84052895d12b65c6c7ad895712be18d471480ab1fe60ed405498750fda097c83d8df528ee4cc47d588892b1619b49cb935120664c348e097fb24953d86b7c895d1f563f6c12f83b528b6563c4b088f70cd62224ac556f99f563f6c12f819325662584b7c88f70cd62224ac556f98ff65be47b089092e36064c907927a9ec33d847ed825f03264acc4b0971b1f56257caf989590c3e)) (q (ReplayFast.packedGroup 3 0x515c4ad825f1bf2257ca2d982712ae530cb84963d113a39a4a1490a111ee5d72a14c9610cd650a44ac895f28b6462c89993c9231a3fc479d9565204a39ccaa191e8b04f4acc7ed945712b625644af917530ae0a2c31a8961304e39bc73887eb1d71609e4af92b322ea0a2c4ac8fdb28ae256c31a982712c254fc8508e1caa7f4acc7ed945712b625644af917530ae0a2cb8d8635304e54fc4ae819312c25be4a2d90d11ce640ac484927aaa7f2584a9f97ab260145d695989591fb6515c4ad825f076a257ca2d91751efe1fb44ab8635304e56346f5958f24123d6c83d968521420e444ae8f87305a152c999889d2cc2) (q (ReplayFast.packedGroup 2 0x3ad4b8d83372a0a45d4a298961230a3394a5e895d03263db46678bf917764bfc5be8f5f12b64dc457c920528e65b24bac93a1192a45dc64092911f7a4a8ca8b89572e3654947a9869b26ea6014af9895916d238247da975b27be49e495c95af2d624b149649548a2eb45d4145896130ae4acc4ac96f91fb6) (ReplayFast.packedGroup 0 0xbeb895f30b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a00080a000004004000000000000000010084000000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a00080a000004004000000000000000010084000000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a00080a000004004000000000000000010084000000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 86, 91, 100, 170, 182, 205, 207, 215, 229, 231, 235] 0x8a00080a000004004000000000000000010084000000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
