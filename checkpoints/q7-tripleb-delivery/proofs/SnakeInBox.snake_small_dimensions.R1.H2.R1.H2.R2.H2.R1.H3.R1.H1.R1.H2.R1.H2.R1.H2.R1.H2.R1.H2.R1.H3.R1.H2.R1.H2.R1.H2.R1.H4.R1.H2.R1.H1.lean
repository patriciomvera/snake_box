import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x126645274))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12e82c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda19422825) (leaf 0x134838)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x131832)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x12e25449883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f725e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023e478881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b434)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x107607262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x110a1f)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee5d5254)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11b806)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd260)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef3dc)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b869) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x3543a85d0ae1582ac5102a)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be35c678c7)) (.fork (leaf 0x1111a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d239c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x120890)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f8ae)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x114a27)) (.fork (leaf 0x1021f43a86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a2744a815) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb956b236)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1035ff260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11e88c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfadee25c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdfdb836e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629451883) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625449883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023e460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x139842)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc8589310)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c436)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x102a03) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xeedd63aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4781f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11762744c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f891) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10d613266)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5b036)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13a8c4)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeddd4254)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1a233c668cb)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1338b6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xca58d240)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf625e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43685d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xba56d236)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x73066)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x125e44274)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x126645488))) (.fork (.fork (leaf 0x10213d) (leaf 0xc4581300)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12e8ac)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0xee19c2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1318b2)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11fe3846e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4781f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10760740c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1141fb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb7d68236)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11762726c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20238440861)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5a034)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a844)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2342)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb5d64234)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c678c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x20220438841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfe5f525e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181ef)) (.fork (leaf 0x1021f43a85d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd7da8248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb9d6c236)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11ee3646a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x112a23)) (.fork (leaf 0x1a228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe95cb252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x118629450)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x125643484)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 29 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfb5ef25c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe05b924c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x102175) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba354668c5)) (.fork (leaf 0x1101a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1121ef)) (.fork (leaf 0x104a07) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x20230440841)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12b826)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb8d6a236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635468)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdd5b324a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x124e42274)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc758723e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f125c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x13766727e))) (.fork (.fork (leaf 0x101147) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431843) (leaf 0x106e0640a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeddd43a6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb6d66234)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x101dfc260)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1368bc)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10c611266)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10413f) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf63ea)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2043e)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4778d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd8daa248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c2b847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c61cc32863) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023f478881)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbbd702de)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11f63746c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e003fe)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x118e2a452)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3de67888ada9e1f3c3c5614f779e1e2b027bacf0f157d3dce7878abc9ee33c3c55d4f6f9e662aca7b6cf1d14c13dae78e8a5e9ed33c7452e4f679e3a296a7b2cf2b14a53d8e7948a3c9ec33ca451d4f239e4628aa7afcf2314513c967928a1c9e333c9450d4f2d941a3cb478c89fe9ebb3cb44fd4f5b91da1bf27acc8ed0b493d5e475824c9eab23ac08b4f5391d602727a8c8e701093d3e475805e9e9b23f445786f710593d2e3c6833706153d2618e830c9e8f0a5c7754f458ae615d44854f4398121bec6054f4197ca3be45f34f3f958a166c5634f3d86520c4279dc16b11e13ce64758f1f022d3cde5198a351cb313644794f1589da026c47a4f0f956e3bdc55c4f1195ae2b6478fc8f10226045447a85a311f93c6e562893f158d3c5e5798af51e27050c4784f2195ca3bfc5734f31954a2a8c49c8a7a9e6b037c5474f339e662a7c5478f271e663cac78e8a9f1e6a29445308a731e663c747948a9f1e6a2a845438a8914f629bc52f8f3114993c9e532893714cd3cd65478a4312562912799cf331e6a3c745318f2b14aa3c9c5208f2314623c847898f171e363c7c7888f0f1b5a36ac4e04f0f9e1e273a788cf1113b93c7e78f89e69e373c6c4fa4f179e2e2812789cf1314293c867908a229e6b3c747958f291e463c9453b8a7914ce29845288a53148a28f45158a1d1e6a3c6478a89fd13fe27e44f68e5913d53cd6506853d14113cce78e8f2b1e522a2c5468a7b1e5e29cc5308a531e6328ec519892714693cbe53d8a651266299a796cf2d13d23bcc4f54f2d9e2a27b278eca571dfa2962795cf291e4e28fa794cf291e563c7478c8f15141e284450489fd13fe27e44f68e5713d53cae7928a1e9e533c8c5164f279e4e3c947908a209e4f3c8c5174f25942e3bec50c4f23944a3bd45134f219e263c745094f139e2e3c4c5014f179e363c5c4f94f1b9e3e3c6c4f24f1f9e3e3c846d58da9137d3c8678789cc9e3f3c444ed4f1d9e263c645004f139e2e3c4c4f84f179e363c5c4f14f1b9e363c746d48da713793c7678789ca9e373c444ec4f199e263c544f74f139e2e3c4c4f04f179e2e3c646d38da513753c6678789c89e2f3c444eb4f159e26277c78a8f171b4636844db4f179e1e271278acf1113a53c4e7898f151b4a368c4dc4f159e1e271a789c9d51e2323ac4e84f0f91ce270a786c0091306002a785c0091302002a784c00912fe002a783c00912fa002a782c00912e6002a781c00912ae002a780c0051236001a77fc0051232001a77ec005122e001a77dc005122a001a77cc0011226000a77bc0011222000a77ac001121e000a779c001121a000a778c8ed11d2241a777c8eb11ce2412776c8e911da240a775c8e711d62402774c00b11ca0022773c00b11c60022772c00b11c20022771c00b11be0022770c8db00153b7e46c800a9dbb23540054edb9186002a76cc8c100153b5e45f800a9dab22f40054ed390c6002a768c86100153b3e42f800a9d9b21740054ecb8e26001a764c711000d3b1e38780069d8b1c340034ec38e16001a760c709000d3afe38380069d7b1c140034ebb8e06001a75cc701000d3ade36e80029d6b1b6c0014eb38db2000a758c6d700053abe36a80029d5b1b4c0014eab8da2000a754c6cd00153a9e2df80069d4b16f40034ea38b76001a750c5b9000d3a7e2db80069d3b16d40034e9b8b66001a74cc5b1000d3a5e2d780069d2b16b40034e938b1e000a748c58d00053a3e2c580029d1b16240014e8b8b0e000a744c58500053a1e2c180029d0b13fc0034e8389fa001a740c4fb000d39fe27c80069cfb13dc0034e7b89ea001a73cc4f3000d39de27880069ceb13bc0034e73898a000a738c4c3000539be26080029cdb12f40034e6b8976001a734c4b9000d399e25b80069ccb12d40034e638966001a730c4b1000d397e25780069cbb12b40034e5b8912000a72cc4870005395e24280029cab001c24180049ca7001c24080049ca3001c23f80049c9f001c23e80049c9b001c23d80049c97001c23c80049c93000c23b80009c8f000c23a80009c8b000c23980009c87000c23880009c83000c23780009c7f000c23680009c7b0024235800a9c77119c0044e3988ca002271bc463001138d623080089c6711740044e3188b60022717c459001138b622880089c57113c0044e29889a0022713c44b0011389622480089c470ff40044e21868e002270fc345001138761a180089c3709640024e1984ae001270bc2550009385612980049c2709440024e1184560002707c2270011383611280089c17088c0044e0984420022703c1250009381609180049c0704840024e01823e00126ffc11d000937f608d80049bf703d40004df981e600026fbc0f1000137d607780009be703b40004df181d600026f7c0ad000937b605580049bd702a40024de9814e00126f3c0a50009379603b80009bc701d40004de180e600026efc0710001377603780009bb701b40024dd980d600126ebc0690009375603380049ba701940024dd1806600026e7c0310001373601780009b9700b40004dc9805600026e3c029000137160028027000d370e0028025000d37060028023000d36fe0028021000d36f6002801f000d36ee0008017000536e60008015000536de0008013000536d60008011000536ce000800f000536c6000800d0005) (ReplayFast.packedGroup 6 0x181c83650679df600ec7ee82bf0592416c47f803d1b8e37344788dc92086372c01c88ef201240c4832904520ae3bc40728f151bae36fc6de8ef31b6636c447e906720d623dc805820b042640ac8238e9d1ea640940519033003a046479c817107ea20cc749905ea0cf23f477d803b1fba0afc164905b11fe00f46e38dcd1b92410c6e5803911de40248189065208a415c77880e51e2a375c6df8dbd1de636cc6d890011f8e419c81e506d8ca61932835c8fd206223bc35486c52056411c74e90250b8640cc82f883320d31d443a68740a07b404c81e50679e3e23f481888ef0d52411c74e85c320be20cc3798eed099623ca82fceaf1dda132c479505789a223ca832c6e70dca23ec47c84190561416e6e688f11b9200dc16480391b9600f407290451e2a23bc779905b1c764194424884b109a3fdc1e183c511fa3e6c1f983e507ea415c82f88fd0a0e1b1482c855d0ad215ac4858f51114e21042ce88370de63bb426588f2a0bf23dc105821311ea22c42cf900d1d4e20d282bce3b20863bec83188f70416415c26888f2a0af23f447a88b11f723bc43778761105a1c5c2d08eed099623ca832d05b1b8e37344788dc9006e00ec1649043208a039478a8fdd0072375c01e8dcb1b7a3bcc6d890650592410c47880e51e2a23bc35485070d8a147c812905707da417a82bc2c9208640cc47786a9057e23c447e905d2056411c7f290510376415a832c8f70416084c7a99025014640cc00e811920ca0fb482f506591ea23c401d8dd7007a372c6e38dbf1de636cc47e8f39116205c41fa90610b3e4034753882ea0c723f4354850720b2147c73e85690ad63bc448586ef114e20fc41b50619df6418426588f2a0c323f445890311f7620dc7628ef109a223ca82fc8fb06960f0282bc3f502e141768218e7d0d5240c471d88f11df63ee477887410dce1b94370875111f623e41869053063e0ac41978f1f083e05c447983e50996242477682050b86405282dcdc71b9a23c41648dd70072372c01b8dc9007a03948228f15007636fc6de8ef31b6636c48008fc51c6e0fb41f283f520b623f478f904311de3bec35485070a3e39f42b4856b20b24174424884b109a23ec1e1835920ad417647786a911fa3c7c8218efb2062414c778904720a21bcc74e85c31dda132c479505b9fd206cc81ed03d1ea5415e82b8f511de1416646488ab0d8623727a8d05511fa242c7a888411069415647e9051105a210482a505791fa1bbc828882d107e4156455890a9d3b23bc2f38e9d0bc9411e82388eea0a3414447e505391fa1bbc7629051905e26d4419504f9d463a7c2f1504d8a2e14642ae502ba05623ba825c503098d412618f88f8a08f3a9475085e2a08b0b2401c80371b9200f44778dcd20863ffc35888f2a0871fbc1865041a0361fbc186503f9fea402c7ff503d9e72028c1fd8118a0770acc4ad82b4a0733bc47dc87170dc21d0a81bcd27075e34a281acd6d084635ba819c74b0e9e1d02818c73f135a1cf2817c7d3121540b66be8f091afd40ae74a8e970bc540a639187310eb53d464538813200a242c42485f110c9403e3c8900ea03b168447e50158d26269434c4fdd9bae372c6e48dc7006e00f401c8fdd1b6237346de88ef202a23c478a8e59203a23dc1058f53013e00640438f50a04f1da44248740a04b155c4c98558a04722b448550218c361864776501f9a8621346a2501da0361fbc164830ca02b396480090152032406a80acf151cb23fa47a881b3011240547a9501b8d52141c28e50198fde405e4b7830ca02b006c050501391ee065c7f450119d0e1792807c78f1dd940060ba88f09fbb37344948dc91b9600dc01e803911de39647ee8ffb01c64002806c8f50c9a268c322500b8d6223ca804c84d11f60d4c1e150079d023a7c77850058ece1da448550038c323eec77686f31059400647b81e70d6e3ffe28e89930a353ff637d88fc9ff71fbc1874ff98d6223ca7eec0371cb200e4477803d1b9a372435483371fb93fde4268fd912f20f0a7fac7e90fde23e4147830c9fe73b2c7784ff1970207345c14fef8eb226b43ab4fd9909a3f6447d4fed83ce23da7d6cfad11f13fae47e8fbb1e993fa60f188f69fcf0e7c4af83a09fcb23d430b8fe39162190a7f0cf0908a53f7e1a983591e9a23fa7eec30f0a0e1fbc28e4fdb8e2e1b8c39f4fd986960f1a7ebcef11f721bb43af4fd58106136c47c4fd391e204441f68f3a9f5301f47d4889b11f13f4647a88b30c853f3e77b86110b2e16427e6c11107353f2e2d08eec9f930bbc1758eee9f8f214c7e2c16f11e13f0e47987670ed218bc31b8899112a242c3328fc18cc63ee27dfc75b13561d7a7dec89b113e0aba7ddc80110063bb27dcc76b0eca3bc27dbc49b0ed61d0a7dac34d08253ece1b08fb1887210227d5c7c11f553ebe14f82a11dd53eb67cc87a71f571f147784fa980fe18ba7d3c09303793e9647a843b012e06f27d1c8a51136103a7d0c43b08113e7e3c087851dd93e7614e829b1dd53e6e1ac88fa9f3323e43d18ec30f4d3e5e148828d1dd53e561308f489f2709ec13e8eee9f23367c6d74f419e822fc27c7cf4117dd3e367a08bec9f173d045f54f899e822fa2790cf2115e13e1e7908aee9f0b3c845764f839e422baa7c0cf2115d13c467888ae29eff3c445704f7d9e222b7a7bdcf1115b9)) (q (ReplayFast.packedGroup 6 0x23f447a90030b4222c43248e7f1de23ee437787610e2e3bb426588f2a01b408483189910c8d40ce1da8908a08341146eb80391b9637246e38037007a23c447a8dcd1de64104819900d207a26448008fe9209a3c7c479861d11fa194c4588646a01b23bc80686b111e540364b7904311ea3ffc815904f201a39bc823902b1c7623c41f68f6511f540ce6e48dcd006e00ec6e38dcb1df600f46eb8039208223c447b87fd12de410c4779033207a40047e281e71e3e250c47986b711fa3ffc7e384d120e63752819d0450072372c6e48037007a3bcc01d8dcd11de40cc35888f2a06740cc84d88f0a06723d447e88b11df625bc8218fff206240cc73a8e6f1de23eec8338f530dc23f2a819c7fd12de410c19b88f5204a40cc8349060a0c723d447e88b10b3e190c32584e51d4e38ea83bc5690bde1b3a826c8f12002250c7e24e3b91fa22c47dd8e37906226ac41a4fcb9f9620c2809c3e51211426e47d83ed1ec9413e82788eea0233a34808504191e2411447a80371b9200f401c88ef0076372c6e68ef30d52185c35f9041212222c447e83ed1eca23ea820c8f1208223ec1fa8f64a08323bc82086bf0ffa141c4788efb066e25bc84d90431de2419c47d8f6507da4182820c96f2081424647a88ef2056413c325501f8a5614f428f50958ef642527b2c3c112ea0f127b1c52b0a7a149284dce751cfa1572851cd571e0e35626eacef10dde0ccc7f74dd9929e07927f9ce7b1fe5411682280390076376462d80371baa375c01e8dcb1b9a371c6e48ef3214623c44778efb2136421c47788f11ff22ebc3fe8ce116562c045798aa31ede3c3c5328a071e5a3c947918f631eca3db45398a7b150e3cdc51c8a4f1ed629bc5418a9d155e3ddc56a8f111e422bfc58989f91eba282c78c8f5f146e292c7b48a6b14fe2a645568f7515a63dfc7c38afd161e2ca459e8a43148e3d9c5348a7d152a2aa47b98acf1efa3e1457d8b0b164e2ce45a98b1916422cd45a78b691b0a407c6198dc1182e3bec612909111fa34547a1901311de23c47fc909111fa1ff477d85071c6e08544a0820b043208240b8901510a609d42e183e51c7639d47378fbb1dda1c5c37987570ec214ac7dc906b0e6241e271dc8ef0a0e40543fe8e3b11fa41642e18efb0aba41342ab85690ad625bc19790771092212c426890b20be0f0c78488051212418c42088370de63bb42669049061941de197896f1cfa38ec72c88ef1df641dc83a88f920ba0bb484989089c6f23bc4788ff9212223f43fe90011f8a3f1c78f8e3704ea40648358e7d1ea240c483990531fde3bc43798e9d0b863bb426588f2a02723dc5cc820b178240047e290131fd23f1c80c8f1f1c6e09d46b088f316aa06d40cc81b70356353c66a8d97188e3cfc26b84cb09a22d8c6ba8b4316da2e0456588f919063eec7f58b7f16962de45c98b8f1ef633e464b8b5f17522e947c1833712de0cbc5ba8bbd17722be45478c7117162f345e58b0715222e845f18b1d154e2edc7a08b311ee22f245a38ac917be2d6c7bc8f8f16e23e046038b8715ee30545ce8b0518462ecc58d8c31178e2cbc6218bdb168a315c7c68b5918da300c5b78c7f18262e146498c211736329c6178bb1187e2f146298bd718d23e2c63e8bff191e30446518c1f197e30b461d8c4f18ca31ec6458c9f1976334466e8ce919ea34048388849109635646c88d3711f6341481a8d111a46425c6998d3f1a9635546af8d691ae635ec8168d8b1b2a36747c88d9b1b2636248378d791ae235946ae8d531a9234ec6978d1f1a1a33fc6798ce719b6333484c8cb4a0e323cc47e88ef20e641c47f78ef10df6166482382df0bc620d417885ef0be23a8c45588a70c6a226482f90052129426e47f90091fea426c08883ed02e1426e47f88f12136082c47b907711f20a3c21d909ea13723f447f88ef1ff240048098fc71e3e41dc83588f91cfa0a3c21d909aa147372401b803911de3fe401e8dcd1ffe25bc82150a191ee082c809509fa0ee23e447f88fb083242761a98410a13741dc47c903111de426c47f907111f610641af8410a1373bc474e90470b8641ec77684cb11e5426665582f11959425e6938d29108a211c77850958ad61ffa849c31f06193d4647e8849109621341e183e5100a3d42848c8f102220fb40b8508f9de21b943d5508d91162694448508b861e25b4185508998fe324a843cceb1e0a33b2842cd7920dd420e14a830aa1030d84204507f8c9a23d283ec353081541ee47e86f31d5e3ce283bc8ef0d5240c47ed86e509a6133483b5079a08e40ac79c5075a05641ca822cdc91b9a4114185828511f241d426b88f2a0eb37246e68037007a00e48229074a0ef3bb477885c31d39400e47a88fd1162190c7389002a0eb3fec4778fff0d6223ca7a8d06b0ad615a447e90591ea141ce818903320a641448238ef0a0e3419c7a98f38a05b40b46c1506fa05a36027a8cf5120c540ee81d88f8a07b1b1410988f6a0bf22ac453890a9d2710642084f39906623f27a9cec51d921cf2835c6a90a0e147a833ceb91d761cf2822c3392089415e47a81a320da23ca82dc4d111e53f7611c88faa08b37246e6803b0592410c15f82d511e2411478a8fdd007223bc6eb803d1b96371c77d905b11fe4024818906520ae3bc483383ed06c205c47e284091e3e06ec47a88f30d92) (q (ReplayFast.packedGroup 6 0x194c2cc8636a28323cc485911b0cae18ca89fccab0f8e32b289ecb810cb62e0a89dcf011ddd44e65e18f29178144de5c78b9117022e0c5ba895316d944d662d876d18b944ce32188f4a2630c2c4988312a25f1a84348512d90a60fbc47e512b82220e82894cfaf0825449e1f68f34a24b23e47e488f9050a0c7415b51239f7e0e844af839ea2433ee487c8ef0a23f030c0f6511d82e623c288dc899112a242a796c28506213dbe188896106153cd61e4896307813cbe3e187bf12153c763c187871f633ec447f4fd191ea13ac7e84f2b87e604bc1e64f298d8a23dc10686c911e93cce47b81f31fed3dae0d0819f1dd53db627585569e1f0bfc3e388f8a1770fdc85d4f119de6122a708c6bd0ca219226e7c3c9078a373c6fdcdfb1c223baa790c8f50b3e194c3234f1b85da0ba44845117a22e3c6c7908f111eee2b547878f6d1ed63ccc7948f2b1e3a2acc5518ab514ca3cbc79a8a67154a145451a4f359476294c79a8a67154a14a45224f3594c2293452f8a75150e3cd454d4f6b9ed629bc7b78f3115053db67b78f311eda2a1c54e8f3315693c6e8858afea22f2c54589911716023c6c58151179eee2b447bf8f871e4b442c57e4f779eee3c947918a9d222e3db45444f2595623c8c54b8a8f155e2a9449d8aa29e47445c5428a831e5e44667b48a6aa22f3da47b58a709ed33da488b91191e463c9488a8f2ca2333cdc51c5117a20a292288aca0709562822889cbcf1e062f42888cc171e023062887cc250e36309a886ccdf0ffa338285fc8fb1a860f6c6a2503591f640d46b790bf1ad940d681a88fe9ec3363c7858d909e2f365c7868d989edb3dac53a8f6d220a3cac5284f6b9ed63c5c79b8f609e2f4414526510b95e6442c5798f1711ee171c57a510b91de04ec57a4f4398163d0c47e824b181144260de88f4a20f23c40bd80551f8944165218f151489440e5518aa50b0215ec778510198aa31a46358c5b18ba313c4b48c46a1ff127c473804ea1fb3bf477750fb8486099c11650f98dca1d1a87bc7e70fc6242a87ad0bf10d21042879c6550ca63ee2874cef904be43a2878c777121543be3ab8761094e43847788771121543b67648ef0a1d71d843ad8ebf094e3bc2870c76f21c143a6117822ca1cf18d447950e5908a20da871cd27076234a2870c7751de1437e3c584cd098d43762968520a1b7140c2828eeca1af3af475c90d6a1b323cc74c8e950c61435e47c90d313621ea286ad0cf0cca4012869c7a111f1434631688f2a19f19a43368fb8a19b0a0c1408eeea197137c77850c981223bba863cb81170619c447950c5995632b484c87df11f1430e47f88871362223a7a3c2931e8d43060e388f4a17f106c47d50bd881a23fa709c2dd1c260b8285dc249073542e62f388ee9e273c4c2e388f6a15b156c85690b78ace3bc285ac10f037942ce1d583ad1ddd42c61b6836b1dd542be3be877f1de142b62ad8e770aad42ae0f281ed12aa1a6a854c7a311f1429e20c8353082542963ee87e11de1427e2118239071141be1e48967078541c647d83ad01fe0e32829c8f7041e04ac0f34f5191fa09041d590198746250c1ce4f9b9f360f0a849cb8103a62e0a82ec4cd0a3941d62fc85f5121541262fb85fd121541866ff8eee9f9723dc2e1861f0d213d4e45788b311fa3f4c47a50679aea111c6bb50359ada35bc81a889d11f1426e7dc8ef10dc21d12839cd75088a35da7aac3eb1ea939be47b86bf0c2e1a52834c6a90d2139c63eb87d11de13aae3a48eab0e853a464788fc707ea415e4a08170a03f23f43779051200720e441f890aa07b403c4434dc789a6422c47c4ffb9f721d026e5cb31168d37362b4856b20bd372601c8dc9006e00f46e68dcb1ff53d5612482789fc723d42cf8fe29ff723bc7fc8ffb1ffe3d5484588f89eab135c479503f89be192282dc8fd0b4238ea822c9890ac1410647984d711f1372e6e48dcb006e00e48208dcd007600f477d8ef3208a416c47788ff11e240fc80688ef11fe40247fa900b208e3a74827902b11ea3d5447b8dc7207a26447f4900311e6068c21e8599203d371e47788ff2012402c81590471fea40c46e3904f1d3a23d482b84e51dda164c7489091087a407a82bc8f70ffa40c447a864d20ae3a447388fe91dda039c83d9069204937563d588f89d270d34749501f91de23fc805904f11e618d426b88f905121074208835311f5371e47e907b10a6371a7aac8fd11de23fc804903111ea1afc2e18f5509ca3bb483d88531b8d3d5647a864d0bfe23ca801c8f711ea1914323903d03463fa2806c36120cb0fb41e0505b91de23fc804903f1cb223fc7fa896f061a416c81888ff1de21b9483288fb11f20af4153909c9d6b3ab475a873e9b8f3d9447d50239152408a7fbc1e511ed410682288f5007223bc6e58dcd1de623c4820884d1fee0f0c1e288fd07ea3e6c4588dc70b3e20d44168ea70de640326e3c8f1007223bc8208dcd1b963fdc804904511ea375c6df8dc71b9236cc6d89003207a1afc8008fe91e3e3d5430e8119034a00740d35003807223bc80186b111e5400e6e48dcd006e3bec82288f51b9600e447790411fee21341e288f107ea1ff44b7904311fa00f480184df203e3752801cefb006e00f401c88ef1b9237348218dcb109a0f1447883f507e63fdc7ff88f51de6400c30288f2a007) (ReplayFast.packedGroup 6 0x348c69a527d9a4a34ca93dcd231a6549e66808d12a4ef34046885275999e3c62939cca9197d49c66538cbea4df32a465e526d994e32f2935cc7f192949a662b8c6ca4cf3164636526598ae31ba931cc5918dd49867b98c429e873d0c6214f4197523d0292fcbab1e8148e65d59238a4bb2dfc5c9525b96fa2e4a92ccb7f1729495e5a88b66a4ab2d4c5b45117a22e2cfa929d11716793da65498f809eef3ddc7b48a6c9eef29a45404f919b0e3e427bacd851f213dfe6c38d8a9f0f36146c55251a4a22c9a792d2511649445e928911716513e0e7c18b0aa4a349447928f871efe3dd47bb8ad2a4a33e0c588524f9f062c327c8cd891f2140b66bd902ca06b35ac81a524d9ad240d28aacd6722a9492e6b29154a147350485152499a7e428a88acd3d2229443669d91149ebb34e47ae4f1999ba3c627afccdb1ebd421e66c9087221a3392843d08719e1491e65792459932490e642924198ea48fe62f923d989248ee8878c349ee730147b94f43980e3dca7bdcc011ef53df65fe8f7ca2232fe47c2510f9f12443c8888bf71e863032888d1111835443e8878c289e832ef47a05239977e3d027c7cbbb1f1d44e65dc8f8e9f1b2edc7c6511397663e2a7c4d2371f12444c5d891391789444e8898bd2a46f2e6c91acb8524672dbc918cb59245f2d14876cb2f1ee32c6c7bcd10b16093e065549104a21742fc8858f811ef22b245538f70a217442c57b50bf95223d865348a7c9ecf27e47b34f1793ee3d9a7c8cf911e2e3d846ca4f179e2e36727c8cf91217e3d846c950bf9e2e366a851d0a31aaa42fc6a550a3a146357a88ad1151aa642fc6a45115a14635727aecf5d1aa242fc6a34f5da146356a78ccf19221a33a278cd08719e93d7e7af910d19cd3d7e8438cf29e6f3cdc8868ce29e6f421c6774f739ee63cdc7a18c149e6f44446114f73a21e30c27bdcf7b1ee63d0c6094f73a22230827bdd10f185d3df67be8f7b1e8630427bdd111183d3df68878c2c9f0b3e147be8f43181d3df68888c1c9f0b443c6154f419e823e1489c8bcc9f0b444c5f04f8f9f1e3e1489c8bca9f0b444c5ee4f8d9f1a3e1489c8bc89f0b444c5ec4f8b9f163e1489c8bc69f0b444c5ea4f839f063e147ba8acd1ef93e0e8858afaa20b44147c18f7b1ee62b2a882d10b15f13d9e7b391051e6e3d7c78c8f5d222943c61ac88faa1c335348968d4ea1df194432a86570ca643bc3778ef1094e1d6c87090f0a1f3194432a86570ca63bc487b90f89cc73ee477887451d721d726e3cdc71ffd43ae403880921d61d5c73190eca45b3bdc09f810b01ed439647e86ef21c948ae47b81371e6548a677a84c9098d489e3fe8310a1f73be487d52259dee0d4407d80f6a1bf3bd486f509d91fe106484e522391fe0a2420c8410a4433bd404b8078a43f3bd403e828b00f13aae77b813d021a03da758ceb11d554176285905ca43b1ff484150599dea412a7efc34b1fbd3c367869058a4373ca410e4fb39f6623fa90cc2e112be0b8a90bc51f131a149290ac8f71fee25240f44e1991e618dc4c786349c2f23ec70b8e190715484e20788fea423104447f5011a02223ba80ad01511ed483e77e80aea41b103c47f520b881223fa904c41111fd481e1cd88fca40b192c47a52038c8e23d2900c63311e547fe31888f2a3fb18dc47951fb8c9223d28fcc64511e947de78186cea3eb17b447751f3855e23e28f8cef90dbd3c1e7838864a3df20bc47e51ed906e23f28f5c83111f947a678488c4a3cf3c0438a51e5905a23f28f1c83511f94786785845ea3bf1a5447b51dd8d2223da8edcefd0a0147663d488f8a3af1e9447c4f599e3e3d628eacef90459474e3d388f8a3a33bec25f51cf9e0a1ffa8e6c38711f5472e77b80f6a3930ab447c51c7856223e28e2c2b311f1470e15b88f8a3833c141a451bf856a23e28deceff0b8146ee77a8078a3733bcc01a51b782e223c28dac38f11f546ce1c288faa3630e2c47d51af871223ea8d6c38d11f546ae1d188fca3530e8447e51a7873e23f28d2ceff024d468e0b688f0a3430584477519f82b623ba8cec15d11dd466e0af88eea3333bdc2c85197838223d28cac1c311e9464e0df88f4a3233c0c114518f838a23d28c6c5e911dd462e2f188eea31317ac47751878bca23ba8c2cf0b11ad460e44588fea303223c47f517f910e23fa8bec69711ed45ee31788f2a2f3224447f5177911a23fa8bac88911fd45ce20588fea2e307a447b516f83d623da8b6c1e711ed446677a84c6a2d71a6447b4f278d1e23da791cf0d08d1454e02584a111dd3dd67ba9153155a2a8c2b68aa4a2a7454c7918a8f1e4e3c8c547915322d644645408a691ece441479b8f5f1e3244547ae89f7123e27e2793ca7b14fe3c9c88c516b94ca02d45335169995639c46564fcb91ee1aa47e5516785c23f2417682e9030e062c484516582b223ba8b1c26704da3baa8b0c8ff1162185c86150bb91fa110c47e81112175457e06080bf1dd5457635184d70a41456e478813f02163cea835c49d20d54566478810702ee40028abc3571dd5445688a8a0a9e473c8c54b5035a06a35ca8aad0351ae1454e7918a989e6f3cdc51b5105a20a291a8a8c8f501320854884514f87b20d2c1e1514d91e613548a5c8f30caa18ca8a4cc5b04fe31728a3cb810cb22e0a8a2c3d9225a0d2c1e4514391e6)))) (q (q (ReplayFast.packedGroup 6 0x4e4647e8d17206e49ec68f8d2f26ad4e3e5f98fdd17e94e3666992a319a94e2e5f986e917e94d561d49354a7130c849518faca70f2e043358b82a69b07dc0f88908a70b164c8cc5383916613ac7e88e9923f538ce47b80bd11fe38cc9c188ff11ee02f49c2833326994e1647b88ff0342067c7198e4b1c9a3ee49509131270223f49a188f0a707482c9c1833304d20c2a9c1c43711fa10d421588f7017a404c19282610619404e7258e4d11ee02f47dc938106220c6c19392a3245623bc24d8741109a23c447b9215028207c480983c8a7031ff42538fbea6bb49cc94e9275199649dc7af935ca6e319449b84e3391ee02f4719833304d20c2a719c8f7017a38cc1928261061938ce47988ff1c66482c21d88f5086e23f445b8435085645cc47b80bd25564c149c0930511e20c8447c92a3064e0c6c47b80bd245623bc90a814103f207c4973890922420f9442683c8a7030c443fe832f25c24ba489688f1242a05040fb81f1079224241e788faa6ff3bc489086e526fb261c3a24e339c6623c273dce7b23f53af63728ebd1ba939ee47c84d51cf6474a719c8f711fe06840cf80bd02824a8498f83c1078644c418683f107ca38cc19789090856482420a88faa60b23d43299304a6f712a47df537991e607e40f990e70b3223ba750cea121cd4dde7788fab26eb1bb43de53739e2623ba9b8c65712154dbe647936d994632e29b5cca326d332e46655367a1123dec9368c3f24ea314c93b8c6924f631f49ab8c8f1a5e328c68f8cb91a1a332c7af8cfea6cb23dc107936382823fa29b0cfb91de21bb43b0535f86420c32733d1871cce46229aed27b19fe4d5c9adcd0d26b3347c6974f0f9e1e3bba9abd249221a40b49258f87210a3dd2829d05311ed4d561d38908a0a707cc82953538caa3bc29a8c65523b54cf699e88fca69f0844484534d861609ac1328f6aa6970c444b2830ca6932d7c5ba53478bf6462a9a2c741134e1d0a9a1c3ed26414d0632a91faa67f16648bd533d874e0f9c8d4533b8caa138c8fd53398996446299bc0bd06420c428b8c8f71fd225148b85335891e3c42999c6532409423e7538e9b24093eb647c8fad1f56135484753318932159c291532f9f563bc437291d8a65b04dc995c3d920dd3cae1ec8f2aa653139c88c53278fd2127499153258ace401a991c4d70d621472990c14107814c7e47b81f1040a45b298ec14107e60f0298dc8f5088604448a852ab914a4aac47c5319a2f639fc87353178aca134429052ef9f7e4bba970d2e111e94c56905843b11e94c4e05c80bb1dd54c4635092f50d354c3e89683c4a61b44b41f98756a61739a48c55197a32e25048ca5309833a066c950530791ea22c497090f31f724c162cf9204a607065c96e52d188324b428d0c8ef233e24f48d0530191f208d417591c2a0cb04bc83252ff8292052c7a350dd899a437482c52fd9e4e266c8ef52fb89263c4297cc1331dd538de71b88fca5ef403447852f58b8a170c77652f3892a3c42978c10d23954bbe47e8111088642ec3af875b04960fe490352ed9cf23a042ae52eba25a0fcc974506d91ea167c83652e99de23ee43778760a5cf23e426a92011d0a474a972c141025e23bc3508f1322d54b8e1eb92cea5c3137c32a92dfa0fe26648fd52dd817a4ab296dc181030e3f2296cc193245948a626e9228a5af050409788ef1e2641a296acf290416477a969c8f5231e24b4860505791e2415c7e252d1a55645d2953c26101764a9a967c3c312960f2a8abc35522ad4b3647e88b111e94b2e104821712114b2647c92b92562020481d52c7807e02ec09691b8a58b091c8ea4e939d2623fa961c0ff23354b0647f843b24164afe0ce819b1dd54af611891d4a5771aec34e91dea57305dc0bd8fc8a56f07cc0ff91dea56b042c8e552b386d20d9c77552b182ee05ec77752af8832104a956c20b03e604ac0f65019a03223f2955c42311f54aa67cd83d711f54a9e020814523714a962879118a5470cb43f588f8a54309bc1388eeaa53f18144794eb79d6e3acc8f2529d997232ec84c8c9f1902322a94dc8fd075210bc8d552999a0e347294bcd071a313cde67d8cd71e6d4a566588cc2a527321c6505291990e326a84acc6118ed443e8878c4aa45f30dc6255111986e3142889d113222148de5c38b9c9f172e1c5d14f89a1da2dc27c2cb5b16e148d65ad8b769ee33dc45a3510ba2162c8a91ecb07164548fe8858b1ca4832c1c58e5247a48a491c6625245a48649146595243a476490c64e523ba4764904644523ba47648fc63c523ba47648f4631523ba21e48ec626510fa21e48d47c28f8917f5443e8878c38a46b48d47c59237176948d69199235173d48ce9189233171148c6876923116e543b6876922f16b943b67b890ed16913dc67bc8f7116653de68858f79163d442e7c0910b161144be0a088f7025e051c89788ee9e0b1f947829094a0ef1abc7819076a51f3bd405b807d032a01e2825c79109963bd430984e72095416e7228e4120b53c2e3598f0b0fce212c45188d6a51b1b2c2d5528b90b2172a944c8bb0b514a1e46886fea50b23442d3528388ae087a81ac45700c53d8622a8426a17f115411e4f6988aa080a7bbcf771ed144167bb8a93220a42fc5554f819eee3e047b08a94a147428c81a524da1464932924d24924994a066928d34a4ff) (q (ReplayFast.packedGroup 6 0xf641ea83cf160248f459d8b4d16c62de45c78ba524724984934908924da49d493b907103f207c49a693551e3610bc81d8fe11bbe3f5432c92a1228637d48d488b125c2481441292e8a0e34e3c84c9135188e23d483988f7175a3fb489c8f7b187e314c6348c7d191e328c65c8ccb1ebe33fc686939111624fb497092e9104a23c490282050cb24d5478d907112113a169a188f0a74302f49d0830ca7e709a49dec333226141c62178fe0a29f23dc4778137229e23cc44d92ab11f223ec1ec9071266e23bc0f9830126024ee49de88f0a29f453c47d53f191ea38cc47b80bd27e209a4137827104c23dac47993f31d0a1dac24d8ee127e64fc41308e8511ee41fc9f993f11d0a09a43b58e3311ee1ff49c084a70eb61d7c896939527be092c896826109361dac77d8e4f11ee09c41378f6b109a4e6c3a08eb111f23d6c8d59287088a233c8bb8edf1dba232a9efc3c9028223c283fd33711f24e6c71283c9028223c2770c8fd270222c499b8311230645dc47c92a3268a4e6c813884b1c020f2489684a711ea3efc3ae8ee1103e481432b86510fea242a700c14111e138961f688f09d0b4fcc47b93f104de09c447982611ed609a447a8e33017a3a1447b8e25028223c2712d2eb11ee38940fc88f526f207c40fb93f104c24fcc70080bd06220cd419788f3079223ec1e7934d20fe4b849ef82bb253541fe19a884d1f723bc424e93450e8623e4373907e9d0b23f445893ed23064eec99b8f3d11f23a149bf53bb91fa4fb447a88b10ffa4b8474792e921d612a440d8f311c754e7e458939e9c4b23dc9f893f31c0202f41888fed1c4a4eec47a4e25a5d60cdc19a832f0ffa09bc13888f311ea0f2442688fb07aa0f3c71293d30caa137c9708e7523f6382c4788445274538961308fb91de212749a2874311f21b9c478820520fe2422975c3ed11e14e7e40e9182a0ff3c6c20f91c29c0f481c8d482411c0e3bba73ac8f311ea39d432a84df095641fc78f91b69c034fc49f988f304c223d419092a311f24f4c9bf85990ca61ac4873537f9f724dfa9f9d3f311e146ae90391ab1bea38049508fc9273d4e563fe82d727293a3e9838fbea6bb31ec6488ca326b94fce47b80bd27e60c4419a832f0ffa23bc0f981371fda4fc413482051d1e4bac3b59381094e23f43af83ed04960f241ee83d3121210bc71290191bea38ac9cf92a0a5d723dc05e93f306221ff4477813711e638cc97588f711de04dc1f683c907b223ea975c8fd25c24fb4975939d07914e7e6f182dea73b0f6447d53f391e223bc9f9832111f24fc41308301064e0c6c47b81f3017a04dc7f688f304d208441028e8f273a1dac253939f079244b41f683e502ce1d7447e890923361bec6f992a11bc60b7471382e2a73b4a8c19088ef273a0f2489683ed02ce23f48cf92e122a63af44c48e62a73b0f6447d4e8fa7e209a47198e111d1e4e729f9c8f711e638cc9f688fd11e204dc1f683c907b223ea9f6d3ed11e94fc671993ef11ed41ce6bb9073116223f29f7c8f311ea02f4898830d0ffa0c8447c93ef026e0f0c1ec88faa7df23bc9e993a111e223d49a1932111fa4bac9f6c8b126094e8619088f9064a4e6c9d0537da6fa1d1a9cdc76b27354fae275864ea7cf10e42094e759cea4f9c9e453e9879e24229b1c8f704164d8a9f3ce791d0215629f2c2bd057640629f1cd2125024d5c9f0cd2f1a6240dc68a8d1aa6d7343480c8cff05a63d7c64b936aa79f3ee43ad8761094e4ba49e788fca7bf4f4c8a58e59207539d673e8e750ab14f7668d8d2aa7b72cac0c68b2ca7b323f408483ad1fcd4f5e5c0865d17054e8e9aa93a2a7ab2c6492053d391e6195426a93c8a7a310848f053a3a03246a415d8df5274640ea9e7c24b26aa40629e6cc8b2797327c65a53c991e647fc4cb9200a07f23d47dc90f3207d44167dc87609e6313948994f779eee3cc488253c7894e4bba9e2cb191e4a23c459c8b3b276e2c845808f82a7873c5c8a98f66a78330ec62753bf965617cc59653bd91de04ac9d953bb91e6194c2cc86b121cd4ee647c808105de40ea9dbcb2b02fe2cb29daccab05fa32b29d9c8ef1dde4ac49d8c04523414ebe6848d1aa75b23e437488e704754eae7c38f749cf72d5c5af4e859d0a39ea73fcb810cbe2e0a75ec8f91f723bc475e8760a14b32ac8528cac9d0b3a1473f91d2a71347ec74c9132a7271b8c8f84e1191ea38cc47b80bd116638449c988f29c230c4418687fd05ae0b4c13782711ed63f449c184eb11e63c7c8fd86551de24d84376912d0f7a481c3e48851109e206c8c1889511ea2264708890aa7270c8447c889b27264e229d4c8fd232646a41d490b3074e072c48453a784d6099477553a58326065477553a39bbe3baa9d0d2cf11e1427e896909f07914e7e9cd88ef07b223ea712c8fd224638949034e1b8eb626a43ae509fa25a1dac77d889b255623e447d933706420f6c1ec87fd11de3edc7ee8fbd2386377c04092a11bea37cc84f8e1b21663bbc47e8e071f7e12ac8db539d8ff21dac253875aa513129c3ad4e8f91ee23d4459876b225a4c8413782711ed645dc8c187f91dbe44b472684a71fa23efc7478f59250a4a24467885711963b8c42a539b893621349a253998b2e3bb29cbc8f703e604ac7f65395894e3f443af8f1f0df2481a9c9d38311e94de6479865326f1) (ReplayFast.packedGroup 6 0x3ceaa0bd1a312964002a0ac8f9050a3f2481d541387e605141e0541185e60be4484540f84be098c775540d91fe185c459917e9e5b0c84796540b91f20c8481d5409857a0afc8845407954a15b4551540594ca1424533540391f2320c84c93cca80323d4221811123254ffe47b861711ee39bc35f899b0d1d4ff647b814127f7082c8b753f98d62461a9fbcf671e2e2c647b853f587be04dc731c3c312f20f1275ec3df025e0f1a9cec8f1041638ae088911ca29345246278c3318754e8e8708d2127c24a04926910d1ceb40b492590851d614a6e8fc899d22653cc635f86151e613b7638b87191dd94a1e30388f2a22f195426f9202a7bf09841929017a02e0c3a8d5c6a111e5494e78b925323562c5c9c793df222d46ae7929116a71f4edc5804f3f99ee43c467c4f1791f62b145638f171e7e23ca78bc10111dd3d9e7b3849f1e2d4e2e9c5938f11f13d6e66a87ef19a53ac66c68f90a7bf3e0c928532fa65e23e29cbc8f70162083c9cb5395826e0fac1e6507f910621e48f24ee1817a4d7a70ec8ff086e3a4a961c177258538867108e1d05c1414e47b80b120a541c69dc93011ddd37f637093678dd647c29e2d3c523c53e3e124833305c94cee99d88f4a47322cc45c9208a4ab00fc8dc536b8b2e461a839c56709324cc480cc98b0a3d4d0647a84df26814e7e2b4856b12154f3e2b284df0ac14e3647c86e909ae42a2975ce5909ae40ea856cef1094e42b2784c56509be15726e4cdc900a646e2809c3330ffa3ee49c092e89fc30fb41e653078e8a1d1c24f8e8f22c9416627290589c4b1ac424e8ffe9d1f0f6c47d53bb8ad21ab4292522b846248aa700c7411d821cfa90fc13511dd38e647b86b50d623fb409588ee9d3f45ec74f9200a67f23cc358933ea45709148ea4fd5894e38ca999c0432371436647988f521b24cca719c4eb20494fc647b80bd27e238cc9b188f0a7df1bcc7764e3391ee4fc471993ef1faa48ac71c81492542487c99b88f9113623ca71cc2611c72380447e522b91ee48ac0a088f0a45738cc47a93f127de3f5491588fd11624fcc47b80bd1fee07dc0f888f311364aac9f688f911f64cdc19087fd066a4eec9708e8f25d212a43a9912d07920f3c78d903b238601f411c8381254247c477b91cb1dda3c7c798522b91ee38040a492a1243e4cdc47c889b11e5487e05e830111e6226c95588f9243e01f415f91c49c0323dc05e8ff703ee07c4479889b255623e447d9337066a23c447c832107da0f241e78f1b2076470c03e83811d564a827ead3ef04c223dc9f88fd51c0223dc05e922b11de098471288f511ee02f491588ef065e0cd418093071fc20984983939b079205044784fe19fc205044784fe191ee02f491588ef1fee0f247f088fa9c4b4cdc47c939b1c4a05044784e259c4a0f22700c8fd1c0238e27eac8f71faa05044784e3991ee02f491588ef09364fcc3b59381266e23e49a2884b06224a8c813939b1fd20f242538e391f7e404c7848f438ff63d143fa907523a14f0e8598fe6a78b3afc8f24fd5a7de098447a88f7017a4fc491588ef27e638cc7fb937911e63f543fe832f066a4f145cc88f727e202f47fb81f9175e2dac47a88f3228e2d545a1922b11de3cfc5808f8324a2445c92b925b1e824fcc9f78261226a30cc62393c31c66299419b8a8f1eee48f459d8b4d16c62de45c78ba522723d0c93492eb26f24fcc13091351866311c639938b214a3dec61f8c5318d231f493588f127e64de40fc914d260e0f2447d832f066a0f3c9a6842f224607dc0f893550ffa4e3405e8cc1279e4e7c80c91a905a60b440868c97254249b490f92751902323c9bc93f303f2453419a832f03e207dc9c690e11a6e33dc66083c911f60f3c9a6842f1a0a49dc89188f11ac24d543fe907319ee4f3c9cf936b27214bae9758301066a0cbc1e48fe111f54f1647e93bb11624b848c192e9225a0f2447d83cf269a384621591229fab4de40fc80bd266e0c4447c92a3229a4dfa7f0c8f911e607c40fb9355079e4d3478d842f083e40ec7f08fd50cb24f22983c3ed11e1448e20a8412a7df23dc05e8e33061a0c8447c93ef113623ca9f7c8f727de38ca8a7c5710ade242a9f8c8f7017a4fc44a78193032a4a84186914f028223c28a7c0dd1fd94fc69f98c4721c234dc9e18e3311ee02f45328cf7168633046398b9911ea2dac83993f1229e23f468a912304de09c41308f6b186635844798b55271a44d444d914727da23e464188fb1a0a426499b938f0ffa0cdc54792e1260e4e0470892e9212e23c458c8c9710a605041e483d911de2c0479f8f831eee4f147928b2124822d3488b8b3724aa2d8c5a5925b16f22d7c5c78b75174a2e2c91c8ba124c23e3c9349366a24738cc9f888f7017a0c3419088f9113623ca84fc8f703e604dc7f653a1826e3a161ec83c2a29f4fc49f98e3311ee453c7428efb27420984479876b11364aac47c88fb266e0c849dc87fd260242cc77784a70eb644b484f9123077a37f48d64e859c664fc447b8c731c22325c742814111e13a168a788f71d0a23cc44d92ab11f6341483883ed11e141c65b588f511ee09bc13888f3228e2d545a18f3f278602f453288f9266e0cdc5478f77249e494488b925724b60cd419787fd04c24e3c1909099190644d49c68f6b1ac230cc62390e11a6e33dc6608b990792))) (q (ReplayFast.packedGroup 6 0x4462a87c90b0cae2284900550d8e360c32a85c14103d95426479889b0d621844a6455078bbe17848bd55059ed652dc8e55503991e34bc6518d1f19725314a4254f3850a0ccca795501960648f44778b35166e4edc58b9240a9ff23dc05e81f31bb323dc6ec8feca9e7096ca7954fd9d3e3bc2a7dc8b7086e4792a7ccf29041647eaa7bc5070d3553d665a8cb7227e325c948502f8f9640baa79c31d062553c605e93dea9df134c2b28522a4f30d8c1b294be9c671fe471952598306062c7e4525da4ba49645c08b8316f22db44a98b6a9cfb147c73e851c9efb02f428991dca8772a3ca028f76a6d70a4ca1053a9a75223d292ad25511de3bcc8dc8eed22a64daa7a1c4a71e8542ae85591dca4eb49d4a1d4f199e3250ea93bcf1924ed3e367c68f7c9e4b3c9459c5251a4a22ceaa1dd43b24f153b6a1d8d0e9ee7421c6588cc8a48f3cdc9c58f671e2e491a7bdcf7b27163dcc62254eb9ef63102a1ecf7b187d421e843943c9ebf33347af54bf818a52faa74c6b511e5381e70388fca923458c775915729214b9e97388f2a4570994146922aa8bf37d4a2f52c3a58623ba88bd11711e94e4e38b9392a83304fca0c5383a70623d271cc6a31c71487e35188f70d6a1ac490f8feca7030ccc9c054e78a0e1aec2b4855aa5ef3c4c97b53158c1a23fc30785ff26294aee95d88f6a9cb182c26792a4a9c70d3c12392bca5c70984971512b91fa10e489554e1a5561092a6fc773219a1de49ae5469877251a287dc355050e08c487d5493a92623da978c36525e1475e8eb88f8a82f505c47854dd832a031414b92209e633cc447a50e9869e0a4c12390e8a5fb4bf447b54db8c12165c2e19198a47b493c91e516d9e521afc8b6529ba53623d2a6cc8af22f1535e0618310a9ab226c8bb54d3916645daa68c36306ca3baaa67c0c70619533624c8744a99742c48ea54c98b2e45eaa63c3d7078553166658f5ea987016c8dc54c1893a1cfaa5fc0c71dd552f647a820b02164302a5dcf291fd952e60cb93e6a96f0d6c1ae8eeaa1a323cc868917aa96b03148dd54b3a4ea49daa58cf791ee2372c9db8b16a95f32d4a56d43d198e421a8cbd19711e952ae6519369a6d23d7aa54d037212e23f2a53cc5b12d2317294ad2951e6d529647f917312e24832955d2ab11e5528e30184e9267143464ce90d0a94323d45b59147293f2dd45c553f991de12749fc51a791fa0fb48d3895f28fd527606292a0a93723c447b81411f7623f41f688fb21e20f641e45499a21a4d6ea1d935aa35334bc8864ff1808a05ec0b15093a1263fc44844e15a40e38548d4549791e61ac48a1513d97022e0c89e866112154fa61ea93e8a26f2e4489b8b6b16e95256144843b214d524e8b7892f1fd152461218287257939fe1b192c4a7af4f5c73f8ef0a16b23d422190b4a067349c69490e32065523e5c094231705523647781f3233d522e0c781911211514ea29859b11dd522604a91baa8d30ebc1db88fd1dde2114a345487997234bc6658d1f1ebe5216a1d8d0ca90725648e2548191fa0fb4903547f91fa0fb48d4547d91f208d4a3c52f1827e4bc2a3dc8f301f603f447786a122f54186170895d05bd375e8cd8dd720c151e647c91c3124a471a834c8f725ea41a2a38ce431c7e51c447b54778d7e44caa3ac09905c151ce35184d70a3951c635092f523b9516ea2d88f0a8df3bec17b8eeea8db03f407d88ef11e61a84306946b913645eaa34cefb1de1519e37a91f0a8cb0154a0b546391e246dc490911ca8c33c4c1e3545f9be248b408692cca8bb3ca4902545b80aa085479d54599cde23d2a2bc8ef28a64672a2ac6a10d4e467aa29c10111f5514689a8c64a50f4a1c0cc88f4a13f23dc05e909ea89f1fa43f788f9050a0c4aa26c09905b942de2b290b6a89708dc47d54498ab626442af507d91fe106483e54478a121482a22cf9726bd510e28885c509524bca8e4c8f9239225ac8f9535d9dfe3bc29a8d3511de13cfe3f287ed12154f8e7ee8edd23e1438647d90e127c53d6e8708f5b1e7e31ac63e8c6526b93e0e78b8b1911e223bc58193b71f062c8459a5391a1c24e429abd0e126ad49d67ad92749e6f3cfc7ad8f369ebb43847ae50879eb6421a927cf17249d444e9c591129efb4e2c7be52339e2e3d9c9198ba29ef74e2c7bd5261a7164982792cf171e49510678b8f82a2173d9c78b910aa4a33c5c928523b9ece4e2c78b923b1935443e7b38f172716443a7c4cf171ece3e22918cf171ece48c2921cf6727163c5c921523f9ece3c5c91f543f9ece3c5c9198b9c9ee33c5c7b38f709ef33c5c7b38f789f033c5c7b38f809eef3c5c7b38f76a1db3c5c7b390ed16ed495e9299256a493438492450a3a1c2428a926d0e1249944568709114a21b438488652799e7e49e293bcf3f24ed3d7e7ad8f5e9e333d6c6688f18a87b3cfc67e543b9e7e33faa1cc50b0a1a3bb2a1bc7ed23093f763748fdd11f150d621f83e9067a086c7915433821e472aa18ceeb1e8e091c16e4dd7a2ca375c8cd542f91f208dc18e828523e550b6088918ea85723e4776941b0dc642a2a14c14902963baaa13c8ef07c64594024804d1ffd509689b8b5516bd508e337866b1de15086199830aa83f23bc0f9813722c9507642983c09ffb092c7fe53938de64e4a8ebd1d7134e474aa0dc7890f163bb2a0cc3ed021a) (q (ReplayFast.packedGroup 6 0x448e2169122ac4f03eca0f562599560bd465656239cbe146ab10c83d1086242ab0fd45323355876982903eac371d744c48760ac3307bc102916eac2f12a497d56158c064162b09c8f703de58461028fecaa4f4a54a93960fa1323202922c63f0c7a479278bd02d210a4eaa7b3c83d23614e2e35893231e6f17748bd55419a2a346caa0524ba4964212aa1c415082e2422758d2ab2399443e14a93f2a80b135c993960522c95716ae2940514f62a3ca03910ea0cf419c758556da0ce55b2a92d0672a4a550aa58d5c5280a52c2843d5252b8a50148435247aa4a5014ae29246aa4f5494a0295c52a4e3cdc9c58f671e2e49146614f41aa4a419c7a050e1a0ce43829d1d06727453d6ea9290671eb54fdeae2940527ed4e468339390a6af419c9ab5095aa4a4252919d4052b8a48ca935d52524d54226a929088a2175014885523baa4a5014ae2952724753e26a0295c51f1148c6a0295c52461490ea9295c5280a549c921523fa80a48faa1fd4052b8a50fa7b8d4052b8a3dc27bcd4051ef13ddea028f769b9757146e550edab8a50148765257ab8a495a929d5c524a62d445b4502da0ce40b2842d06721095836a928c7aac1757145a65609ab8a2d2ab03d52518f958163f4849f0a39580e37792e913121d72822d0450ab9580624c8526abff1fe42539360abfb1fe42548756abf743bc37789890fea1d743b89370abf323fc20a842b24113f0637b91eca1ab43547e09004abef23fc904895122e557d628e8513061557ce28390b70a4d57c67cc95caabdf0c3449a8312a6a7194c9a955ed81f6472aa9ed2011c324aaca9e55eb808655a2af4d45322f5579e08291caabcb457c18555e3866e420a73ad067249a39d2af0d3a525b9577e3518e6eabbb110ca99533589464cd2aedcf851f173e2c7c655d991de03ec1f19164abaf0cfc79154a7a94e311a833d0672bae23f46ba88b71aed419e83388f4abaf35d42228d76abab2dec89b55d391e61d943b58fb909a24966ae595d0a5b74b6c92c8f1aa5a3106447f92ab25a226d48bb55d18a4226142924ea191fe46048c2905e9d4f3a9c75055cf8cb2074447a55cd8c4e457428e8e65200d4e662489398ab9745ec8039200ab9303ec95a55c791f21b9486955c596824a1c5a155c387be4b3aa12c8f516da2de4a1255c191fe10641479172ab7f02f4192830cab7b23fc14a843b2b2956ee47f828f20f9565647f9595241556e665a957aab6f110479155b5a2ae0f0aad9d4851a3d4be609c92f8a46f48dc889528f812e0a2c94755b1a2ae50a41e155af8dde1d72ad6c2e3125a0b92ad5cb81039e2e0aad4c0ff2339569e1a992e2ab4b10ec8a855a386ae457aad0c7ef0625567e47b80c326c5545ea028a8f280e3de27c0d4051f0155165b08b752a894a1e943951711ed5676a1e8c52a1a723e43f484d721a5566e20c835320fa254490455998642565e0598310ab2b25dc85e55938c12182c7764f81a80e3e02ac8c3532659563e27587bcab1b0f7c1e2558b8e3a1c8428e5589827e05147d7558786360c3aabfc08f2afd4d7617b87dd26b956168a980490e895136221944cab07514c868510198d2440462d8c5d2a8e30ec3b9948f2b033e345c58ba0a9bf316ca6f8c5caaff0bf490c557d9c0a3bbaabdd4ad1a1145e68bc917eaaf3500ca5654fda29653f289cc0fb239937b68f98ded238555ce47c84d72ae5421ea9390871e2e4e2c7b3924519913e36a938f8ca48f549c9234f41aa4e49745bd8f41171e49845d2926922724224a1e926d18a652cc634927b18fa540c9ab5113aa4e444aabbd5272271497ea93925eaaeb549c7a0510faa4e443aab9c8f9113642a28bcc99f22f1508e47c8eef1f9208cc8df535da6ba3bba88cce592232184c4795571aae2508c32992d2aae33bc4a11865525a555be17082df0ffa3ff43b0556da9da43846828d08aa1323cc26b9508aad723dc1058fe8aad3030402c91b8aacf0f641e34de19bc23794884556582220e92ab1c5a11e3e5204478556191fa22c42d093c4aabf3a3c1ec8e012abb1274477555b91fe226c3c19182aab309a4aabc3f31ec93ac66458ca524e652cc93d9249205a3ac4842924b221a34bc68f9485298a32e494e913f192d39ee5c79137228e39eaaaac43b086e407447a545d9fda3764a2e55539f72448424d9344aaa3508c479554f87be04dc1e1554d91ee4ff44979362aa972cac2fd8b2caa934e1c479554798b61de462e5545971a2d547c25543aa4e345491a8b8b17423e3461d8c4f18ca31ec6458c9f196a52b4a768d1f25023e1491b9113245e425494892951a16346c698910d214640b49d5908522aa3d74aa0cd2d1a0a4a5aa34cd271a52211ca34553fa3ea261c8c4553da39a514ea2988f2aa7723cc267861322f554e634f86ab121554de72c851c9c07380c8da5535a9d245eaa99c8fd02225202a98c6110c263bb2857cc5b215e3172a97c5a1233154b614c917eaa5723c410581411fa554a62bb857d212d549e5d794e9175949469288b1916415496639829918e151a669394691a51548e28692faaa4323cc306889b09ae514c351917aaa3f0a3c9af51b3846a46caa8ed2ab07fe4602a8dc315064e0c6c48455198bfe183430788f511fe10e414790809f9b23f421c8fccaa2f183c47955158a1e1444776551382fa05e44845511899a) (ReplayFast.packedGroup 6 0x582eb038c8e9e4b3c94b055251a4a2582aabbcba72aed582659b9608aadf111447e88b7088e23d2b35c4172cd541667cc9058ab9b1894ae6561fa792587a830d0612add5c46878906ead3f5a7c47b55a5ab4a23d2aeed5dd11f9566eacd88feae1f0f6447d555f87ae557ab86c2ef08860a14199809104920b9a9f1ce471c924f8ab85c34b025e0f647f0545fa9d20802b6ed6dd11ed43561ae90d4ac2b132cb0a522b869e48aa7f3cfe711f9510e38c94429bef37dca2f5419a83223c2a71c28729c53d3e2558f4ea9eb53d4a015113a4de52ccb4556ebadd6444ab84c17b21f95a2e6458ca519724a4cb455707aa860eccb6a57058b4251dab10d6211a5151de47a84eb28ed5c0e6408f40abd7098caf5543fa87e444aaf5c12d2bd55a4eb498d26ae0320f469456ff972e59cab7ec5ff0d35463e8848de9231d5bee14a9596adf32e2c7c55333a66655127c6d26d287a52cc6299503a4f631a49ab96072a0548ce9198f8cadef23d42d0860124055bd680191ecacdb32e4b3656f38b3e3eaab78c4192949593e27091daa18f2e045c190c72c9d5bbe75291eea6b349ec9ac54b7a96e57da8ecc7c523b15bb66e59234add72d54a1f56e98a1245c2b46d4c52d193c5e8868f5d1e2d5b9ea428d091a3e346c6978d2b22ab44348aa56e58dee57f29b7d60726de53129e5d3cb1ebd5b8e7af94ad290a342487056e191de0dc41bc96dfa33624748ce4f839f065822b0ed61d2c355406a809608ac1b319cb0656dd8a0e1afcb4f56db852a3dba9c8d48527214cce6fd8b8aa5cf0c94139562991e63e64b148e9f25cd503ea079332adb342dc86d8522a87750ec7c0939714f54216a568d2f275734248868d1b214634ac81693aaa2ab428c7ae902d22aa3dfc8428f90adaf0cbc48456d591f646d449e91aeada74aac20c90a8a79b49a48448b6b16f223d48a38b8f1a0a23ec68a88fd192e2d7ca508ba72aee50f46298c692c0e323c6519273296659e45d08d271a523e3442383b9187651bc6278cb918ca53149e656d19bfa3bb2b67c3e1082e0c9c0fe91e0ab9304a4ae456cd89ca5392b65c6e50eca1d12b64d2ab083257c2b63d2e1260a3bc2b62c2ab2b595b0e4c88f20ad8322dc4589594ad7f44d4b3c550faa1e23caacac8ff052a5652a2ed45d29d24802b5ed39f2ba137ee8a38b6cad73313c65c8c65298a5ae287ecd271a52425c1dc83b721f953ee7fe94fa9d9323f43778ec923d93b06377961b1d8e3b043d6564197022e0c0e79640a96329ec58188ef151e501ca5850d582524352960c8ff052a56f4960819d1bf55aee47f81972b295ae678c93cdaada58349e694acad6f2e045c1948f03a2073c89d56b5a746341468456b39d1245eaacbc3372b2d59a60bc9668ad6353b468f55b983de07b2877d3710fea43ba833d06719164a746938d29193e53141dc8847290a51bcadc93a2ad5f129ca24564bac961472b56c4d70ad21ab4ae856aba8763e048298a7aad2f2c0c47788f116324edcb4b5451a8a25832799c8f7017a3ccab54cc4f2d315a5619b9694ad4f32ac65696a585ea0bec4844f5b988e44d47ad4ebf850a3c6c1724ec99d923afab51d15f2bc55a865d29576ad3f17fc35191dea6bb0bf49ae569d966a5822b4dc31b06215a66632960cad2f49046e5548b995632b4b1f82fb05ea522ab4ac09505b958c63f49630a2a3042c8a85693ac1e34a2b45d4c5196a5a2aa44d15f291159b6a62966cacef31a493696072966323c93d8ca32ced5a466e58b60a32f02448cb4f579c260b747fe8f56ad1f2a3ca0390ecad1b3c64b45d4ad2ad95a266e58f84ad0f3f248645685995632b49da935c9edf0cdc0618f6eac67137cb1953aba7563d74b41d15521094d763f0935cad031fa47dc8ef10dca4c1ab3fcf85246d59f664f967b98ca5834645536999464da4a925679992e2de473d8ba52aee50f45ba8b8b24ce314c5d08c691f1a581c61d926b1eb7313c7ad5677a90e4d5ab3acc8b1a12327ca5750c985ca0b8411f90c8ace72e847c6567194f62a3ca038f889ceb443473a566f84864752a08d411011a0b8aa02c6a3280959b693d948526b34d649ab560f876e0ee477756319f7258c2a7acc8d193e53d4b078cb4acd723bc20a95432a2659a60fd919eac3f48048ff94e92c3d43560cd95c8a19f433c86a566791fa167c42391ee9d634aac758917301f63ebab32c6a111e5598e45188a112155986776965f89ce5392b2ec3271211596e9179094acb30a549f856578f8a475aac3c32f2b0d595647f828f2b35590e5c095cf170538267f48e091fed416647986b1267e4b9e9738ef0a043408482c5649ac9225bcb2156538ff213ac2ae55e9880247328d8d1b523624aacaf456518186578a9b2c8f701864d927d0c2951f41593e333890aaa231854a88564d9e52524ab25ce650a414d467d59350ac931fbc18656479ed6482aa88c4e92a21591606e80db22c9590e3f7830eac83573c7775639819e58e278bd0a322aa3c5ab1fd3b51dde58f665582f7195942b625590009e133c24856563b9c9e42b2b1cc0cd22c951be6558cad276a51bc8525637899a4162b1ad4e922dd3afe75f961aac67394c72890b70ac226247845631a68a1264890562f9dfa3bc2b16c2851f29508614c9420ac571fa4a155603ac063bc2b14c6110c2650aab0cd61911ed))))) (q (q (q (ReplayFast.packedGroup 6 0x311c5b588f518665afa7bac353265542568999095240959be132966eacb7311c89a965aa6d3311c89a926918a631a4b03926d29664da284ace7923c53dee18d8331062147fe9509650a6a350e4b935165aa424592acccf8114f6427c07395989d832d7ca50522f8c2e460a9d8d2a107853ac647f86052ab542861428321211f0cdc0598310a3c7478c9e2908f1de156d69ef8261017202ecada566b84de0d541e1567f96d659fc47a55738fd255caaa7c2612a9d3e4646386a522f940b68168f90adf723bc47d83d906a623c4967812f2df659ac86a90a111f643541a983d911e64b3c13893091f5e3ac49d850a191ee5274850566b91de23ec1a983d911e20fb496783f3225a23d4b35922f11fa22d437b88f711f60d4c1ec88f309ae1fa438d826f04e23dac9b28eb12c2a3b04afe93512cce47fcb6a8f7b1dd948be64b88f107e644d46238b032882494447788fb06a60f645aa8b63276e5bec53d8f81247a5a745af8b7b226e494c92e88f3294255dc92f92692cd62e64b3994eb18a631a4b0388f711ea451c5b583ed259e34dc682826104de09c46198f6b18764d946278a8f29625a64a038f852e2648dc651922f24e64a7484a927729ea3d7c6608f879a0a521468a8d1f250209846198c97173223ec5aa8b0311fa52b468493e11a3644348518f871eea5a0c7ae8d2b2a82349c6948847077251bc94a8b19247559ae47796fb11e223ec1a983d9259e44b41f983ed11fa1c6c3f488ef11f60d4c1ec88f309ae1a8c47a85ff2a7a194c32a90f322473ffc24c9602adf723bc47d83d906a623c496796fb21aa448cb3582711f5d59ae47888fb06a623bc1ec88f32df65d7c96783f107ca4c5489456f389564c32b7dc8f107e60fb447e96fb0dee23bc47d83d906a64b3c38d88f3225a23d445a96f311e20fcc47788fb06a60f6447983ed11fa5bec47a88b50dee4b3c38d912d2c3d5bce84f8f290ff213acb0d929b0f7a1dacb79561f91ea17fc27586bf2c3643cc8fd56fb852a23bc47896fb22465bec47d835311de0f64479975f11e24b3c1f883e5262a44a2891c8f70416427a894c43b11de435409783d906a609bc13896cf25424c2489493132442448c72c961f0636034cb35561f86220cbc96589092a2659ac0fd961f01a207348c856fb91de23ec1a983d911e24b3c09796fb11e223bc47d835307b24b3c69b9756adf723dc84f8167291a00fcb4dc26f1e655d5e47788fb06a623cc98a88f50e360fb447e83f107ca04bc896826f04e25b3cbab8b9703e602f47b581ed1c225b047948205260a4d0448490132d355d5e66088fb11de0f6409783e507e25b3cb528c9707e644d46238b03288249441a98b5516c64edc58c8b212d3a2d7c5bd913711e65284abb8261186650f46298c692ce630ec62796992e26328c65c94c51a0a494c92e925f24d2581c93694b304de4c5447a914716d61c6c1f688fd225a1afc970975727da22c481f90132c36580c7fe8efb2df623ecb67826f07e20f9409783d906a605dc0b281792bd24a84989941106223bbc18d97072a255beeb7d96972a4a320420c8f2d239a03ec98955e991f603ecaf495ecad4b5a94477575791f60d4c1ec8b5516be330447988f5228e2dac68a88fd1a0a358c9e696791902349c6948419213a211c8e6956f01f64d049899756adf73ddc54796fb01b603748d05487a4f6322c9ab8ca5290d4216a428c9f1a3e32d484251ff91e6194c300859523fd482e943860d24155d0eba188f2acdb5a4cb364eb191363ac2bafd2ab113657daac1c8f301b6560abaec71b07854ec647984d70fd223ec98a86a30a0e45ec839915d28a65b248e6548b91de58fca4593b0a6d3582c9b44fa582ca059c7d2575b8a1253a4ae85759a5424c4c9105757a0263cb2841c2d321055a966558cad276a58f4b5281fb25864eca799c8f71ed63ccabaacedd20255d4e2728556a5cf0f7c9734dfb9f1637ec91952e780924b9aba8cffd0f620b92ba7c8f7213e04dc7708f291e661c6c94393f0acaf1354b2b548984de5224950574d9f724ba42538fbeae9732d47af574991ee52fc85055c384c2570aba3d4f51ebd53fe47b813729fd5d16a758c52a6df31a49b7574389ae1a8c74f51d989a64762a3ac43b28e95d067b581f303d9454647a843b03364542b9fc5ff26a63862b9ed4f52d195cee26b86a321a15ce691a9332ab07037426b86a32b064592b9bc19b1f655cd60ce8fb2ae6717fc9a98638ae63531478c968a9f8323f44578fc0ae5f3e1c7ba572da8ae45eab95d4a12ce55ca668b8f40ae4f1fa42499472ae4b0e5c1c9920aae4725ec8b957219eee4902b8fcc532dd331a4b054fd5863a57ba9a8c4d709d642dc9a887f91faa129c79496e928915c6e14a971aae3b024c8dd53fb91ee04ac9fd511f9ed6447ab8dc43724155836b4c960d2a8e48bca479236acff23cc5aa91472cfd4a5e6858d1b1a624434851902d1f225a0c7ae8d2b1a5a40dc6819296ae3330cc8885717ae26328ab8ad4ad212a53d2935cca51971473e87b91cea223444489a96989ef71b8cb6955118a16544273ad4ed11f6347c81b8d2f250239d2810c333210554166dd8db72a0938fe7238e3f2041585e38c85052c2d497e92f8f7aaaeb55d47bd5261a4be49827bfd57524c140b68168f7e9f0f40b47c35607ac0e49aab89d6071921) (ReplayFast.packedGroup 6 0x50b29e6c6a12b264772b98cb5f293f527cb3953d5a47a4f54b044f6d8d7e3db2a33cfbb28cd4e162ce9384a963051477551019e260f02b3fc3f32826473c1e056e7992e53d494e94ad1ebe5b9ab80d7011a4d579619d95e4a39f04fc7754f2f86660c52736c5f920ea39a47368f2f239d558630686a12a8d4e063b59380ae732d545af973911e55c9668a97251a2d4f5e4009392a2ef45dc4da9174aa8f47744ca917cae775cec4795265988e49a49328c5b18ba551c6298773287a4f5cac1cb8b2aed3d9e69490fd10121dacb0d570591ea22d4b82571fa87a5c7a9b7d48518a64dba868cc532d193ade75b8eecaaff55fc95853518932159c28f568d992e5c5ab93c50d2e4d4b7e96f88f4aeaf13ac8fd4f098d7e3c22b0fd6cf26262424b56c31b065e0c42a9ec8ef2a7a0f6447d553d91f654f4478894b2d5a0d4cbae83c31a6e23cc47883f3225a3e1cb5696fb05460fb447e961f2ead54f6b56835311e623d48968f8711e20fb41f9894b2eba135c47e85ff0d4654f432a87e90ca643cc891561f8f721bdcb0f56018b3e478ab56d6ad225a3e1c47883f312965804b4688fb11fe58043c18c970f121e2c14c88f107da23f4b5688f3113623d48968f870c2e34149a891610cf21a3486888f5225a3e1c47f861711e6226c47883ed11fa5ab4b0082990f161e243c18c971a0a4d448b08679229a1a0c346868b11de252c1ec83f3017a3d9cac1950c9ecf23d430b88fd27da3ee446388c9053222c489690132e9a580c18587f5266a0efca0d905b0b4254bc90294531ece4dc2868d72709ae1fa4a0d90d124025584ae6568d91f623d4479914716d62c0ca20925116aa2d8c5bc8b8f24a6496c6199261188e44d49348b972d4250f46298c692c0e23fc3c182991982226c69b8d6111de4edc1ec96ab247a5a745af94a12ce630ecb4696972cfd5afe5af96bea6a30fb447e88f311fe200c7dd935111ea23cc8a38b6b160651049288b5516c62de45c7925324b630cc93083f3188e44d493488ef276e23fc44d894b0c2e0fb447e88b107b25aac91e969d16be5284abb943d18a631a4b038d371a2a358489686bf27da23cc97088ef07b243c4bae903f20264402b00c8f511fe44b47c3861711e20fb447e83f3116223cc44d918311de43c44a588fb07b25d74b0096372c2e3eea880c8ef07b233040f99337258650ec640963f2c1649b465194b319725314a428d1f25024d5c6978d291012586ab00c8f511fe22c430b88f3113645dc33d86870cea4fb48a68fb92c06159c26b87e92c015ab647a88f311fe226c8968f870c2e23bc47883ed12960f7c47e88b104c24aa48b088c9118e23ec47e88f32b6a141cba186a309ae5ab4ae8856b216e1bbcb7a56ab9eee3e045478a7b2b06565a7c3c8f107da3e1aa1dcdbf28753e1e7c388faae9f26bc8694f879f0e358c5cc88ef11e24edc581974f2d5648f4b4e88f516d651049288b6516f239ecb5088f316aa2d7ca50967329d6494c92e925f07e6311c62992632df60a8c1f883e51a6e2dd447b812b06a60f649d08cc12b4e59ac138969b18663dac89a9101187658649b295bb22e6581c62794b11902550cb4c967f2c16322cb12965b194a49bc65c9730ad3709c4b4d543b9b7a37049d94f87ae9e23ecb7d8783192e33045cc88ef11e24edc58196ab247a5a7447a8b6b288249445b28b791cf65a844798b5516be5284b3994eb24a6497492f83f3188e314c9318b7511ee04acad3835307b230cc9d0966b226a440461d82711e663dacb038c4f26ca5a64a5897132cfe328cb2d9273253a531478c8f86ae9f23ecba788f1160623bc9db943b247a5a7447b812b2ab234dc9e688ef11ee04acaac8b191edd599e6349606ae9f23bc47893b7160623dca1d923d2d3a23d45b5944124a22d945bc8e7b24a649745cc96a124be0fcc6238d37198223f447f88b11ac234544798b550c0a226c5af918316ea528447d8d0521e259cc9d092e329d61c6c6198c53226a30ec8809263189e581cb4c97132e9e44fc37b926f2d2e52ccb3f965b191a329465c94c5290a347c94093571a5e349c694966710161fe488b90eaae9f23bc9db8b03287648f4b4e83f321e25d3aadfd6712a4f48dc8a388f2a47748eca934f8991e63e248a39236ab331af48024f8791e20fb447a83f311f623bc47b812b07b259ac1a993a104e23dac9b28f33280e2a3c53d88f3228e311c69b93b716d6325ca7a8f86a79b2e6447a8b6b160651049288b6516f239ecb5088f316aa2d7ca50967329d6494c92e925f188e314c9318b7518664404b038c3b226a330447788ff1ac21e0c14c968d279a59fc64096971eee56645474f6f91de4edc58188f511e6451c47b8d372b4e098447f8d610f060a647b795bf296244d4aa2574f973223d45b58b03288249445b28b791cf65a844798b5516be5284b3994eb24a6497492f8c4718a6498c5ba8c332202581c61d9135198223bc9e6968d190259fc14296972e9e29ec7c05717986644d461d8c692c0e3d6ab46cc9718665a34888971724e15516a208b212d3a23d45b5925116ca2de473d925324ba2e64b50925f188e49a4aa2967329d6314c6349607192e330447b8b552cfe30f462796992e26328c939929d2d1a5314a788f192b8a5c54ab6568d98664444b2d971329ea328c94e968caa6b4684a2b9534ad7f)) (q (ReplayFast.packedGroup 6 0x3584682887f11de0f64097835307925bec1f883e52b4e30cc96788772cd65eacaac8d37134a44a447783d9025e0d4c1e4912d2ab25eac47e89a51192231cbdc9104a25344a479e8b6b11ea44dca1e88f111de4edc581944116322c84b4e925116ca494c92e94a107e20f9409796cf07b25a9414a8c97225a09c41a9975d11fa330407d96df02f20594a8295ed11e62d5476d96ab172e100c8a38b5f2d2e4da464086bf27da40fc809968d2c353cf676d89a5225223d447783d9025e0d4c1e4912d2eba21dc43e97ab11fa3cf49c090130b3e1afc8f14f3d852a23bc09783d92cd64c4cb568353259e4a844d2912911ea5b3c7ee83c907e20f94aac975d10fe569cbd588fd1e5a3cf48548e592c3e100c6f18e13217e3d5ab0fce112376587ca898f1503f61afc7f1966d233d3996a9096fb1fba1fa4896835311de0f6473284d711e53996290851d2da639948d690e52b955806b008ef0acdb3ee4ac2568d9ffa3afa894c29511de0f64097835307920fc41f288ef07b244a41e14edb852a44a48a688f4af773414bdd57b59cee4b7aacbc2852b2d5ece72784992be55eee47788f1025e0f64bd588fd2f5e269446488c72f765ecc6938d292e02210cbda876b094e3d14a9088ef07b223c409796df02fe12648e857b591de52a487e97b51db55ece47788f1025e556489a8c47276e2c0ca208b1916425a749288b6524a64974bdd83d92f6656d4619966b226e5284934943d18a631a4bd58d15198234dcb4688ef07b25ecc478812f2f7656d464b97ab1a2a23f4bd78cc11a6e26949db8b0328822c64590969d2c0e59b477e93b524da52cc93d93571a5e347ca4294c51972328cb058c8106420a14acb8a8f1eee5a5cb9c9673172e07cc05e93372a425d0ca8693812d0159b6bdd97b3192e23c4477812f07b25eac68a8cc11a6e4edc581944116322c84b4e966d2c16320419082852b2e2a3c7bb96972b9a02f45cb97392ce5573619082852b2e2a3c7bb969711e223bc09783d92f5623f4b3593b71606510458c8b212d3a3cb480b950d04e24e04a9096df25623c04ae6566d91de23c46519273296659b4a9096de9db705ecb6f54a1a4be509473d8b7b16aa2d7a89bc8ef11e204bc581944124a24edc58c8b212d3a2d944798b5516be2dec89b96a12aee2e5cb9c94a12d2e57847bb8db11b6600fcab48a8eab9b23cc5aa9739291e59cc7c58b971f0a57845b54dfba46237eab36c17702f658fcb3657bb91e223bc09783d92f5623f4aac97af134a232446395212f7623ccba184d7240245ec7dc84d70fd223bc2838fff22ba5814ae685690ad6467437786e5200605fc8f38edb273e213c7838727224550fe5b6943eac43588469357bbaf5e269472984d31c96141c92c57b391e223bc09783d92f5623f4aac97af134a23244638783115e5ec41e497b32f731e0c45786f711de44b41ec812f2f625d7447984d52402433cb0d57b78ff213843de57b5a8a64c62882c78311fa22bcbd8975d0dee1fe4afe91051f76597c47956dfadbe23babd9c9a52f5e1fe447783d911e204bc3c197ab11fa22bcbd883c9225a23bc478812f07b21e0cbd588fd2ab21bdc88290f12eba1d84ba18fb8af6343c41a99182a20b23f437b88af23063d347e083531d365d7488257af913623ca7adcc971eb555a677592a12ad15eb611a92b0a0bb1fa482e4fd987da3f62bd5c34b07da0f22b2dcc332cb55da6926924b2e5d52061b09480a7b72cac59688f127b65da2bd4d31306420a141864e059f9251e294fd2872ad64a7c47a4dff9bfe38148c957a782f6015c82b57a591ee52fc9d2956aab5323bc7e492b92b515e8e37b87f90ead4f461f093d0aa4b446ca924e759a2e39d447e539587b24e52bd0c513017a4052bcfd2f52ac15e763f4849d0a355e6e547923eaf3305041e2520d91fa44ac21c83712419380e70191ccaf2f20f4783552f9f7654bab99c5992e6546664019198a23f083c88f4fd19e3e3f42705ce0b1e755bf635f96fcaf2b1afc30b94f6acdf0a4cb375793812e3dbabc8d08924d95e3e6db8dbb2f1d5e2e35f978aaf1f0db4b3f578d820e3bba8c2c6ab23095e2e30a92fcaf134c4c1865787a77e552c778534f840a4d3abc2c21522b55e0e58c8b20a77b4ef447d9559028a04fc7a35781a8825a7458c8b20a77b4ef4283932711e54ef613493bcaeff226c7d650eb8f8643aabbece8f07955dee9a681eca31323cc2cc91891d463862b9fc5992e7d5de608694191c17382c8db55d78882575a8bbc8ff0c1a226c8bb577588865dd2bbbc55f132a1562bbac2492ac95dce3f4849d20615dae354976aa9ef1aa4a7b577191663d4c10a88f4a9a723fc30b94d2aedf23f4088947eaedb05041e6576ba8724772bb4c1851ddd3e9e10a8fa6a75b3ca41059766a30b1f9c8c250eb8f7e3eac24d90eaa9ab23fc30694d4acfb52b4b3e8cb4a17f42fc9d65185918e225c8c257678d52141c80a576581f2040ca825763a06e34aabb0c2151fa5559e0979566a7bb23f468b903727b954968f4890aae0f3c4c7b254c98c125322a08cf132ab157a674783caacc33e7cb3051cf828a473ab8ad3d52b8b4e3cb4e517d8d7245f2aa2cd37221943ae83a90b8a3f347e490189a111e942fe85f824ea34b06048d25117886a2422ac6c12f2b193dbe47a843902224422a16c8f50872) (q (ReplayFast.packedGroup 6 0x5b745b6564dac865932bcfd79f11ed623e1a583c8a943347c93e94a0b11b266c8c54ecf8eae3b3c3af576191e2051402c9760b1171ff418858898ff23db27dac4371f69420621b9080b10f481473c9132b10b0504aac52af851e4abac41c0bd01924c9ac40c10d1fcd3d2e0618f4ab0ff455c971587da64e1ac426b89932f3943de9ef97ff26253b4e76990f6ac9b451ca4788f51df656ac7774e139c26593494d587b89c61f143de5879a5c24c1481f9602b0ef458c1e0587591e244744919000ac5f4efcb1793dab0e73dac2095871832e3b064798b551d8147860fb91e09e1f45a477d8f0eb0df23cc44d84d7240161b6abe81091ddd61ae47c8321282961a6747912d0791619e0cf95ecb0cb4cec7dc55db91ea2dac8a395daa0fb23fc14788ff1ed641f2c31d33b26c16186138826f25420434c25585f84c25db2c2ed2a1202d616e38d900cb0b323fc7b59722b09b613447f585787b25eaac2ac3e507e22422c29c331062e0c42c28c76b1f7d613ec1d83c9225a4792810c269204161361b0826f04e23dacb8d584b9dd6455caf6535782ee03fc0b152898ed64a229e1c8fd06964f0a788c4a51e215f3e6458ca524e652cc93d97cf26ad61262fa91d09c673fa4ab58f291c6623d2a6cc8af29b2267c8bf560dad3258343b98c5ab08f16642f991f4b08b52b4c21d0991969610647b93a52a994bce2e292f2ae4723fcb9190bcb07f3c7c0889132acf33414b3c583daa525882907c56d241d504e1369412b0770fb41b083c8b073141c9935837ab1a60d69de88eeb0670d941e05831ab124032786c8511e1943763c590dcb05f132cae84f0d8ff63c32715c8f107da38aac16c4cb1dd95f76bee8746ab5b3ff437b95acb0570cd479151178856445ac14c8ef01fe05dcb6f52fb8e324beac13c50709a61fa42b29825893a1aa4293582386a623eac10c7fd04ea3fbac0fd4e90d463fda792cf2516564944a208b0316022534596533391e223bc09885c8a1d743ac477520da41a23fa736c5f51cd9583eb0788faaf1b5e344784dfb9bf623ca919cf7124654c1e9be93069ee33dc4999552f9c8254baab4d1cf2ad15d8e7b89762af673934bd95189a31223babbcd77911e15daebb588f6aee35dc447854679c8e519ac0ec71b0615606e1ec88faa333187c8cc5761aec223c2a40d48111f95a06b4088f0aeeb0fdcbba5561aac223dabc2d78511e15e2ebc588f6aecb36ccbb25767aece23dab9ad73511fd4b9e13092e6ae6f5cdc47f51d9a3b223e2b2bd65711f15c6eb8d88fe9f233e4447b5573aae623e294bd29722a93afe8968854a8670da40cd9432a2eb23fc8c089b322e9423684688fea3c707f48f1518590964612aa3d54711ed3e1e8968f86a7af1e249eb55118f0a5442b2fc7852cbd489e3f792269e1f3c3c65556d7adae3afaa6cd4d911fd40f67218e4911fe22bc81e58199b8236f49ed58179b8a370c9ed581591ee18343519546b0273ca435f9108b02319640e4580f9e36470a9c8c8fb1a0a4e42c06c8f7274a4d8ac05c3d90791602647e84431ea1601e22084312a2560167e495acaf87165cbe1580386ea3f9ac00c3c1128e0f2a87ad56f21e956deadb8f1aafff0d5497157fda39e4032bfdc6a111e555f688e97d72af95fe638d97caa79b23dc97a93ccafef1f243f98f04afeb09c49d257f3a542547abf8c3531e555fbe3b591d0afd7394cbf557ed8bf642e28c9cdeb1bce464a9aac31f062e4d528d9c7371f721cc473e560fac1e46cc7774f0f995a4ed478757eba16e3bc4270855eafd304bc47757e78a665742bedd7db11e53aeebf092a09d733ae475d8742afcb527406280c7297e455c95e57e391de165c9fc5395869609a49ca57e191f20c8403e91f2afbf41cc77857dd930a1d0abedc4d122955f6611891aeaf1b415c88e80572f195f5e88e8dd31e755f561eb8353259d532ea658eeaa45f23fc458922ead7723fc14a96baafa723d49b885ff25bd5f466529273296649ec924902d24964434be7cd2f1a3e5214a6297cda13232e27cecdbb1b6a3e7421d82dcaf973a3c1e15217a42e149428f8e590fde47cabe4cf3f0e815f1e3e687d5121546662e19198aec74cccb395299ad06455494c97631eb95f1647997c38d4251aea3588f29dab23f471b91e51daa213c48557c19e3e3cc2bdfc111042a0722bdec4ab0ead5a060bb9680ab9b036c06e919ead03041c88e4efd91f60f6489cd13911f546b6a298fc2acdb3c7c83f556787e6559a7f1c8f70d3a1ae48ef50bfa36e3c7c82b8e1391ea1afc94d57a791e204bc1f997a6ad570fccb554ebd87da3af28aacd151a16346caa08d3122a9587e47883f300ba5e128f1c32b27a1589e47783d92c4d5a36a7481f30a39520e47c9483238d5c5692788f116322c84b8a4e7b96be50945bd8e7aa6d3142418556aba77a559c4774edb89ae1fa43d64e0b8956382a999cf81249e2c84b4e8b6121da4ccc479550586ca0d8c9895669acd223bab52c8fd048e0d8caee544d848e5132a50cd2f2ed34434bb44f3d825e0f64b35510591ea1afc9c157b98d764052894c3ed06c20f22732c12f07ca0f4c1e2536f9a5e50f49b78d1eaf770f941e257afaf5e23ea868cc4729d64342a66c76b29995ebebd788ef11e204bc4d283d92f565eec6b0835310fa21dc43f83c90a0e399447897af2f76) (ReplayFast.packedGroup 6 0x406e05e901b06060314c018dd10e3607840ef81db0a26075caec86850d161a0c33c9617262e3c34130826f293a09a477b9427093a472ca2980fb230e23cc7479869109257b426598b3315623c28e5cf0d23963c7c98391cb1e3e3bdc1ec98a507920e6447892b51bee5f0492288f4a60f4c1c427986911e23a7485c8eab256a37dc47a8f31310e481471d8fb91d523b64be45307a3963c7c77b88f11d564ad46fb88f51e624912a13c8ef07b2612c07d83c9233605944785317abb219e434280bd20360c2438d81e103be144c0eb91732b824aac47988f92e86620c3f484d72ba623bc98b907322f63bc4a299427260d57b647995d1277645ec2b5911ab1673eec77686f323e21cb4b0d5245a26648147dd92451dd94c1e3729306abb302f480d8309018a1c6c0f081df0a26075caec98b320360c0c18480bd300607840ef81db0a2609a4af69443293a3bdc6f891cb1e3e5b04747986907920e6447892b51bee3cc475b55d9a2e6570495588f311f21a8cc4187e9262e41cc95088f30d46135cb0288ef0fd203ecaec94051d1e4c54ba19120ad83077c0f0901b300657b4a4e851303b602f41848303316609a46f882610e3623cc8e58f1f28863bdc30688f1256a37dc47a8f312d823bb48798ead2fb937c6a218ef72836098438d8df101f223c4c55837f07020eec74c8ded2fae3bbac55c8f301f203eca218ef72836127435498a52f5662ac479860d28863bdc24e86a91e1a15942b385690ad662a426585191f763bb481386f31d6a426c88d884b1d2a4152c54c8f30c1a37c4a29947b23fa219c43798a8b157574428f8e5909a2132ca0a8fbb1dda3bec37998390e62586aaf6d01b11de57b407d98aaabdb078447783d903be406c0eb919b315623bcaf688f102ca0f22c59d01b04d202f480d830903be144c47993150d4662cc05e88f30d46078428981d73162620c26b88ef2c0a0f648b258b1b00623cc05e86a320360c2498a83030e3607840ef81db0a26075cc5895d10ace62b4a4e8dd72c2e510c33e88f111de0f64ae492cd314a61e26ebc6a32ba215ac2b485670aca4c5447c92d11d323bdc6eb8ded1bce37acc578eed2c2a52f44784dd79e1a1a8c6eb8e250fda23c4766945301f237c48fe8fc31dde5f5cab8912d1caa580a766d1cb256a3aac78f8df711ea5b047988e3b22824d4c76695fab15b02f428988f30d4662c4ae8901b06060c2498a980311f24b4474c8f0d0e3607840ef81d7315a40ec8e48ef705de62bc6eb849d288623c47769615267223d47b1852f256a46b47df58b3a94a5bc495588f90fd2135c83995f122b9564e3719592b163406c1818309262a600c47c92d11d3207840ef81d71cb2132c97598ad23920bbc77b98af1dda510c6ebc8ef07b203ec6eb95ecb15f200437993e2ad8323d435f96c1240962b680d80c5254162ae06292a0b1533b24ab858a789a25742c52d12d07915bc6b7888feb1471a8447958a18f9e479ac4fc7330e62461ac01d01b03c2077ca4e88f111fa3aacbd583ed021a600ac4ec4ab283141ee20c8fb4afcf132c28e52458de64912919d11b22e94ca63c89328af8357b4ae492cd2f815e3696d978cadfb3414a424f07a2363a82856c419051210ec20952cd81f6572475592ccaeab23d430b9476acdf08c4b3751098666513a74cc8f9050a4c0280dd01b263a23c280dd01b11e560e647e86f320f240e280dd3a111de0784a639443017a12743548f65225a5f2c28988f126865f8c80d81e12f964e84bf1983911f2077cae088ef0c1a23c49a188fd050a3c3424e86a90fca3a6474e8599209e19f48c590770be2446c8734e999d3219f405e81e10fda1f94c1c88f903be57049d088ef0c1a23c49a188fd1e1a12743548f65225a5f2c1e181db0a2656843fe91092eaa514c1bf8df10702462c90b8519216e51ec37788951fde4124856575591fa1834baa5109817a1fb43f287ef11fa3c34306849d0d5223e40ef81db0a2652fcbf28ef904624bd426595d12776159485b82cf05a20aec7dc9003203e470c78f92ab221245ec78391409d33078405e93a111de3a64c1c88f903be570430688f1288612743548f65225a5f2c28996fd0d36461c47a9453256a48cca5f97e52b423be47fe87fd1dda3fbc26597e6a037406c818989b0996411c815907b1dd95f8e47785c32fc55bd67dd94d89e0f17347834e9983c2531c9d088ef017a127435497cb0a261a2c74e88f32fc6626c478934311fa1a2c0f097cb274223ccbf188ef1d32510c0ef98391eca44b447c95c1134a1aa424e8e9d230e514c91986831192231c28995a10fca1ff4baa88fd017a52fcbf28ef91ffa3bb47f784cb1ec657449dd9339216e21d443d96f4b137510c24e86a9262e406c9a884cb20723bb2baad1cb25b23c7c6fb92e11e625d5274cd31d11e148ce14288f8ac9f15943e2964ea84f3ffc2ee94269f174fdc5aa8f851f024f54b9c88f31f1648ccb21948f1e024f6aa64d4c911e560e605e93a111de60e447955e781f2579aa23c13722de23cca7484d7288d39d6a6294ad1e3239d274ace951d314dcec0093730781626647c841920e1625e77792b1008a523274cce9921cd5e4ebc988f4b12b23d408595a4a89723e4955944b2391624e78f810b1dd63bd497a8eed1f763f3a75ecebd11f9583662796992c1a3172c48c8f316ea)))) (q (q (ReplayFast.packedGroup 6 0x3ee47df9531028212a4711553191ea1c6c1348fb922ca23c47df95311c4604bc4778f132e9a209435f91330a7a46ac8b54dd791ee52740a0952b094e5d347788825135662948a283cf07aa23bc6eb8e5900fa377c4798fe9093a1ac47948f632265375e6eb88f1028223e481d82f123ce3f748f9841f06220b0415d82bd066a5b5c96d82051f89603e47c8ef520760bc48f386e11dda536c47957799bbe604cbb34e4f8e3609a47dc8fbf094e12a47278ef09c471c6c1348fb91f7e393c2538ef09c9f463447d834b0e3609a41308fb93162393c974882530d2451447797dd1dea1b8477694db11e5375e3f7955eaa633ee4134871b09523efaa0cc8ef025e45128c6c71b04d23ee47df84a90e3609a413088f104de473c47d834b1f7262c4c548fbf095646344d598a530d245144779419250e23cc9b388f92b825464302953111ed506647d918d0e360984478826f239e0d2cc348fb928325f72a98d52b11e94d9e9438fb92736554c77889a723ce1e4c9b395312e35506647d918d11e209bc8e7914511de127447d834b04d21c6c13088f104de473c8c68fb91f7e12ac9509869104a50647948ef722ca375c130871b04d223c413791cf11f60d2c8c698691f721d043f7934511f23f748a288ef314a0f541f68fbf09564a8408691b71c46506479497791dee4594c58980f04c21c6c13488f104de473c47d834b231a61a47dc87410fde4d1447c8fdd228a62941f68fbf09564a8408691b71c462094bbc94191dee4594c5892f109ca3bb481c8ead1df63984c5682851bd94bc647c83d51e520a1489981b1042e4bc478d837f2385603e47a820b042e595425390391dda545497e8285301e1e44739886b28f63c6c97891c3035e107c8d792189baf23dca9584a711ea44cc81c84e51dd946be19793e8b01f23e4c56980e9bdb23bc6f691ab2166462ca2991aeb15b4aac20c908ca31b1c6c134974cb11b62348c651659046209c3b051c5a38a471c3f78fdd0e8962c6410881d0ec14156097983ab153205c4088760aaaf04bcaab511d84c20f32b79c8f120025bcc88e4e999ffa1bccaee4f11891a3c42995d1572655538e13794e2a033406429153f584c24fd26decdc31b7a23e418e9414aaa33954aa84f5ba74a5c728dfc8ff0f0653528b9c2a30f0645caa50d485294137be6f78deb237d42a647c90a92df5559eab388faaf075e0cb4e575791665d5a854cfdd21515b060978f9b07b223eab81c6212549474e95591d2a2cf39ecb5057398f8a5eda9a5c7ef26955a5e25582771fdd3ec695f8fb0ab73081cadc550187da534412383a4b0eb61d44785427a84e23babe3d7c71955499e1909788a4c7498c93394a718a537c66f88a8f1eee5404b4b9738b13b2d5473d4df19f065ce4b4b8f8114f6381405995e2b0671ff414a8ec0b0ef0fccc3b4f9d868202641218f9ca4833e04920571589d61fe42b156ff9b6636ecb7f4e0584de09c4b7f519f86e60decb6f55cda87a49a462990892ced3716a3c88f911de371495c95cd233d3ade75b88f29b8b37146e08e0511f1372e2658ffea7ab23d45b6819716aa2e5cb98519f91de37b48f992b101aa467a75bd6dd11e961c647b8b9930e259ca760d2a122615bfe7b596ff257e3b02a3fcb212d395d4ea8a97531dd9576eb50957730e22e5ab9cc8f316aa5ce4b3995db032e2e5a8ddc07d2375381ebeb8e07223942ee74b8ea51c6d52e61a694b8acbb0c447bd965ca91723bcb5381fb2915602647880b3151e3ddc927925124a602f447b8513172e02e405d88fd08860d2c81b8d1707da5774b528111301242eca3f91cf26263e8462388f316aa3bdc5b1925d1d6e1a8469b83c91d1e0f641eb837106ea0dcc5808c331a0a4bc4a1993d5226a3dfc6b08e7b16be49a4b50943d18a631a4b038b191b962c64792925316aa2d8c92e80b3151e3ddcb8a8e7b017a2e5cb50925f11fa0d2c47890bb188e5a94989813f07da23dc28988f307920f5c89a92690222110ca3f8375286635849788d0518660f547478d3716be3bdc498964301224ed49ec90371a2e60cc1848307277233046f88b6d036260ac715989d3112325c8b397029b9749049e193db1b965f5cb9c8f29036206a4b39901516da2e0461d970719820c246f896c11eb53ade05c96a511fa0d2c1f691cf11de0f641e456c1858a51e26f8d4431a0a345c5ba8b8b2ce64344b3086e32ee53e8647f92bf1f415f2647f8437069a488a76ccb79171d538662391352d51387647f82891c393d867b094e0a48b1bbc784562faa9658babe0c49d242d60161429804ac77392cb1d4df789ae149ab1dce4d2c754ad684c88f8a60f42dc98b58ab84d24422ac6c3f304ba5632c59d0f1225a0e4c8f655eda1e23c7c1ca91eaa8633cfc9a850b5a16a50c2840d08111fd461e80d88faa39755bc21d9180b0eb041c0bb9874b0db3e8447f51c1865e47026f4d01b11f53dbe2539850a85b23d408897d7285a3dbc6f4986ca84f011c0bd919ea9b3536447f53178d46629aaecc3eb04d20f029c4c8f50d7e13ac9c44dd191de12748c553eb8d7e4faac01c8f30c1a439aa47c17f0be623bab27c4d32c9d44ee255912d1e754b4e5aa8dfaaf8f5f1c656551daade5472abed57d25a5468647783e3234156aead5913b291d406e80d835506ae52fa8d0c8ef25864ae47e480472341) (q (ReplayFast.packedGroup 6 0x402c47b555d87ae5572be1c61f2f85512e44d944aa0f70a2483d586786ba619a912c1292449519e7219466a2f345e447f5697a25a5a5ab1bc78b2c6d60868969820aecb04f4bb255519c9a5542805c50d28e155d6bf08eeaae1f2c647928f832e1e2e5caba96a12dba402ab1cd04b1dd9528e3c894a2a2cf49748b34ebda1e23eec75e4e41ad4255d28b3d1672ae9402e5b29424a58b3ddc927552f91ea2dac8a38ed8ab57590cc0c954b2b5539162ff8e450b86165ca9753fba4a25c3e9298b6524b9549e807940cb11b623447757e9a77a5fa2bb5d76b11fa549c478970f20a95dae47d976b053221fca9393fb0a0e4b14a0d8ef3201623c472096cf025e608c1e483f1078609bca9096df2c7205e4b5692cd26123dac47995df11e93906b9388f2a58b4fec96288f513625cec96288f527f6549c4d88883110a21e435f82990f0621fcbb58e410a0e3a249e28f269c8323d435f85a11fca3c5477b8e4111e2606cc11812f1bce621cc1d83c307925d74c52984f212a418c95083e52a7a5d348098ffd0ed602e47ee922731160b74b569585064e59a488b52c5a7f6549c43c8883110a21fc4d896b311e2065c96e93c5826e23cc28384d70d4623ec8bd83d906a660d44788e8730764f143f4933124b15ace479981509ae1a8cb5952b3a5664b129fdc8f72a4e23c409593fb1dee21e4441888513620a6478894470e3609c4137826904c25a6ca4e97a51ed623d48b88ff70fd223cc79494e909ae4d0486c917b1ffe3ee4b1888fb1d0e1264c3494fd212a586c83d90d6a88f23c4a93981b11ee04ac78883c2adb35b0cc3c4f1186a623ea912c10d24494fee9fd941b2a4e21e444289b10f123c44b6c88f7026e3bcc79488f111e6436c26b944704de3dacb46916ea88f5c2c47d56d991ee5b641b093a111f53c46a9388f7026e4feca0d976b10f2220c44287891e22549c47b813728363bcc81080c5216241bc1ec88fa9e23402c788836b080a0db447994bf09ae436cb468ff69e2323f447b813711ea3bccc528f111e5226444798f210786427c47b871b04de3b247b590b722e21fa4a234f1191ee04dc47e98a511ea3c4438d82612d363b243f4849321b653bc1e48f871fba4634b004f1191ee04dc1e156d991ee04dc38d82612d361fa424996cb11e6135c86c96d8ad1b1fa4249968ca7f7506ca93888513624fea991c8f309ae51aa9fdc8f7032e3bcc47893fb26c653a406288f32162135c8bd9453245a5274967900b87b223eabb5d5092a4e22144d8878b0f12506cbb5900b264604dca21969aa6471fa486d9322a017549c8058f1330360f0c1a988faa017506c3c484a921b64beabb5c789110a21fc3c588f725ea5daaa93d5272a1223ba9ccd12d293a4c82966ce112599549e477888510fe1e2c3c4952728361e2c76e878921b64e62a93c8f725ea5daa918d2312a4d4e664778495110a26c43f4939929e25b2c80588f330de135c2938e9f22f63a04ae596310bae3c429ccc8ef0f121e2c4d888850fd24c8e47986b109ae4c8c9cc917aa8a3311c6279450a957341493794b329564e42a9fd53f11dd62d689683ed1fd546b61a58fc11fbd4bc680892f111e13f0674d8fc0abf74014485884f0ec1588e72e9622a7cf4c249f3546da25a61a4af4826f239d5996b32945328da600c47986231c3160d68968e4f11e13cae7959834a87f50748e788f0aa4f549ca1f4ecd91e623bc35085991c323a8c8fa54bd8eca479a6f3c29527e55eb614a951f2612375a89cc8ef11f603ec09491392f5a5b7a94cc8fb1a0a34249f0910d21464a64816547da8fa23e2aaece8f07b25574818547d85d651f2966d855235f4fa41e44e73866e3cb26f6c6f3309d3c8e1f88f229cc34efcaa5937eb09719dcbd752f9a5f2612aacbc3212b2d4bc674792ceafb35f6447d56d7a7ae3bb2be1d7c311e53e9609788f506a63cf41e48eeb257e3e928d5cf2904164bf2a5ac07b01160a440ca94b4a2670ccc79654679c92403ca334e23a036144c80a580f992e500a7dac2951f69393e1ec812f0791591eb2388feb087320c47c9293308554c647b850727fd4e4e24e8e7caa7323d42ff86bf25c151769db88f0a1f3568483553679dea4a828a2c8ff052a4822c47c3ed311d3d266db8db11f2e3d227d0c6a309ae57ca6ddcdbb1b6636dc47f90b11f41506647b85070d464772b1bc61b2c6d375e13792a1262601f4910558f916a563a8c6c7e929994596abc956cb1631fbc8e14ec59d8a416ac54c71b04d209844788fb91f7e12acc5498b122ca23ec1a5918d1b6e375ca0c88f7293a0504a9588f52e9a2094428884f13566294c349145268a23bc72b8e5d26fe3bc44d388f323ce4d9c87c879b0f3a5172a0ccdd7231a3bd447d871b04d23ee4c5898a911e23efc253974d09523bc4428884f13561b948f394191de21f6c3ec82610e364dfca9c87930f361e749c994c91dd9375e47c8dd72a625464479553191f223ec1a58dd7250e57048c68db711e223dca4e8141253d375e8c68db704e223e47cb88fb06961c6c1348fb922ca23c41f698a91f7e12ac6eb918d1b6e09c447c8f9711f61c6c1348fb911e23efc25595312a565cd4727812f11de3c4c47788f1022223e47dc98b131523efc253974d09523bc441289ab012e110cbbc980f06421fbc83585332ecd54c638d826911e2) (ReplayFast.packedGroup 6 0x159c2b58569216e634c209956f236a1464479860d22364cfa8dac7411d1e61a48e691b52bae514c1c890bb2a7d41fe950943e9bdb632cc6893d711f20a3c38b88fb06a623c440086f31df21dac3b288f31bda4f5c47c98bf0ed21d9c3b2876b11ea22c430290f32d8e1b1c4c886bd1e42446c7dc84d1279137b647b85070d42569c6f698d31b6236cc1388145316e5074804926720fe12748f890790e563fea6f6c60d0eca1dac9eb88f90832104cab78ded27ae42b447c4ded91ea1afcb6358cb91e64f5c47c828f11f60d4c20c8ef90e2e1bccc1a961b0ed61d9447898cb31a6104cab783d9025e63446f6961d11f60d4c09783d9306a3be43b587653196634c9eb88f9051e10642098ded10021bcc86a974929724c0ca5f85070d4241fcb6a561d91ea181487996c72c3a480c8228f1f319937b6ab793d711f2200437988f72f5637b48f68e9b1f7242b4a9c58d39ed64afc47988f72a72634c77858d1a7ae23e4147871711f60d4c47886f31df223bc09798352c36632cc6888fb11de0f649eb88f908320a3c1a98ef91bba24c498993b9227137764778ddd319623ec1a9983507b24f5c40086f3259e23bc09788fb11f23be4c33850910fe23ec20c828f06a6406cc638e6f11ea4f9c83f586791ee52740628f6b30ce6184b3658d1b1a223bc09788fb27ae23e420c828f06a63be41908f330a0e55d447d88ef07b204bcc1488f908320d4c43f947d27724eccc4b913929d25eb4a2c5575b15e3bf4aba58d1adaa21fcc688f6b257e3adac68c88510f20d4cc1a961b0ed642b447a904530f223cab6ac7650ed623ec9eb88f908321c5c40086f31df247c4c57872b0e5e5b5447998d11ffe1344778884731a6104cab7839123d9634e9438f6b257e23dc47a86bf27d96346351981f1ed623dac67ce591bbe607c7ff58cdb0ce52fa6eed8cb11f60f649eb88f908320a3c1a98ef9315e3bf47758ddd23e60c0c96758cb91f60d4c1ec8271259d41fe4398879110a41fc8f68e9b2ba5632624e87171ff61fbc19b83109ff74e4c7fd58c78d4623cac62d2372b565baac28c71730a15d2647b81412e91630e2028f6b04e25072b4fc6c12d3d411679486bf1fd15f6e47b850727fd58d6b1a97daa29f137c8a79044ad474c24b5158c1883261cabc6c35327214c96900917b264a5742ab2c3ed2ac9575e0a388f0a5b33b74809560187be4472a61cc9729e9603613483eb0795503647f878f281950a6b3394a72c0d620e28392d711e14bfe05c9444a2135c84b444ef3add2582ca53d4a7189d3fe68ab95c8a6d74dac1348ff90666461c845536b91e609a47fc918706660c2c9b588ef026e5aec7fc918711f209a4a1096490d46135c44d829726563bccbd996289ff35aec9b588ef026e09a4a7f8ff91bb253a447991091ff209a4199908aa21323e4a10964909ae3ffc837c8f311f2135c44d8499092658a27fcd36b11de04dc06380c526554dae9b58ff920de442497f88f9310623ca97fd2ff066609a41854ff986aa0d5ca5f8ff929ba455c88488f92852603447887ef04d2530c9de8dd911e653a406c9600b01b0d541ab94bf04d2405a7fcc26906aa0d5ca5f901701ae1fbc72c8ff9093a3ffa884d0fb066609a48848357297e422a884d0fb26d60ccc13483c3029252fc845576d84d20fccbb6536b84d20f644ba83d511de4dac06380bd018a4424c0690fb050a5244a1488f33106389472c88f107e6082c96c95d72f1a0dfc1c091c6b01b4dac1ec88ef11f2620c479536b87b223bc4ba833304d20c3c185936b21164bfc47c88f11e5660346ec94c311e60364c3e56bb91fe10ecb5d58bf832e5252c5ed3e9079562ee1a983ccb17323c40a0939d1ba654aac5bd2a120194e4695093a0aacf43c4ab3560189ae582624f8ffe9f033e04b048b1924813e1e47b80c3041e3fa2b39cb552ce623ca8edc66f23b553be58c9720a1af3ff43af5673ab0259cc8a38b6d2d115156a2a972c9fef23bc1f19534a2e323f481b8f251a2e3ddcb908e7b16be5a84a1e959d21125ba493794b324f6328c65c94c5290a347c697910d21465cbcb418f5d27ba3424a568cb5193e322cb4c8c4f18762dd4ac096732b565a22bf6c49b2fd95e36bc688f0a88f2a3ca03923e9e235a749c78f76ad6b53b4b5a88fab00b403ca6c4dc18666370411f9804af1b0bbc175978ca22f0c843f78e24a0bf446c82f9180ab0b5a249c78f84a0e323e41429070ad7f23d44798b55228e5afa831c8f125b6518ab0ec8f513225872763cec31d8e1d0a84ad1c52849621e9209688b0371cc43b04f2796ea560ab15d62b11f13dde7bb960916325c82a2ed23d2d2251745805167a4ae459a720d235238a4974a978e40a78b48d48e2925d284a3902783cf0711fd5aceb5988f6a2174b14885560b98d6582ab89cc6b2e25581e6359606a4c731a4b8954eba9d6498aaefd4eb18a950f6a1e9262a5a750f462a5577971a55dab39cb8d2ce53c967928b62aa033c945b252539e4a494a928d25116c547169288b64a46b494492953f7a7ee48d27c2d3f71f0948f69fb8b609f033e0491e524f9f02493a7bbcf772479375e1428dd6a907520c8e24db99b725402a16d42d11e1625e09598969ee33dc49695861825e6182959cdb9256546b687891ac9f633ec447f4f5b9b623d6ab7ad6f511fd37ee7b88dfaa017))) (q (ReplayFast.packedGroup 6 0x537c0fd989124d229ecac0908924825d1493696892dd248dc6518c3d28a232e4c0790caacc71b0435c9662a9630a541894f3b91e223d48ad8f3b1bc252c289ece310625430e861976b1125582e53d9407221554a6a9494a90afe58828a4d6e92292582a77ecb752ce55286651926f197252cca6294a0a1973d7c93b94a0a7cb2e5c47888ef276e3e0cb4898912ce53e9e7d388f4a38f470ca3c91c71cb21fbc351851ca98336dc6d9813326555dfebbf88f8a28723bc1ec98289df323f41f693c2af831aa4be0582f8d4660ba6f9d52f16ae39eac64c3f330015e3e134978e9bef1a8c6fb4ded883257daa3bd4772eaa4a1cadd54c98d42510ca648eec9c933924c6888fd11e237b47da98c931a223f47da928711e20fb46f683611be63be40d0819d1bbe379447a914311e623dc47e8361052a1c5ca6098c30a0e1afc97254c19fba23e447e94c1054a141c18893e506e61afc86551439c9e23ba77cc8fd11e23be48a197fc9be763446f68df311fa23c477e88f905e223f47da88f107da0a5438b83611df23f7489e88fd11e20f6482a513d91de44f47ee88f905e223f47da9287086e0a5438b83611df209c49f38f6b11e623d447b86a120fe473c6f18ddf20761fbc180937d2ea2486424e876921e61e3c3da87b3206247ec8f891f910961ae436088711d2a40bc7dc507f9df223e41788fdd052a23f41b0983b06e6469c08690411bbe40ec3f7955ca27b57a4a608ddf2ff93bf647c82f11f6a0a541b09479238e470c72c8ddf0fde3bf489e4df391f223f41b088f107da4f6421b82951df237cc1778fc920fe5f8490082952fc223c447e83611df21b84bfd8efd11dd480690097fd254204347f39481075e3ff4a5e97faa0ff634447e88f11df237b438b8fb520fe29ec92798d111fa0d8421b88f11ea223e477c8ded1be60bbc9ed8b1916425a748e2909919063ed414a9135186640dc68b8c4704e24f9c7028f6b11e62d5447a8b6b2a5e30ec5cb914722ce576c62792692b3a581cb4c960b191649bc65297cd308623c41ec9054b0872c049209689246e596cc218f5f1e3249ec47e90371a2e3304682935b27b941feb8588ef20fe47347fa8de52ff9632637188fd086e0a5438b83611df21fa4aae98c9231a1fa4bb592870342378c0ce88f711e623d4351889b2ae6135c76d914d30de3a7c178912121e64dfc7d5906111de04bcc3458c9a39e60ea865d2e52f55450e47e88f107da0d848e792a1021a60ec1b98fe6a40323f447783d920a95fee14a88f9064247cc72c88f12fc2473c4798efb11fa3ed494383ed086e0d84bfe827127ce4a847b588f5021a23dc9a98e072ff64804794914310d2432c8fd53dd9a0a29ec58092412d1248dcb2d9843295a34249ee911521465cbcb418d371eb9473647e88f107da0d8447795e9093a47340d088f725ee3a742838ffaa39b23f4bfe88f09be723f47da829528f2471c8e18e591bbe1fbc6f983d911de127483f8ffe9be7473c1b08fe1254237cc8e654c1a0761fbca604efd9dfa628e950970aa27b23bc24e8fff20ff1ac44795041a5425ff27dec14130d14f8e9f18fbc9c93390c7238e4925561064820962ab1873a3cbd550798a260c326f6d5a711e1632e479860d2645634647d835311e21bcc77c871731a2632c6f6961b2b4e41e40a098c330d241fc83c93d711f223ecc5f907911e223ecbb293d711f20a3c1a984191df2050438b86f31bda586cc6184132ade62941ea83cf30d2569c6198b191a6e2144427912d31962c04a20923531a2320c89a8d051002311c47a8b6b227a23d483c88f111f64f5c47c828f06a6106477c81410e2e1bcc6f6961b3186104cab798692b4e632cc6885072036628c35f98c928da3f74bee546da7ae23e4a369478b19323d430b8717093a5f743a090910dc2489cc648f08a27b2e649b28a8f1eee471492e8f7f24d2422489e93d711f20a3c47d835308323be4478907902821c5c3798ded2c36630c20998a507aa02f4a49931f1c6a5ab4966513d94f6501c24e97dd247a1d046608fdd0dc257545ba87ef0fca1fb48e191f32d4244f47138e592b3a5604b748c3b189e5a646458ca52f9a49cc93b94c5290a46d40649301058e41ec7e4843505d258bc68a8f1b269e3e2468f8f032fae45bcb2d92812c423c7ca7496e71daa220499251b58fde0af4188507fa97e41fc8da8ead2fb946d69eb88f9051e23ec1a98419082610d4c5283d5079e61a438b88010de647c4c5797e1236a127470487411e3662c2a36c2bd266d41e647888fb0e2e1bcc6f6961b2b4e213cc6598d127ae23e420c828f06a6200477c88f70a0e41e46db8db328da5eb47ee86e131a61bcc47d83530e2e4f5c47c98d111e2632c6f6961b20f236ccbd686e11fba23dc428884f08320a3c77c83212ff647cc4798e590c1a5f6c43688c7240251ecb0e88f526a64dc425387f530a15f6e6d98ef92fb623d495f90acb1a712743548741242e1fb42b390b71b9a634c815904720f647aab0ecdb3257e48b2bd6c8011df247c443f97db11ea4afc856507991ee23ec9eb88f908320a3c1a988010de63be483f907901725f849f1887f2fb65eb447a50798a0e23ecad3871706a6200437991b523e25f7443f888525ae61a28dac6a9093a36c42838851109e23ec9eb88f908320a3c38b835310023be47ee86e1242e) (q (ReplayFast.packedGroup 6 0x5ba493794230e362d54b399689187658346458ca52f9a531478c956d2d1652b4b2d980f246e2e045c195492d6e19bc9539360a8475e241ab92cea32306ac8c8542f8b3254fa99cc2852b360d4cbfd887f31a25df499c544b9cae265429988ef093a37dc47c82850d7e23d4acd88c719061a8c6828b190aa62a3c5809721258a2c8478890950d062e5cb5093c516da1524a0386bb0d8634dc6608f2909563f4caac88fd1a2a311c25384a9226a49a472e90892e1e35846de8a7b20d657443f792eb05de0bac9ed97632dd65d1461e94512dd25f3a6ded559188e320c69b8cc1219630ccace96e92f9e5a646278c3b26fb2d549a4937ca5bb23e4142913126be0b04065940aae1f0a14acd88ef06a65fec43f900931a24ce699c90adafc63bb2865c3d72b6937de3f48df69caf2c649298553151e4b145908f112a02497435f909516da23d42999407132a1aec3618d3719823ca435184ab31063f4c47e8d151cae23e464190cb276e42b458197212d222dd4c2e970f14f64c5cb388f712aee497ca75908928624b742a98a8f258a1afc58c8b211e2242545b690cb276e42b458197212d222dd4b8796712aee14cc35189952ba23964c1788f531063ca42558fd311fa395c47c985d1ac20f648ac82852b36345469b831d1b7a512ca17942325d6107c21097a702f6509c02382e9282e415ca2b8fc709523c7c1f883e530aa3fac0f791a0a5bb30cc61d95df1de64b74c428c47226a313cb4c97d0a5bb3dc46198c3b172e5bacb8c97d0a863349c69497012952210ca18570f9632154c54790ad16065c8479486bf11ea620c25590cb132a14cc7e988fd1cae23e414292c516423c4484a8b6d1d6644d4968970f1dc24b7479e97f4ae1f620c6418c472e1e49a484488f921322e5cb508c332b3a5ba493784a730ba35849db88fd1a6e330425591c90e362d549f29689187658346458ca52f9a531478c96b52d1652b4b2d980f246e2e045c195492d6e19bc95395fea39323e4c2e8d611eca39941f891c8a9bf438c87e943b008a537abe8cd61190623e46458d052fa14a9e0bd8e90a5a30f64ada585d86a65fec74250ad9e521afc47a98830956432c8ac89950a663f4c47e8e5711f20a14acd85510d761b0c35190ad30ba154c4ca85330d7e23d4c418f2909563f4c47e8e57215a432c8ac88f9050a320c68a8b1924a62a3c9628b211e22540492e90950aa21aec3618d37198244d496888f906420a149dc83d92b36620c351823729e24a9c9739547219a3e4c2ed85d30bb2507c77a84cb22ae60948d8917b306a1f94bcb911aa5a330cc9308eb3188e49a48448f07172e5a8447c8321050a44d46b0959b2132320cc4186a30956311c253959d2dd249bc96884cb2652609464b87ed1946397465c94c51e3249ecbb496fd1a5d617683595d1305e1fbc72c92eb282a4ae4bd3941725a2042c80d94dd30b93c1e77092dd251e064c95056fdadfa347a968d5470bb63f2c8058fbb2f3e3b74a0f86f30ed21d9c9688f06a83f3f2c805849d1f765e7c76e86f325a2586c2938e911ea34ae49754eb387e643ec899915b26254b463f687e52bf63b9482f50cb8aa6265429986bf11ea620c79484ab1fa623f472b88ef215a358458c8a8f16025c8424e88f9050a566c6419253258a2c84788950124ba425435d86c31a6e1a8caac8c47094e12a489a90cb093a0a14c4186a304c20f5cada8237297a4c3c835982f242e406c39287352f3e4b44759961aa19730cc93092692112432c7a8826f04e223e414286bf11ea566c84c8c8331062db44ca8cc11e521a8c5aa8b5f21e62dd4ace96e924de507c33e93a51bae042c05e88f906420a1479690ab01aa502481d4f51a0d660bc98b87ed0fca3eec82f8849109e5f8cc1c8eeca197556489a88f9050a23d4acd909911fa4b1484a8b6d280e34dc66086a31eca44b41f883e5239229ec83590f92ba260bc98b923d0fde410c97590f316ea406c16090cb1f96552496c541f9ac2320c47c8b971f964df461d8c4f2d32322c65297cd298a3c64b5a94ad301e412c80796f4a39323e414290991a6e33041908ee122624d7c5cb832f017202ec06596a122ae40ec9678b5505820f545af909316ea432a856c8f9050a566c1a998bf083242b4bfd95591c92066cbcf84cb305e445c933935f0462032c8e44e57b1061a8c26b87e9304a57446fb88ef1cae127c1ec8fa511fe4f3444d9521283e5aca7d2c8ef07b223d414a835321aa3a14baf82711f4a54d2a5ed4bd2c5a23e2a5ec26127be59248ae53cd91fe506c8bb57e7893a5f9c9e65481afce3b727f3d4e3239d3cfe9508f649cbb349c69497011cba210c79f4e8d9d1a62d2bfdd309215948065aa8b5eafc323fcc0294a31f753f561428fd4a05f1e2c8bb51f99f764582879cb6d16ea23d4ac195772b565d465aa9688a6fb59ccad59580af9f23e464197cea0ff3a747fd4e5dac42425c26885793049449e1b091269d0b0d4c7424e5f9cbe39746fb505591ea566c47d50cb992e320c619943d211249b4623959d2dd2328c65c94c51e325ad4a56980f2d32313c61d9581172e406c47d520991fe10dc1b09208a9bf23e406a94df20756246a2b91fca9bf59a40fe8f1aa343311cb878f831606325c5cb88f92132320c9db8b1911f6341481d91a108422d5498c82ef05d23c6c8498b5f28d2) (ReplayFast.packedGroup 6 0x4cfe47a8b6b228e3414641913524a6510453d8f81238a4974547923d2baa4984934908916ea560cace96e92f9e5a646278f8b1875426e76e909b1dd95c3e29a83372e1e41aa761c8c723bd3fd61998ff4af1723d445898789e7723fc2b5856920bd3fd6134908aa6df494c92d926124d2422493694b314f64d4492090972d2249ec5ba97692b064dba983cd271a524c1c84b58778a0e61dac4dc4ab1e3e46da797c321262609a479757b591ea17fcbda5877b0ee23d42ff88f9051223f472b86a311f62624253953925ca0d4cc4d88fb06a6395cc3b88f50bfe4b945b591471632494c92d84a711fa54e4a5489891a0a23e41448d152ade4c1481f96c71a6e5a2cad38c3319824d84974871b2ff23a14bf188ef16023fd4a408f3b2882406c54784cb2f1658545cb8f77222e21fc7bf91c50626358c16b96beb13742749f68ef11f725a2cad3936125d21c6cbfc8e852fc623bc79d8ff52c2a406c43f91de9feb3fd49af989aa6c3262425488f510a2213c3a8983526c261a4c528ec30dc25f8caaf8f051dda1fb427297d2af6b1954bda9316ae1f1fbc1885877b0ee23ea72dd6ed2ce561de21d88f9051223f472b86a308320d4ca4a98bf250e066c0ce916b23be4b9484e98771cb621b443e887731a2617498488ef2e1e507424e92f509964f2499f917b1cf2514c2538f631de2499c87297d8a60f21144239306a84f23d49a98ef125be134473b9824aa07345447e90af28d2540a9b0c75130d25f72bc2d12d283a5e1495052a796423c42c27d0d525423a127e0cfc1309d5ade47a88b52609552672993069bd337a40a8815328a246e49d2542f89563c7ca0b51139c9e60d447e8fbb1f8262d2b77ce972ddd3e267bb8c83188e30cc47a914716d6494c92d8f7f24d2422468288fb1a2a23f47c4972b1876512c62796992f9e425ca34954b276a444a79dcedd2ff25f8ab45c50725ca55628b8c6e128cd4ce689683f30ec1476ea848eec9dfb2db477e57798b3e193a6ffd23d271e5a4287bcf8116da23d47c49190a97b2a3c7bb94072a2e3ace96290952ea24edc4778b01247a43caae6d095278a5a84ae658b3b1660f1274ace9526323bc2b54c74d0eaa5aa2be6c6f325e951461058de903d93ce6ba891472b055d46b4897509caf395c2ff860d11ea4a1cade88faafe309a4bf8519196ea56aa6ebc8ff1f763914c02538da82e3f1478f98b4acef5d14b3b574f91f21fa47ee974f2719632613498c8a0af5d0cb1852b99fba08dcbee4f53ad325c4ac23d84711dd50de35188c7113250da8acc7e50ece1d0280fc49d126a02ccad08ffaa90323bc24e86a30e364b3caf78e8f0fde0c84bf194809f4b412c76e577f91f21e0cbbf52d184d23caaa5bc8ff083252daabbc5131bd24772b54cc5d2d515d465b68b752ea255dabe3d7c722d14526ba29148ab575604ad59672a6fb2db49be88f4a89730eca254f89a80e48f2b31d66329f9440eb50943d2b3a4224a5596e918b61db462e4efdad223bf2be3c5f12f8d60de1f99836a227345447e8c83188e313cb4c97cf2226349c694965b108e21148818f88ad53311cb54566f86b659ba72bce5711f5512eaef8ef29e0f0a147834e578aa62a3c96286bf16322c84788909516da23d42a88533280e265435d86c31a6e330479486a30956395c33d8683172e4f14b50944b276e04bc7e9955911fa345462384a7095244d493492d10d46135c3f48df7304a127cbd78fa511fd4b4647c8c83050a566cc2e9089118e358496888f9050a566c09795591fa623f43518e5d203e04bc47c985d050a42646419559226a311c79e91591a6e432c19091e318665674b74926f1ea63964975941505da0ba495c941720ae042cc2a92671bae03a40fd91909ea712746b088f9050a566c84c812f1fa6345447e8cc10d46149c3f28d0529664d64a4294c51972328c64b904b1ea61bdc96e8fbb0e3657ec44a94c90f1e460a80fd06b2ba260bc98b87ef0fca4bac7dd92b9282e3f1c78f8fcf203e3bb476e8ef10de657ec4208f38a5a32c0cb90969116ea4b4453d93172ec65baca189745187a5144b748d052f9d512e2a98a8f258a1afc58c8b211e22425472b8683172e5a849e2867b16da23d42a485510a66501c4ca86bb0d8634dc6608f290d4612ac4778b01093a34146fb88f919060a14a25894b2f9a512c4a5813f1cae265429988ef093a37dc47c82850d7e23d4acd88c7190619ec6828b190aa62a3c5809721258a2c8478890950d062e5cb5093c516da15242a886bb0d8634dc6608f2909563acc62384a7095244d49349089297a397487b88f511f204fc142959b11de1a8ca71811108865ea48e79417012e37fcbbc88f69bff37fca00940b30d60bc40c6953f0b3262a426891daa1ef345487b8c332b3a5ba499c8d612f9e5a64627937d187552f684c8b19258a2c8478893c516da23d466088fd30120d2ca5e8f2d16aa5774619917105a6325abe6ca7b20d6574498b87ef1cb24bac17782eb27b65d8cb7594eb187a4224aef8ef32f9a50c4b45894b11f223bc47a94e30222110c8e794171e76025c6ff9017282a62a40c6942ead173454c5588f928a212a4be793391ac15f3647a88fd2d4a0d2c08884432bba3cec15d8310a5a304bc47c985d1ac20a1484c8c832ab244d462388fd1e7a0f649db8d3719824b441908c332b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49845ba92691e724224ace96e924de328c65c94c51e324d6468294849f4b412c7d2900f1f765b42b29ce5711f21a8cc3b88ff0c1a129c47d968b188e4cfc79e8b1924a629ec92793b716425a748e2925d1312501c97291351ac2320cb2991871c462e5c9c682850d4612ac29a80e122be41acae8810b0fde3d44a0b538d951e48fc6ff95d52d42497c934908914f6493c8e295d52d42170c6238cc111fa4c1c9db88f91a6e44d46418d151a0a4e3453d924f238a5754b508c4711fa23ec1ec8cc1093a4c1c9db82851a6e44d484c86a325c60c741308313261e4b646828d15235a325c93694b326b25214a628cb919465ba4ba295ab16aa5bb296cd54925b24ba29c6cc332b3a5ba4be79699189e30ecad58b552dd9594e72b88f930ee23fc30688fd094e23ecb458c47267e3cf42548b1924a629ec92793b716425a748e2925d260e2624a0382851a6e44d484c8c831a2a12acb878f95151e30cc91f8dff2baa498493490891a0a1a8c47f860d11f23e546198c47198212749db8f0d25ca44d46b08c832ca64edc1058b552dda3ce4ace96e924de52cc9ac9485298a32e46518c9720964e340a88de92fea5142b29cb9723be45acb5088c70b86176cace96e924de5f3ca59969926b2313ca428c3b298a3bf465c8ca3192e1bdc8258fa5201e594c7dd91592b1e48bc2b48ed72bf54cfe47d8b1924a62c04a2088f9050a395cc3b88ff0c1a23bc99f8321211e2a3c7bb91c524ba5c849f98c47198226249728d37226a358484c8c831a2a23f49dc90cb18663c243518e5730ee23fc30684a911de4b9499f90cb186623e4190828527722c649298b012882423c5478f77238a4974b9093f3188e330469b91351ac2426464188fd25ba461c71180cb172e170ca058f7f16aa0bac9348b5f1cf64f6c84496a12dda5674ad596e9187649bc62796991916329465c94c51e3255b4a56980f0dee403c82588af1f763bb49f1908ca5bb341464191350d46395cc3b88ff0c1a23bc972933f219630cc47c828527e6311c5808321211e2a3c7bb9441238a4d7c5aa8e7b09563cb419a92dd04e209bc47c8285041658e296ecb972d425674b7491df118e4b7458c925324ba4984934908916be1c6c9dc9721198223f478684a7131234dc6b08d152d52432c6198cc11a6e23e484c8c831a2a23f4728938728d23d046de8c9716da22bc27586532ef15aa6b5484d12c6615949768b6d23fa36f42e691f71cb95aa6a348ef120265f3c78096a927b630ecb7695aaa5bb09c413788f9050a45ac9d696389e1323d45b593ed2a7254bc8a38f0928d24984780926927b64224b488b752b065674b74926f25ba23f4a9c860d27da3ee447a8e45116212a466084a70e3609c4c3c93611a0a455ca598ef52a063bb48b88c96a5bb4b747708b972cf158e694793a5254207b408580d503ee505c96d940aa67f23bc47e987711fe3c3425386a31cae183497288fb267e5a2c8c38e2323be170c46396390a6a152c05f80c126a623bcc3b88ff1cae23f425388fb0d464cfc71185c30c1a2624b45849d09524b942558535017e0304835982f262e61fc8ab8fbb1dba3bb4bc286f3303660e29a9d82f25be3f94c3f915711ea3b74867935313324d84c3c5639b0ee23fc3518e5713124cfc8c38b9711fa129c47d8e23163212a46b08d151a0a320c89a88f90c1a23bc47d968b188e2c04a208a7b1f024714a038a8f247a5754929925d2d42497c93490890b8649049838cc1093a4b9469b90992c72311c53d8cc1093a501c1428d37226a426435192e307ae0c741308313261e372ca208f81238a48f4aea925324ba5a8492f926921124efc8d69763192e59da6e5d54925b25d32b1ccc332b3a5ba493797cf29665a649ac8c4f290a30eca6290f72ec632e4b198b2d277e328c2e88c97207258e296cd2d90e4a372a99fc8fd30ee129c47788fb260e33045808b19280e23e41428d371ac23454b878ff51f2a311c619933f190644d447c9877095223bc7fa8c471632494c580944114f63e048e2925d050a3e5461994072e1e2a3c91e95d524c249a484488fd094e4c1c6608d371ac2345473c984711f20a147ca8ff5188e23f46608d151a0a1a2c47785c3190644d458c92531602510453d8f81238a49746199407151e48f4aea926124d242249838d371ac223e484c8f8b280e2c0453d8f81151e48f45aa93f69f173e2c8a397e12b06325c7c64f8b9906494ca208f81238a497491e95d524c249a4844924116da43ccace96e92f9e5a646278f8b1875611e5cb96a12b3a5ba4c2388ef280e2c0453d8f81247a4904ad58b5527ed611e61d8c4f2d323414be74e79990644d447c86a31cae61dc47f860d11de3fd46238b1924a62c04a208a7b1f02471492e82851f2a30cca03970f151e48f4aea926124d2422492088fd094e4c1c6608d371ac2345434d916b275a341473c987711fe23bc9d6849d09521a8c72b860d11f20a1497288fd0956611c2cc8e9d1d2250bc800953f1d1e4664752966b20a21bcc7769893099609c48218e249cf339e447e9549094e3bc43778fb930ee23fc46386a31cae183425488f9050a3e547fa849d1e1a4b944588e4521ca262425587ef0fca410ca8687612672213c89d915b26e23c7c950864f29ba39647b150e59ffe132c84d4e7996da43ccace96e92f9e5a646278f8b1875) (ReplayFast.packedGroup 6 0x57428f6c75d23da479474d91b2b10323f41a89880ad9b1e2cb66517d8d3a45f287ac8f91136135ca0d96cd2c5537066e08eeeaaf75314a42957b274557ce6b0956caaf7500cabd5551970655445c058c185823ece79680b91d81509e1a592e2aabf0b0481d5127a7724f0aa82d1352dd13cd679a950527bd5ae61f6834b1c9d37c66f89143291630ecb5c55c5ab8a3e02a61d4ad2cb6530aaedd4c32959603e6b1980f295a55b2c4ed1c5313a576aa43d089289649bca599486b0c74e24c31583784ba60dab91cfaf2e4562cec5992ceac030fb41b09600a3ef1a7435c865123ed58060979600ae67393472a9732a23b0fb41eb911ca3f3141c8fc575fa31a397e3719438a3f347e426b93cd1cae1a8c1f683610fd2397c21b829524164b94806983b30b65d7c893930911f6393caaf88ef292e509a893c4370fd20d8426b8fa311f6557ca7e575f9cae47e43f48e5f11ea5d7c47d50dfa1be449c94385ff0c1a56247d988f4a21323bc58093bf221147e628393cd11f247e447c93cd1cae23ec1b0951925ca5764c68900d04de09c41f68289086e1a8c72797fb318223bc47a901523be4bd443f9614a3f3387447d50dfa5ca449a9e6c507279958de47f88af2ab54ba638d87171dba4b3c97a85971d1e0f649fc5653afd255629e6d3cd11ea594c47e86a325d223fc9eb84a92c6e437cbd791f8a2f740bc8fc52e991f6594c3f48989052a23f49e695391cae23d42ff92e51cbe135c35195a72ab20d4c97488f50bfe1fa472f84d70d4660948bd95f2a5d323bc74298350e364ba4c3c8e5521ea53f28bdc52b20d93a2644d87830f594f36b2984d711fa395c35193cd2ca61fa472f8e572ebe23ea9e6c8ff0c1a226c9eb84a921be5ebc34d93cd1d1245ea86fc60d2ca61fa426b98250a56437c8ed575f852a1fa426b86a306a6569cbaf93151d3e4b94af988ef309e393c7428f3d30ba36c4854976b258157ce3f4849d304e57cc9bf86e52aba5d72b29c50711f623e4b298321267e2c6447e987711fe3c34253898909521a8c72b860d050a4b946b084ab2d160f6479e93572592183497283d90d463cf49ab88f92d16311c19088fd050a34dc68a9597151e330478390cb1e5a5ab46828b9723be45ac6198335118e23e484c8c83226a494c96293b716425a748e2925d1efe49a48448b551cf65a84ace96e924de2d7c8f194b329be3c3447c90990b863f1c72e8f0320653f1e9ac9485298a32e46518c97209622bc80782c11f764bd4c5698af28f1537e58194df2e425f3cb7696992ce64f02964c8f527da54e44588ef11f72508c78086ef0e3609c4964987926723f1cc1a989b217e43c48ab920523d63c547f991bb0ca23c140ec8ec320054d5e47c8285019e032c066931328164d5c07d8ff11f91594e47d9653160623f4253930714f64cfc9db8b19280e395cc3b88ff0c1a4b9469b91351ac23454b458c472d1e23d49f6953911623bc479c9187172e5c3c1ec84a911fa14d405f80c1305e455c7dd98352eba3b22b87ca8f1a0a5c3a79cce5730ee23e447f860d2d165a3c6608c83226a311c53d924f267e4edc58c8b212d3a4714b298b0324825a44aea925324ba2dac5ba8f3924be49a484488f5228e23f42539307050a34dc6b08d151f2a30ccace96e92ce21a8c72b987711fe183447c82852d165a3c7ca8cc114f6493c99f93b716322c84b4e91c52ca62c0c92096912baa494c92e8b6b16ea3ce492f88fd2a72129c9f68ef111ea22c498384a925ca34dc6b08d150a6a152c19b982f2ba24b7c7f2908b1f7618ac78f85a10e363b24917913b201e083c6828dfaace359c4b7c8c3b189e5a6468297ce9bf72e5cb5f568f9cae23e4351987711fe1834b458c4714f64cfc9db8b192ca62c0c47e84a7260e501c69b91351ac23454b479187172e37ec79e83d9050a12ac29a80bf018203848af95d122ae042c967941706063d426fdca8f1a0a5c3ab47ce5711f261dc47f860d2d16311c53d933f1632594c58188fd094e4c1ca0382851a6e44d46608f9518665a3c64191351cae23e4351987711fe1834b458c471632494c53d924f267e4edc590969d238a4974b298b0324825a44aea82851f2a30cc93092692112330479e88fd094e4c1c69b8d611a2a0cdc845831104e21fbc6fd85352ba239647d28f5b25f137ee5cb96a12b3a5ba45aa96ed2ce630ec62796991a0a5f3ab47cc8324a6493c9db8b212d3a471492e92412d225754930926921125a3c79c959d2dd22a3c6b08d1516aa37ec61d8c4f2d323414be7570f9906493c590969d238a4904b4895d524a64974b50925f24d24224bb197452dd23304be79699189e30f45aa9230a5f34e9408592f89f4b14d4ae8851f1cb2127c7ad9568aca74cfc9db8b1914f6493c590969d11fa129c98384a9280e395cc3b88ff0c1a23e41428d37226a358484c8c831a2a23ec660968b188e594c47a93ed2a7239147788fa5192e5c3c8c38b971c8249a4844926d2da2493c590969d238a54bcb50959d2e8a30ccb95831d04c25a44af7979aada35ba46518cb9298a3c649ac8d0529095c3e47e88f930ee23fc1428e570c1a12a4b2988f51c8a54e425393ed1de23e9464b8a7b249e4cfc9db8b1916425a748e2952f16d623ecb458c471982494c92e9307280e34dc89a8d612132320c68a970f1f2a2a3c619923f1bfe)) (q (ReplayFast.packedGroup 6 0x4aec805987d11f20a149e688fd066e14e42aa97cd305e41ac38d90691f761fb43f28fbf1c9248128aaca8f247e37fc5ba95ab18765384a0194ad29da55b468f8d6122aa617494a8b5516024a447c298c52cb548163b4905ead0f0a1419997a730ea5a1aa27c49d279a1a8c1a9887d2ff6513c97894daabe73b4447a8c33279e330453d924f172e325c4778b03276e04bc7c09095278a5a84a1e8d372ab2311c89a959d2cce57cc96088f919064264c2e96e924da35846518cb9298a3c64ab694ad28065a646278c3b1dfa2c6492055f3a26a2e5c53d924f1f024f1461990952d4250f4623959d2cce34dc47a8c971632490477e8c3b294e313cb4c929d298a3c64af9860d0a0e1a8c8ef88fd11361fa4b9393d721ba5acc77655f391f2500cc2e94ad2be54b0635197ae9e4711047914ed191f63b446b092c1228e4f3c3068a7b249e1a8c5cb92050a0e39bc35f8b192d3e34dc80a968b1642571487f88f9190629ec9279235164257148e288c711fa33042e991f70c1a1afcb459135188e34dc84c91471866345464b8d05206943fe5809241226a311c68288f92132325c6418c3314f6493c91a91c524ba3dfc934908924da141c68a88fd198243fc81a954b260d5f36af7970721f2445c896853b09965f347f750359e822d545af55e5850a0fcc13490fb2bca04fc7b252059da2358496093cf172e23bc58188f92132325c641860d0d7e5a2c89a8c3314f6493c91a8f81238a49747bf8c4724d242249368d37276e43fc58c9240afa7159cbf751f7aa92141c35194312a5247da87fc8f92132320c66096912baa5a84ace96e9194632e4a628f192ada52b4a019699189e30ec5aa8e5a9da323ec9e785070c1a1a8c7688e6f0d7e21fc80a968b2c2a392497a4ed1a58223e420c835311fa4f3c283828511624f3430686a311de04bc1ec97f1306a5d747428e4f30ba09c41f88e6f2a921afc78688c727da5e2c81f974d1df6126483985672c361fd43f795d123a2485c975817f257256a41788ed121fe43bcbe98051240a153c81a92831e3e20547a79525282e3c0c90d544f866e12741a982850d46513cb37851d1c92132ca4092f31dd95a7e464969ea583141c99393cf0d465ebcb6e53cf8d4623fc14a8507279e0d8498a92c12c02098447792f722d61afc47a973511f60d8487491cf22394b0647f8295279e0d848408507258229ec9279055151e582cae291c5172e4f3c5aa91671cf65a84619943d2a9223fc14a920925560d8498a90810a0e330435f8d3725ca60ec80695d91d1e1c6c7028c472e8a30ec89a9667189e529cb4c929d298a3c6482b980ea58323d498492c1264e419447752c191f2387447d53cfa79e23d447e88fb2a92141c47f82950d460d4cade9655262a57dc98488f925563cac26b93270fd25d0c4778fb9025e0f64c1a975d22454f3e47f93cf2b4e23ea9e7c8fb20aa141c9e686bf279e17fc9728d37228e29ec547960b2b8a23fc6b18cc1249e2e5caac913525824c9cb8988f916323a14b2a95bb160262747c452c1a49e48d48e2925d18663dfc47f9559226a311c9348d37280e2a3c6b18c9711de2c0c9db8f3d1d0a545c91e82712baa4b04b508b6b2e562d54ace96891876599cb069237294e624282ac8ff052a0cdc82a908122a2141c905515191ea4544a2696a2a417415447f8295066e23ec90492ab11fe0d8421b920b0d46387447c84d7264e58143f4973b2c96496447794531e02571c09783d92afe467282ac33711fe0a5482a92870bfe4c54ad2989511ea0dac1a989411f3a026421d947522be46547ab90bd062238b412782a71c623d8282ac8ff20aa569c47d50558a0e41549b4971311f623fcaf180c1017e42c414a8337093a513c35195f509964c9c47c88fd296e4274ab792cf1d1e0f64974901f260a19ec74e566f852a59bcbc795e4ae2723ec99388f92132325c6418269188e44d45cb8c3314f6493c91a8b19164257148e2925d1efe49a4844926d11fe3304add989d1c0a34dc61d944b189e328cb4c8cb9298a5c4a82ac6a320aa141c477812f11fe388469b8b9711f609a46238c3314f6493c91a8b031f02471492e8f7f226a49a4477812f1a2a23f46b18cc10d4644f41ec952f16aa5a845af959d2e56599c61d94a7189e5a6494e94c51e32603c26b87e92c9639f468296be9c433a1447d505591ea44f447d5369a6d223fc14a96dd0a0e4c9c82a88f8a6d31a8cb6e88f511f644f619b88ff052a56f489e930926d144f647f843b066e0854791809911de04bc14a83532bf20f64b2a95bd228a23e498492ab227a135cb0295ef2e5a3884a894f9d852a09a47ce95e4b1234a74b2d973c9cfb52a432a88ef21fa52a40bd84d11cfa127cc4855498a0e3944aa4529d992e4a72a6fd3251d3e574c3778762a19742ccbba52c987065b7ab89cf19301d41b6298906ca53b4a749318ca2a94f325c938926d19464264640944a9ef33de4ac25263a4c6529cb89575f8fd25d7cb2554a1a9d6541484494a0b0ef535c73987ef093a3feaad7cfb92b5e3bc299fcd15192e322c94e8c9f298a5214ab69359295a349c6948cb5108e0ee4a375067992e328c93894b31902419c47c53ef89964fbaa6bc33729ad5cfe3508e4d1caa5cfaa82cc472e8a54128edc25b008e09f418e823707ae09ca74dc295053245da8f2c56509a2) (q (ReplayFast.packedGroup 6 0x325c8a38e3f10fe21ac43a8d051ac25ccc7dc8ef11d72586c8819063151e45046ff884f2e51440e798952f104a440ab06c8f516da4254bfd90632d4235845478b5526fa5674ac28d0518765834a5996e2a1ef23ecb05987d190629ec9279235279e2c6459095c5238a497469b90990a0e3b443068cc1172e325cb5c9427160230cc9208f7f21ee2e5c53d924f246a4f3cb058b19164257148e2925d1da2509c6198f7f2d722c04920987d1906552424e8d372132501c28383ed0c1a33043518c970d7e4054972968b0b8a4bd4b83988f3186311c724871b07aa44d49348d61211249b468294b32572418c5478dff2baa5a84ace96e9194632e4a62948521c23424a56940329c230ecbb193bf2a9640e295cca7b249e48d48e2925d18663dfcc3e8c83213254bc88186bf2a92127414285070c1a3eec45893ed1f7240e495c87430ace5f0475698aca1ef23d484a844302225a84a1e908924da43dc0a392e51fce4eb404b8d051bc2604ca598ff5033a4df46238d6118765d14a7096e2a1ef426464b8c83249e48d458c8b212b8a471492e8c331efe4254b50943d211249b447a96b9160249041a58d3707da623c7b2955907aa5fec62390631ac244d4ace8a8f2dd243dc6518c3b19725384a6294031e3252b4a7690e11a0a3422b71d29d28065b8a8aec6a32c164f3c306900b0a0e4574723921925ae3b4473788f525fa3ca47e98e2b1ba61b0c72b91dd2a9261f4c1797e70a6e1fb447d83ed11ea110cc1581110a0e183496b82850696623c1ea92db1f1e40ec8c993c321660e947fe82411fde3bbc427881d1dfe3cecc5492f6a2bb582c9e7979f1da20fb4306850725fa3ca43518e6f11ea110cc158b9714f6493c58c8b212b8a4254b5092d71c564f1436192bb201634dc14290991982325c24e987d1906457458088fb24820d2cc4783d71d1e0f54619943720c64b6ca1e8a8f1f1e422487b8c471c9249b461d87171d3256746b094e122b24a74a018e751f76417c3b491daa3cb0f5cc4751db909e586ab05d15d11dd4b067dc961aa2bb3b44b5c88faa4331fbcbf35063850a0cdc1f68111286a026483192189da323ec53d924f1da209848ae92c111f23f54547960b2b8a4714a0393cf23b62c6491f8dff2baa48d492e8b972d42497c142850729e642646418d37118e232468a88fd19821a8c64b92e32b4e08dc6b091e5093a50447688261258223e42838fd50d464f3c8ed8285063a0c4c3fe93cd11fa1afc72290150b8a5c1cba986f33041504647a8b6d2322504468294a0a823349ca94836f242d476e47d8a7b249e3b44130915d258223e47ea8a8f2c1657148e29407160648f4aea923524ba2e5cb50925f2a2e23bc9db93cd050a0c7418987fd29ce141c9e794f32132320c69b88c91a2a23f466086a3192e569c6b08d0523ca476c768826122ba4b0447c85071faa23bc35191e5050a4f3c68295a71ac229ec9278a8f2c1657148e29407160648f4aea923524ba2e5cb50925f276e0c7418987fd29e642646418d37118e23249e68d1511fa330464b94492a52528458c9762a3b73bf4a1894a0a58361f4960533f91fa52cc99f91352d314b068ae92c1279d457647d93cf11fa4f34768860d0a0e4aec35191df1cde23d48ae88f92132320c5cb8a7b249e2c6459095c5212a5a849e286c316da551caa494071a2a330464b943123b6569c8058d611a6e50449ae8d052942464454785390aaa61d483551db9da24f3c47e93cd0c1a141c35191df1cde23d48ae88f92132320c5cb8a7b249e2c6459095c5212a5a849e28f2916da620ca038cc1192e23bc58193b724823bf4a75908924da476ca828ca31972531478c916504c23f528b2ca8f2dd630f48b258758e6a3efa8c8d24f1642571491f8dff2321476e47c823704c2476cc3a9687224a559ca8e515d8c1a620c28382610d46135c44d87e92e4e3a6cc3e88fb28e64574b0290dd11de0f5c39c87290a6e54d475e8fbf02ee05ec8e583332b5243229aec7170e4a5f9aad4c7e909ae1a8ca3996052c961cecad4935d21a53b4647d8ed116da23d461993cd11fa4f3c3068cc114f6493c3518b97192e57cc283940730fa2c6447c8c831a6e2c8484c82852b8a42549e296a1287a422493691551192231c95291552be661f447c9099192e320c5cb8ed114f6493c9e78b19164257149e28c33212a5a84a1e908924da34dcaa4850716da23d466095e5188e44d4ace96e9194632e4a628f19289e23e484c8c97226a320cb748ca31972531469b8c33025e61746b0956d295a2d54a018b5f29c22dd461d95812aa2590c6829502a89f2c04a2792411ac255b4a56940329c24df461d52a5951e48fc6ff8b752b5630eca258ca31972531478c9165254a61f447c82851a6e552468a88fd04d20cccaac8ff521f643e48e795291a0a3794a4294951ac24d62952d4e12886500ca56956d1ac20d4c436887f31a25fec9678e8f2fc63bb4265982f254a3894992852d2b421bbc80a98212201459669b88f9198204bcc2e95591ac253848b25155abe661f447c9099192e320c5cb8ed114f6493c9e78b19164257149e28c33212a5a84a1e908924da34dcaa494070a0e2db447a8d1511fa183466086a331064aec97e86c32862556462391352b3a5ba46518cb9298a3c6493d9155279e1834c4195590a0e4bf436186a32a8e) (ReplayFast.packedGroup 6 0x5ebab9ad3cf2e6a4f7c05d80b930fe23eab9ad3cf2e7a23d447e97352dae23e41429099192e320c9f98c472a72183435f93ed215e2e5c619914716d6597454792c5246a496c7bf9269211249b46f38d61198234dc7af92c516aa49427afd52f2d425674b748ca31972531478c956d295a500ca708c3b2e564b1458c8b211e222d545af4de7ae7a23d447e97352dae23e484c8c83186634dca9c860d0d7e4fb48578d15228e2dac9e78b97192e2c64660965d1bce494c1908a8f188e496c9628f7f164249a47889089238a2d54936952f16be5a84b95959d18765384a01929d1ebe52b478c94ed1a3e4a0447d88f905124ee4a348d2f221a428cb9796831eba34ac68d8d051a115b5e72296cd28865b5ab9ac8fb2e6a23bc1ef812f2b6a4f3ab9ac8fb2e6a23e484c8c97190623f4a9c973d0c1a23d435f93ed215e4f3c14293f3188e30cc5cb8b03288259745478f77238a54bcb50959d2dd2328c65c914716d648d492d8f7f24d242249368cc1298a3c6419088ef025e22c41ec98291a6e3cf4a11871b2e6e23e4190828506a66264c1a948aae6f3584ab694ad2806538461d972b16aa2d7ab9ad73d2e6a1a8cbd75735adba23d27bdc6752f5d5916a909644ae7b23ec47f973d1ef60a54b9a97372412044421b8df1208236d46dc83771cfd3dee7bd88f52e7a23fc9e786bf27be144c86f4f7b91fe0a54b9e8f7b11f2387447d4f7b91f63dec9de8c47172e30cc47a914716d623fcb9e8b5524ae496c7bf973f24124aac35085ff229a42bc9348d63279e325c70e8c8121121afc6609695151e4b14928952f2d425674b748ca324e234dcb5c8b011eee2d7cb958c3b29c24a7464594c5193e34145b58c97296652148708d09295a53d465a965b276a58f491b93db29de5a22b4ad3bd1f7210dc3f48337016644c4c0e826f2aa64dfcc6184a7239e4b94b4a854721ad5cf6b9e88faa0cf311c61d8c4f190250f4a25908920ce44d4b4c573dae7a23fc1a992e2ae7b23ec47f973d087630cc68a8f7b1ac64f3c5cb8c9706a643dc5aa88f91902495c9de8c47226a330414a95bd1be24514afc9131082e0cdc19a832f151e4b14928925d1efe49a469b92cf07b20f3c1b8837f27d22c048498d051a4e3ddcc4e90d116be4f547a0973f036e06b48d2946eae7b23ecb9e88f92132325c6418b97186623d48a38b6b21de2c04a20923524b63dfc8369135188e49a4844926d279e23fc1448d3706a643dcb788cc12cba2a3c7bb989d2b3a5ba46518cb9298a3c64c0796ff29c141b647f910f279d5cf647f8f7b11ea17fc35f90ef160223f49e782952e7a3ddc54787e901660cdc283849d1bee6074b65906d1f415cf65cb90ef160251048e2952f2d425cf46408f7b11ea4ef469b8cc11866451c5b5923524b63dfc6b193052e562d545af5305992e44d46239269211230ccace96e9194649c447d8c3b189e341499f5753a79a5f8cba9573da79e3dec47f88f5277a23ec1a982951a6e33045cb8c33228e2dac8778b01288248d492d8f7f226a311c9348d63192e4264b2e90f72de22a3c7bb989d2b3a599c936973d11fe3dec47e88f50bfe1afc9e7965d052a510c35093050e361c5c89885070ffa45ac2e191f92ea54c167bd90ef160223d447e88fb0bfe1afc9e7965d151e43dcab79305207e2dac350850722d62c64b908b552d122cb42e785d126895cf691b965b2e7a5bfe61d96ff1c0a3eccbd482cf25795cf664b94e1253a5cf2877c8fb11fe23f487788f9051223d435f9539025e17fc9e7835307b243dc887956f06424c14bae98a52e9a404cc45913104de4d5a877c8f52a7204bc7bd88ff277a23ec1a983d92eba62942ff86a12e7e3ee4ba696030ff6126c9a2884b1092177c8778e18a91330eca704df191fe4c24ade4f7b9ef623eab34cfb9268959760598e729ef73dec477812f30ad4c562558fd2ab3701140bd95349ef73dec47d573196aa5cc27bdc8ff1ef623e414488ef025e4f3c8a183d906a623f487b959b262a55bc47a86bf27e60c84c4c98a52eba522e77d9878a56f17fc35f92b69ef723fc7bd88f511de04bcade93091d093dee7bd88ff06a64b8a7bdc8ef11fe04bc7bd95bd26123a127bdc8ef025e0f6447f83532fe25d7489a88fd306a311c9e796cf18661afc2ff914722862c0ca2092351ac62e5c64b8b6b24b63dfc9348f7b151e3ddc8e2952f2d425674b338cc11a6e0f241f283f12a7a522c7ee926d16aa2d7cb958c3b29c24a74a628f192ada52b465a8c9f1916320487b918d2ade61e27bdc8ef11fe5fc46239135172e30cc5819441246a451c5b5925b1efe49a41a982952bf24f3cb67812f22860f646b18c9701660cdc69b83c9259e0f941f88b5529164944a9796a12b3a599c9368cc1211e3cb47bd965d1902544cb3496e92dbe034c65180fb1be2522287bc8ff051242728aed2bf2929582e5aa8e5a9da33ddcb488b192e414f3e9e788f930fa3b4447796b911f54f3e76893cf19822e5cb05915d21ee23ec2658ef514f6493c91a8b19164257148e2925d1a6e4264a03850707da325c1a596b9284e3f9c1e495d9160230cc7b283d5188e490424e954930fa60bc7bf871b226a4eec641856724d24224936960d284e44d424e8ef51fce630c8ac924f246a2c6459095c5238a49746198f7f188e40dc26588c711924264a03860d0d46)))) (q (q (ReplayFast.packedGroup 6 0x49b4b4988c7198252c4a598d6116aa2d7c73d96a12e3e328cae691470d7e3d046938d292e0251a4421914eab9b32e45b695cd298a2dd46938d292ada0edc42294ad2c9a57c4a015693a12a23e484c8c971906609489a8c47172e30ccb49973d1632494c87a93cf2b2e2a3c9628b211e22540492e8f7f24d2422493688fb1a0a34dc68a88fd27fe2db4a1296a12e3e328c65c927719825314a588d612b9a5ad46938d29295a0edc42294032c9a5384b988c3aabe35604a4454b191f20c84142835308325254bfd819b29625ea495e8231057651e2c12d09511f24f3c14293f29e5f43ec1429559027e3cba84acd050a0e425282cd5150b2e143c28986a1050a0c84796950d2702532498c879f26fd5ece35084d70fd25ecc82c5095a12a5a4c350973d0c1a510c44d84d70fd26094a8497b3283657c2a72d18511365e045958b2d277e552c2fe84d7304e1fa4c12939f1de21f6cae34f25a4a649745aa8f24a12b5a4cb9e860d16324f3c87a88fd277a330489a96d716da311c47d889b1a6e2e5c14283212cba2a3c9628b211e2242549e296a124d25394580812f07b23cf4c2e94231ac21c6c5aa8b5f16ea37dcac08b811706554433795069bef23f468a90d11a4e34a442388451bed5396b4993bd226a311c5cb973d11fa5b5c9e7965d151e4b1458c8b211e224f1493490952d42330469b972129ca4f3c87a8321050a23ecc118419292a5fec0cd91312a3e4c4c95e82310576032c15c54e59ac24df447e8d1521a2349c6948847108a37daa83c4d72a0e58c26fbc49d216e37da74dd3d711f6226c350860d2ac23a6cbcf850f0f165394267922925fa15342a4852d2f8a3a7c7dc8fbf0baa173438d91d12e0e44c477886ef30415a4e69b8cc11606510491a88ef025e30cc68a90f5279e2e5c64b88fb1a0a0f64aac8c47226a2d54928925d1efe49a4b49973d1b82612cb9e8dc10c1a379c7bd86a322d55a4e47c8c8321320a14190965d30ba422493693b9151e3584a598f771cf65a84b8f8ca319725314a4293591a4e5a4c0bd8045233e5b846e2533f988e30cc61d8c4f226a49a48448c972e3e529c651933eaceb5384b3a4dc1972e30cc5819441246a3e0c8e2925d1efe330447793b71a2a43d49e78c9711f634146e088f9190642641428321211e2a3c89a97a7188e49a4844926d296640bc6b08d372dba2db484a96a12e3e328c65c94c5290a347c9408c3311fa2e5c64b96b52ed252b469794031a4e34a4a7083b7108a30ecb268ed1293d40be47c88ef025e617286ac5132265370647788fb07b24f3c0978d05172e30cc5819441246a5cf47c191c524ba3dfc66093b71a2a23f474d8dc121aa358469b8b19205e5b7484a96a120cd40beb9e860d11fa23ec6e090d5205e4aec58c88031dba23bc87898351a6e45dc6b08b9718662c0ca2092351f06471492e8f7f226a311c9348e9b11360f646828cc1025e4edc68a93cf06421e648478a8f2e425a44aea96a12b362e5c58194412e7a3e0c8e288ef276e23f447d8dc121aa40bc95d8b191d364f3c190908f151e5c84b4895d52d42200c76e93d72a2a43c4c1a8d371ac230cc91a925d1efe44d462392691a0a33040978d15256e50ec7b393e521a1566e77e90d12b363d9a95dc507172e2c0ca20973d1f0623f447d8dc121aa458484a96a11a6e358474d88ef07b24f3c0978d05186648d48e2925d1efe33049db8d151632419cb9e860d11fa23ec6e090d5205e2c6495d9135172e30cc5819441246a3e0c8e2925d1efe311c9349161212a5a8444d90c3114e34dc8bb8d611e1a3a6c47783d9279e04bc6828cc1276e34541908799211e2a3cb908efd21a234a4406972d2d663b72b96c8ef1a52204cb0d876b200a43f4352817b008a5cb2833d0671dfa5c845479645211d435647e8e9b11de0f6409790f52e7a4f3c21d976b30464354b678e851c9e3cf498483f12df64c4c70884132d5a544c9644dc191fa3a6c9f993ceaf4f23e4477812f22860c8414293b92f4e370287ad0f511f24f3c1908285211e2a3c9628cc11a6e42646419735172e325c47d8d0506965ae45808f77238a3904a9796a125c64fcc619971f287a328c8449271197252cca62948529d643d447c973d11ea3d7c3508285279e48049f9973511f60d2c306887d086e392479885132a2a3cb477b859729b65fcc7d491e52ac53cc647d973d21ea23e447a8f5f0d420a149e7920127e6392420c887f10ee5cd41a592e329c60c8435f83ed0c1a405497292f522020f24c61985b1dea1394798911904e23bac8f98fdd06e63edcbc59880a9d735848708d09295a500ca708c3b2e562d545af51e58576502abc5c8252f1548065cb973d11ea3d7c87a88f9279e0c84142908f151e4b14b9a88fb2d722c047bb91c52a5e5a847208d05198234dc84c8c83192e4ffcab085130a1e3c4c97a920122664794724972b2e3e30cc6b094eb194630ec844927119725384a59957aae3f30cc62391352e3d43d67af86a12e6a0fb447a973d279e1afc87a93df1e6a051cbd050f5a1ea5cf447a86bf1ebe4ef4b6688fb1c924bd4bb350f59ac25cf447a8f5f2dae345c9de8c33198234dcb9a914716d64f3c5cb88fb1a0a40dcb5c8b01288248d492d8f7f21ea59745478f77238a5afa87ad44311ea1afcbb385c321e93d7eb9a88ef025e615c47d4de78ce6) (q (ReplayFast.packedGroup 6 0x529421a84172ef638f4966507d91f23b84137827120f93b06b5d9824aef74d3cbbd520991fe616c904955325564f4a88fc8f50d7e609480d88ff052a5ab42ff814111de07ccb67911f11fe050488788ef07b25d74b6782952bf2067c0d0983325423b047f098bb066a23f4896953d2a263dbcb6f9879070655bc8a2511fab2a542c21a82052599423ec12901b11fe0a54b5681412ca2423c1378271064e447cb238f6b03e210d496650f5a1ea61f447f982511f6406c81082950d4623d42ff814111f25f2491196f111fa4f34ab7819f03424a8490e941d0a0e410c35f93512d8e1bbc7f750f5b04a23ec0a088ef07b2141c87a88fb11de0f649e7871b259d4f3e47a88fb11de0f6447f9825203640849e783ed11fa54f47ee912d280e1afc6608b5514f6493c928952f24ae451c5b5925b16063e045af8b752b06497c2ff8d631ef223fc810829524463e54ab7918d30f13de66408f7911fe0a54b6d9651231a09bc13894b130f13de65478f792df24cfc96753cfb04a05041e450f591fe23ec80d9021052a1a8c47a85ff11f25f2491196f12eba23f4ab7819f0342629495090430d7e4d44c3c533f9a0a23ec1308d37267d52c6ab79646b04b6094a58834b11f552c647d94b121ea6094221976f2a664f3cacb88f906420a14b5298091d36473c03e91e506213a6e47c8321050a5eac1b9837128f20aec1885597b04a565c1a588faab2f43d4a5896a52b2e473c77a88fb279e051474d973d304a381c9de92e3288640dc682987f1602345cb158b19226a311c5cb8c33288248d45aa925124ba3dfc9348cc11a6e59748ae8a8f1ac23ddcb908e7b2d4243449be86bf2ecd58ae44d950909ae58aaacbce071d365cf4c1288fb25c60fb4c3f86a10c1a3d94c61871b23125186c1396309c0f3a6cb9e93cf21ea6094a5884432ede23ecc0494430752044499e83ed1136183478985c3311e506c1ea837306e25ecca99828506423cb4b5682bb25960ae40408e06b0ff23ecb5c9824b057085cc154e9b91f66094b5c88eea963609487a93cf172e325c47d8d05069655946608d372d724b8c5808c33288252c4b9e8e9b304a23ecb5c987f0d420fb4306889b277a4f5ca2194610a1e1a1ca8a8fbb0b2e536c412882b2b2e5cf4a16860d113661fc74d982511f60d2c9eb944328c2143c7dd951529b620a48c1882b1032165c34396b90d420fb4960977d1cce3a54a6486e50eca1e548f355979eca630c38d8e672c361d9474a54b191f2320ca5890991e5e565c14283211ac22d546238a8f2772494489a8f7727b6459c73d8b5f24d25a84844971f24da328ca598cb9298a52148708d09295a500ca708c3b1cb62c64b905461a8c261fcb9e982511f60d2c97193d72886226c35083ed0c1a539479492e5202a623c7b298c30b864bd438d941b099e48a49cd97c51d3e475c77885d51d8d5396b9e8e9b1982341464b94611902609447d834b25c661fc9de9135188e2e5c46493d72dae5ae4580944129ca4f149349089238a5094b50971f194649c4a5986a1285a35845b69443113643d4088844307da4f3cc159641027e05147a392c1079644c41978db9239e3bd404b8eed2802165cc0181cd03a662f2b20c34b25c630cc69b956502220fb4c478f652fae1c6cb20939b2d0a2d5465c8b5f298a2dd4a42958121c230ecb3a4db99b720dcc73f52c1828e04fcc3f93bd2e7a60949eb94431136183438d92a11dea3eec77694c929b64e1426a882510564b02a16d73d304a23ec1a5987f27ae5b5c35083ed21ea18342838295285a3ca49729015311e3d9497a93e71dea0dfca1998b6a85b55941a5811108860fb4a16813f028a4afc984979325414afe1e592bf1b720dcc95952bfa39e4afcbc9542d9eca4c24a165461ae7a3a6cc1288fb06964b8cc3f8d0527ae5b5c44d96b919821a8487a860d279e51846b094f52e7a609447d94e3050a61fc9eb9443113618349e7813f028e473cbd48fb31dea1ff47dd8eed29924e1426a98a8a9eb630ca7a868723124162a7ad0f5304a4f3c1f68f650e360d2c97198c3277a510cb9e889b0d421834a7a8f29202a170c97a941b099e54ec9148e9f0baa59a2a7ad597151e5ae45808b192e42426464b834b25c644d46238b9728823ddc9e2926918664714a1296a12b3a599c93694b316da34dcab2811107da3d94c6197d70e3659045aa937d1876538494e94c5290a438468494ad29ea596c91b9689221258bc7299630a8c3538c190828506965fec83d819b2f113a6e47d8e9b07ae61fcc12834b07da5cf413094612ac13a6e6198e9b11f24264641987f0d4243d4c1288fb2aca0d2c68283ed2e7a18349e78b97192e0a1419093b927b6551c69b96b91e262c04c478b1928825e041ea9253238a418c92e8a8f1efe5c84b4895d52d4250f4844926d198252cca588d6127fe4354b8f8ca319725314a4293a31a1252b4a0194e118762d5472d53ff986623e484c8c8302222e5c64b93ff23563bf4beb944b187642cc651977519725384abd4e9bb0fe4ef49e78e9b2e7961fec3f88faaacb0d2c221824107565592c3fc8ef2d7260969e7982527be02ec05c987f11f56096283973d1632494c68288fb304a44d447e8f0d188e425447c9099190634dc6198d1521ea4f3c5cb8c97050a0c84acb93b9151e4b145908f112a0249747bf92692112) (ReplayFast.packedGroup 6 0x42d491698112cc956deb8582712bc1579ec1288fb2036629474f88fd07da110c088933d2ede5774b52820b0282579c993849d11f20a149a18271274a542cc4783d506e20dcc8e382bb2b6e0b0c70681c8abcf609447d88fd0282615c4774e9f9d3e3b04af392ad288623e426b88f911361834be1941b2f654ab6c1288fb2036629447792ad032a064c9c855e7b04a23ec80d8e9f314a0504105936b1d8218349478f071e5a0a148f088ef0ffa0cd477086a128863c3438d827104de4a849c093a51dee042c91695e72a16514c0f892ef1cb261ac44d93d72a763bb2977cfc323fa4bbcab8913b1caa394cba6586b850a61aca0597d707ca3c6a74fc6a31d823a7c7508ec111f63a7c97198250d16231c46486a3314a4dac306901b028262fc8bd94df2c2e23bc9f7849d0e3643b43f7911720d6409c72c84cb273e3734a6e8fbb112a4a848c18ef71dda3ad4c6198692f6943b6c12814111f6406cc5292e322f6537c9f7871b317e3584142909921d93a8647c93272f5d3a7e351982511f662949b58ec10c1a050474f86a3304a23ecc528ec10c1a406c0a09099317e0a14b168d611e1a45eca6f88ef288612749f7871b21da1fbc88b906b204e132c2b4856b1f76446c750884b20bd3a7e47c889b264e135c3f488ef2c960f64c1a975d24b23a7c7298765224543b653d924f246a2c047c091c524ba2c6492088fb304a62949b58ec111de34dcc3e8c832a9245eca038f0d186644d43518cc1188e406c6828141192e535cc458a8f29ce4bbc91e94311f7257549df859924c243b493490f321125c7c9368ca3296632e4a62948526b234541f698c3273a523c6e853ef91de510c142901706165f2c7b291172fc64fbcc1054dfaa92629447d982526d645ec76082850d46183480d814107b260d4bae94df304a050447d98a526d60f64bae983522f63b0478682850d46406c44c88951ce650dc845827104de4e94ae492a12442396415496bd2b5a1da43ae4e73a9ae622c73954dfa9be1fbc9a895af1d3e3964a6e8dff304a4e4447d54df82820f64bae9835202e622c138826f29be4e9472c95c929ba4a826ffc1932b9150de3fe83371ce7539c80292eea2f760941058141262a4f328f0c3d508420cac8f050f3ab06451c87956cf9d1e0f649fc58a58a0e609447d98a511fa5b3c64188f92036050464b917b1ce6623a8bdc8f511f65b3c47c917b314a23f41f6982530be1afc80d8ff5226a0504c618c471866538c66086a12132320c8a38b6b1d82183464b8a7b280e50dc9278d372642393c91a871b04e22c0492d8f81238a54bc9309269211237fc24e9159050a23d4a6b98770fde194c848902720ee408a6ffca8f2a2e37fc5ba95832e3e5184a554e7391f623f4a7182851dc209c4b998d6116d623d48a38e73151e4b1491a925b07da617c6198ff5198242641ec8d3716023ddc5aa91c516be39ec5ba92612b06499487a58a5ad9e23e447a8ec10c1a609447d901b314a44cc79682850ffa3b8435f95390e364fb47dc98a9279a3efac52c5072d9e23e4c1288fb203645ecc52871b25d2405c2659116b14b45ecb6788f9304a23ec80d849d050a3fd4c528ec111ea391445886a102825e54c619869279a4bccbda84cb0a3a489c81457b59dda3eec37991ecaf2b58b424e8ff5050a23d445886a10c1a6094bca860d27da19f474e57959ff6489c82186bf2a7240fcc5493cd1f7d62968bd8ec111ea391435096cf11f21834c1288fb203605041ec85071fea0a14c52975d093a615c9e692f32f2a1a0cbda93ed20263ee4188875d0fde1bccc16851caf2b127447a88b10c1a1afcbca98790ba65f4a8bdd6cf304a45ec47c88fb0282450c47781f3287661ac03e832120e2107c7e4828527724ecc8f183d91c9e0fc49c8962701f603448cd8e172382544a8bdc8fb11de45ec47d88ef07b26094bb698351d8223d445886a32d9e23e414285070c1a406c0a0975d0d7e5524c3c93ed231a5d328bdd6b911f951866b097339ed641ea8c6d22726a15b3e47a8ec1304a23ec80d814111365b3c8c693df2e663b04b6796d711e95cce47e98c326861c6c35084d72e66518287ad0892e3e52aa8c6c507264d5b3ec1288fb028223bcb67985711f95b3ec12814111f623bc1ec976d20365b3c9ef975d11ea3b0430688b1306a393ca9e8fdd0d7e4634c3c56cfb04a23bc47d81412d9e3b0447d88ef09ae1a8cc1283d92eda141c47a90f50c1a22c4c1a93a10e365c9c3f4917b2c961a0cc3c56cfb0ae23f287ad8251d82226c30688fb203605048108e4921ea5b3c9ef97411d825b5c87a574191fa616cc61973f27a61fa4aa956cf9d825424b64d439264d43d614a982511f6406c810814111de43d413782711ed65b24b5696cf2e82084410292ccad9323bc87a826104e260941378f6b0e36141c47d8ec12ed6226c30681410d46135c3f4964b2ba25b248a697431f6a58c447e93cd30d256bac2fc3d730bd43d647d93a130493b0647d8ec111fe23ecc1290f5052a41f447d90f5304a406c47f82952d5a57e40a08e3d304a23ec47a90f5223e5cfc47f901b27be0a542ff8141033e0684950901720124a8c90488fd1fc2609447d88f521ea423c1ec88ff2036067c0d092a1202e4f7c951911f02824024c1994432e7e1afc47e95392aa61c5cba94fe1aa725d74aa94e3dab2a))) (q (ReplayFast.packedGroup 6 0x4b8cab788c711925ae474f8fcd1cda5d528c4c8ef2312261c7665243a48632dc8434f73996a3dcaa76d4ed24f94ba6a768d20a90b521493e5827a90a348292dcca5197549c66519270a46b48d492d5257a4ae496a92ed23524b9494e929925ca4933584924524d9ac24932925cd612495420e6b19248a24f358c9264f459ac6492a97fc7ef0621417e82f88fea81f0efcc10908aa993532447958c192d663026d8cdb1281d5fee1a997faaa4f549c47f506f930a41ba6dbcdb725fd6016c0288fea7cf0d849f3582b888260aaadbd5b711ed5ee6bdc88f6a2fb17fc8be569fad3e23da791c2171e45615e0979856a6fb4df447957edafda23bab9fd73f11e54fde91e93f6a2934524a82523d9f0248f2736c8fd06966024aee82d31e595d56b2f87f90f06183447786a111ea441445986bf09d640fcbaa934123f6195c9bb84a7093639b48e88f4510924d148088edc9f9b23ec47e83ed1f9a04448934fcd9d3e23ec7e6860d11fa0fb447a88b30d7e13acc1f912786420a148934fcd91f623f41a5956f11f23f34c2693429f9b3a7c47f88fb11fa0d2c1f698631f9a23fc6f898092105618e5cb8e9f2cbe23ec47e834b25c65ae4580944111de34dcc3187e9304e4ba47309782b0c7311c89a8c33246a23d48a38b6b24b63dfc93491c5186654bcb509862aadf23fc47e88fb1d3e0a3c84e96552a3256ec3fc956f28ee3d640a0962a9eb323d435f8e9f271223ec47e96b911fe23bc350850725ca45acc2d85c325123d6476f9285251a233c42d88cd1dc63afab15c1a1033e62dac2fc34b07da617ab4ed00f29a54dfe9e9937eae2b1afc2839714b0c723f466097cf2e562d545af58798ff23dbc47a85ff116a61e2944d28930c5442e885969cb04b4224937509b8de254a2bbbc4eb2eed5f1e8b485ef2f8d52266199488af731a74bdc55b791921b0c8ef54878ff23fba89fd5892f5554a63fc875ea633399c98c91891de1547e7df913b0ec146fe47f88b3237d3df638d95eea2031a842ff91011efa547ac32c8f5116a5adcc32534791de126c9a3530b91de126c9855715894e159cb8a4f2791ea2dac8a38f26b07b60f42bc9528af9f44d4623959d2cce345c47d90371a0a358c61d94e124c65f3c89f94871c3a32026f6c8ff051e37b274fce9f2b6e0d2c47d55b791f656dc84d9825288623e444d860d2c561e2cbd95825b04a548474f835512ea02f40a088ef291a56dc47e98251d3e426c47c982321e2458433c97aea91b23d4af0803f04e246e4a4681690789548647d909b11f261f4adb909b11f223bca9085071d3e25d426b86a311361834878982502825c9c3f49605280a51cca2a81d520de632cc37932528361e2c78095c71d0e4ac476595cf1c7638dc47a956f232d426e47d8e9f304a0d541ab909b1d824a3c95097a89d83609484d91e11d3e0d5c1aa901b1d8256dc30688fd028223d445891872f523cb414283210e360efc95087fd066a3dbc03e86bf2dae5b1c81d876525b60afcaf391bb095607647e2509b9d3e0d5c4ba982520363b0435095b70c1a23f48788141279a426c9b5828528863c1c88b87ef1cb2132c83594dd25420c2c98787fd1fde1bbc37990b71dda4bd49c24f078a0e3c34142860d202e535cc4595e72542539c3b387690eca537488d8e592649426e9e6982520363b04adb860d11fa23d44588e45230e58b4142849d2a72141c35f944327da40fcaf391170fde132c839909aabcf405cc4595e69d833b0447d5187a30e3fd2760cb03288248d4c1288ef1d823c1c53d8f81238a49749e686a3050a3304bb78d610a0e56dc3068d1511fa3a7c0a08c97203625d41aa835726d658b46238c3316aa44d473d8b5f24c249a4a038f0d23022db45ba8d37208623bc105828502821c6c13892a1274a025ca6e81ed1cb207d4ae885690ad6633cae8856b0ad21da43b2911b2649633e7df87fd3116489c18b82a9319e56b4170849f0eba601c427911b2a69410e18590172086399419b832f066a0c7c8399093151e52f4a8b93072b0a5674b7c8d052e2d4d3644d9742a30355249b588fd1e1a0d5c80d86a30c1a43c44589181118e4d3447e88b125425af4a6e8ee91dca3b9c8a0534d86164d343fe83370b3e539ca248e370ad63a9c41d911aa3031afc47e88b12a924dac786835720361a8c30690f12302226444a96bd06163d943fe833730424094a2492450c824fcc79d51419cb24502b5ec8fd0e364a84a6e8e592ba25af42b3884f2b5e167c9f9c83b1c6d3b0614298252b6e183447e88f52a721afc9f68ec1266e3b849f987fd0e363ee49e68fbe9d8323ec581944114f63e048e2952f279a56dc30688fd11ea1afc9f69539228e2dac142982519825dbc6b088ef0a0e4edc84c8e9f0282325c80d962d1fea30cc7608d3726de4cf4adb536f99064d3438d8d0526dd3b068a38cc11ac223f487891611a0a320c69b936f0e363b04185534d86163b067b287fd066e4914c10536f9f72311c53d8f810d4642bc68a88fd1f7e489c58c936ea67b1a8cbd7576f9d3e0d4c47d55b791fe3a7c1a988faabcf1c6c7df58a5879e0f941e458798d7e61e274fc507304a3a7c47e98a504e24d0ac52d82511f6629474f88fd2d4a579cadb88ef08865dbc1d48111267a0fb4c1595dd04163b0480d93a52a164d3419796ad1e5a0a5c7a382cb11f2) (q (ReplayFast.packedGroup 6 0x50fc98991cf0fd6521c255915323715d6613793092eb13f6e11882b8a2a7454c7ed92f524a95956b2a88fb1e5e23e2b2ad83f1d3e23ec47c965511de1fe437b938906423e0ca1183d9025e0a449678f6522ae5a5c963542387b23cf4a114f8391f623e44778b19160651047c191c524a644d4b5c8d1507b204bc9db87f9188e320c69b8cc11a0a1c6c130826f04e23dbc61995e1172e3dfc93490892ff64264850828516aa44dc5478b5f2e3e5c849378e5b296630eca708c8b24d65314ad990871a4e43f40bd96df233e5b8407d8ebaacab3a7c3fc983f0dee4e2447d88f92caa22bc190955f1002200ca8a9443201e4464776555f9d3e4e24aaf88fb11f2595419082851dc24d7c3c8878f2f3e21ac18982c11d994d7e47c82851d3e60fc9c488fb2caa22bc3068321315a4d7c83c8313017202ec16982c122ae4af481d94792886499c72c98af1dee4ca288cc4e7050a4462994d3291dd9557e74f87f9307e1bdc9c488fb11f25954457832104de510caaf851306124c4c77b900f2a723eec2739118aa734e2447d88f92caa3a7ca21826f2abe4c4c77b900f021609c405c9157239e0c24c1f95390e361fe47b786a11e1a1bdc457860d06425c0cc568f2305e20ba417697b70f7a139c7768dfd315e3bc48f985991cb23f0ca9493391c1646ba88cc7bd22320bc481d555f9d3e23ecc1f93892a723cb447c5539a88623e4b2a8321060a54e440088031f76545480784e72abd54e6182944311f259541609703915e23e4190903b1cb201f49508ef7201e62b4a3c98af1dda139cb815087a4fe421ab82d15725c5597668494ed304e4f84924965ca88b129ca43538991ea17fc47d86bf2712594c134955911f2051409f92e50a2651129c4ce9f11ea17fcc1f88fb271223bc09783d91e7a5c1474f983f11ea17fc47d938911de5ae437b86bf0e3661949e69528ae0b3a1496790f106ae58dc98988f9050a4d7a9c4d83f1d3e23d445a85ff27125c14275953911f64b2caf7965f2dae1fe41a995a7259e3b749cd944330555b5eb6b88feabdf4b2c74f87f9307e23d4a9c88b50bfe4e24b8284eb0d7e23ec47c8321050a0c4c9af90792bde02e405d92e51eda455ca0e84a92e9a3b74beb900f2abf4464aaf57d785ae4272965ce9f0ff260fc37b88f52a7222d42ff93890d7e1c6cc549865279a54a2c15cf9f26ed526684194c52e5e52647a25809a4965cbaaeecd0511f6609c9f0910d1e8a5cbc851d0a3241b49fca4290371a29595ea57910d1a124f82aa3cd09304d60fe47d88fd06964b8c74f983f11f2551c895889b0f06595c08896b911de0fb4906988f1eca630cc5283d50e365774c0484433056469c16982cd05b65ab41d492ff2596554cb9f97d72751483647d983f2a8e23f41a58e9f028a04fc90688fb11fa5ae4c1f9547069644ac4778f13027e051474f88f911361e0cb2b860d277a1fe4350871b04de4c4caee8f4705a6462497f8fb9278e3eb2906d5dd1e8e0b4c898512b91fa0fb41a5912b11fe23f41a5826f04e2483489f8fb0a25744ac1e555479d3e23d427585ff11f623f4b5c88ef11f21fe41f6834b25c6551cc478f650e364e6cc26878311364414459965726ed613647d88fd2d7223bc9de954707da3d94c269862aa8f23ec47e834b25c623d435f85ff2d7223bc9de86a11d3e050478998632a8e3e444649754b063311c89a9268a41b23f41f6834b11fe4c24906512b91fa0fb41a588ff225660c41b895f6b07f23ec47e983f069648ac13494131b6e59fac1fc8fb1d3e60fcc2c956f11fa546447d96b911de1a841f6834b1d3e23d48df84192b4e0a3c91c87f90d7e13ac880938928864d0438d826f04e25cccb5c88ef0b863c4c7cf988f27364ddab99d7332a8d616647d8e9f30b260fe47e834b2bba60241698f2cb0b323f4a8c8e9f11ea13acc2c88b30d7e60fc8fd934111f644143fc956f2d7223bc350834b28865a7419088fb2d7223bc1f6834b08320a3c724910104de09c48ef814120364784c3993371ed65eacc52843308525dec70f903b238601f41c08eab2fe55a76b4e8fcd11ea1afc74f9105116640fc275983f26821fe447786a107da0d2c73781412686083cc61871b251244eca3193471fad39be3508e6f23be150437887172a513f36b6e814120364d0cc6198a50e364a247e687f9094e4c2cbbb4fcd9fae44ec0ec821123c2050447e834b050a469cb5683a92ef55a762cb86292d39477e3508e6f0a1e5e7a8b4d27b298a4924ad9902d1a5e45a2c2cc8f52ade23f4a8c88fb2d7223bc35083ed069623fc20c828f0d7e4404137827130b2141c8ef556f91fa23ec74f956f1192231c7e68e6d1d3e23ec1a592e32d725d527e6c8fb1d3e39b47e6527da6da481ea5994c526eb49ecad99087a49234bcb2ed72f22d344349254fcd9d3e3f34c0c8efb11f623f41a592e32ade5464b5c8b0111de0fb469b8d0511ea441435f88b309d645a49a0983f1de22daca2088f5228e48d427588b3190644d46198c4711fa546419090371a2e33045aa92512a5e498493490892cba2a3c7bb8b5f1e4e2dd4b8f926f296649ec84382850ff223f41a58e4910da21fc21b9375240e0bc4169903b0622396428993292991421e924972f2496443469795b3298a49ac64594e118765be4b448b192e413b3681d8e5929913f3647d88fd0696) (ReplayFast.packedGroup 6 0x23baba7c8f32ca23a7c4785651aca223cc47788fb2b7661f447c51d3a94a1eec3da91d2aca3594447988fb11e20d4c47b95bb11f261f4b5dc8f9294a5aec955974f2a7a393ab28c8f126ca23ec47b81372dba0d4c47896511a2a5bc46408c47226a2e646198a7b249e2d549da8f7f24d2422464b925116324e3c73d96a12e3e49c4ace8b5f2c324edc47c94a5082e23cc6828a8f288e501cc3e8b032d765654b05923111ea2dac21a8c3b2912596c8a3929d191649dcba38c9f2b66490c93f8d0927c2346c88a8d2b2a82438c923565186a65c6a787cf0f2af145266239148a797325c84c93ca9d131b9474456dd91f65b741a982692ca23cac478565191f623cc47b96510a124082b28d3272b2223bab6cd26b29895b7647c96dd292a23ea98ec5090a0e4d8ab6ec8f511e623e4b6e8ef3866609a4779931d11e161169499844a4d7426493555f9a13249ba779c36b06da52fc841558594f62a3ca239584a5a74b4c77956e9a14a49b4857cd0511f652a485796e8acbb0d2c9715657acae40dcb2e517f8c421e448bf5757aeae23d295ad2932cbb3414b2e88faa4fb1c6c8ce83c1027e457a7a2c71b26855fbe2b397eead5f159cb5754fb852a0d4c77b85a12fca4e64a7d4ff5a1f652fc7fa57ef894e5fbabb3c1412bae5d9aa3fcc8319163304a3f519d8e360c2a8a4d48922915c2624f849d09325c248ce55a38e365d74ad1830aa0ff23bc24e907ea3db21f443b91eca10709a484555ddaab26214aeb88f70d7e5d9abb2d765297d4e9e9d383332116031ca48525b859a0b64908546984d2555a9dad25124b94fa618b93e8a10f421c9da9832a10f3414a6295b3296623ec90390871ca251a2907c33b22be422a777ceef1f92483a72fc6a911f2476472f9392a88f29eca2351499a0a23ec47c8c812292322c9388c9f2966496ca6295dd2b6652bc93f8cab195a4ed484187e11e8a5cbab74d6e924f9595e68288fb1a2a5314ad98f1924fe4924b97924b221a4f8468488fd2cae4ad4a575657a9665314ad9927f240e49246938d292e5e0ee4423924b28de595a923d6a7248d60cea628d0524de52bc93b90a2a0a75c7ca448c8b2599535e14294d6acb31594ae85543ac4260f43f2851ea147341447d8d0925d24f84886924b21465cbab2ed26f295e52ccb2e5297a4fe4a5ab2ad16911f14b3684c947eaab723fc459955aa84b5404a124efd99163bf4a44517991fe22cc8079178b0e7345c47e88fb1a0a40dc9ba5129988e30ccace94892251627e2cc989eafe7492cb974f0fae565222843d27f210e49246938d292e5e0ee4787924aac2307c4b08549391ee064cab551299876529c94e9206ad37489c7b7510fb07e443c47788f702565a6c74288faa21f443cc1f88f7028223ec1a991292926084410297f32eba61cc1ea829525995fcec1f88f7028244a4a498f292fe623ec1a9965511ea550c302976b2cb1550ec1f88f7028244a4a498205042223ec1a998a5294a550cc39c0bd052a5ab2894d12930e65fcc47d8353307e23dc0a098a5226a414cb2a8b6b11ea451c91a8b9918663dfc62392691a6e4a1c0cf81a130662d54928952f2d425674b3395f91162101c44d93d3254240347b28e850786507468a83f116020f54b6c89ad198259447709131017a2a3c640832f202e4c7c7bb971f20661facb53987124de5224645926b298a3c6493d96c7094e1d6437b8d05192e4212b63c8f52ed65b1c44d86e51baa3e62b63c8b12d8e1c6444d976b11ea22c44c8916d1c2653a477896290dca3752afcd83f11ee06840cf88fb06a605049508f6507860fc4afc4dd5899e375476e8ecb20b55b667b796d92e9957e61a988f7028202f414a931f2bf2546abf9c8f92fe660fc47b8141292608141088289266e02f4197921503ee23ec1a992ccafe723e4c1f88f7033e0684bf95873b07e53c447b57bb87a25eeab6cd6d911e95fce05e97f2ae8b19549e457cf988e567489a966711fa23ec81b8d051a2e5f3aa8dc3cf27d20cbca8d57cfaf9e5d12829d441258a2c048298a8ea71f4e3c7c0512991fa10dcc1f88f7017a0a540a096ad06c24c7c894900d04e209bcc398f6b1c5e3fa410892cd11f5384e47a859f1e424a1c7095115a22a449ab2ac8f7032e5532893d1272ca95a662539528ae8b5d1461d94a7189e52ccb4c927b253a5262aeecd052bb93c3e7879656a353165ca9f5169a13249bc935927722d151fe937926b240d4a6693f9298a71f4e3ca3f4f459e8a51a48d456559e8a5cba885cf77271e442aaeecd092bb960fe47d8e9f307e5954b2f95f711de5ae41ec93890c1a22bc3c1889b2f62594c9678e4f0e3644b437b95fd290e5ce488995fea71357dc477812f11f64e2447f8df11d0957de74f96552cbe60fc47d86f72bee3ebc30694431f764f5cb1b95892cc13ebeafb829511fd5986a21829f05421fe4350965f2cc24bd477b8faf25424c4c7b290092d2e4952afbd83f1d3e595437b86a12cbe4e2447d95f70c1a22bc3c1889b1e1a5ce4bd894431f764f5c8c296372cc24bd477b8597270a3ee4a6498031cb25d6419098ad31825fec7ed9788aeb35d6496783d91d1e54fc8758e6726323aa4bbf86e523ce20fc76955f7b07e3a7cb2a93bd0dee1a84b2f938911f623fc1a995a72bee61b46dd8df1033a44c496782d31d1e0df48ea94cb2f12))))) (q (q (q (ReplayFast.packedGroup 6 0x23c2997d0f128395f7eaa497de9f5723e47d587e909ae4cbc77895c722e5420647990812c2a23ec78e88fb11ee62fc47d88f7026e0d4cbb54f1d9e3a23ba808c71b0e323b74bfc941d20223faa78ed49530fa23e2b0ac8f311ea585432990a9210221dc440887f10da3c7447b88fb026e5b0cb464f1d91de1ac42cc90e6aecb23d432996c309d623f490188f12ca240aab46d68d11f95856b0a936511e1585647a90a9210221fc47b88f32c2a5d9478e871b11f60d4c9d088ef1dba1c64478859726424b3c74696ce9e3b23cc47d88f11e3a23dcbb288f511e642a484088fb110221fc71288f102821fe472483532c2a23f437b975b1d893896c4288f0aecb23cc854908110fe23d4b0a887d11ee5d94477987d11f20a24712871b11f60d4c708907b214e23f421a8edd11e253ec0a092cf2a1a38249f44e25aeca23bc47d8e250ace3bec479987d11f241ec47e8289093a1ac447b8ef30fde4d2c284921711e13bce854907b11fa420414490a710ee23dc47990731de639247b790db0a8614fcaaa929a9c4b42a4479976511de61f447c88fb20f60d4c840887710fa23dc71290a911e65d94477987d11f223ec83d8d1511fa426464b8c33190623d48a38a7b249e2c047c091c52a5e2dac5479407247a2dd4ac18b992e5630ec969936d246a3dfca1e95df285257e469b9081110223dcc558cc129125314abc88f11e325ac40a0927f2eb652a46978d052755389624e8e2509a23bc47008ec9310a23c2764cec91f7a23c2bb2c8f7026e5d9438d8e8511f55d9647990a9210221b4440887711ee04dc43f88f52c2a0a54bb287ed130a62ac9a097ef11f65a347428e4911fa4d2c7b78509293a1fec77b88cb1dda234c99a928b0ba64cca9a0c8f321524204436888110ee23dc09b934110fa21fc778969b11f55d9614a88f321524204436888110ee23dc09b934110fe5d9477d849920e61424837981f1ffe396426b8fb9299a1d0447d8fdd1d1e0d4c20c8e0329055d9647990a9210221b4440887711ee04dc9a0887d10fe3bc4b4d88faa9073f24a41569b91ee04dc1a983d92d1a3dd41e4912d1d914d2e9a5969a9d13135c7d58e88a42f0a5420c95d1242e3964118976528295a369a088f720f623e4ab984d70fd21b9483793312d1a3bc48b78f2921b141be47c87e909ae14244c9981f20de146a9a0c8f526823ca4b1a565989a25962840c8fb210223cc47795bb30fa23e2840c8f7026e42047c388f0a10323dc09b8b9911e630cc53d924f151e501c69b88fb2b760d4c1ec959111f232041e48c4730fa44d45818f81247a4714aea925d24c25a84934908921025aec4785081ab76330464b82952b7a4204b92972b229223f29e8c31f03ea4f42b28c141318542a685488ef2ca223ccac5860d2dba23c474f912f236623bc2cc860d0d46602c1b088fb1c9241a497a94392a7e3a5c75194db10e2600a8d9c8fd279a141cc68904b270944beb2896dd2b1623cc4788e9f215223bc30686a3225e5944479958b11e2602c85488ef2dba3a7c47d8e4925ea41ec734512f91fa4f3428398d1225e23ec1a991b32fc6412c8565385a5ea42b44019384a15b4bd497d8eeca36746ccc3497f91c354bcea518e4526234bd47768edd2a4541a64779069262244bc7a28e5731864bcc8564e6991de1a8c47c977f09ae1fa4b93889b2f3a50ac73491a8b017412c74f50a991e6562cb6e88f11d3e42a447e93cd0dee23ec1a99835290d54deb8e92272a6d42a647896b911f55dae47c84d70fd25dac44d987d11f642a4c0556298fde535abbfc8f90fd25dfaac5c8f72ca223cc478958b27fa4d8ca74850911f662fc47c84d70fd25dac837851cad1b53a447c84d70fd25dac44d968d2c51629e8378ffea16f1d947dc90b7314d586e37b87f90416547cb0d810b2731562e478965111e6562cb6188fd1e3a23eaac5c8f311e223dcb6e81412ca223d4302958b20961fe447d8e4906a6576c47996b911de61f483d88f8abb723f437b975b1d8a1c6c38c95db1db95b0e47a860511625b0c9f655db9eca1684c5a4ec59f7223f47b7875f2c363bc425498691dda3b14bee52979a2e5d6cc544e338a1238caac5c8f32dba23d45b59135188e2e646198a7b249e23c458c938f238a49747bf92692a5e5a84ace966726ca2a3ca03944728ba5caca448c3b294e4a74ac58d15192e34dc8a38b552b0a48dcb2d8c8d2e8e327c78c9297192e501c8a38b1911e244d46198a7b30fa341466088ef160656ccaed93b724764a6294bc8f9190642649488f732d624a5c6609294ab1723c447988fb1e3b5ae483d88ef30fa23e278bcd311e2d5d6e2b288f509a24b8479490452eb645baae3d2ab2b8d594647d95bb11f21fa447984d706a6594435188f11e3a1c6c38b92cf1d1e0f64ac54f1daca23c7447e974f11f656ec1a996312b7a474ab18c8fb2b7a5d3cb6e8f1d11fa23cc4789651279a23ec1a988f50bfe56ec47c84d70d4658c48a592ab2949562eaae97e32872562a8e9c8f311f21fa426b88f50bfe22d48e98f20ac6317fc26b86a31f7258c470d8fbf10a2213cc3498350fe2575c0a088ef22fa3c2ca874f1dae3623eab9fd5bb11f21fa426b83532e7e23d421c8f1d24263e8cb6995932e855c6e1a9971aae7f56ec47c84d70d4617fcb9f8e551c9a5c2c91294fd04e24aacb91573fae7e) (ReplayFast.packedGroup 6 0x5c64c628b552b095e7e47f904b1f965e7ca3888013009432e479956b11f2141c47a97f111fe183447d970d91e204441a583f304d20cccb8690cb00ae3d546ed91b723463ca4972557d8186422abdfc09908865efa8c5c8ff0f064abca6a54d1a9a24d0a832c299230555aeab588f2a4f349e4832548f91de1ac4478820b11de127447881411c5659447fd8599291e462a8c7c8f108860444ab2918f2af9629ea628f19214555aeab590f111f623dcbf888ff11e2629c0a093652662412c3fc949b11de1ac424e976504164d8c9fe931d018e62e447e90110dee3eecb0d95fd216e206c403939930d2166482791bd0216523cb79576591e223dc9b297f111fe23ecab598a72662412ca4d88ef30fa320c47c849d0d621fe489a8b99186629ec9278b19271e471492e8f7f188e49a4a238a8f280e5174aea96a12b3a599c0a088f52e5618144598c3b2912498cbb295f9191649acb72975b10063eec7dc8edd26f55b9666094c51e3234dcc39549b91e243c472796b92d82526c89688fd0e365b92998d8a7226a2e646198a7b249e23c458c938f238a49747bf8c4724d223dc9b29447151e501ca2e95d52d425674b338d372ad643c466088fb2fe2325c68296e926c64ff498e80c7018a53a484098b911de23f468a987d11f2320c84c971f26da49b49038d271a520ee44239330b14f23c447d988511ed5086a1098a6a983530499682691fea0d5447c94bf11365084bd8556baad62e646198a7b249e23c458c938f238a49747bf8d05198223ec47b97f111fe34dcc42814126ca311c5479447226a49a4a03904b0ff25174aea96a12b3a599cb5788ef16021ac424e987d11f2320cb8f92d326c64ff498e80c7018a59648ab98b911fa34548088f6f2c36425c3b292cd2f0e3d3a969cb9914f6493c4788b19271e47149b28a8f288e501ca2e95d52d4223dc47d98852d5e23bcc3e8c832e3e23e424e86b1226a30cc92e8f7f188e49a4ace96672ad61fe40a08d371a0a3304bf888ff11ea5cac96986051166522481b83ed2eca322c7b2929725993d3e64597632911404680888fcb17323c41058141310a623ca9583ed1c5662e41ea8f4f1c1e01847b4945ead5f23dc47d88f1310a44d45cc8c3314f6493c58c938f238a49747bf8c4724d24d945479447280e5174aea96a12b3a599c0a08d372ad6341466096b925a64d8c06380c522ae4202969cd1511fa1fe447d8b992fe223fc61988f52e561814aad8c3b29125d6c47c8c8325a6322c96694a92d5e129c7194efb998223e4b2c92cd29523bec2b390732ba21fbc72c9414aad72e646198a7b249e23c458c938f238a49747bf8d05198223ec47b97f1192e34dcc42814126ca311c5479447226a49a4a03945d2baa5a84ace96672dd255ac06380c522ae42044778b0130fa23e464190992e3e49b49b694b3298a428cabc94892b562d549fb56e9a26a2e646198a7b249e23c458c938f238a49747bf8c4724d2501ca238a8f28ba5754b50959d2cce341447a8b6b2dd25cac4778b0318765224a5393b7253a52ccadf94c52986428a9aad3551bd65052998d659192e33049989099050a42bc77d84990ace41cc7e490a98a4a1fbc97556e9a26a30cc53d924f238a49747bf952f2d4250f4623959d2cce325c547940730fa517447c8c832e564264a259489294e4db464594c5193e595a998c8f91902135c3f493312dd14206ae49390afe323ecbf888f321021a8c85488f11d3e571cc0698c90dee5cfc9e68f2110fa21dc28390bb23ea1bdc1ec812f306a3f028fac8ef093a16648fa918b2bae5fe4c3491ec9e433c84ade88fa9e4323cc47890812b8e6034b9f93cd21525fc447d98c91d3e23d42ff88b51e425adc274867b0cfe4becae08e4922264bcc47755c191e2571cc0688f32fe223ec8408e9f2b82474a957c6a3264e5ebab9fc8f321525fc447d908131925ae4477973f08724abc47c8507264d5cfe74f88f50bfe22d479096b709d219ec33f8e5725f65cfc7249384b1935564c64826907e6575c47795e90b324fe2c06d5c711e6420447888fb2fe21a8c85488fd301a5c6c1f689a510fa3924c058e4f11de12742cc92f51d3a47d4b28977d1d2e1c6c7e78eed2872548c72b916ab01b23ecbf888f307ee5564727980d2bae23bc2cc96ceab8f0d4c47d53eb8bfe194c2cf93eaafe323c4bf888f3210223ecae383530d4656eca4a977f255e592c21c88fd0dee39249e6939320f60d4c1ec812f306a5d74bd1539391e623ec854835321021a8cae395bb292a5dfc957964b08724f34bf888fd0dee392443e89a5272621b41a983d9025e60d4bae95d31c354e4e477849d272614747dc84cb215a536c978871b2a5141ee47786a3209642dca9490ad0e465f8ab25c8f321021a8c85488fb2b8e56eca4a97f11c922694436835311ea592c47d88f321021a8cae395bb292a41ecbbf564b91fa23c49e692f311de0f6409798352eba574c70d54958a0e4202bf8d0812b7623cc47d95c70d465fc428394952efd5fc6add88fb11ea5fc4478577f91f25dfc26b87e92c955fc6bf895dd11dd56ee47d95bd11ea420447988fb2b7623e4b9387e909ae571c1a986a311e24b44a398507210151ce99394732c9657444778fab07b204bc7408e772eba5bdcc2b88faadef23f49e688b50dee60d4b7b875d1f3e1cbc8ec55c79d3e)) (q (ReplayFast.packedGroup 6 0x320c9ec8df32a9646fc793971ea37f23cc9c2956b11e23a7cbf888ff2946552c4779327190651a489a8c47186629ec9278b19271e471492e93d91be64984934908911f246fc69b88fb206e22cc3068d0519825d9c47788f3264e23e4bf888ff2ad623ec1a5849d1e4a183435186831e8a594484896291ff55d9e5cb972b2912322c966939d1a2d552ebf888ff11e655ac4788e9f270a22cc58c8a7b16024904477924f271e183447d96912a965524a2186bf09d65d9a9ecc8f3270a55acbf891bf11f64f64a958b1914f6493c478938f238a2d5473d552bad422e5ca9588ef11e64c9c47888fb069605047a2948f311e1fbca2d53d991e223bc479932719064e14ab58e9f2fe223fca5188fb116651a489a8c470c1a4f649349089286a4e7674f95490ff2426c9f598a8aa5723c474f88ff294623bc7228edd11920fb424e86a32a561a2c0a09651273a12ac97d90b922b217f42fb8fbb201e446c91753d9963229ec92788f1271e471492e925f16aa39eaa1acd1711de23cc9938c8328d25c7c47881111e4a50d447c97f11a6e0fb447d834b206e2c6453d8b012482493c9c78d0519824b346459489066e0a149ec97bf2aca538c8d38b5524fa2d7c9ed88ef264e23e4b14948ea7b72e5c72d8b2b165a60649ed818926a95d9ebb3902aa37f55ac28391bea5af3abc3a151bfaad65fc4479938511e23a7c8df88f911f60d2c47f88ef093a3c9430694a325ae41a4c61878f0e2e503475794d322b240c4bee87692c525a7c7f1911aa8b723ec47883ed1e4a0444a2d811111f20fb41a58285234e5efc9e183731bdd550e24e86a31a4e34a4c1e9543108e211498b8fb930923bc29c2d56b28d223bca2188f311e23a7c3fc97f111fe412caa48507093a3c9430688fb270a23c498d8f24a70b23f49e688af0dee3eeca43912d270a1bdca43884f11de510c47f904b1f763c34c3e88f90ff2552430686a30a721aec83582850fde1fb43f28f7d20be3dbc7eb8fbf0cf6627a9c2d2e51eca1c6c7b78fd71f7e4e142cc90bb0f1e47c4396988c9e4b5fc4ab588f311f6552479288f12e2b141c35f88ff0c1a3a7c97288b3311213ac8259715279a12a4b5c902b8d4623bc24e98c32fc63bb481c86532056193a792c8f32ad65524a3488fb2fe223fc4788e9f0ff23c94b0f88c9118e620cb5c871b11fa4f3445786f71ede5e8c7df94e71d9e3f5cc1a8767200a433c878911b108247a43d7908cac3f3c94a3488f111e655ac74f87f92fe223fc30688fb2c3e1c6c91988f130ae23ea919c8fd279a3c3437b97a31f7e539c76798350ece43c4919561f91e223ccab5946911f6620e09783d91d3e5c2c47e93cd0dee4c3ca434f25a8d244d46238c3316323c945478a7b280e23c4885942524c249a447994471d665674b338b6d28ba2dd4ab58e9f0ff25fc447f904b11ea5524283860d11f623bcc3e944311f2320cb8f98831192231cb0f871b2aee23d44788b19288e2db4a038a7b151e442ca2e8b7528d244d46238c331e4a5094930926911e63accace966711de61f4641971f2ad65fc447d8d052a9223e4c4188ff1192231cb0f871b093a3a7c3fc904b0a0e1a8c6609037262a23ec81b97f111fe55ac47994692a922c64a2388f114f62a3ca03910b1d662db4a2e8b75226a311c6198f25284a4984934959d2cce23bcc3e88f91906620c69b88c711925c7c24e8b011d3e1fe482588f50a0e1a8c6608f130d1619ec97a98c3172e58ecad5903929124efc823902b209e166464596eb237a49acb2d97c7298a4ad298ad3ad262a1c6c47f8d3711de127474f860d0d461a0c72b8b972b56522464592cd1a2e62a47df8e9d270a1cb4a335315aece4c549de557791fa4f3445786f71f763dbc7df94e71d9e3f5c3b3911b270a1e3c846561f9a6e23cc477987d190623e424e94692ad63a7c3fc97f111fe412c283860d0d46341447d8cc1213623f468a93cd0dee539ca439543225a4b347b28c8b0282587ca44509b9d3e1fe447792d52886127428386a307da0d2c7b295e925ca5f8c74e8e571dda3b7485b909aa5ab3a7c2e192f52e0e3b7437883ed279a4c32c41c8ef288612744788e9f0ff223fc82588f50a0e1834351988325aa55dc38d94f711ea23fc30686a30a0e23c496a988328863a7c82585c3201e5bd447e83ed231d53dea7b8e57277a23f4b7a8f6f0f1e4e147eb557791ea23fc30686a30a0e23c496a988311de510c24e8e9f0ff2412cabb88f11d3e23d447f85c3201e5bd447e83ed231d55deabb981529ee395c845977111de23c41a58fd91c563d14bf6577191fa1bdc90753bd91e2630cbf68e2aa41f60847b257ed9d3a5fb47eb561f972e56aaa0cd707283151a6a3497f12ad623cc47d88f12fd3141c47f860d0d7e4b94aac5469aad623cc35197f128d25fa4b0f50fb84d243ec90757e991fe23c474f97e9277a01743c197712f5e5352b0fc8f528d2587c47c826911f643ec907546984d25fc4ab588f311f651a447f889b0a0e183447892af1d3e45d487896aaa19723fc8258fbb2c6d60061f5834b300151a647d88f128d2432c68a88fd190630cc58c8f25151e29eca0388f12216509493088f3247e3acca1e908907e655ac47c95490a0e2db447a82692fe223fc30686a31a0a23ec66088ef160234dcc428b972b6e464461d944b2e0e5ee4a1892cd1916) (q (ReplayFast.packedGroup 6 0x471492e8f7f24d2422493688f31be65a84b8f936d1a0a49dc66094c516aa428c5af8f0eacaf5314b2b88faa79723bc47893b71632501c5478b03173229ec5aa9230aec723e484c8c9721f6320c5cc8a7b249e48fc5818f81238a501c547951728ba5754b50971f26da44d46238c3324ba3dfc934908924da23bc47893b716325d8ca448c8b27963c6464f8b552462596c9488f7311f6341468492e927c24834926972f249634dc886523f91ee48fc47c83372ad6629c0ca8193254255f291fd407151e23e484c8c97190643ec89a8c47173230cc53d924f314e2d549da8f7f24d2422492888f311e22c64885923f1cf65a84b8f936d2af22c049fb95ab2912322c64f8d37198260caabcc8f92132325c87d8c83173229ec9278b5524a22a3ca0388f1221639ecb50971f26da2d7c58c923f226a311c61993b51efe49a484493b71cb652246458c9f1a6e3304c1958a791f2426464b90fb19062e6453d924f11e22c649c791c51be65a84b8f936d226a311c6198b6b11e623d48a392351efe49a4844926d1a6e3304c53957929125cac5aa8b5ea1f743ec479901930fa23ba80cd01911f63dd409788f0a03343ec80c88f322c65c9cab5928711f609a4c0090cb11f940668b188f31d3e23c28b1d16311ee04dcab59019032e43ec479928711f60f649ca97112c6e23f28b1d56b11ee40640c9819522c604dc0cb88ff129e23cc87d84d70fd2420c47d83d92cd64caca5f921f2841420eab588f72032064c0ca916321f60ccc8418285297e0c4c12196c4a03323dc80c959111f54066479956b250e406447e88f711ea23fc45894c111f5406647b939511f542a6479849d0d6242a480c516991fa345c81b9168a1f743ec47c88fb06a655ac47894132f1e4e9c0ce9490a74f23cc47893a711ee55ac943850711f6556497286bf11e94e9e87d956b033e068447c93a711f54c9e64b909926d95e7e47b85072f3d43ee47888fb11f255acaac8df921f623e447f88fb264e23dc792955711de23cc28386a304d223c41f997072e1a345447e8d372ad64a1ca0c88c9163229ec5809241172e30cc927938f238a49747bf8cc11a0a320c54794072a925fa4bdc8eb316da50c4a1e9191211230eca2592cd19164444c628b552b095c36ab5850711e64a1cb86555791f623c413495569e4b4c9c47888f711f623ccbf488f4a64f23c4c4288fa9f0b29ec54794071f09561658c88f1280e5612c43d3b7310d5d2e94990992e9555aeab5850711e24c9c09788fb07b223ccab58e9f1e4a51a4bf888ff270a23f49e688af231623e4a128f3d066e0a14ad1954a9bfb23fc457849d25e61e3c38b8dfd211a386c7df8ef1112a213c3f8907523a215f4485500b91fe528c6eb8e4325e55096bf8956b11e623c474f88ff270a23f4457918b190651a489a8c47186629ec9278b19271e471492e942524c249a48448b6d11ea23e437b93cd1a2a4c9c9db8f250d46341447d8cc1201623244638d372b925fc447f956b201634dc46388c911e623c474f938511fa22bc8c58c8328d244d46238c3314f6493c58c938f238a4974a12926124d2422479288f5042a2db447c86f7279a345499393b70c1a1a8c68288fb1982030ca858b5516be2dd4a078291296a5c7472c95d1307a4bfc58192412ea25a24b8f92cd19165224b7c94870ad6213c863540f825e503c84055c9972e5a84b8f95c9017e0a44b8e8b551cb22d7cae88b751dfa55ac35197f1093a550c9668c8b291214743f787e5244e56047be8ecf218d3bf6c1e8b03259a490477e55c99e7a04bcae480c11ff2457aae4d40f025e0f64ae493b0a5ff57444788215025e23ec1ec849d02a2055428e87ef25fe489ca8698211f7e5bcc7279681220e39ac3b295ed24b24aacb07540f86ae503c79f500bafe255ac47988f11d3e23fc9c288fd115e462c6419469226a311c6198a7b249e2c649c791c524ba50949309269211223e49e68d15264e4edc79286a31a0a23ec660900b16064904ba8971f27ca23d4bf8956b11e623c474f88ff270a23f4457918b11f21bdc9e69327025e23ec1ec8f250d46030c77a94d921e23eec727975d2102124c98682912a6d5366bf8956b11e623c474f9385279a23ec47f860d264e23f447a88af231623e4792812f01861bdc35194d92a5a56e4a078f6522ea0d5c95084932e3a3964b14851ca2eb23c4993812f2fe255ac47994691d3e4e149e688fb11fe183447e88f5115e462c47c8f2501861bdca6c952d2b72503c7b2871b22ea226435198051dee4a84b8e8e592ba21edc7678f0d1e754f969f29489191634dcb2a8d271a520ee477d55b98dee04bc1ec8e4f2eba1edc9864ef591fe22bc77a500b91ea23c409783d91d3e23fc306900b11e223fc79e88f5042a3a7c457812f018656e4a8593d102a2055c77a903d10062004856503d91e223d410a88ff1d3e22bc306903d2a5a4c44c298ef729b655a478f809328c63e9c8608e2930a9402e8058fcb300a43c47dd8f9b2b924d9a77ac8ff1dea45fc8789080a70b23c499396b911f54c9eab585072fe223fcab5946911de4c9c47e88f3270a39144788e9f279a22cca518edd2a971bdc35193eb27b342dca945787ad225524bc35327a64e141cab5547fa4c623e484c947ea64f4e144778a7b249e23c458c938f238a23ccab58e9f28d25fc447f94a3264e) (ReplayFast.packedGroup 6 0x23ea8fec8ef093a1ac48fe86f70b3e22d447792a1316e402482391ef265e38da8fed8b711f9593e47891ff0ff223dcab5920311e643ec0cb8b9914f6493c5aa92512a5e5a8489a8c4718664ed47bf926923fe23ec1a9964f23fa067c0d0978d25422c047c098712f9e0504a0e92cf1d1e4c847dc88ef0dee1ac499c875924221fa426b97730dca588c778521186a623e420c828f2422496c16b97e530395f3e69b8c3319825f3a8fed2032ad643ecb278fb911f60d4c8ff88f7032e23d40cf81a111e64a8472487f923fa1bdc4788141264262d499c51fdaad623dc90188fb033e0684950835311fa4d0c478564fa3fe23dcab5920311e6065c47a86552c9e55ac47b92030342067c95091fd23fe23cc0cb985b250e23d447786b10caa13449e492ab093a23ec1a988f9051e484492d82d72fca56846e351fd91e6616c47788f72ad6480c94384d1032e23d432a86b123fa165c9e491ff09c6392c47d819f034243ec20388b310e623c49508e49028240343fc88fd0dee1ef47388e8321b642a2c2dd20311f623dcab5819f03425e32c5ac719209623c477698b530b64072c43c8f11632621a8ffc8f72ad6480c0cf81a123fe401c69b8c3321f6311c5cc88f32ad623dc901819714f6493c5aa92512a5e5a84ace8b011f0261c461d9489253a44d49da8f7f24d2599ca5388ef192e23d48a38b6b033e06847c2987d11e248dc47c8c83028262dcb2d909919163454ba392932522330478c94af252a5ac4685954124fe346c78b5007a40655ac47b819f03425e3447d4e898fd23a24803520391e6480c6e7987d11dd373e9018dcf11ee23ccab592872d82480c47f8dcf11e655ac943955b11e643ec825949b11f55b0647a894f0326065447888f702564a84b60963711fa38ac7319279029e37626e7c8f32406373c47888f72ad651740ca8193129e23cc90184d70fd223ec7e980c31e7a38e4b0495689fa723c447d98571a2a341469b8fd3276e23dc09590fb226a311c5cc8c3314f6493c58c938f238a49747bf92692ad651745aa8e7b2d425674b338b5f032a064c4a78c9711e6480c26b87e9288e61f472d92a127964e4479e8c3b2912529cb2d9157297e4a74ba3921f1b9249dc9ba8fff093243f26e7d87d11dd3f4e47888f7025655aca2e8195129e23f47e996a51c560fb46e793a5029e031c6ec545d91e6480ca2e8d0511f6525c47b88f1028243ec89a8c47173230cc53d924f16324e3c8e2925d1efe49a46f996a12b3a599c47f88f32406135c3f4956b250e0f646608d3730ae5ba468a80c3041e38e45aa946b16be514cb9591292e123ffaa2ed87d11dd525e47a88f111fe23cc901889b09ae1fa447b956b250e23f4a4b88f111fa615c47d549791de23ec1a59651292e4f4c7a29552a40755ac47b92030326065495088f928ba0cdcabe52039a6e320c87d9135188e2e646198a7b249e480c5808f81238a49747bf9269211223e4a6888fd11de2d5473d96a12e3e57e45af8b192482345447988f516d65cac8a39489191649acbb18e4d1ca24efc84b96891a0a48dc93b965b2e964dd2bb1d20329a223f4477945d11e223e447988f70d625d8c7e8871b066e55f2a68d45d11ee55ac47894d121f6480ca2e88f111ee050410797631fbe1bdc47988ef0d62127447f956b250e23d447d834b2ca23d148ac8fd10b32194c6e890e70be617bc2f8911b209a1fdc42897bc9fa323cc47b8141041e23fc45790fb2ad64a1c7e8903f0a8a42da7efd45d11ee55ac47894d1190643ec89a8c47173230cc53d924f24062c047c091c524ba3dfc934908911f22d5473d96a12e3e2d7c68b8d3711e65caca448c8b11f6341481b8cc1259953460c981952ec24a84a68520391ee55ac90181950326517447c92a1066e55f2901c8fb11ee34dc6828c8321f644d46238b9918662dac53d924f11e623d48a392351efe49a4844976328ba23e44788b19041e5ae49c78b5511fa34548e28df316be5a84b95971f2912322c9018fdf1c9a52a466092cc9fbf23e4bb1945d190643ec89a8c47173230cc5b58a7b249e23cc47a9147246a3dfc934908911f6341469b88f7026e23c410796b911fa345458c938f238a37ccb50971f16aa2d7cb9594891916480c1ec88ff2ad64a1c7dc88f520963f4438d8edd2eba4c3c2d08fde9fa31fe437b95292a3e154c7e8520391fe23d445988f32ad64a1c72584e30caa480c78f946521fa3304966546591e205eca32545d91e65d8ca038a8f190623e45cc88f721f644d4623956b186629ec927945d032606545aa92a124a24ed47bf9269211248f447b956b28ba064c0ca92a1129e5d8c3fc88ff026e23ec1ec8f65274259ac731912d21e2455ca5f88fd1e9a3fb437b8f1f2d2e505c0a691b8a47b23bc5808f812a2e48f49fb8e7b21e656acb8f94892bf2322c93588fb1a0a34dc84388fb11ee0d2c9a188f0a10f23f468a86f711e22c640a08f65225a521c2538cc1210e4b3494990fd2cb66064918545d9a6e43ec6418b9914f6493c547940711ea23c488591c51be65a84b8f88f911e62c64a23945d2e565224645926b226a311c6198b6b228e48d47bf9269211257e484c8cc12cae4a4cb2d923716aa5612bb1c8f911ee55acbb18337247e064c0ca92a12af948fe69b88f92132325c64190fb226a311c5cc8c3314f6493c91f8b031f02)))) (q (q (ReplayFast.packedGroup 6 0x414a84ed64f11e6427447d920311f25c9c3f4954911fe23c4c6886a32ad64c241a98e1b2a9223fc47d956b31a20674478812f309d386e477849d259e41747478e1b2fc6554c7cf8e5ea13b552447f82892ad663444a8909d11f5552690188f111e655249e698830e364f62c41d20311e623c4aa493cd11f6620c47790fb2c9e402c37b88f324061a8c28387f9209642dc786948727b2510c96a884f0e2e3b747dd907b2fc63f3cbef906b10961c7c40798a1273d620e87d9203310623caaa4c8fb11e25524b85964f240643ec479956b250e412c84d53d9a1f6593c80586f711e6480c351850727b15526805964f240623ccaa487f93151402e478956b31a2402c901964f1d264c2447988fb11fa0d8435183ed22565ae49b9977f0a1639a2749c8f120160a2447e98d12ad62544749956b31a2402c47e8289033a10049f396a52ff93a4e74988faaf3b127447992030d4655ac94387e909ae226ca84979d2d965d7cae5500bac9e480c47f88fd11e61a8c478900b11f25dfc3c188fb0a1655ccb5c86e330f223ba805d00b11fa23c4b27920311fe23cc47d834b1dda412c70d4eedaad623cc901964f11fe402c47786a3250e3bb4b288c8309ae51acc37979d2a125d7c7445651a1f644d46238a7b249e23c458c938f238a4974619956b2406593cc6888fd201623ec4779651172e3dfc934834b07da57a4138826f16aa39ecb50959d2cce2d7cc6191cf1bc6377c6fc8f97206e341458092410222330469b8d172e3e4b3464594891cb64df4c0c9817035a06e4a998e15058a3bbc28390a89ddb23fc80588ef240623ccbf1849d2c9e23cc90186a321f65524283904b288642dc77686f12d3240e2805c8f111fa5ae447d58d1b1a2402cb2788f31c9223ec87d920311f255ac4788fef30fa23ba70dc71b1dba4b3c74797e29fdf1bdc1a984d711ea1a8c943985707b204bcc1a93cd2eba3fbc70d87f10ed61d943b4966330c9634647e88f31c9223ec47c88f130ae61f44775879a5ea39a2724d20311e623c472493cd201623ec1a9828911ea593c351987911de1274c68871b0e2e1c649678e8f2fc63bb4a1c84cb31123df428e58d1b1a223d4b2788b5240623cc9f588f131a2392490188f3279a43ecb2786f71c3a3ee4a944f7d8fde3df2b77d7cb283a5bbcc464e1d91e65524901587991e2634447d920311e6402c1a9964f21f60f6409798352eba61e2724ce491c3a23eac68ce4911fa387447d4e4991e2402c47a964f11e6480c35190fb2ad64a1c20288b31c921bdc28398d111f6528c9e692f311de0f64727812f306a5e34bae930d1c365a7c3f8876930ca1ae488d95d30b3e3a9c8f74e49ac9e480c87d956b201623cc47a88f111fa23ec7248507294710143519287294641a40ee81a1033e62da834d85711de41a497a887d10da45ac72b90ad0b2e3f3c31d90e6a01723d4b2788f324061a8cab5928711fe402c47c87e909ae556cb939511113650ac74598caa017480c28390fb226a311c61988f311ea451c53d924f16d648d44788b19271e47146f9926124d2402c581924111de4edcb488f272b3a599c7228b972e56522461d92632bf2593c90188ff198222cc351918b1a6e320c645926b11f6615c68a8d05240e349c69483b91df53916901850711ea43ec47988f1201623bc5b58b1914f62c0c920924f271e4edcb488b75228e3914a4496f916aa621a722d20311e643ec4788e4511ea23fcb278d371a0a3454ab581d52016077447788fb07b24b0c53d924f16324e3c8e28df3160649049db96911e4e22cc8c58c832e3e44d46238c33228e2dac91a926124d25674b3386a319163bea722d00b11e223bcc2b88faa017480c28390fb226a311c61988f311ea451c53d924f16d648d44788b19271e47146f9926124d2402c5cb96a12b3a599c90188ff2c9e391468288fb1602490466088b323165a7c69b8c832e3e57e4a599531118e5e1cb959489191649aca6298732c9e480c87d88ff198229ec92788f116324e3c8e28df320162e5cb5088f311ea22cc8c58c832e3e55ac9438e4516024904b4f88fb1a0a44d46238c33228e2dac91a926124d25674b3394a31a6e54c446397872e5652246459037259a4e7468b5873b0e634549e6954325995e1e47a964f240623ccab592872d225e1c5958b2d2fee412435f86572ead54c647f953111e9402e90188f511fe593c479956b250e23c472288fb093a22cc351900b0a16143434486810d1a4cec6eb88fd2ca20d2cbf18e9d1e8a50e4a938fb925ad402e478964f11ea23fc459920321f623ccab59287201623cc47a88f12406593c47f88b32ad64a1c72288fb0d4659441a58f451c861a2c341907f267658a4b8a4e43a1f623c4ab5928711e6480cb2788f511fe391447d834b1e8a594489a8c471866451c53d924f16d648d458c938f238a37cc93092691166462c6419089294634145809241093a33048348e43281a3abc6eb97dd206234dc3b297871e4e2dd45aa971f22d2322ca4496f92c525612805c8fd279a4bcc80588010d06232446396b7267637f2722d2030a0e43ec47988f511e223ecb27920311fe22cca51985711fa4f347228edd2a9537f6c328dfcac9f480c4798e9f11e15e360d0819f2f19480e479956b11ee480c0cb88f52c9e47fc0cf81a111e205048fe956b11ee480c0cf81a12f1a) (q (ReplayFast.packedGroup 6 0x3304a628f192cf6327ca578d05275d53e6a7c8fecb0f74784aa380bd2266311ca788c33307e2e64a6b8a8f258a0c8480b871b1e5a2d54928952f2d42567489a88f5228e2dac88788ff2d8622c43fe8b19254e4d24ac093c11ea64c9c64b9099246a3dfc93496671982531478c8335050a5ab4302814130f6320c44d97b11a0a4fc4794909f1fda23bc0f893d3206662a499b587ba132325cb3d8c9f295e34149d753379a2a56caaa3c0bd2a8e0a1499b814111f623d488788ff2d8622c437b87f9064213ac142830d0e363dbc160987b04e209bc3029045207601f472c8eeb11322254437886b1dee45e4afe84a910a23f5c7df9599267539663fc8f6f0dee443c47f86051cb201f48ab8eeb1dee403cafe84a9306a3f5cba288eea08b1fe419086f7050a0c3438d8f6f04e209bc88788ff0c0a60fc160903b1cb201f48ab8eeb27e23ca435e86c7208a3fb46fa94e92a3e1d943b38769223653f2aa3d88511f5535e19094d6ad635ac4aa38d15206e53b293dd36d24f55b66b0394b32cf65b64ad955a7ab4e23ec47897ffaad64b8cbff8357297e58b2c44d7a5279a6222ad3c8f311e2569cbd288f911fe1e0c44d8dbf115e0504ab58261255258dc758908d250e23d49b180c7018a23ecb82956aab4f23c4ab595a711f556cead9948524e149ee93d9248a75f551c9d757a591e65e9447b8e9f11e1492692494c524de5cbabd2c8f12f4a55ac1308285063a3d24a6788fb07ae5ffcad854eda9da49c6938924d2fe54ebe9d798091a2a40dc47d57a5af4a23bc479987d11f149fea62967d275d5ac6b58927f2492551481657a591e65e94ab5926d11f223ecb1680c7018a455caa757a591ee3a7c4785809a9da6022936d26d11fe5e94acf88f30c0a36fc458889b1e9623dc74f88f09e9755ac13083df11fe04dc7a58db12305567e47a97a511e655ac47d88f11d3e567caf597ff274a23dabd2c8f32f4a23dc74f88f0af4b49b447f88f32f4a18146df88b111e255acac693b71d3e04dc44d83df04c2570cbcc93f51b625eec1f88d152306330414c878911f65ffc1ab94c7297e3204b099649061a0c6419190332d4e493ca8490db2715493e64b8a7b249e2d549da9251151e501c8858e7b11e63a7c5cc96a124be5e449368b032a2e4fdcb39950526da531493a927b24925cbc92592711a0a56cabd2c8f111ea082c4798e9f026e49b447f889b09ae55ac1ef82612b865e6447d97ff06ae52fcbd296491c724d8c0218db31ffe4a1c0b48f371fed4e2e47984d727154ebeb58927f24925cbcaa2d24b2a8a34149d754c7aad609847a4962d018e531a937d26f2495531ea63956ab01349249389808a98f455ca635831aad60f7c097930ea4df56cc93857eb892e5faaa80d2a72a0149b693688f11d3e23ca936d56b11ee23c40a0826111f60d4ca6357eb8ace1492c3dc78330f64dda725ce4b2fd5533e13194ceac0f4264b0352a791e24b1495355459a625512926cd2f249949c66979544a49334dc9245089a11249c2b33d66724d9581eb03926e9b6343c41e14db39b6636c292fd25f306136fe47e956b11e223ec1a592e29e9303147a4510ba21623c26e1cdc31b7e23f40848ef8aad755ac47992032c9e634484e974322564dcc47888fb06a637b498488f9259e1fa474783d92aba23bcbf186e32d914dce457930911f6101437b86a311e24dcc9678e8f07b223bc24e85991d3a3c4cb77512bb1a223c4895956b31a25d0c84e88fd26e623ca895d12b11f54dce20288f10336067498483ed26e6628c47d537391de16649b988faae8723fcb279743115e480c479956b250e4f5c90188f311e25ae49e68d152ad643ecb2798d1213a5d0c69b8a7b249e2c649c791c524ba23ec7268e51212e1bdc6609551226a311c6198f3d11de2c0424e93bf24825a4468295d524c249a4b8a88ff2c9e23cc90186a32ad64a1cb93963720ba3eeab8acc8321125c545aa96ed2b065c7c9668c8b2912396c5cb81dd03260654950920f2af94f5e47c963727ae462c40194389e7b480c47988f12d723454ab5928721f6593cc68909d2e8634dc53d924f16324e3c8e2925d11fe23ec7268e51212e44d46238c3307b204bc79e91ad04e24e945cb8b551efe2d7c73d92692d425674682934d11fe593c457909d2aa223cc901958116ea4fac5b6534dacce30eca44934d28fd46b698791ad07855ae6ab588f321f6480cb2798d1213a5d0c69b8a7b249e23c458c938f238a497447f88af11f6393472890971982554489a8c4718660d2c1f696b911de2c042cc93bf248234149b996910e3609c413795d5274a49845cb8b552f3a49a4b508e5b11f2320c844971f291257e464594b324d65314a4292492e5e492c8868d2f304e3424c22965b246e5a249f58b6cae87480c47f909d11e655ac943974311f623f4478920311fe427447986a32ad64a1cc2b88ef0b3252a49918c82a95343ec47988fd11e20fb41a5909d30ae23bc2cc937304de44d46238c3314f6493c58c938f238a49749df8b0124825a44aea926124d255acc688d051ca23934a548d371a2e330484497152ec24e945cb8b552d42396c829574391f2226cba1537387964dccb675715a1f644d46238c3314f6493c4788b19271e471492e92412d2257549309269211242747288e4d2952480c66088f3151e5c54a0394bd1ee2) (ReplayFast.packedGroup 5 0x23f40a088fb314a60fc05e9611198262146828b55221e23fc302954711f2226c9e993790e365d7480b95871eca4e84a0e83d507e22c04b539033304a03746ec5379998223ecc429135188e02f46829547190260fc5cc937916024e5ca7f8a8f16324b1495395011c8239ec93496a12e3e5b0a9bcccc1017a443c47f86052a8e23e444d8141307e425caa68dd9292606549bc92a1202e5f2c95195529c9f23bc581914303e653fc84f8e4f306a50ec79481672a7a58fc970919f1a4e60966239135186660fc5cc9441276a3dfc93492511a2a23f4aa38c81221e54bcb50971f304a52ccad994c526da325c37b944526ed425e47d9885188e44d4619983f173251049da8f7f24d2494405e8d052a8e3204a9796a12e3e5b0e68a88fd2a8e320447c910f11fe5b0c7dc90970dee5a649bb5097992e4224a59909709363dbc9a287fb0fea21244258f431dd24314b10927aa12f345447e9097214a49ea81bc14111f662946609885017a34145aa910f11fe1814aa388f911363204c1f8b99206e615cbd593431e8a23bc58083d5273609bc13893d32882610492893b52a5e5a8492f971f1b86551cc1f934304de09c4c20910f11f23d1405e88ff1162226c30293d32d863ee49bf98a92c061fbcc45881d20c9370e68b8dc328de6094a5995b3298a4db49bb8c96a8df32ac656946f2c4a0bec9bc934ea6ef443c47f86052a8e23e444d8141307e22cc3c187f909d64ddc329937929f1551e47d9885188e551c47e985f186660fc5cc94d7151e4b14c2b8b011eee47140a083ed1eca09bc13898411be65a84ace88f5228e4fec92f8b6b226a1c6c477988f206e341488788ff017a4a7c6608d1716aa4d24ac093c11ea6581cb6c94b3190656cc44d93d32736531499388b309d61fe43c1937727064de4a5d534fa69e3fb2aa3c141307e551c19080bd2a9a524c0ca92a1202d551e47d9547017a44cc62394f1186660fc5cc94d7151e4b145aa92512a5e5a84ace913511ea451c5b5910f11fe2c6495393492b024f047a99327192e426491a8f7f24d2599c66094c51e3261ec8f0889b10d6320c682967ca3c361ec8f09547017a44cc62394f1186660fc5cc94d7151e4b1419090170e363cb49c08b5524a254bcb50959d226a23d48a38b6b221e23fcb618b19254e4d24ac093c11ea64c9c64b9099246a3dfc93496671982531478c8335050a5ab430281412cf6320c3cb937f11de615cb098d1520663414ad9567dacfa5ac2b3dd547017a44cc62394f1186660fc5cc94d7151e4b145aa92512a5e5a84ace913511ea451c5b5910f16324a9c9a4958127823d4c9938c97213248d47bf92692cce))) (q (ReplayFast.packedGroup 4 0x43c447c956b046e5f5447f8dbf2f4a22bcc5682c1238d4b3e96788f0b06323bc478956b11f60f7cbd294f30ff25f5447f82611b7e1bdc9e6812f306239448d64fd591f255ac1308fd49f7355ac1308fd4a35b46b47dc8758afab23c4ab582612faa23ea728d7a50ff25e947288e4aa9e755aca79956b11f2524cc1b88f0a927569c47b588591e2621447a983f028202f4a49954d032a4a841058fed01ba405ac42d885017a4f7ac42c8fb1982621489a8c47186634145aa910f11fe18148a39547190223e40a0983f173240dc878834b2ab6345464b9143017a23ec88788ff206e1814aa388f911360d2c47e88b12f620a64b5690f12ab6325c1ab8975307e05046608b5527a65844aa68dd9032a4a8406e9016ac233454c1f8141017a584447d9885226a311c6198d05228e551c6408b99221e2dac92b8f7f24d2425c5809397213e2a3c10892c524a254bcb50971f211252ccb6180bd1a0a23ec38d950d1cca0c9cb53903324f5425ec1f8141017a584447d98851a0a425c38d950d233a3d949878327066a0f94b5390333049450e4778b03228607cc9cb94ff288250ec5478b6b24a24ed4b1f8f771db24d24b50925f2b025c7cbc893c126da52cc93f503791f63304c4280bd1a0a2d5488788ff0c0a551c47c8141307e40dc47e8e4f206e) (q (ReplayFast.packedGroup 3 0x5f54c42983f11ed5f56bea85072b4e23dabead7d52b4e23dabead7d511fe3f54bd28dbf2ad623ec3c188af0c1a226cbd892e311e13f567ea88fb11e25974ab54fd59faa23d4c448fb911f16226c4488f09fab3f54c18956b11f60f5c13092cf11f60d5447c956b07ae5e94a7987f92faa23fc1308dbf0dee23c49e698891ca23e5414891cf261e46b27cac8f92f4a55ac18e826106263e5416092ea9f2b55ac47c831d04c20c4c7ca97d511fe18346df97a52ffe5e7c46387f929ce0d541eb849d20963c3445786a32fd657442b590f110d61e3c97a93ad2b9655ac13097a51b7e1bdc80198b32bda473c16b8de0a1e3) (ReplayFast.packedGroup 0 0x8f311e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000004000a000000004000800088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000004000a000000004000800088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000004000a000000004000800088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 107, 122, 157, 159, 174, 205, 207, 218, 228, 234] 0x4100400a00000004000a000000004000800088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
