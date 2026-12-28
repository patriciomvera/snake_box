import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2984b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121892)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac678cb)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1742d84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x16626c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12781e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe9dcc252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b724c)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c63897)) (.fork (leaf 0xd619c31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac5d8ab)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x120810)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6584f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc35867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xced96242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xca18c22825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c2a853)) (.fork (leaf 0x1422644b889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf7de825a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e234467851)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xde1a433827) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12b8a6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xc21742d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10218428821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023f44087d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6b056)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12581a)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcad8e240)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19e27c4780f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xea19431825) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe17c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdcdb224a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11d88a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2644a893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc658523e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742d855) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c440871)) (.fork (leaf 0x1722844c889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xea1cc32855) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdfdb824c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc9d8c240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122814)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439855) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12689c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c2344668c9)) (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee19c31847) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf0dda256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe619431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe35bf37c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744680d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742d855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x16625449883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1181e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c32863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21d432855) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf4de2258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1a233c668cb)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcd593242)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xea19431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11d80a)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12d82a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c1b827)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de33c5788f)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea5cd252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842f821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdf5b736c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6604c)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e234466851)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c23827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf25dd256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x101147) (leaf 0x120890)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x19e2444788b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcf597242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac728e3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x129822)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x10115f) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a433849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe619431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xff5f725e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x123816)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139842))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1d61b43584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdb5af24a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f4768dd)) (.fork (leaf 0x2022043c841) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c678c7)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1025fd260)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x420740c815)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xce595242)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x13225c4a889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xd219c32829) (leaf 0x13c848))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbf57723a)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021c437869) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1bc34867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12b826)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc6d8623e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc21742d84d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1a228448889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102139) (leaf 0x2023e440879)) (.fork (leaf 0x1b22844c889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c8a8)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe619c31823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xca58d240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1308b0)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3382f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xda1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe95cb252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x10c15f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdedb624c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x1ba1742a84d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xce18c23827) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe61ac33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xffdf825e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66891)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625c49883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469853)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431845) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206c40e89e689b71a4c5358690896726844d189e689631e9c40544ab893e28f4250449593b6075424a449793aa203453e880a85a70b4c4eb44958aae151a249c85305bd120e4ab84818f7624da1b5c9d506d628fc1b3436b86d6275223ec3030b11025e04b89d088f70a9c13b44718a86276a22cc41513c9115e4ea82ed08361e94409408d811a18f44eb409b8936128c04d84c505c111564e781390a2a069a229c139096911464ed872f086b264c4bb442f8502076c139442d839e09da215c42b0f1906ae0d589ce88571d0c212c7410835108e4c9899707a110864e58089050202fa20dc81f10320bb220bc6971395104e2bc853e87f7235c47189e687e721fc1f943f7874e0ea416e42d385a621741f9c88305d90f8e34d89ca87b718f431c89cb01860f3e07680ef05c10f0e4cf89930a8d0f0641c883d05bd0ed64e8822b1446089a1d2c09513a10e8e40889d485a7275c42c82d310b90e661cf839b05b90e5e03f80ba872b392472c43338666329a1c9c33319490e461998ca2871f0ccc650430b86162f021c6c30b177d0e2e1858bbc86f30c2c5dd437786162ee2187c30f17650dd61878bb086e70c3c5d74371861e2eb21b4c30f17550c4e1898b9686af0c4c5ca435186262e4a1a6c31317210d161898b8e8687002c5c3432f865e2cd21a0c32f16650cfe1978b30867b0cbc59741fb83f62c5218dc31b16090cee18d8b02863b0c7457b4311863a2bd2186cae7061a0c4456c4339861a2b52178c9c705e1015e4e38056866f19d44d9876a866b038c4e643339936000464e41a7834e273a198c905120e0b7a190c9ad12650c665868b0f011f18ec04789d6862f19144ec431397160be45c6430f974e2ea409dc13b13a1057e5e1815f17890c2e5da82fd176d0c1e5bb8b75169628545a6400b9672002c18a832f16e20c1c5928b35168a002c19781fb16e20c1c5b98b5916b62d2c5a68b4116660cc4591430796c62d8458d8a131639002e1998335065e2cdc18a8b2906422c6418d8b0b06320c2c1878313062e0c1c0058e571caa2a6a005c00b15510c1e1838ab6862f0c5c560431386262b3a187c30f15bd0c2e1858aee86330c6457e433596722d22199c32f062a07ec5ae8b5f16962d3459c8b45166a2c9c198cb15161a2834587430d861a2b0c17a8ac4861b0c34563432f96560bec596431583f60c8458b41fb865e0cc418a8311061a2ba45758ae315ae2b645698ac703f62b12198c31d15f10cbe18d8b0686430c8418e831915f50c8618d8b08863b2bc40018af286372bfc17b8b0086330c2c18a8aec86170c3c1858adc861f0c4c1878acc86270c5c1898abe862f0c5c18c8e551ca62a6218cc00b154d0c5e1838ab4862b0c2c1888ada86170c3c1858aca861f0c4c1878abc86270c4c18a8e531ca22a5a18ac00b15490c4e1838ab286230c2c1868ac886170c3c1858aba861f0c3c1888e511c9e2a52188c00b15450c3e1838ab0861b0c2c55c830d061e39347258a90861f002c54f430d860e2ab2185c30b061a393c7268a92861b002c550430b955e0c1e4e38aaa8017270c54e40098012296c00543058012296400543038012295c00543018012295400542ff801229340054007801228dc0054005800a27dc00342fd800a27d400342fb800a27cc0034003800a27c40034001800227bc00142f9800227b400142f7800227ac00142f5800227a400142ed939227144f142e1938e270c4f042df938a27244ef42dd9386271c4ee42d9937e002a16bc95b00150b4e3d9800685a31ec400342cd8f5e001a164c79300050b1e3c78002858b1e2400542c38dda001a160c6e9000d0afe372800685771b4400142b98d9e000a15bc657000d0ad632a80068567194c00342af8ca2001a14dc64f000d0a3e32680068517192c00342838c92001a13ac647000d099e30f800284c71874001424b8c32001a123c617000d090e30a8006847b1834003423b8c16001a0ffc5df000507f62ee800283f7175c00141f9800e175400241e9800e174c00241e1800e174400241df800e173c00241a5800e173400241a3800e172c00241a180061724000419f8006171c000419b8006171400041938006170c0004185800617040004181800616fc000417f801216f40054175801216ec0054149801216e40054147801216dc00541458b5e00220a1c5ad001105062d48008827f161c004413d8b02002208ac45700110436229800881d70c1c00240db860a001206cc30300090356180800481a70bfc00240c985fa001205cc2fb000902d617c8004815f0bdc00240ab85ea0012054c2c10001029e15f8000814b0ae400440a3856a0022050c2b30011027e0a38004813b0514002409b8286001204cc141000901d609f800480e704f4002407181560012037c0a9000901b6053800480d70294002406981460012033c0a10009019604f800480c7027400240618136001202fc0990009017603a800080b701b4002403f80d6001201ec069000900e60338004806f0194002403580c60012018c061000900be02f8004804f0174002402580b60012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x272a05dc0bb139502f605e89ca818303044e5402985ea00a20d6c1ad139d0c2600283088fcf0bf40a547e5860214b20d4c1a9139d1b5e17c86d6844b08944e84227844e2742111c22313a10af600382bc845308a44e8436586ca27523f1c7fd13a51f863ff89d28fb70c144de436d86da27521b1c36313a91f6643b89d88fab25e44ed47d392fa276a3e5c00913811ed64ba89da8f6725fc4ed46af92f6276a355c97713b5038607089cc81bf037c4e645418a82276a354c6ab1399188e17b86228d4f1abc4e646a58d4a27322dac6a71399133635489cc86a300242da433f899613344f2431d86a20cfc5bf8b8116ee2dd418387b3067e2dfc1838b7516ee2e0435d8b6316ce2d4459c831c8f67272c07a8b6116ce2d4459c831c867f0cfc3d987b5067e2ce418e8b5316760cf4348831906760c44350833915a227f456947b5867e2d345a88b3906391ece5a58b5116720c723d8c1cf0f5f0a8413c47ad9ac217246b147ab885222dc2054793939e04b40da81b088d311a416e4595801216542da40e581ca27322f1c2f50f7a17fc2f14791939603cc05e478f912a226c4f3478b927629fc49946a18d422b92283c5071c391e262838e1a867f0cfc5b6431986322c42348c691163d1d664eb87a1119a21623abc80113a51d566fb85231bf11d361038a1d04151d2628e850d13c91d164eb842913a61d0e3d088608d0f0bdc1cf86868e8335844428d628e5302544ec88e513991c7e39281cb05da1c3e00282e08def32041528c7e8ddb31546188c388dd7343c4108d108dd3276c491892712ed1b9e09c84bc8dcb0fdc2a446e393a208a411084bd00c6183a302c0510c0a273236ec59d04f106be0d789ce8dab26344c389e68c5f18b4317862913ae272c20f80ba8da7255c02989328da3220443e89e68d9f20ec41f84138826276a366c97b0d9720ec4eb46c793a208bc1144411882a10dc20842a5854a2742356c28504dd07c60f881ef05b90d0e0ae826e862b0f8444289d686271bf437f82de861f0bd42f1430b8df21bc416f41fb9a1e0e24688400b8d5a1b1c185830f06362e94189800b167207ec5a08343060e2d52005c343060e0c545ac8b6f00162e22363c15f179d1ab65e88bde86af057c5e6431b86ae1ab419f8b6f06360c545ad46ad970a0cfc5b58b6116c62e0c5bb8a1716e90cfe18d8b5716720c761868b3c86370c340fd8b42861b0cfc35686c706360c74350830c8d8f0c6458946ad8d222c82350c6ad0d422734570860515c51ab64ea86ad0d422734571860315c11ab64e78ae300aa2b82350cae100a22b8a34fcc8d000e323a34eccc7000a332234dccd513a61a6c66a832719ad1a6e4ea87bf19ad1a6634c89cd1b22110c6c946999b2215d46c945599bda17646f745078a0e38642ac8e168a0f141c4ed43419c720c1471d432f9c820024721431583f62d1c1978691062a2c920fdc3410d320c640fd46998d222c8a18ccb0d0632272c0458b0e8d2f276434b8cbb05de32e234bc9d519721ea465d42218442274234ac12f036a06ba348cb1b012e2c72347cb7516ee1b2436282ec8d0f020403b46859192230c4f3468392762a0449a4681908a18ac311467d8276025c11046578f76251c49c46559042274a329c9cf0e220afc12582ec856f275c3278a8710bd0a3e4e6828f056e1a9a328c64b0e8613aa327c85713ad19360e689e4857f273c2ea82bf0e21192e3a28749083519264ed8975150e25f2115c22b13a1191e49a8a6f127915162a289da8c8b01141b5463d91fa23fc16f463b8f76274a319c04b06c518c64e686a90506188635a82ec8c3f10fc205461d83a2074c16e461b8d32272a30cca0f0411185e1188121041518560e9807680a71f2c3e882de80a3014c02889ce8c2713c4233849a8c23118424e860f898a131c170460d8aea2732305c82f106a0bb2304c9d70f4222dc420898f0c0d0a0e4e686a905061a92303c85913ad01ce110822700e617ce11982e08bcb022405d45e19132227417645df8e3e279a2eec9470f8224d22edc205141208222ecc94b13a5175e09184aa8bab1c3c4e745d3898e048c25045d1897e288425c405380a6181c4ea45cf8d961b344f3449390aa124a2e6c661115d141e70b8e190a0e26544eb45cb8e2a297c38945c99122223417645c78f82241449a45c5943e06b22e1c87513b10d9e1b389d48b832fec60845bf988a08dc62345bd90f629a443a40e781ce27322ddc86113ad16e62af82088b6f273c0d88a21035516b641685ac8b6738041808e028b6309d414d86b08b5f28cc13740e9939a0a8407444f5853e13d22d6c6b911f116a607489cc8b230bb43ce886081c7273450880e28b1325e453a897e862f102c5248406812f025c18b89cc8b0f34cc6a345859b3a0bfc6cf458392ae24fa2bdce230af516064e682a701c5140e2818e2c8af7140c715452b8a56275a2bac8f113b1159e22f85328ac31aac52f86ac8a73196c31145378f4a21e229ac55b0a8914ce4ed8579092914ae1ea8a3d07ad14a64ab89368a4f24e454789368a37374c2648dd48a0f385c2b58e188a0b205453188128a07389c1818e2889ef13dc4e645018fc61fac40744fd8e6a1ccc16f44f3909e13ca27dc9ab138113de3528a6b0d4d136e26d89ca89eb079c13644f3909a0b7a0d8c1b1139d13be0ed826e89d7) (ReplayFast.packedGroup 6 0x255c1d1495f93aa17e44ab87f292bb18b4311495b8c6e218a4a8c7a505d9143e260850f0979253631486229297107c206493184da289c13945e78bce0c3a35ac6a714d213322c8c9d705a60fcc31b85908c3717ac35a861a925b0fcc176879d1005249e4e686b30c821aa248fc9db03b624662ad8540922f275c3d0899d0c0d243632186228a17142c27449098df61ab2480c27d052e09ca47cc9cd0542037a47bc9d7133a1d6247ac2df11b60c3a0f6c1ed03d62282479c1e7114d23c64a68943127923b60c58a1b0321237e2f4830e91b71bcc37782de91a3056416e48cf853e09e2329c5ab0fe60b3432948c788c6118416e48c5805a179223cc90908f2276a2b5c6f512ae24ca298c56b0aaa1aba234c53108d1171604789ca8357273c2e281aa88d315ac355446788ce11a22f2c9cb051a1792460c02d02a200a245ec1ed03d60b72099c1330fe111de23b847505b922e60c38a25031122d60da81b905c122c604483d0915b15542a448a7853e0a140a78278901701f440548a593b6263c47d86aa914719b43114433886623344eb48a186560cb416e489f8112275a44ec90112060b7a44dc9010f4e1e523d1c7a313a522664eb88b70c0d22364e580c3141602f2444c085017d21ee6db8dc8871f36b46c4838e90f335946bb48159a76355a3c3cd3b1aa11ce668a8d2a8e3f33a467f437199d2341219dc33b06e11a7e6258c5e8d3b312c63245598ab230d234dcc1f18691a5e60f8c3a86ef0ddc608415f82be2fb2348cbd517d916ce0af8be68b5b2f545f345a78b4e1a7c63045a78b4e1a7462645a78ab21a6c61b45598ab21a5c610455986ee1a44609437786d20ddc5fe436982be0da45f4415f868a057c5eb4539918e0bfc2d64449888e112203bc2f700fe079403b444d8e3a070c38f43e9909e18a417b87310c8614e2158c7870e71016615880588227113408943958b4e0fa212bc5a704ad0c36186881486330c345b383190b662df21a2c30d068a0e545b445078ab2141a408c55910211a86350881090ef37446ef48759b9e377a439cdd11bb921c66e78ddc90c336cc6e1485f9b66370242ecd810725216e6af8d7290b335746b948579abe35c2429cd5d1ae120e66998d48906b342c690482f9a1a3482415cd0d1a4520a61c58cf4866731ac199482798da0cca412cc4118ad208e6218c5890433064615400b8016302240ec00b180d20565b38344861b20541868b3e902b2cec5a9432f9c620cba1c6ce2f065d0dd67188e3486af38bc71a431b86362fc219cc31b17dd002e18d800b17e50c7619c8bd8863720541ab838d06ea0c7418d8ba2902b0ce45ee481386722f6a197ce33065d140e71285028a0f385428348119c26141a3c4ce110f111bde70787888ab337ac2ac46a19bd215622efcde70bbd1a666f285de8aeb378c2ba43939b1e0e4a1c8cd8d072116166c585850d32365a2c2c5851b450e2e65b838a86f332d41bc437399660dca1b8ccaf06e10cce63e8332869b31ec1a6433d98f20cf219dcc7506751a7e624869d98661a6e60e8697981e1a465fc837797ca0da60af8bd2868b2dec18c415f8b66057c1bb8369173a2de41a2415f82be2f1a2d9cb65072b2cec5a7431195a60c421a0cad106210cbe1ca832f068238fa197c32f1c8d0e561ca85b3068238f22d9c32f1c8915662d98dff0ab237d22d9c5b31c11177e2ef8dfd0ab237ca2efc5b31c0d15d62ba8dfb0ab237c22bac5b31c090e4e1c986991b350e4e2c28da687230e4434c8d98872316146d2438f871e1a646ca438f8b0a36821c5c38b071e1a5c662438f8d3a334a1c5c69b19c10de61bc838b0d2e330a1c5c69d19a10de634d8cde86e70dcc1bc869719810de634e8cce86e71a6c66e437186e20dcc34b8cbe86e71a7466643718d36336a199c33306e21bdc64543718d3e32621a6c393069a1bdc644434d8d3e325a19ec391067a1bdc643433d8d3e325219dc38f06761bdc642433b8d3e324a19cc33907160c745d083728673057c5e5431986320de41b8834d173d0c660af8bc886230cf4348831906760c4419c86a0888f15d44e6844713aa23b44ec442b910221f42ef83f2800f001c3b6842a8d9b155c2b685690d9901ce03989d08c2b0bdc04a86148e8b09fc09382088c1b107c3a24443883e275c4c7874485f30be4221860c85f3227c206411785f2118c08e8116901f0bdc04a80768d030bdc34046198462048430c8616901b078c15085a102d209e2405c2f70c29175e26385d690132384476840e900f0be40b18135022d13ee00484fa8a0314044ea4547934a114c4e8452d850210b2265c71d03862ddc5ba86bd0d761c7c08289ca8603143418084cb06fa14b2064c0c901b6127a0a5c2fd098e04bc0da81230295150e4ed85471496150a071c0e301cd141628289d4815b0bec05647118e22273a38bc717139d20162a389da8a7f14fc4ed478d800e1e32389c713139d1c5638a89ce87a30f444eb479580021e52181c303134d16ae40589d4860b0c142d540bf817e272a349c6931395196617d86589007217c4eb480190b6275a165c00105951ffe42e89d68ffb0bfc47c47fb900a274a3fcc80313a51fde40a89d48feb204c4ea47f3901e27523f8c2f9022d0f4e1e989d687ab0f544eb43d987b2275a22dc2ff08b50f5e1eb89d68fdb0bdc03b40c38186))) (q (ReplayFast.packedGroup 6 0x1a41044ad39872313a568c56901120832555c9cb169a2aaa4bec69911a625f234ac695139d2b3e19a88b4946f264c51b44fb8f0a13ea2f9c2310be52b361ce855b0a9102e625a80b9097923164e5841f118a272a565c94f12aa1b422a1c9db0af207542a14847908e212c16f433f81e203cc19f83ce8ac315844e64747988a1d1c623418b850a062a508ca1108f907160e281c913c92b266b68dd91afa372c1c88ac791a636f2304c0890c112b1631a82ec9587145425a4a0b8a2a12f233cc6790cee0b7a1e9c9d705b60f4a44cc089011622621e9c9d707b2282c1e94ac1808a038a2e2c7710c721a4a045c08b0b89284644289d8844b27441148a11044906b64e781ad140206ba55fc11b157b0a3410142bd81e20af255dc2ab034d0cd619a806101bd2ae637a89ce956f107c1d08972913f10cc1408a09018a232c44f4ab58cde2432559c9db0afe276442486ae956302ec03380bc83872fd45fb81c303960b82310c6b30c4101d60c4807503152abe1018099040d297e30084cc8c0b03c407989e480ab015430289d49363371443886a10a060d046e58dd90d321bdc2bd89b114bd2ab6036806704011ea60ad818885df1ea417789d483eb07dc0fa849a95570c1c1a28a4116c128d62ab8a12934f0e644bf49778ab60f4242ec9d7132628e218ec9d7146a2002094c12917c6273c5e889f5063a2fac5ff4341868225da3aac9a710b90e3e3aa89a7071d15d61a085748b0b269c2c248138252204a19dc4c306750dce261837286f3130c1bc4829898620a2188c1290639057e188812902bd0c6e094831a8ab304a418885588b670c4409485b28b4f04a418885a686ef04a4188837686d304a41888368868b04a41888344860f04a418883069043002c41046a186821a82283c3410a0d20461a088108bbf0d042ef469986821a62430c75510c1217e3aa885e8723269c1c84393934e360c1c94aa98eaa36ba469c7551b611f6e331866705bd1e8e46987da85c71e8c17189d68b2715f42888441055a164c1a84aa78cc6199c1984aa5826e1fc2296c2a10a59137626e85d90a4d2a8e3b88a9495430b8430782db093905960c48037031d058e0b1816505b92a7e26e85d90a4d2a7609c82289537275c16f8a910f2e181a0b5c65d0df2237a0b4c16902d60b7254cc5bf18a525164a0894513cd2a5e4e681df0bea18c23a3c74b0e8e0bb254ac7810dea1daa060c0c113f202fa549c80114ee1ffa548c843108a0b7a543c0d305c128de45d8a369503055c3564a7d935e15aa53cc9d7083e14aa53acb770d762dd2536c9cf0f021c5a535c2a104e5299647088ae811f1e8c1e5808f0c0d28264e580bd141203024f7c9ef13b1298e0418233041529864e7829f145f04e40d74a078ad2281a4ffcd031373338c67649798a061bdc2bd8a5e903b1edc3de82de8673251c49e400b8252207400589f517c1002e19c800a8eab36a423c8daa82532e640948b9a86831d544ea8df912f228ba188c9d3062227fc4e585ed0681130e26189b913ad269e6c38d8511aa269c4e948d591aa272a52fce37065d24b649689d694b7056c51d4a5982ba295e28984e894ab272c1428a4d805a02ea524c02d09e2291609381889487056c35c43b3877e0ecc05d4041808200ac01445258a4a145449e4a4196ee03d45ba4a3d8cde19cc16f4a3b80961ae21e3c3c7079a02fa35cc02d00511aa6354823b0d491ade35b86b913cd186e30d89ca9473275c3d18a378c72181a51aca650b7528ce4ea89cf12ae180418586529463145427449eb928e27aa517c957139d1fde4ea8757139e04e43fa87f70c0a14940d34a2985aa287a3abc9d512ae18042d542d18eae0b443f04a21939e01344e78521027205940d346d985be0c2c37086d8943f0bac16548d591aa274a50bc54b0a91027e04f82e086ff0dfc1704a158ae62792509c5790a910ad604a807680f3024403c428b85160ad42da49539346254a506c51b1bb1281e04489e084eb0a6c13a85b48633371c6eb430d8ac60c12183c30d060e0c624ffc34100760c424fecced1a0527ee0a7895e93ef02fc01a80ba93eb2fd40de8bf692bf0b8445a803311d91ff64ea881f12bd10ae21587fd13cd1b6619886d88b7b16f44ec49f38afe15e44d249f1897228fc25e49ef910619043ec49ed8106183a4f5c5d9139127a61ab838c92db2fd43928bf6847b08f42ea496992da25a449949e3805a23b24f0c1270405277e2ab8548938f24144e345e19ac217846b149dd8fd2181a4e4c1270941254e4a984fa856716ec1598606938f1e5c3ca49c58a4a273a4e1c325063e0b724e0c1e303ca0b724dfc1d703b20b721d1c9d50fe629ec1d145f78bee1fca4decd371a7d26ee5fa871d17ed25de6e2851b10e2372c6ec8976937332a41718caa936b0b5416e49a79b0a10cc6c344c399521e8c65544c1898613024d2c6af151e1f5211ec23d0e29267e30089cc811b023431c80ba82172ddc5ba810502160b8236bc6d705bd1b6616f86d90dad266e6ac8d6c80f301e43f649999ada35f24cbc04d118126564ea841b05da1e943fb497f883e10224afc95f13a925f66de8dcb1bb125ee21f8406862b0c5417049799bee14946fc49778d421a6428186f706ae15ec1c644c1898227924bac2a1139925ce2068a45081125ae6118c3892bf257c53d89d50bf2) (q (ReplayFast.packedGroup 6 0x130252ec13b12b227c220bc8db0f021daa1f1c41714ba0f8a129c24513a1093e129824f05c12ea637d8155139d2e9e2f489d2826704740994ba5981607746064a9993a230c461e8a98960306144ea85ff160129464ed8a510a7d28762518a1d093d2e8e2f9874c886710cc4e9497d807a0b82468cd6d12f91f3e5638dca8f931f243e782de82c305844684b9f8c322e7a5d0c69f06752e7e2f982e1010e082a5cec2a112612e6e2ab82089733049c1468a62972f20ec4ec46c396ee2dd436186c113cd2e5621f840a972710fc2074b91967227345b18a4106d1211e16f88470f292c0658083a2970b2ce44e68b6114ea0da2115c5f304552aae2ec8745024e09fc0a78b84868b2ce41a28aaa971f309461c8b44971b1804475881697172714683464f93ae232c31c864e92fb2c0c4be49c989e227225c4c7c10f8e0b7a5c3c12716392e160b285f294a329442a24345868a0c1c53a8b629707275c45b85ba9703022c04488008d530fcc432886d0d512a0e49d8a8312712dfe2ce8b0c886f10dc20c840a96fb05840ac83f696f709fc0ed83428f5300b43d44b798bfe2dca04dc2e105b6026a5b9c66911bd2dc619e8c4f18c510b613f842c96cf2d9c3da4b6f85422db60e78276946f28dc4eb406b87a201ac1ec486193ae18e45b44137826e045a19ec86106790cee430833a869b21841a6482790c2209a199c86106652dae2b481270932293c24d4b6993ae264c3034b6794e61eca5b2c9830d6d2b8e3308ae296bf198445f88ae96bb1fa43ca4b5b85ba04745acc8c70c1e12aa07ac9cd01ea03925abc9cb006622324aec95712b9085610c82150e99233e13f88ce886b276c420843496ab049c13f89bf0102080a5a9c7710ed52c460d0819b139e18045884b51824a131c2504b4f8e8235325a4c5690405242e2ec890b08f2126a5a3c9cf0c021e0415f4b458b7e313a0fdcd0f1a2207ec1bf4b4383be07a44964ac5958a275a5a0c23104112cfe32186a4958b2b14169479f93ae21fc3cf422780da089a039c09300e52b0e09c8ac2967b08d411789e49677005400783f6966f024c5014b358df609fc137422593a208c409882249667250c4a7893e96631cbc39882de8c17343c3058d10965f2754290804f06c525d64ba8930965b148c26b893a965714844ea44538a42114a594c9db10a21ed2593c79d1126200a430cc71052231ba18dc861063628ac5f5431b8636300a515cbf517ee2f8c5158be0964b199c46f4b23873a25fa590c27f02ba1ec258fc56d131e0f5235fc6bd0d7e0bb2297c56d0a5e1f4a239c1d108e62a9258ec089051a080c58dca2d040128ee017802503210f5e1528279039e274205ac0ab016a0f5a075c0eb01aa0f5a1cbc9cb072e0b72229c57908a519c60b08a3a8cdb19b433882de963306ec0db89e4962f23ec27e8980915318ac31140ad91520c9c204406785c217cc043805f80ce01c402f80ac82cf16840b382788b5f0a14138c5af04e12c5621f89c3062d2c4e13f89bf04dd2c464e7830b0ba9233e0e788ce80ab2394223840a80a3015402889cc85df0bbc4ec4b0f8112080a428c85113b11e7e3cf831c961b0a041374a0f8412283c1054823904630c461e4af9916e21044574ad78502234e0ed827890bf15b44c78542906719b43388330900f047c40344c39a1e344441989d2806f127c0c78189006e183a1c9c39309850dce1c9885e867b0cf41b9486186363012261c8d310c10e2e4698dbe86f30de4261838b19ed2ad61bc8cf2938b0de467843919afe0e424acc57f13a1148e29189d512b227123dfc01315f11e6e0cf879a891f066c3df448d891a123c56b4aa38cbe2a8a559c5a10502059c4674a29863e0e6c51448b193ae15a445844fb92aa13ea54ec57915652a5e4e8857f15392a4e0d28a96938f1f044e349098dea2422479c59d11e5226e426889a92a71cac31688a28843272c20f842082d71f1c0b5438780920e1a425c84b156923a654989d68c7f23a44a940db815e036c25b46258e5618fc31288a28d23204c34848899112272a585c9cd01260392584c8eb13a92c1e4c986ae960b1cb4355444f931e276a02cc059089d2c0e6be83909603014c4ea4aff8afe1eca57ec9db120e114257dc6010ba92be623b8a1e95ef23ec4c787b295eb231c51482dc95e720ec4ed416b8bf605aa519c9cf13aa28cc3ab49a5934a276a578c2f5138128ce3d38a3295df0a944984aed83ce284a500c46b08da0b72073c9cd01ca280407347558eaa217a575c5f304492ba66728cec870f054435c438387060e1c4f2460386d20ddc2e089f517c10f961f289d90e82275a02ac0550c06273a501c9cd01ca280c2d4405f80be018c1034aa99ad216165548d790b0903e607c86bb139901c60358071040d019e033806d040d01ce00f801713a20a8403943e59ac20f946b14a47803e00745bb8b75021603e44e58a75139926666ac899907210e1e68783871a211e6e31e879b0f290e0e6888d0f070621e64ea86eb13a519566878a471a210e1e32a838713a90e3e43c838e95cf275447387f38c021fca572c9cd11ce1a92571c8e715c322ec4574adf8f76176449e4add898e04c44f84adb82ae056c16e40c18182272a4aec30b12651efe1e0895c864f0c9c4ea87bf13a52b6626081030212183a06cc0d905c12b5e3078ad58406) (ReplayFast.packedGroup 6 0x2a923bcc9a912921de43d14a1b8c1e128a3c4cb7701f62dd219cc8fb067115ee5bb8b751806042a283c5070aea140c3c483750af60cba251c4a3143612722a8c4ff0aa2109c14a83048267053409940ff96ea03f607e80fe915322a416f4c4993b626bc5824c438b4a1674355899313b5310617e81fa987f1adc1f14c3398660cea61dc0050d7d2b8e56d826e848309045714b459696272c5e889cd16c229d430141eb829a07aa0cbc19704411d1e15580de8e1f2d144e84245988a311c3a3824504821c3a61bc38b1b9530d613d8278986720c434f4c2d9a06301a087cb77021e2dd2615c2a108592cae4d7852311f61e2c19c86f50f762caa610c63d14e128ee4738a3d15f11c7638e88ec805700ac51d8028983f07140c34c1d820e2b6260cc32514b5305e2ec8a1c982b0cc44f6c30b0f150cfe4e584c7067e27b2609cb03158e1ce21a0cd6d1a7e2c0c6aa839315520d02608cc670699303e23c890e9737049c5cd4b2b9656273a606c3130c7a24ea06cc05b01b12ffe5ff84d6951724dc54589329817055c09b411b82362a92604c44d17ed301e68c85ec980b276c4c987310d55300e17e86be8fc300ec3f0420b8422082a5fecd3f1aa929c649c8a71127928b6516822289a7134c6ea4a19840a28641034bfb8b823092555c1cf1555242e485893697f31e0457d4bf3839e1d12418c5c10d35130e6878d11098620c44f34bf19a3217b469f420d842208324f4c98f13d12fbe5fa8bf703860bec15d4bed9aaa2aa219ecc6306792fa62e08c2518712f9e34c897897cb276c598843481ff03fc4f24bdf8aca27925d2c1cf0abe08d43a245a78b4e0cea26ac27f03b62e92269c4d309aa0b824f6ca09139600cc4f680c097bb26dc33a88e717b12f6e33682df0bfa0c3a325c7a1128e1b7a0f5c1eb0265109632584248f630a043d84bd9916e1f0c4574bd785be254e3218952848727344e789d5048618044758b3e94cf299c2c84bd5884e0c12488c54f10091b7e36f891087431c7c1d04bc7910623a2582c9db13262c12129cc4504a6311a5e1c09305c11fc608f87f0974f214c3aa4ba5854e1b725bcc5ff061d2ce614b8278922f18e448b4b1191961e843f0424384862752571c25305c12086283878910412a4e4a387bb127d29a65e886028f9723bc3e54a57906e2f1a4f4c7a10c0d0aee38e872505d9099e4e689d504ce0aec5884473823611ca2bfc57f0af21eca127cc45049e311a4d8c621152617d4353ca690d4d099e4e689d511d6273c30086a504ce090e02989b0847708ec12187109233276c1ce8918814727a4051492f82621f9a494c929125e1aaa4f4c1cf13a1139609384a689c326b43e68ae28147028c27284e104fe09ba4d8c9d5139e18044758283146524ae39787311535237e2b88a16907f1f0c37c8b78907317f446f48218a0615ec4f446f78dee15ea3a8c54b0aa22792051c0a309c2197c4e68b2113a1129e2b6898f0935028e0518771094e1cb45ea40a3894e028c41d89d8868320fc1c583408c072e9459c86028e7320fc4d843a187421ce2363c3a11071161e1d0858682bf2ce40af455996722e942ac45b3967216ca2d3cb39174a169a1bbcb39174a0dda1b4cb3906d10c1e59c83068b832e942e04681974a2082005cba5001630646164503907e140a2bdc83f0af517b61d08d2e8bc72e9460b44d7974a30520f9c3a11a61028e0f989d30bc6129c09384d709ca0a440c485ed0ede1dd427184e10e6a1d440518bc306622e9c4e740a3894e049c26f84d70e6a1ccc5c48a57093615942b6849f17920774272818f135e148c49f87b3128627644e8857f09660bfc28884a90982028c36345e397b2129c09384d709ca0a440c485ed02ca26bc26f84e309c22f5c5e188fb1256273c5e4849b0a262dac2b689d50d5e178c19886810c5623a443689d897b3073c4e84bd7921e129456a860e83e707cc4ec4ba78bc6144c4ea4a57935e137c26b84e309ca138429188fb128e24fc37a8a31139d243e2b685570d5507ce253812709be135c272852317aa07744e88bd70116295c28a890f09362e9c0f98233006d2e9e13f820a921f273c37a87330e6a275402989af11f624fc487889b174d2f5e2538bd513a6295c4ea88cb094e049c26f84d70e661cd428a89cf0dea160c5b5849b0ada2f5c54d4bd5935e137c26b84e309ca13845ea8a31139d2f5e2f485e28b071bd44a389af11f61eec2c14a5789be135c27184e509c2295a5eaca95139a2c844e84693919617b434949179196245a5e3c7cd178d2f4e20d83a2979f27544758bcd8bfa16aa328c0510745129e4ed84df09ae049c2ab84a513b6137c27084a703b62012212c651084a13aa1a7c34f01c5038604980e0979704743f84bc9824e155c24d40f7853a03dc585475791d61d5a095c12b0fe12f1e45d89b70cd629925e2c9b70cd61daa5d3c2df0fb617fc5d388f492f320fc4088978978711e451848a79382229a5e0c94713a52efe4c7808913ad2ef64ed884111492eee30082830ca52ee64e7860112ae1c422f7c5ef0bcd1a7634e833c976f176449a4bb5823e2d225d9c94711f624d25d8c9d30f86191a5d7c9db10822c1a5d6c1271691195667c865519f520fe70f89591c410e8669283a11a4a276441f8d268743275c1d08d268ddb30fc3764bab939a183c19a84390882)))) (q (q (ReplayFast.packedGroup 6 0xfda014c00f019a27442ce8029164615e40f68acc8053003c28980cd13a2217c28885090b3a1afc4ec89d30f42145c4ad8b7d09c6015c045828d03aa05641fb802d0d72033c35c802d03aa0a3442f85790a22142428986bf0a2e245c04688f700b21064213860d139a2cf42398029018e181411684a91421033e0678051011627544e7878111d6125c08680dd01a21eac06185bb0cfe19ec43586b0821b275447584970f4e273c08687bb127d033e4e68407019e03cc239840b1432109c59e44078116028c061410d8f021bbc46d866d167d01664ea87bb080d015e5be885f0f421d6430388cb051a05641fb802d0d72102c05e80cf021a009c02b80590891101e4ea89cf11d6180449f8953080e125a4adc00f0a2627442ce89d313aa1afc4e7858303ce104a49fc9d5139e1e0447586010ca524e62ff8b248c6f18dc5e3471b851e09d447447199106189c47441df834a077a1c8cd6907210336007851501991b5e14f8b6c8d7f05742d7469f956a341a2fccc410c15101e3d388da819b274c007859d0a2627545bd89cf0a2e101a014c02d0052033447b45c59106256a2a7c9d5083626542fc83a28a7f236c36b44738aa6153a203c7b9128e26dc37a893f11fa23fc63289d8871b2ddc2e78b7482b30564239435786ae0e321a4c62b0c0d08ee11d82ec801f274c4e8800f165630221a0cb770d7e2dd2164c7190e36279a056c9cb119617a42e2400f93a6251c16485230b3a27442bc81e7001e0a144808a5318421eec05689d5084e10643a4845f142d003e5e889d10b3a276416489d310422d8418386911862316c3a0852306220c6c00589cb16962d145c284d718522a6434f882318220cf41bc8ab5001e251c4d6857904fe14fc13884791505003e0078917073a155422f8aec801f232c0f38c5b128e148c6f08c1b04fe16fc34d8ba119de342441589390f7633ec4ea832704fe35d40f3893104e2352c61080ad080e003c093834915b6343c1a0820b01160f244f44939927209ba529c2711273079c5d489390a4e308423c84128417082c3f643419c1a0d0469a85339232294c2994c8594a61502641c3070b5932066838c7f9a3a178a63ecd4b0f0d31ee15284f698430e9c1d48ae296870fdc2094535812a1fb2299c39d0a690d066838d1d03e6214c1a042c99686148c4e9853313aa1eec54586f5139e0b2447989d08a6714842ce8b4313a6148c4e786f50f1611e4595853313a12d0e29182c913a620a45d4878b151611e447f83270f762e244ea82f7164e2b6a488c1f10db9081e2ad8089040d153e2a786048adf15bc48842c98b3a272c4e982c90a46076c13f8c2103b631ec5d48b4298f7076c291878b151611e447f8327164e2e2417b8adb168530864ea87bb15162ea413742c99656148c46587a10592308431589d103aa117c48c885f0c0d13560a784d48683340c2f18c071ab20d021a7c349069d31e66718c0c91ef030c05e888d011623da63bc7a7138d31a66ad8d6c98cb19e463941c797ea071c5fb4c0d86e2301c2f686eb19f61c7a283cdd70a0d302622f85570a8519de33b8c7281ef03dc26042c991961e844a3878b126e11e416487c7181a18ac4e8854310be156c3034c0183c2068c5624be798122fd25bfc15702352dce5fa82bb17ed21de1c58dcb0a36376443b8be696ab01443524b4384fe16741374b27874e287a41cc013001a2d5232ec7bd0cba20e2414c1db16fd209e4eb88c3164d201e23181d7100d0de6413837886670ccc1bc46c7904e20a2281c33310510dd6281837486af140c1ab41f383e61b1a58bc1f31a89178e0f98d4286370c6c2f1434d98d20d3226bcc0109ad28ee3dc8a3a94e726bc58b492b94e624aa36ccb310db1046e0e8811a93d327a44eb44e1908213823abc75713a91a4e34989ca960306045804b2183f22d0a3dfc5a116411e6e0c9879a891f0604247400f801e1efa559c45d02a613c45184737839e2aca234c47908d1162e0ee873683d711b40f545518b16154248bc91713ad0f8e1f189ca8f8b1f145b94b2d8bb22cb2514c4611451271e42189c680af014402b42f185de0bc25c7cc6513a11a7e5c789d08a7f076c13f853f07520e9c571433b8d3e0cea468cd5911a12f3e5e78bd698eb079c6264c73916e2992638c313171224da61dc9cd0c0a0392560c9cd01de2b022f8c2851899179e2f885e6901f01f4407410b96ee2dd461d810a98df0e7420f897298db35b46a58d5885cb0b941654c6b81021852467c14f119d134e0a8814d05b903e62698dd281c3273407c80e080c70884031822898cf313c34e40f781ee2732632cc31171d318e6a58d549363273c4e687810485077e4e681df13611fe60f382a10db917162e289ca8fc71fe453f87e296db09fc5b64c618cca19a416f4c5f883e0e644b94a6791ca2f6232cc6410cb11a9e0e78b9c8c63273431086a70c6127865338b428f97155c4f047858f0a1f2a2e0c5c10d2d317615081e712611a7e2ac85bf0d3d17364d687c311ca1732410c59d18b915d66eb86990aea208262ec1e717391586321856093f30994134822093bb1fac4ee418d831e27e40c641298252135a2f6cd1b0bd930864a386fd0dfe2e246104c5993b60cc46244c578c1e27c262ac47908be3122626cadb0f5d312e6768c2c98071dfc15f4a8397522a0a3d1c2dd1382) (q (ReplayFast.packedGroup 6 0x2f4418844c98992246a543ca8713950d961b289d48417079410540e18d760382197c9d711960cba33bc83d0ced28d60ea8a3480b311bc02c4b2586262f6a1bbc377171d2a8e1bb8ca29497292c6104a67906e299a325c99d0c952a263968aa2932f060459241ab8356273a49ccca11399203e1918c868b1b20dc2c646f38de624e2299c53313b515be2b789da8e331c644eb46378c6e275a07fc0ff13ad1f4e0f48c008b13276c3e98a890d5510c62c489da852b0a5421846a3854a1a8a338c325132d074e0e9880e86530ca43384779931a1de223acc0913b50dd623a837492a720f44a94315862a35823f9c7f313a9333e00d801703853336010801d0385332e4e7814f14c1215642a894c999300ec05d409f8942027c0c74cc78daa1aba662c31f064a270418f89c315b604da661c8fb194931e61b6803106c52d9663c89d2967f0bf43d6498993122d9249dc5231275221e59f89da8a73221c46e8538954726bc55146e18dc21b6c29f46138ad20b543094af586620bd457a4cc1897e288c25d46bf8b421afa3c1c7830c7d32fe16a8396882b107420a8b18997b0b6c25142318462052a65dc1270ad22c6c5d64caf846632ba086c45d05c2183c16d810c80b316642bc8058862b358c1f28314983b16844bf409f82ca027a56cc0850c1e2872080cad9183a040430744219396275c20f8421050202242b489f714f22d44037809a9973273421f804f066905ee0be817b01752a1e4eb841f00fe32cc06083d500de2a1a65bc0ed11112b4e22e85a106462b4a5e9c9d512ae2f4a65ac0eb016a12ea659c9d7083e01fc1e84cb1810e0812657c08704012c963e383131649127616a849c805320dc0144cad835e00bc0d34a25851a049c0f68a25030d06a651281a89957107c5c940d980d603641ec422b84562742026c2dd02c601340d948779c1621da654c9af1529216e6ad885b0eaa21c435080cf0dee1a646ec8dcb158e2c0c6318d6e994f073c13f8618852714844638292994b251c3234b0f8502156c0ed8b0e955f076c2ad8aae957b2af41704ca3971e0cf2505c2e10c1e282a258c8e1096132861558a44993f0dec59e4c9d81162aba0d6c9cf116a0b8409781ac993701442d54c99939606d445a83cf192f02140604a3793ae210451b4c9580fe030211cc1fb04720e0a649c77b0f061b422edc28d0be6017c09085da8c27049c3094c918f722be2238c47113b510c6218830c991f0c9c3e18316991b18e446588629917111c472840c919b23344e94c898c1e24be17085f3125d2f6e0298bda990f0c9c5d989d2971f0d144098beb17fe2e3a4bcc69912f13206395862298e7273c0d780b9116915064ed855708be1502632c08b00fe23a2627c1b9006623b23a3c9cd012a1d1a220c07d113910e62208439163131064e68b63148216ca5ebc45d0c1e27221d0cce3074125e640889790dee267c1ab48d5870a1f92214c42911a91a8e04b86a301bd25f6476807512f9173645f88490b9929261468a48835706e402381aa861b13fc1864bd58b1e165c4f24bc7873a2ca25bec2a1138224c2542c6d515092dee14081cf14d521de6e2887695a713c452c479b8af227422efc1690f610dfe5c4879b05bd0c6618c85de86cb03b41e7837f05d20d92238c57908e12af630782e9097d244609284c709390e264ed898f071116363dc8c7289db284402f4293846617cc30782e915a50376276858d0526037244ec12715790e2644e86aa86ff0e241bf4595854e24422bbc43d0aee1652057c367015e0d8a5a2c13913a10e961d28220967f13f43554b378b0e214a593c2e9096d2c8e2f9838116792c2e45a81b2960f2ddc3608b74886b264c2c840fb93b61cb44d9843480bf17cc02f82e081c3273407080fa8207040c08482e095ef276c3968b0695cb2bdc4ed4ad3827212ea2dec2ef0b790c666e2851b06312a1618189e68923124425f425187822f5a126c251049a0b82541c4cf0fc929ee4fa8bfe88b703cc22d4a0b825e282a538c12f036525ee191897a80bf020c02f4a5382720882526cc2315a60cf2522c9cd01da2cda50cc12f098e27c2508c231024a176a506c83b13b1267e2cf89af13b525c64e680ed1615256e627834c927f052c170493d88f224ca485c9af120a241c638486b938a3202430c9470f7629c2333c7650ed224ca056c9cb0cce02b207dc0fb05c11f664b8896f12651c8e00c87228c9f2a143274723802e006c4af46b19a3a07ca19cc7bb067119fe3758ce48aeb09fc2ba467b921624ca1d0c9d519f21bac1d046158f76153a2bac127031d145e0fd82fb0c15144620c84c08a1316b4183834509bf2d8c254c16b169912963d3875688e72e2417c432f865e2b12203c3f30e461b421bac31f164d0cbe3ce831c85f324f429386f9066108b6506857483db0a345224159933e2b92086c4f1024e15a425240ff9196218206ec56517a9033e1ba832e819b1f0c4db8936818f1f6453d85c2805326dc33a8a66801f003c23284f11791003e0078515001e137c00780290146272a02cc1d51599015e07f8b768053167400789d1019a27644e789d30f42217c01488830c1a015c42f89d91106183428989d50af21e840f68acd065a220c35f82b311d2022c0ac83f711420be430a89cd0f02180438d40579646220c474831d01160a340ac8409149a) (ReplayFast.packedGroup 6 0x2992693c3c30b21337e4118cde9a4b1eec53e4ce1850a3382691cb7b13a13486608833299bf337c1994d1b935a1f0c49a4d1992ae195a68bc9d1186216fc412474b8e96273a68ac307102530b64e88c310b7e30b2689c9cd16c629040af4c6b88ba20ba55fcad105c110c62b68557086113be41d89d8826b09fc2774117826a045a1d0c3a113a5138e29184e30a4d14de29b89d894230e7c6354433939610cc05f4747939a10fc3a341d583aa28423a3c9cd009e1d1a3f1c7e313a507960448abe8123027c06a849a80f701ec048839f03ca1fb2609cd591ada304a1a8c57d06a1343600f8017050217cc04181cf0e99342e4e682a11489341614b82768353273c29081391a0a0aac02781a8992319d44d98c90992b106422d4ad1824a17cc5684491992a272a165c4910595341e0e789d08e3f27541be836c806300c401f80e288e3276c2ab845f03aa11c22f6cc070bda195438f4445888a14741a84d05939e013c2908aba9a03275c41d885c88a70bac2294cff87be0f7458c4617851a185a2b0c561139933f609884c7097104de4e0813705b933de2d08b0c99eb08dc4e84535938214d2679c9db10762bda678c1a9034d339e4158ce3138932961938ca513a5003e4eb8ce7001d33ae1be8c9e894b014c2524ce981de00cc0624b7d8ed22df2673c2e30c0d0e964ac83a489cb275c15b87ff05c6139223dc14f08f5339647d8682965f275421f8b2e91471cd44514ce182ba09c266fca99182102764e7814f0139337616182c10e252b8e13f8ae297f32fe44e74121885225ca04cc12101320822033c017003e019a534ca690d35336e04e89ce877f1dbc3ba89e6877b0efc1de8202967f2cfc18a482f85d2131466048058aae117c402482b905620bc32a8d0694bf297c4e645ad868a16b202bc05709f233422a7c9d50f76153a66cc9d50f7626525cbc04f087e037a55dc9cf02722aea570c9b717951c3e387833c959f20dc570419983322b3a370cbeb17fd15fe5cb857e833706140cd81a10e661b82400c9d70b7623344004cd580fe1fb2658c01f0042006c2aa8ca08c13022c3044c5388be2bb214bc29705462792288c4270a21311e0e7828104e50a7614e8c3a92fb02f4558897c988b275c41b85ba987b255c3e68936985b30f462941f193b60e742aa8a2903e13076489891513cd2f2e3e18ca4976f275467c86eb18592a965fa8bf70e421c9c4f3474b92ae2a921e8c31317122eca0d9cc1b0b7e169a0c7c56d177e0f42096c76d0e95027609681b5035d011e02381b90365026604c809d031d01ce03989d0965f27541758b2e96b726bc4ed49bd8e8226f25a1c9af17652c465a189da8cb317a458844d988f213645db46358c6a1962588cb1113a52d065c48cc295f7275467d81fb106915ae3e6856a95b30144291870d034d1a7629181a68ab315642df869c8d6b1ad44e646158c2a276a245c4870916080a562c12702c92ade0928b408a5f256429749a5930e26844d24aa595f6273a456c8ad139d28164878202915b06e447680250b6d197637f865c8dab1b542c44847909e2432421c907066213cc48647d78ada15542c44087975a15a4093808702ca3342359c1b511d90b9616782e48cb31acc44186588d271a4c0c4474b8efa0cda365c9d102721b8a095cafd04a1046608c812a899b1f5c187411f823e2a9211dcb47047505664e687810cea0562129cbf717ea311462382530e9611320c5c2e1116a00cc0c542478506133412382ec8baf175c668801f145d07860f481a303c215b42ab8569158a1b2c4ed4577873a22b228cc2a30a3215da30fc83b156e275a258c3270f861eec30f89d4835f273c0d78a0503610186030806d04450c1625889d485130a24182480d85be1e9c423476982b616ba30ac8fb19a9031e06389d88ba71eb4001831488df239c3dc8b5e83df07bc5e543b18b421ebc40681e51142269a195c9d1065619d43df89cc8657336c278845d19b2272c20f8ad313aa11bc4ed89d9108632c44e787630eca1da42e98cd908de276c19588fb07360e7c4e5841f108630841d8846f1066276a1d8c9cd16b60ec456c432b99b2272c14285a108de276c0ae8c1d06560cb44e087af106627322e9c5890ada26442e98cd1003e0bec4ab8a2f139a274c4758b470c29336e66c89cb050a022465d4cd98cbe1efc4e6446f8b3627440f3857908dd335e4e085f087630b6c1d88a2e96b7272c52a80c101da2d6a557c089155d210e66b89cb0066107c2f2438993b6210c1c44cd793a2197c3df89cc99ab26442c44cb199622742669c41f145d33462eb8c96997b0cc44ed4387865a0e1a0f8c9db03e21512237c46f159932c62d088ce81c32ddc0708b748bef275440f85f68ad726dc2b54793939e054415580490f252006400831d011602ea3b3c7670ec21622651c57908be2b72642cadb0d5931f60b184f4945b28b4110453b83ba14ea1afc36106be037a2c2c58518fa35aa29dc53b0f6915164ed8c850a89328622f8c9785c2183c65e48d384fe234a2fec905066217f44cb4c9191ce3242643c2ab009e06ca610c4f10bad28be4e583cf192e0b82268c9cf0a2a28ba23ec23509a211f2503c28d140d302609181b5031928c60a98a309803073c1408a6297b715a46584b8f8aae076c3a246cd8aae1b344ed48f585be17ec47a491b8636))) (q (q (ReplayFast.packedGroup 6 0xd542074d8793b215c447989d09b0b357c6034d2f93a6338c69749958bee2652229c67108a5360e4ea88eb092d360604a805d0769114e23b845305b924ce4ea8ccb0b6e148c02889330b561e9c189413383c6118c0994d7f88c2231c4e083a4945b352c07c475d89d60e8a31fc097027227cc51642d9935e18fc16c875d0f151b563dd88f10da90666290814f139a013c21f89d10e8e06a409c8cc5190e066405789d31a4a198e23c882e83fb1dc43de825d03f9123e331848e9afb0c7c1928708974f14840a781aa92f313e446a48898b422acc19688a681f336d436389c51716161c5d38db503f603e44bc406180c2222268bc00b1a2d279e3b989e690d7338c4e989d519f21bac4354d7b969a3102697cced176d1156028860108a9177647e85dc962f2ad46978b1699a7007c00e801719a6272a364cb770d922dd26bcc5ad175515ee2bd833a9aef01240d845298dea14a26b9c0430b6d339667c89d50d3e3392576c59d15d935c63dd89d2821730e42ac810b17f535ae5b083768af735746b2857a825b1cb40964d698b4e2d926b3c52315bd3596010801f03f5357e0d181a50c1535760f481f90c1534f600b801903f502e6357845d12b202e2672cc7f0cfe30ca2b8c9db0e5a34f20cbc9af19c906560ca81968217333408545499866266a0ffc5710a9107f60ff81fd0ed5355e316883d11d1354e02885230e1a33c2585c063161535261fb8a3495db117c5764c3f932620ec43145ed8bda34fa5f5cbeb187d34f64d78614975730c469e89d095b3345444589f514732fec66f425d8eb60972384c74705b909766a985a10eba354c4cf8d491472276c4e989d90c2a1c24152805113a204e467885230f16120423c826b04ba163c2db8ad9115a06dc5d58d5d024e264c6ab4d5d9aa6267c51c89db13a60a946a489d1027201443848cf10a461e2c13589d90c2a09744568ad90b1e16dc0db8bab08f212044eb81270955355e50e84ab0c9d28e62ce8d528c9f275c46582e30c9e28e26a9c8cf13a12d0e3dd8b4295b335244e989af13b20a941f489d10bfa04e456c878a95db0e742aa8aec9aa3301c58b4d4f89e61aba6a6c66b1a9910d64eb883b086935364d98a649a9327444ea8709054a0144698406f80de14aa50cca191579351e34f85e2986733b46194d3d97f634f26a2cbfb0b81350e1f081c2996f308c65b4d31827214846784c33984a34c24bcc87118fe25e22d4c9cd012603b42d447b793a217cc54b47998f6e1e62532c84914c922e61e5867a89cf11e45d484e7126500be4e68c33005e06440c38d43117206e4278819113a605542ec87bb15d624da6a1c9cf09e2255c5d48480805f00bc01e80e28903176424089d29867009401a80e294930b740b08a489573148c2898ab8965f1764278864694a727441558a529593329459744cb994a132a4c0c4ef1301132e5f089cf16c2272c5a58a750b66132a4ffc9d1186216fc61945e393fe178a526c5bf149925e66ac8ac912f134f661c8c6b8b7e2dc22c8c8370b21089e4e689d10126089a5e6c51318d52f263a08d4d1aa9026e5a8809a92ef02244bb4435886a275a55cc521157224ca5cbcced172d1a360288bcc844f089c501443381161a3421948b19162275a532c8bf14c90dc66778370978713c45e44a838d2220c45238be69137070454147998f32226a52fc9d1178608aa11dc9cd0c0208ec52f4879919627a2265cbfb17ee2fd44e68b6109962cba305c60b13a507ee0fd88789a771ac469781f29a67131c6994d3997a20d12699c131096d32965f08ca49a6331fc2f18d2f8caa340a696c9cd087e2b02562c27f15890d264eb884506912f7e152878104d92cbe5e8855889d3166c23284e895d7148c4ab89cf055604e40218cf0895f0cc453e44ad85d212bc2568aea9457272c20f85e4802b275400a801313862cba26bc55f17bd0d161a28bff09ae28ac2d64cf199e2273a695c83118cd03ae07580b5096d34a62e08b71067a34862df8c2e9163107c4584d1f939a2d8453a85b2987f27d45ff48d9987e272a459c8d9116622ba68ec14f0dad34262b48b1c993f144c6604bcd809e1752203c8810592101a447c18113aa1f245e64385911e0e142f94b239822339a447cc9f1645222e34d8a9886070c0c447888b05d930be61788308b73279459e85b899bf274461885bf196f30e44ad4307860e2ffc26b8a2b1905329668a8beb09ae31465e88c82933b275c3d0899d0c9e245a614c68119bd309e34b869b10462a64690415f9a2a057a2f1cd1f0bc52c5e68f8b1683e7347c0f94ab59a3a2c5a415cab51055309655a8d08938b27144154b97938a34221a6cc5106990cf6628833c9237246c6134813923630a2005c91b00150c6e18d8c268d370c6c61446978636002a301c6030d2d1a46301869a8ab3180c6124345868a1a4229ac34510250c1e18386908317053c0c5437786ee156209bcadb026d06760068534833306740cc480d8f92203247ac66d11e919de3dc867696cf0c8c6524805972e2732033c01d00cd074640289da831f263c0c7411f83a2047a23eccb7139511b62af847c83df11b40f7461f9092187a1c4c19f071128d622f8a34822f053408b44e3864e138a4cbcb6713b5066e481819a8a7711e429d47bd8326265a379c7bd0de508ee141823a8d771aec0624a658f72) (ReplayFast.packedGroup 6 0x1a5e14184568d031d54581863f90e21f3c311c4ad1bb20d5c301c69909010e2e1c588728bdf0e2c6e645a9958e21ca2b1cd5b1add15666ac88588a8f35646b7450f8d022092265c6971045002e0058822895b382c350448f9c162042240ce0b0ded11f60458622847708ec4e74407974e273a1f0c4ad13a10f6600c8ad0878f21f420340118022269a1cbc72b091d0e266c089d0870b355c4eb435d8cca2152187c4f10901096e4bb89d6848b34c44e7422b90f2275a0fecceb070907be0c2888e835f132c4e6419389f2226a0b1c06b0c05047e231811e81f3055c0f740eb83260e22035c3450ab101864eb806b00f626d2029c9d100a601842908139053e053c02340a58ce200cc05282850e45029620f814d050a0e5a030c0530a42096c4e88d8b13b626bc4ec80a5053e0fa40308cf31076315462c89590a8e0bd436582eb138101866c589db04b6029454489af13a20a7c02981390e5a361c4ec89d7083e28a45108061035e274c04e81fd07d20cc40dd81b7027214845148569026e0e7c03d8ca105c2183c2c482e905b612dc4c9857d0ae610544b983d907ba2f52052c0530a42096c4e88d8b13b626bc4ec829f014a33cc41d8b0518aa254c4ac854706621b2c1758af0814b274414f89d900a6148409c8d8b13b626bc39689d7083e28a40308671026604dc45389c106ba0e6403b807b00fe165c2c7806514f2183c09f80a5042e045458c8bd5096e03ac58584f9068e1f92030c16304d60e7c4b9405384b6362c4ed89d901f220ec4a98c59050a018402980170032006c4fd406193aa19744e9405393a2096c07c8d8b13b6276441d89af15fa2c146c38c5519e62564482822b1bc2254c4ea8b25007620cc189829f050a31640298c310e8227d467c81391c1635d45a685350d2e274c67186eb0bde2f441228345104a1a6c54c86c7106a053c47681b500c234d42c3830f0b5a2f8c4ab82f90fde2c02187cd350a3636d45fd8cdf10d6215c3aa8739158e2c0c6b68d4b1ab1018620f8061192e0f3405d422b93aa27644a9805312462b0c1778bce81f303e40a782850e4503e66c389d513ae35c469b89f513b2096c4758cf913a204e428d8d8b13b626bc3968e0b1aea36d44e98ce30dd603e414f8a8907d219740a78be30bfa15a41d88de11266345c5e88129036a0c4418a888b1a961b1c41a858710a61d5439c8ac7160635b46ac886b1472320c5b0822b13c601240d385230a4a1e2c37e831309e61e9c3ca87e90fed08ae64b80930272073c118822b003e325a07cc9d31b0e27544eb8d711a6e276412d88eb13a2362c4ed89af0e5a382c1d88de107c220cc4838bd101f21bd43008a950f06255c3b687730a4e1fcc3f784eb061e26844c38d4e81f32d3429a8697068a1a6c41189d513a61bac67189f519f2146c6e28d751b6a27645f185ad17f61bb436388350b0e30c451c886b10b634fc5db8ced078e08c418a8d4b01f10f865a685350d2e276c4d789d513a62f441a2869b1046275c0a7829f0dd6338c6b88d3713ea33e428d8dc51c1635d46da8de114fa2f8c2d68bfb0dda1b1c41a8587186228e4435885b1a7e2edc67683c707c230246b38694876304cc22e83b087c334dc6ba831514590f1e5a68a4719a635aa1d8c5a11112004c450425b93a22734155813904b634b43a389390a422014338860f118e12f44178217127d096e12d801b0032005c1c3c28513f5096e4e88139139a0aac6c589db135e1cb44ec825b08ba14541e389cd04b60e1c0a983b113a10f1e4eb8cf31076264c4ac8547017224a437482ef0b52282a1d8c2850761096e4e889cd0556362c4ed89af0e5a27641f0883b13262c144e9825b154e07f431f894d18b1096e4ec8d8713a227546c589db135e0f84679883b18aa274c6a586eb19c625643a08de119f227d428d8b631a2a1a5c4e68e0b1aea36d45a68d1314f625c434d888b1472208c3638b8b138a1ac423e82850272143c155841f19a60ad412d860f0846147c1e384a288fb214c69a875510d6304a1e3c5630aba18141e343e19bc233e44ea89f513a2361c28d8b631a2a1a5c4e682ab1b16276c4d7872d1c1635d46da89d913ae34dc6b8847d13a6338c0fe86eb029e352c1f08bd1060e1a6c44588230d8e20d42c388530eaa1ce45638b031ada35644358a3919062f8c69284af154e213c4a6875d130e18fa3aec9d50f761de44d7872d0ee2276437a878312ae1dac12e877b0eb92e364eb8479118e1f5c1cf8cb288fb34dc4eb8de119f227d46e28b631a2a1a5c4e68d75169a334c6898a7b0d36222c4118ce312e228e46a5823108f925c65e88b908b5325c42d48447193519464ed89d91076194215ac39f0569278e23c8d7f118e2f1c15a447d862a03e212dc4bd0d96183c12d847c8ca3276c4d789d919e631544ac8a1888470a140a782db05aa32644f1813680cb275c5148521083e276c338814b008e045c16e807f19aa29e403282e105b632d421184790b110f864ea87bb1ac2358c1f28315167e0f840da87fd103e06b42db85230ca128c64ab8b8c86bb107c514835c9433148450c48a189e22284518454183b61502312c9d511d61eec2fb8c9719a20bf42ec8adf19b21894485479382461e4c263849d05b9362e47989d098970b6c0e14bff9756312a0afc15f17fd362616d85f286bb124416e435586ba)) (q (ReplayFast.packedGroup 6 0xe7451a42238ab234dc0f586811a7e266c6038d3d167d06f64e881bd13ae117427881cf02ba09fc04341ef8ad2073c41c8ae282f7215c1b9839102f506f64eb89d1037a073c4ea89d30f76273c4ab8d370dd633e46718b4b0a6a306c18d84cb1a722a6436388350b0e275c2b48c2317c2272c5e88127194e09fc41c8bf30b5a2b540f786f5135e24f4187867b05aa0b6c14a41ef98b630444ea89d304fe073c3dd895713ae07bc2d2827115c61bec54f82d516d507be28d8dc518b627544e9827f024e1eec4ab8de119c6275c2b48db50446059423c89071542333c69481ef1aea0ff441f849308de00ba0f7caed03dd0a5656d809e82cb049c3c58adf17522dac0b28d88844709fc09381cf0ad209c457186fb05aa19ea0f8c59d0a8107be69b80ec83d7352c2ac8d550ac61a020dec9db073a11c20d8c8131531001e00389d1029e1b5a0d6c9cd054e32e20d3c1b9054e35ca0ccc55f17a906365e88129060e0d145b18b4d03170fa40b5833082f737146da851b0c7d05e64ea88eb132905de21e859706a103ee07d89da82ab04e414f8521144232b437b414b8cca2b3a099c669159d048e4d184fa81db33e46a580ed13b103ee4d68849132d03b66768ce51a06156437480e78eaa34fc4388c07095a34f46af80cf167e1ce205cc2eb097502d651e8a66814b1204067409398221a7a00ac9d5139a005438440858f9e376434c885715521d546dc838b1b8e141a037c2ef06fd01966f0869880bb0bac165405393b221fc29b4043956a2c5c3758ae880470c544cc401987ba0f7c4f24007800e014c4ec80190052274a00dc9db134233ca00cc01b139a00641538cb88037273402989d513b2001c52b801901da274404980e707d6020c0604019800e00644e8801b1a5a194200dc00713b2006402989b7106e03ec4ed890515fa19e44ea858d13a500664e682a7029e0a140ed86dc800f275c02989d9008619d400c847908ba117c527846308c2276c4db88490e5a1aac4cb89d1131a256409c80070a42274c25b87c30b9a22cc174841f0ce201bc05282e1116a2e34091847f031a0554273812d00ba346a003c9d90086014c00c845f13b611744db84790e5a118c4eb89d5083e274c2e6814f010a001c2918adf1812062c16d808914aa2e32003c9d700a6010c00c845d13aa107c231845f13b61f3433a89d9136e1cb44e985cd08f2006c042884913a20a7c3be8285029e15ac09c899712b2293c47284b71996069c17781bd116a1fdc00382db0d822e34011888c80bb0b5c259401b8f9a276c4248997134622cc36a401993ae00644e9804300a627644db801b0e5a173420f8a290ce2274409c80a500ba053c14f8133026e2704042839900fe1fb40328217143101be4eb839900dd01763388a290a420e74651857903d622f455e807908a5006e4eb801913b619c42ce81f0803300641d889d08033014c4ec89d500ba00646a689d2803302d400b801900360e1a05ac9d90086014c33a805d136621244e8813913aa1f3447289d7083e1cb46c3814f050a0a7c09980850c1e02d42b687d7153a12f42e8852305de1d5c2d581ef00a2210c19885b7011618bc0bd8183095502d64ea89d913a618944ab80b4810b275c042806f14aa0e6205ac9d9016a02e2037c06f13ad02e609c8c970c1e052c34a8213097902d6291862480df021403780c080bb275c4ed8aed13a1010e02989d9139a02e423c845f149e118c23089db135e21244cb89d112b204e40218521127212dc17488b5190e0544384404380a602e422f89db08f211744d789d1027227344ea87cd0ad6010c0bc80b908f2117402989d50ad61f344ec845f13b626bc4e88139139a0aac39689d719a60174291851f0a4a139c2ec8c0905c2275c16d845f13b621242348b8d009223040d8840508020a540bb405d93ae273405c845f13b611744d7805313b221244ea88e10f9a334c23c856b083e274409c82ab132e25642308a4f096e33c4177805100921fd4463807f012a0e9402e80c1016a088c29580f313a60b8409f881f05fa0bc42e482f3072a0f9a021c2ab0372010c57584e7036105de67f83d2817305dc56980b882ef02e40cc88228173208c6c389d713aa12740bb84f1184202e400b801b031505de02989d913aa275c41189cd02ee06b46a689d282ef208c4e689d502f227646c3805313ae1cb44ea841f02ee148c2b489d31b0e275c02989b319a6183c20f85d70946176456f890b05ee108c4e840b980a627344d989d91092361c4eb841f0e5a05e461084f10a2a175c517856d168a02e20d6c0ef050a2d5a0bcc05313b235344e941779366212466981ad109226cc0a6815119a6183c2aa8cd30c1e175c251817702f232fa0d6c60f0aaa175c64b85d9004206b437a8c3c8aab14c44e889590dcd12766c389d71962127400b8019070d127602989d9104627344ea8d8713ae32c42aa841f10aa32645178123098e053c142849d11da00b42ca48559a9a274a412c8b514e20b82411c9cd054e0a140a789db03b61b72408c4b3198d1fce6a586e88d43215c63483730d41180e25686028fcb0bac660479593ea1b823aecd551abe2fc20afc9f502bd188e43a86228e732344240472b89020d5a37bc9c10d9519fe67c89d5106a19fc4e246e98ab235543aa85470d4321c458184ad0f9e180e0678dd90c05) (ReplayFast.packedGroup 6 0x2d8c19743d393b220ec60d8b4b1a72308c6188c3913a216fc0bd8c6713a627440e78c3100b2306c5f089cf1696272c5e8846f0b5a20c41e98ccf12da26ec5b18b61003a0b2c5f3856d0c6a08dc3a2439593ae15a441c8a2907290d365a5834d13950cbe5f089cf16962f442d683d283c3215c5548755065d05ee4e583eb13a205ec51a8b3b13b2274c2e681f5139905ee4ec83eb13a2272c0bd89d30b9a1a9c4e6417b87d627444ec8059139607841f589d113b201644e5817b0ad220e44e985cd139a28a41ef417b84fe27440e789d90e82306c5a58d39184614d418d8a9919be132c1bc882b07d6352c4e58a5719f61a7c21e88bb024e378469a85e3133605ec6aa8d3f13a617344e68073156e2b540fd8c071a0633b467141e193ae274c2e689cd145228441ef407393a633ec02c89cb03c2338c6768d03180e34f42fc801d93a20a840e7801d003e01cc5118a5e88e317645d8446f84fe073c23743eb9aea306c5a58d39184614d418d8a9919be132c1bc882b13a227646f08db500b2146c0e7827f1a96338c6768dc5184a10f41f5847113ae34dc2b48839194e28a46198cc515b604dc2ac80410d020c544cd44719aea36d43a0846f10a634d42a4868087d709fc0e781270aae117c1f58b8f0af22b54192815b11a601041078c5688df049c65d83bd079225ca234cb4b1a3e272a229c6f51286253c066443d9a7626e2211c5870d6234d46b28d3d173d0f9e60d8d651a7a35741278bef1a550f7e0e7839487bb05ac4e382de87a72f441e9439584fe31320dec22503790d364e68b6114ea29a202cc05908ea2742133c95b1a420d320dec07303f5052e3a08aa910ed02165fe8084826734bc69f40598266273c4ea89571396052c4e6865f0f02016413389d880b3273c1ca88fb139627540de8133135e1bd44c789d1029627344ab8b470c021e0432f8a9513021dd402c8197128227644e687810cbe18043c186b513421ada02cc98f135e23ec4e589cd0cbe276441d85890c6201643cf43959396052c4e689d50266273c4ab87810cbe0e5413389d8872b27544e689cf12ae1bd432f89af152a0a441878395120e26c44ec4395824e27444ea83950ada155c2c489d8872b073c56a839502ba2b145eb43959a4a274a0a5c13313aa052c4e7858313a5052e4e88133135e273c37a89d512ae272c0de814b13a61bcc69288cb0f760cc423c8aa7126e1cd4422862b061e09fc4a18949072a1bd44d7827f13aa255c18789d313a2272c09388cb0e9e1a4c0ad83dd14222dac16a813687bb276464984e4872b1dac0e7876f13b21e0c36884e516d60f2c5d6435192b21b320fac45f0b3a09fc5bf8d49001a31d20a5c7bf13a104ce4e8814b03ea169409988fb139e27544ab827f13a6195c37d827085e32734176864115de13da116c62b108d07d60a585a302ba274413f82708297273c099814b13aa255c19c89d2829727440e785a105ad04ce4ea82f1045a169428d81f51a6a2d2c29a8c1b063634e454c8c5b1822308c6188c3913a216fc5b88ce5037a272c09984e10b3a35d46f08db5185219fc2c389d90e82215c3aa8dc510e212b406784810d3237643e78b031a96266a099c22d026616746ba8b6305e216944e78de1169614d460d831b1a72316c6148a99182219fc0fa8d350b0e308c5f089d1186216fc61c8b7119ca2f446e285ad07ba33bc1ca8d3f0a3636d46a586e88267272c4ea81bd045a0bc42d289cf139a1f344ab89d118561bec19089d911c2052c099432f9b720d42116cc5b18362d2c4e583df14ea08b44e881630d4e2d82116c1f51a6a0bc419783df07ce37845b08bd117c22d2c4e58a750b6614d460d831b1532316c6088d751b6a30a433f8587037a273c1ee822c87d7117c5bf8d4887cf1a9c4e843df939a1a9c4e8422d99de2d9469f8ce5074208b2092c125098e24ba116c51b102a158c58189d91a961d042ac878715520e3c6dc875504590cbe0de89cb13aa13844e686a713a104ce099833082f736d40bd42f18b4227440e782d685970fcc19741f593aa0bc40fa89cf12ae0b2c2d2833913a50b2e0fa82f113aa274c13f88fb139e255c32b86fb1a0e09ba0fac1f505e216942b489cf13aa255c0de89cb059607d417885a5139e27544ab81bd13a61eec1ef89d08597273413f812713a627643dd816b18ee274460a8cbb0cb60f2c165867a87bf049c13f856916de32ec37d88b883eb27542b489d30f7609fc4e78957037a27445f98271197607bc37d8a9f079611840fa438b84662f6a178c9d1039e02620dec1bd07be0bc44eb838b13b627544e789570dea0e744e987bb08be2a2c4cf891e87bf275c1c589db0b36076c2ad839d0a890f4e5a589cb07a620c218ccdc510ea371c6ed848f019e0c6424043dd93a216fc6188c1b1696272c4ff8ba107a726ec3488a8303d21a3a1d8caa9186e146c311438b85e206f44ea89cf0b06274a04cc15d04fe15a4278809907150bc617889d713b6076c2ce8532872b2edc4e9438b82ba09fc0938ac515aa04321c3c7890d922cfa1a8c5ef06870e2c30142cb939e1bec3788b6d054a090a0b1c2cb17a2058a179c9cf13aa2eec4e642f193a606f44ea89cf05e2255c4a387bb0672149c13f85a50df609c44e842f193a216840ae827f04e10b5e13f8342845b0e2c43d85ef04590b2e63589d0852b))))) (q (q (q (ReplayFast.packedGroup 6 0x274c03389af025e37845e889d11a9a35d43dd852917c6306c1a28c230a6a0c6c54c8cdf19c630c461c85bf0b5a20c46338c3319da371411c86c7138a161c28d8aed0fe6027c69f8b611ad104be01783e713a103860178d1d13a1021e01789cd010e13544ed4087810e276201ac03511d9021e01789f508f611c44d7806713a61eec6f089cd0a361bac6718db5169614d460d82390636272c6a68d75025e1d044e88c31185a16fc3638d4b029a05945e883451846337c61c89c501c211e453e8be3035216b467c88311716319c3588073010e34d2070cce3169614d460d8239063630b4363806708e211ec0978bd1068a308c66f89c5186230e40b2814d005e27346a589d1055608c42df89d30e82272c6a68d75135e37845b1851b1b6a021c69a858710a61d546e28871095a033c24086991bb21f3c581899b186621ac633804f087e148441780e10d21021e508808682cb00bc46789d0829b00bc26a89cc825f11c44e9806708f6273401789d708fe27445088086813f26bc5088d4d1aea378428d8db5013e06a46e280ec813f15a409389af0f761bd44ab830f0cf609fc16d82d5195e027a043c2ab029a04e42b489af0f7609fc0a7826917e6021c23c88c714fa0594024869c810f15a40938ad5010e176429488ad192e0f4c09781b51aee0b7223fc02f119e274223dc9cd0f7e2742238c02f139a053c61589d087cf168446743e189f2126c25080d5099e0b820a6c14d023d019e01789d500ce14840a783e107ce0994023813913a10f9e0178d1d13a10f8646789d080cf019c23a89d080cf00bc0a789d9005e27541f389af19c6274c1f085210a3633ec6da8b4b0a6a306c11c831b13961d040938ad304fe37842388a75005235d45e8834518462a6436389d11862337c2df81390462073c14f8177119e30e46738b8b0b3a163c21180671b8a34d46a588530eaa21c425680cf09021a646ec87cf1606266c2f18c7f18ce35943488a5f16c111c64ea88070a4227340d6804f087e0a9c41280af1afa27421f3c02f1a3a27420f8c1f113b5064613f814f03210f864eb89d5005e14844e8829f119e05dc2c7806680e7351c03943d385aa1842116cb3b075231f2111c65f0dfe0c4c27e822c83d707ac6c28222813f134c04f436398360d8a1e3c27f08f50d8e2e08266805f00bc4e942398636132a018c9cd087e118c46389c3009600c41f0836280632734018864482f70f1c388402f93b2272c02c817b07a600bc1f389d1139e16942c7859700ce275c465827f02d620ec11c860111d6255c3dd8c770246305432d862b0c86228c30d84710df6139c54f852709ca25244a186d118060fca238cb6f18f62db211cc17b13a201642c7859700ce34d467d8239139605ec1e9802f07ce16946e289d100b2163c2cb80671a6a2d2c29a8c1b063634e454c84cb184616744eb8cdf06f2339c2c385cd1aea1d046f0851b1b6a215c3aa8871095a033c24086991bb21f3c5818d4b133508e660d8b4b1a72308c6188c390a6a0c6c54c8cdf17c22f442d689cf04722e2c671446f896e293c25a406784fe049c0e785691452078441c8067141e331409b822f03fa01045cf860f05d20b6c24c830909f200621f3c59d13b507862b48a2903c108e66a383e718fd00be0bd802f0b3a276a0f0c83915b500be01789d8811f00f40c3407399da266c6818b03180e2ff40f0402f87a605ec2d2827f024e273402c89cf139610fc4e881cf054201cc4ab802f011e049c2b48619141e019c2498164811f275c465883b047211e400e860f093a0c3c2508a1d0ada0b8c047834917460cc441782cf05ea11bc1af423992ae349423f878a80e727344e885bf00b205ec2cb858f0b3a0f4c2d28b631bc2146c6da8c1b169634e4611853506362a6426589cf139633ec1ef89d71a6a232c3a08c3119be30e4197837919ce319c2c38d4710ae11c423c8dc5047201cc69f8c6906e621c425680cf09021a646ec87cf0722352c6aa42399b8a163c2cb83df1a6a33ec5d281cf0b3a169413f81271bc2146c6da8bf315aa08e425d858f0b2e07f421f85a5080a100c3e1836b008a012c2f9860f105e0b944f58523091e04da25dcd750d4234fc6038d0319da338a238c059139a05ec2c7859713a20f7c69a8b4b0a6a306c18d8d391532132c6118cdf06f2339c2c389d70e8233ec2df8c3118722d8c1978c671a8e215c4e588cb0b3a0f4c2d28de10a3636d44e78dc508e201cc69f8c6906e621c425680cf09021a646ec87cf0722352c6aa44718b1e165c1ef8d3519f60a845d281cf0b3a09fc0938de10a3636d45f98ad503fa08e425d843f024e10143e1847106d601142f9860f05d212841b685231572139c5b644bb9aea1a8469f8c071a0633b4671449d8df61bd4615449388f2325a247c2f705f111fe37d8b6c88df025409b43df839e10fc13f81270ad228a441c83df141d0c061808c888793073c21f827f024e284465d83bd198a0f24207443d85d20c221efc137198a0f7a1f5c38713350f7e0fe804b06d50f4e2d0817a86cf2734022803106cd0e5621f831683d72c5c2ac868103d626f44cd417b82f62b4c02c434d907627620bdc9d102f6159c4ed417b9696306c61889d10b7e34e46118c3902f6319c1a681cf00b20e544e88c1b169634e46118c31187216fc0bd8c6713b2272c1e989d30b9a) (q (ReplayFast.packedGroup 6 0x2dcc3cb85f905ea1be45e8895d1666352c00a834519f60e345f0888b184e20d41bb8c110b0e01ca026c00f037605ec2d289d91396274c0ff89d713a228a41068d4b0a36371400781bb02f616942d089d91396274c61881ff1a6e29d40768db513a237846ba8c5b19c62d2c29a8b61035e2d8428d8dc5001e06ec0bd85a50b4227644e589d303fe34dc4eb8a7501da36d44e88de10b2e163c6ba8c5b19c62d2c29a814f13ea0a7c290813902be09dc023888b184e0a4413d8c11138a161c02681390a4205ac4ed83e90ef21bc438287030e0213cc5c489970c8e25644d189a1152e250c36582210d6e293c04b85b5096e237417484b304821e32026c78b12ae1c343858cfb171601342b9838318fe1fcc5e88d3f170a2ffa026c521029e0a7c09c80471452302c2cb858f0d9608840318229149e025c25b84f705d2111c45a82e11616013411f8353068e0e7c207819308b106be5f08d39035e06c46138c3918221c3c4e28ced1866161c0a687f30eaa34fc4388c0d095a033c24086991bb21f3c581899b1ac2358c1f2889117ce2f4419d420d85422db45088ada81cf34dc6768c331a06053407387f283ff05ac4ed83e90c72232c4c9883b0b12265c2288b3107ba1e5c4348c3e82f727640bd89d513a61eec0dd800f13b6272c4e88b9d139a0bc40ff417b93a6003c0dd89d913a22e740bd8a29126209fc1068ae281472e2c69b8ced1866028a0bdc9cd139605ac4ed83e913ae18e44658993107624ac2c48a9b16421f5447489ab0342219443686d9086a18840bd85f517be16d20facb65065e2e820ddc9cf1a3a2742076c00f13a627640dd80ed13b626442d285a10b121cc40fa40ed9396274c0dd89d9001e276c4e88b9d139a03b44ec89cb13a627444ce8a29050e289c56d820d12610a1e4e8827f04e103b64ea82f101d9083609385690d0e020410641f593b626442c4872f168106ee4e78d1d13a102764e7829f013a04e45148a2114c204dc0dd807b05c2183c17482db19fe0c2425b837b142907ae514813683d326b45e541358cc225d2076c7bb03fd028e68181ea801f03b4007859f135e028a076c9d115da04d44e589d301da003c2cf847f13a22e744e6896f13ae03fc3cb8d1d139e05ac36c83e913b104d64e980ed08fe003c4b789d913a2167c5ce89cd026a258c4d58aed02f7053c4e78ba913961de44eb81f50c72232c2f585f511d2136c4988777054a2b2c0bd4135801e167c09a41a793ae117c2bc86cf1a4d021e20e82870619003e0d380ed010e272c00789d513a607a44ec89d10b0615e422f83750b3215dc4eb88cb09de21745e143758de61cb43b88d250ef21eec37a896706622a9c294876b15da0e144a18c9313ad07a64e7816513a1015e5238056810f274404381a713a6003c07689cb104227340f489d905e30fa44ea87bb02d61d5c3d386d883d3021c00789d513a220844e989cb13b21eec2ce81fe8347068c0f441ff939a2754475860117a61ff40f4c1e905e107d64eb88cb0869021e4e88087139d069e2ce80a282ab272c32f88d88147117c4e88579092902160a781a6801f003c076808507a627444e989cb13b2117c2bc88cb15da34041ba80a3151207d44e640a3939e053c0aa408588ea2742007c9d907a603b4247899309de316c4e889cb13a6232c31c8ce3169614d42ce8821139a2d8453a85cd17a20d145c2806b0d361bb426586c71822271404284f108ca057419184e90a16028c0078411077207fa042c9d3010a13bc465863915da27a2042cdb5104227342ce899309de316c4e988cb0c7237146518aed0a3634d407f8b210fa6161c3cb8d4b092637844e985cd1aea0fa4671816b16e6305436c8bab12ae33b46198cfb1a060212249c9cf029e13d2247c47513a1028e0ae84f1014613a223fc1f104fe292a23dcb4b1a72272c5648bfb16ee2dd452386c517cd11c65e88d788823057428c8323073a16642088409083a0f9e14b8c3513c907fe2a681fe810b174c28b899b01090f4e4eb8aed13a103b62ce80ec852b1bfc3e38934849b20542c2422d98c6158a0a6cd4b0ab103b64e88579139600bc0a681d113a603b4045827f0f95088e0248aba829b0a544e840ed93ae13bc11540e19396273453a8b611696308c0af81ae813f0b2c4eb40878aae16741168c52810b2c0c603808480cf34f41268382805f00bc23a89d0805f27646718b4b0a6a306c11c831b185a1b1c03380e1013e05345e883451846337c4e289d113a6088c2ec827f01da34d42c3802f029e2b1414f81cf07a630c461c8de1010e272c4d787bb046204e42df8c911aea29d428d8db50e8237146a588530eaa21c425680cf09021a646ec87cf1606266c619886b18ce14843488b610352297c3318a7c87a700bc0b289d08447019c070809f029a274c04389cb13b206d64d7865d0cbe31dc11184fd0d0617f4315884282cb1674467414d805e0f9c4e8412f93421aba076cb6b079632ea04fc9d913a200bc4eb8569013e17645b582db1555027e69b8ce3169614d460d82390636272c017806713a6021c070812f17a20d1454c86c71846274466f89c50b0e30c461c8d4d1aea16fc6f089af0f7627d453a851b1b6a14a46e28be30b5a20c46338ced1866027c22f87f301da34fc0d48b6516c206ca04fcb4b1b6a00bc4e5808714ea275c69b89f501c2) (ReplayFast.packedGroup 6 0x274c03489d50dd633e46718b4b0a6a306c11c831b139e2f8c3ca8a990d8e20d46118061001e276c01788fb002a26bc4fa8bd10b5a0d8c5c586b10b82251c0cb8ba90dfa21842918d75052a272c4e88c310b7e04e44188c6700862aec1558aeb0092276434a8a5f00e61e64279801f142213f43da8959118e31ca021cce319f22e2c030800f005e00545e88c1b1696272c4e68b6114ea169c1d089d91a5e35044ea804313a637144a389db1bc206d469b824d00c501a64ec89cf13a20054017800f13b601844d789cb00e6274c46785970b1e273c0a789db165629840d581b7013901864ec89cb002a018400789db13a6353456989d480c327443df806113962734034802f001e276c544801480c3005400789db135e274c56989cb139a01a40178015001e028c19689d113b61cb44e7829f02a627641f489d50a2a117408b81390d2a11542688cad0f7a0cc4371858912b215f42b9852f13262ca44eb841500c2325a051c9cf0b422aca04ccb3f133501a64ec8015001e15c44e887bf00d101ce4e989db13ae232c41d80190f42263c1a480a280d3005400789db135e272c007801500d2273432f89d90f02077c4ed89d30132275c03988cb131e1e8441d819b069200641ee886915c901a62d080688147251c4528ae50e6621a45c4865906fd01a603489cf054e09fc0b340819a9615644ec8b4b1396028c34083eb06ed01a64e589cd14ea2d840408cf919c62d2c29a8bd1068a1a6c26589cf13ea2f8c2d68bfb0dda1b1c4e989d50dd620d46a589d91aea005400789d1186228e41bb8b8b1a5e1ac4021855900d227444e781390a2a003c4ec8153002a15c414f812704620e2c656810c80d3275c69a899d0e8234fc0d9899b1aaa0e845818aa90f0e0e4c1c78dbb00d217bc18c4081939e0c8c559407393ae20ec4c782ca80d326bc4ed40639a6e34bc69f822d029a2c0c1c9806280cf2a3435740638a3603b200cc9d7131e1d0a00ac01502ba09fc2d0826e802b00544e9800f13b600bc00c87c3135a330c4e78bb3175209fc4e58277054e27342e689d880b335940334019802a006402c8d1d13a10066031807313ae005413f8127169228a40f08a0f00d2020413b80a113a204dc1078213198a0a8c0208271173e183c2c782db05d212dc0fe850d00320c22039c9d3002a00bc00789db11f637844ec8d7504fe316c6718b4b0a6a306c11c850306361d044c7812701c20f1c4e78d3901fa2a646118cfb18222e2c4e289d1186216fc5ce83c9084630e45b885a51a6a33b42bf8c331a0606f442b8c0700e5038600a802f001e276c47d812713b21d044e58de11aea09fc62d8ce3169614d460d82390a060c6c4e68b6101c229d43768c11138a04d44e7816319da309469d89d10b7e30c40fa8b1710ae052c2d285970b1e2d9c039861919760e2c5078a2903c20f141e5808103fa04dc02082e10c1e10f20a5c9d10e8237846e28d751a96266c58183930762355469f8d35145207ba09acd1d13a103f647d87bb1a32330c2d28b3481db30dc31185a5068501ce3a08d351a7e31a46a58b031aaa0e4c0a540638b420b5a00ac9d9002a018c4ea89d313a2003c4ed89cb01da03f44ea88e10f7219a433281350b4a1684198895d0c8e06843d38073101903f64d68a6481db273c4e8814f053e10b2039c7e90a09018e07e807313a2003c4ed801513b221244e589d3117e302c4d687c30b9a22bc4e6843f173a100c202815f00c60bdc398835d012e21bc47c8baf009607ac4eb406393a6003c4ed8015139627644d689d10b9a0cc4076806282bf22fc2e689cd087e0bd42f486f9099a014447c809503d60b744638d01143d03f64e580150cca19a400789db13a219844d689d30662018c076c9cd14520832039c9d1001e00544ec89cb13a6276c2e681a91399018e03189da80d731fc6198d651aba2fbc5d5406393ae28dc3cb8be4802b27444e9806b13aa1eec3758cf9001e276c00a851b1b8a23ec6da8a8f00c635d462d8ce3169614d44e589d903161ff44e68b63173a16846f08bd1031a1a6c2658503106a01cc68e89d080e72f842d6847b0dda30445c586b100e627345ce85a11bc2316c6718741186230e43878ced1a5e2c5c42b875510e212b406784810d3237643e78b031a96266a039cd3710d61fcc0a68d3f0eaa34bc43884ad019e120434c8dd90f9e2c0c6a5899b070e1eb44dd8aa280d7005423c800f13b6272c03189d313b2062c4e8806b139a2e742cb858f15a62d8c6e288fb151e35d462d8bd1031a01cc514820c80e7338c5a585350d36132c2818be10b5a11ec3768c11138a378428d8db513b6274c4e589d71a6a18e44658741132620ec2c38d01164218dc4748c3116e622145d58ced18661a8469f8c0d06762ddc5ba8a470f121a3c30782fd09460b842af82e906120df407e406b939a0a84290814f009e06b409c882f008f011c4124063939e274414f814f16d9005600789db13a6272c0dd817b0b4a168400a89d512ae1e2c4ec89d100c612744e6406393aa255c3dd83e90eae1e9c4f6404d80d630e200ac0ed1b6a06ec0bd85a50b4227644e8804d139a0a8462d851b18160054514820c802b2d8c00789db13a6272c3bc8de11aea338c5a5853513ae34d431c88cb0e82264c41d857f0b12265c6028451164218dc07f8c31044e24ac4d189a11712))) (q (q (ReplayFast.packedGroup 6 0x1804475814b057e274c2a787bb1b060e8c3d381a30e5a26bc12087af02ba3494294890710661fbc2d888471649068e00389cf13aa255c300890902960afc475854f0c820bec3dd85f704720a1467085af0ed22e740d1852709ba16d428086bd086a2d5c20f888d092205cc5ac424193aa23ac4ed8007139e255c12089db135e1cb44c9883b0b122bf441982428483275c6b882f3065620cc333423f8b0608e437d85ae847323ec4ab858319c2195a0a9cb3702a508b656e8d3308f224ea0d3c1e7034d08a613e8b38844f276c4d68841132d08860f38412841b120428d806483ff230c5524121836a048421a41f593fa2d844e68c3113a22fc42bd85ec83c72cdc61981778eaa266c58180a59b8a146c052411798fe078a086cd51021a045c0bb40ad81161a2405641f3960e0d0460e89450dbd06d60da89d683df2a740f441eb9a6a30cc4fe8d3513ae266c2a3875d0bc102462788127012227220f1c10d17e2078a0f4cadd1579078e116817683c3077c387404d97a201320efc10b13762fa20decd1913a906ee19d8370836b22dc2c841b392da27845b941af98d22f242b1416186960c2202cc24900b1042e5b083070216273208cc46702c204620d6c959132d002e48d800a8357204c005419d81fa204a0cdcd4518d630bc19e41979aca34f41274117933608b43a081168327025c034417b933605da0a9c75502a505de3aa8b030149058e2e589ce82bf038459b8c331ac2358c1f28d431755011e02389da81cf0dc42f640af815e2d3c07340a58f9e16a4052415596060e4c5f888711aaa0552052c0e900ca02920a9c99b10e22c0c07487cf02a5055655480e9186e054e032872a829b117c1e1414b854a1e0449841358de21294185412f860a2572091c5351a721a6c54c8c3106d2013451c825312b5045e69b8bf0821b352c07340118a3a0a8c0bb400d801a004207ecca51a2a2faa032cdd900c903b66778c2481d3378425640e783e61562070c5870ab102be0f98856815b33244e540a386ce2752010c02107b1021e2c78086813b078c605409991de048a042c73106b9004e009819c81033044614867e80e7026458140698782019e3ed88a880c72fd45fb81c70c99018643288690a09015e4d289da803b1b442598a84802f005c00e4047908a3012021c7a716ba28c201ac03d006900c6278845d14b100be47d81e8801f003c0e789d0802b276c03387b4801f274c4e5800f002a0184017803100862762018c03113b1010e3e1866b117e276c3bc872d0ee226bc4248d4d0b9a22bc4ea89cd11c6235c02184530dea2f143bd8810808706a44e84031801e276c03089d3139600bc3bc80150e5a1dc44d7803113aa1eec02186f51512349437989570a521e0c553890713a20cc427989430ed618a44a6877b07c6025c0238987025d011e4ea84eb0b9e0e8c02880e88087273c017800f002a15c44ed872d135e274c01880631aea272c3b889d1008611e45538907022e011c4e789cb001e0054030802f006227544ed8d7500862a9c4fa89af13a21cb414f8905120e11e467c89d30dd6338c5a5853517c61e5434d84cb03621b1c41a8c310ae2146c6e280631b6a378437f831317a213cc1f4894d0b5a27345b180971472294c1da8b8b1a96256409e857d0d6233cc2988d3701ce21ac1bb8081010a163c02b40478ed609743de833109e60bdc1f4894d139a025c0428a5312b214c43c9801d192d010e67c89d313aa1bac6718b4b0a6a273c5f187950d36132c0d886c7106a30c44e8802f001e018400a857113b61cb44d7851b1b8a1eec6da89cb0ef21dc46f0858911e2264c4c38bd11a6e27d42d68587147221ac3f98d3f1a5e0b641c6837716c61cf40aa403193960054017800f13b6010c54489cd087e274c03189af14521dc439686f513a200c4553876b1816011c17a87bd05ba014404a88f8808f241c21f833109e60bdc4a6806903d500c64e8802f001e018400a857113a6276c4d780430a36272c5448b630e5a1bd46e280631b6a35d43bc8de119c62d2c2c48d250f16264c4c38cfb129e255469b838d008e2f8469c8ac90362345c66f86c7138a161c03989db13961de43c589550b12261c4a7838d16962d8c29187d7186227444e68bd106ee333c666801d142200c464b40739a96039a034c04b0d45011e29189cd087e013c1538747066a3314023404393a206a44e889cf005e003c00a89db13a6272c4e683e9053e01a419880430f7901a66a58ce3169614d44e78be30f2a1a6c26581b10d8e00bc2348b611396273453a8ad9138a003c4ed801500c226bc3968589132634dc2c389d1053e053c66d89f50ae236d4203851b062a2f446ba88530eaa30c44e889db135e378467183771866266c58185a9095a033c24086991bb237143e7406393b61cb44d789cb13ae264c31c80ad19e620ec2c488e906622a9c436894c80870144122402f801e276c00a806113a6272c01788fb00862b844ec89db1a9a17344ea89d103522732021c9d9005e003c4ed801500c226bc47d89d3128e0a540218cc30f8213f42c489cb0b060c9c03189d500e627441ca858f0b2e0f7a023c9d5029e013c1538139015e011a031c98311f626bc37a878b12aa253c4a3829519861f0427e89cd0cbe1e0454a898903be0efc35a88dd0a721c1c49385610a7e0bb436d8b408087) (ReplayFast.packedGroup 6 0x146c4c9828504e21bec670809913760bf40fc823f128e23ec3d08cc30c1a33ec29387fb1b8a1f844d4887d11022f4429188f703e6013421f80d106c905566da8dc518b6068a032c007139e276c04389d90036187c4e880f513a605345a6812b1aea275c28d87411a6a338462d8d4b137601946da8ce31b8a068a0a6c9d701fe0fa40b587970db1019662d8007139e021c4ed89d90036274430f80f513a604ac0328b61194a06c46088d15184e35d44eb851b0e8234d467080991a9626ec11f88fb122e330c3258cfb19ce37145a689a9122a244c59b8ce30d862f44026406596fa0c7c5ca404d97c234e40d88c1118622d84026870f1a8e266c581839310e203a41ab848100ca30dc55481f51aa904ae4eb89db135a053457e80b481eb04b44e9408781ea276c00d8007139e276430f80870dea26bc00689cd087e274c3e384b1191e10a44eb8435132633cc6248c5518b2000c4e889210c5a0e14685886d0c1e320452e875f0479021e04389d113b2276c00d861f01ea274c3e087c71662015c3e18d750f7633ec00389cf0132316c6a58be119c216bc3b4815718be275c69a89930e8218dc68b8dc50c16146c09589a9021605546da8ce30a0620d40a98c7f171630440d886e117a20c42095c0f50f8e27644eb80071a96276c00d861f0a361f0459889930c6e182c6e287411a6a1f0c6ba87bb19f6273c30a86ab1b6a062c5a685351a7206c46138c11106a054c63f8b8b19c5021e69189cc801b15c44ed801b0c3e26bc00389cf0dea2a244e889d30f821f1c0958a7f0f86006c008809d15a60c9c142841f12fe323c006839b134e021c56d802d00821ae452a888d15620d6c1a583b7075a0eec080830909460b8423c81ad045904ae09589d682ab03d44ec89d7000e352c4ed801b0c3e146c4c986370c16371461887411a6a1f0c6ba87bb19f62f8448b8b4d0a6a34e467181b1184e2f4460888350b5a2cdc5f48c6b03d627f40aa410b93ae07fc0d940f593a227644ed89d3025a275c4c98d3519c6006c142800717c2273c30f87410c6e30c468b80f51aea042c37a89af0ae22c1457b8afd1b6a371423c895915a6146c56e81b51482352c10c8b631a1634b4652860f17ce2af40d885230d8e149c2ec8bd1190628e44e2815318660ddc5a6864f143906d648289d71326001c4e789cd0f02254c41981b511ea1aa4108410b81ea35d44ed89d3025a006c30f800719c633840858db516f6352c5f089d718b6276c4c986370e8234d44e789cd16c2329468b8503036230444e2860b1b8a146c0a980c7186631fc5c58bd119f6320c30088eb08362eac40b87a516e5086648289d71326001c4e78953036a23d41f98211886a00ec4748429011906d648286f51066179c12841a397c2345c2818d39036230444e2815308e230ca085c007139e2f844e9812d13ae345c6718c5b0a06338407a8d7513b6264c00d861f0c6e182c61887411a6a08fc48b8cfb169a2f446e288351a7216b42df81b11822352c5c58b3718fe266c58183930a3621c407483570902019461b8aa91aaa2fc44fe8b7116f6042a07ac9db0036187c4e9812d13ae264c00389cf135a06d457e814d01ea19e437a8af717b2179c432838518b103d64ed89d3025a275c4c981b50006006c4d6861f15fa053405a8d0b0c1e2734150843f15a622dc1428007139e16bc37d8a6b16fa0774175846100ae2ebc54e89f1198229744d182190a4623e407a852700a21a344a189490e260b1412583fb085505364eb88b713b6264c4e389050f2e03ec4348c44825b276c00d8285000e273c20f814d010e068c4ed801b13b2187c00389cf135a2b4c51480770e5a114c02b812d139a306415a8cd6834725cc1cd839f15b609c437a89af002202746628137162a102c01686b9139a0d6c1a58a8914aa02f41db83ad0776040418484a309b225f2096c72d0dea26b404c8781025a19d419b88b313cd01de514809d15a6004404389d9083e0a142d7876916fa1bec56d83991382273403d807700fe09cc6458b5f043e084406089f7043a02ec080817302de27c43f3893d05c2148c593414d803627642b8814d0b5e1da40ab8c5e829b276c00389cf0ae2338401740c792ae33ec6e28b8b0345006e4e8801b049a0e9c1d48adb073a275c4ec8007018e2754142814d0f76274a126c01b146a27420a6c9cf0dea27544ab81e70ff209e44e682a50c022fe4475875712a628cc17982750f4e0a2c3b187530cda15e415c814d0e7d031e06389d0849314f452540c78036079c3b48a810492275400d81e70c76001c4e78c5d139a052c4848ce112ae1f644b480c684930fdc2bc8a50818f27544e789cd0c02276447586530c820a3c063424191f62a4a00dc9d1039e006a0d1cc7f02a5006e4ec8007139e242468b89d113b6275467c8285034627345b18a4114d61ebc6528571135e05740d88db513a6338c37587bb1a4a1b1c41a8dc517a2146c00d80070346274414289cd14d627544e7895713b626bc484830f0ae20ad42f882d516d5006e4eb8d35132620ec3a0801b0c6e090411c8b4d024621ac12285ff095e352c33b8d7502a509164ea87bb139e255c15f8bd28483275c4c989af13aa1eec294894912863494482878312ae1dec64984eb070a2c0460a4239935e1cb45538b528347001c4e7890913a2276c4ea8957050a)) (q (ReplayFast.packedGroup 6 0x20ec3fe8849109a213c69b8d75182a0c2c17c895d030a2c0449e830f031a338c3f781ab16f201840198b3f00e6276c0c681b080e71b1c41a8b370eaa0294581899b10d6304462d87db0841018600380030b3a276c2d089cf13a627544ec80171076275c2d2884d0f76213c4ae895706160c3c03089cd010e07b2030c41f000616744ed8007139e274c0c585e4803b2eac6678ccd0ad2325a00bc0030b4a167403c8afd13b6001c4e789d313aa27646a58c77002e0c2c6028007139e274400e89d313aa1bac67c80030b3a276c2d08007139e2f4418886f518b60634613883517c206c46088c77186227442d289570672146c6da8dc51476062c6ba8b4d0b5a338c5c5810d13fa1c3c24e81de803b12744e6401793aa274c03c80030b3a276c4ec8c770e82352c2d28afd1326001c5f08d17186227442d089cf12ae0ce46da8bd10f7601dc293818d036200744e68b631482018400380030b3a276c2d089cf13a6275403c89d90f76255c293801d139a169419c830f127a01cc019801680e7274c4ea8007000616744ed85a1139e27642d280790f76255c293801d139a0c3c04381ec80c334d431b80610c7218b45a68c1519c6048c58086c7138a21ac40c8b3713362dcc1b98377014a01cc1c8408d817602f41e683cb0202128a039c1331aa901864ea87bb13b6255c29388e913ba2c0403980610d5d021e4e989d5000e273c00185a50b4216744ed89d1056a255c19c830f15b60b545b5401d9292250c4c989d50f76273c4ab8601013223ac1d184250a02206c3f485c502f2091466e877f003901e603c8007139e274404689d5000e273c04389d713a20274016839913b204d417b82dd05aa22c2046c49d1399021e00389cf13a2021c4ea8007139e27644eb80030b3a276c09a83e91455021e24e89cc80f3001c4e780030b4a16842ce89db13a627444eb89d512ae0ce43dd893d061e02744ec8079006600b41cc808713aa276c4ab878b06720c3c3dd893d03161082043c017139901e64ea89d3000616744ed85a1000e273c2d28957067227444eb89d90f160c3c03c89cd056a021c16a8b6a810f2b6c0f64079800616744ed8007139e274c4eb818b145501de02386d280e71cbc39883310da5019615a8136802f15a400b809a80af2cdc63f8176809b27f407081170eaa34f403980a48037275c1f982ed11d200141e78432801b17643d4400393a20a140068057074e0ea456d81e704f20a8c63a89cd04520e744eb89d9009a001c4e780030dea006c2bc89d30052154422f8cc5026e10dc01686b9098201444f8813b0baa29b42918cc106b61eac032871d034d01964e7872511d901765c488f480af274451a800c809b001c4e7800d0036000c3c089d1054a079c2a889cd18320a143fc815707ee10fc6968d0b194615e4008845f157a0b8446f850d1876025463a8cc505c9000e00681db000600341428a4b03e1000e4ec8003009a01944e8404d93b2003400d8007139e275c02689d0800727444ec801b001a0a141248007139e079c62e876919c209cc48089cd054601344eb899313a60484001805700ba25ca032c00d050a092400d8007139e079c62e876919c201341398901139a0a8c4e98065000e273c00681e71212264c00d8285135a22dc02b8a67006619cc33786d90662117c0d089c70f162a6c1778523011a1444660406592e610642a8805d18a614442a587510e9207144bc405d883215440f3857908be144450b874903d212fc03c82eb026d015e0f389090c3e26b44728bd90ce619bc198857918a6117c3c5852303d201e4662805d026d013630f8c6f135a274c3e18076801b001c4e7808713760bf40d289db00362f844ec8d4b0c3e00345b18ca50356013439689af0ae227446da8dc51a1634b4569851b03f62cfc4e9806513ae34d44c98cf318922bf40d8890500ae1eec3e187c71712338c67d8d75070a1b1c41a815310da31fc0338b8b169a310451c405793b201342b8808705fa003400d8007139e27446858d2d05c2276c30f872d00ca275c62a882f0a46183c4d78cf314ba312448289a316c632945f081b118622bf469a89d3034a2cfc0fd851b15a627341508dc51b6a015c37a81ab1482352c4dd852717a2250c4a48c8314720de467189c501ea273c33c8af911ae0fec164877b0e2903d66ba815318fe30cc5c5837719f62d341af86f30325019600d800d13a2274c4e6843f191e04b2026c9d1001a2dec4e6400d93b6006c4ec861f1a96001c4e7808713762f8404c89d11a2e013437a872d135e15c400687811512015c6da8b4d15a6146c69c81b113a604b40958bd113ae34d46ba85ad0e8231244a98a39120a0cc4419841706f217ec3b6877319ce0afc2618ce3018d013600389cf010e276c4ec8d1713a2006c30f8d4b050a316c1388ce10ed21bec0ab804d13a61eec3e187c10f8e33ec6ba8c5f0db2275c69a814d0c5a1d046718b4d0a3637142818d39036230444e28b8b00ca276c3e087c7166223ec325861505860b04492816280cb36d40a98c7f1a221f7c3ee8b68809b001c4e7808713b627644e88ce10036187c6a589bb01ea275c69a874113a6146c0958d75029a2d346718155000e273c04389db13b2274407a8d3513ae1d046a58c5b0036187c4e9814d169a34e40d88c110a6a309c0328ce3138a2cdc214812b1aea) (ReplayFast.packedGroup 6 0x2cdc2fc85a50b4201846da80ed18fe266c1b980a5072235540738ce2803b006c00b89d1139a28a4039401b93b2000c2ce802113b620ec4c989d30b4a001c5f089cf050a008c5a6801d1a7218dc01a8c5b008600ec5e885ad175633344dd896d003606ca01dc03518b6010c00389cf000616942ce89d313b200840118b4d1a7230c45f08bd10b5a078201ac0030b3a276c00389cf17c216942d089d313b2352c010809900462d3400e8d39107604ac6ba8035120a11e44c98637050a274457e80170dea09ac13482650e5a254c679878104a219b44f98b8911ea17ec20b8add043200ec3b6877303f20afc4768acb0a46253c15d88e9105e12cc38b83db11ba19f43524043800e273c00185a50b3a16844e989d91a9600844ed8023169a007469c883b025635d40d88d350a6a1d040308db5184e30444158b370eaa0294581899b1866338a01ac1b113b620ec4c986371a6a14d457e874100c236d40238c49132e2e2462d89a117a2191c01a8c27182216b44a48cfb19ce2cdc3aa80a51606266c6a38bab1376042a011c9db10762bf44c983e902d6062c1ee82df132e0b1c4348c8c803b005c00389cf000616942ce85a113a627640308a29083e0a1401089d113b620ec57e85970b1e2f845a68d39008611e4482808d007600b4032813716c20bdc03d8b8911ea316c011801d17a2320a011c0030b1e165c00389cf0b4a16742d089d313b2018420f8021050a010c23c808d13a2005c514802d026e01ec019802312b22b742b48c9680472764001859d0042001c5f08b4d1a7206c42d289db10762bf44e989cf0b4201844e880171452163c2cb841f050a010c23c808d005a04dc17b8b89120a00ec47a8c5b1822338c5cb8d170d8e271404e83991382335404b830b00f601945b080b51aea00cc618851b1b6a352c6e2802319f61954475805300ea04345e889ef16e6043c0dd402393b2000c2ce8021000e2d3469c81b10b4a276c41d8afd13a6273c2d0806113a2005c514858f0b2e107c142804308f20234016813705ee2e24482803b11ea316c6088ce3172e345c36389c5006601ec30780b51aea146c6da8d4b1b8a27f4011810d05f217e429188830b7a3302021c9d900061674010800717c22d3469c81b1002e273c2d285a113a601845148d17186227444ed883b15fa165c2c7804718922e2462d8bd10c8e2cbc60883330b5a00d467d8ce700862764001859d13b6008441d85a5132e274c62189db10762bf44c988b7016a271c3cb88690e76218a021cd750086107c1428325005a056c5218a55011a0ecc4be83cb078a293c20782e902c1010e03281df0e1e1a7c011403598ee2572011c017000e273c00185a50b3a16844e989d900c228a401089d113b620ec4c9851b1b6a352c6e2813700f6338c4fe810d1a2217e43f587e90b89008600b89d7145200d401089cd005a01944e84021806a005c4eb8a29005a00845b0806513a1008600389cf00422764001859d00d635d401a8ce3005a005c4eb85a50b42274c0308a291b6a352c4e786f113b61be427986f518b62f4453789d1004604dc67d82f70f760c2c198804305f1008601a802d002e275c514802100ca2742010cb6100d600d4671802d00660a1401d801713ae001c4e780030b4a16742d089d31452107c4ed858f13a2027409b89c107320bdc03f8a7900ee316c0108905120e0172010c0030b3a276c00389cf0b4a16842c789d3002e275c20f803500760a140198ce300d627640168a2913a204dc4e0809d073201fc53c807718b62a2439687d700422a1a03bcd7513b6273c4ec80611b6a352c03b818b0f16255c67d8bd1004501de4e789d900c227444eb807b05ee35d46da8d4b13b6124408a807708f224144838b8911ea01d467d8bd1004501de4e789d900c236d46a5878b12ae33ec5e8802280eb183c4ab830f06aa33442558cc10aba05cc2868d0480d7274c4ec80030b3a276c2e68035080600b40198285002e275c51489d1026e27042b48021150d00d600b89d7145201d40018017000e273c2d2859d0b42274c4ec8061006a338c37c89db0de213cc37a8c5b17a229bc4eb8a291b6a352c0358d7500ee0fa40c58b89182a191c4e8804319f6008c0398b6080ef275c20f85e480eb273460c806513a101ce60c806480472f844e78ca51906008a035c0030b3a276c4ec89d713a6107c2e685e4806b005c4eb8a29006a273460c806513a1008e0d585031a6e008c4eb4035800616744ed8007139e275c20f803518b62a242f24035802e275c5148035183201944e8403599c634dc4eb8007139e000c2d2859d0b42274c4ec80611b6a352c4ed8be116c232940d58503006a35d45e88c8300e6062c3c5895719f6008a026c8331085008e0d88c11138a2e2c0af804d00d61d545d580a5199e3334011407393ae107c2f2404d9716146c6e289fd009a357c0864035850a005c4eb8007139e000c2d2859d0b42274c514841f13b6100c1fe84050b9a223405d8ab1011601fc56d803511da01cc03b85d9031225f403a811d05b60ba457a80fb0f1627444ac852312ae07a41b6848501b101de4ed80731a362bd404e89d080e71cc4425404d971634dc28d8dc51a8e0132030c9db198618543e387c11661005e001859d13b6005c42885a1000e273c4e989d50b4a255c19c8db50f761bac67c89d91a96)))) (q (q (ReplayFast.packedGroup 6 0x276c0348a0d004601a44ed805f131e000c4fa89cf17ee2fd44e889d30f42049c600844d140e0aca015c93d13d5005601185a113b601ec56989d513ea273c0ae89bb12da005400c89cd0076180467b87630e661cd44e9881d13b227344ea88eb0d2d00663d889d0802b274c00a808700f6057413f8279054a27d44e78ad313aa255c038815d000626ec4b68ccf13b227443d88d0d139a1804074856d17ad005604389db00f62b4c4ea89f5139e05740348bf717ea1c8439389bb12da0054075898f0d56274448187b1139a00ec51d860119ee021404789d9139a1e844c7800304fe0fcc4d089a30d6a110c5c08685005600640be83bc811f27540ae89d10f62273430089d907e623ac221828308120c9c22b408793b601a441d89d880f7073c4e84073963e034c0c740718112000c13f86130ad201cc41c8a4880d3275c0078089000609fc65d89d080bf073c4e840439076214402140558a4220ba021c9d7011215a453c88b100e2312a020c84913b500ee152878104d9008e0078023139e23cc4e84031983601ea011c02313a500ae14086bb0175008e4e8808f139a038401d802b11fa23fc336800f0006076c23c859d11f615bc07a804313b200a4067828111e6217c2a1841316fe090c2a983a707520fdc4e1801115b6039c17a802d008210dc11483e700a218f43a486b50c86015423e80690d4a185c061844711d6041401182e080571674007804301c200c40ed8909007634644ea80f5128e021c2ee829512762d9c02f898f14e6049c4e889590055017e23a89d08057003c00181db0502298c2ce855708be28d40f4805f08820e9c01587a2810f1674007804313b20384018808f139a00a40ed8909007634644ea89af03e20e9c1d48adb01f20c9401684370b3a003c0018ad703b607445c7855103da13e404340f981c226bc0f883a9074e2b6c1fb84770236274207ac04309de0eac0f840e796fe2b6c58889c30d7101564ec8043107a167400780e1011e27340148c6f0c860bdc01d80cf04c627443ac8221074e2dfc56d89c305ba1ae402a8b54807700ec4ea800f00060a040ed8557024e2b5402189d901c2023c4e689d300522e6c2a884410b3a017c56b89d105462e9410780f9138610dc1f384f9158a1ea450083e080bf1674007800303b6155c2208adb02ae056c235879b0dc900ee007800303b6155c220808f139a167407389cf019e24243a5813b01f200ec56d815b08d61b942bc89d0807700c4007800303b6167407389cf1212023c4e680cf1772255c4ec88eb0aae274c3dd82811736038456b803b13a2075402f8213000a08ec333847910661252073c16513a10386070800f074e16740ed83a919090386007800303b61674217845f13be2e3c10989d081b3000c2208ada8087003c00181db0502275c1ce855b083e0224557804307aa01c406982e101c203644ec40e18066031206cc00f0006275c1ce8043161e122400780030502275c55781db0ab60e7420f808907aa01c402180d305c2041c0848207027e023c2ce8acd01b2275c007800303b6167448c839d011e273420f8281155e156c04483d500e2010c06982e113ee17344e940d998de10340a184490896095c67a857904a900c62ce80d913aa0c8c01840d9801e039c1d383a902d220a404789cd08ca03844e7860101b2076c4ab86f50baa04ec3f88a4881d32734475871b12a2125a073c4650aae076c2ce8a1313a10386007873713a1036600781db0502023c4e6859d054a033c0b389ce819f0a943c0842e817b08dc4e8408f801e2744047859d146902864eb85f903f6220c15988030ada3272047c3a707522b6c2ce87b113a1023634487e2810f028409e814513c90036140800c80f327442df8c311836345418d8c2d00f102163b180eb0cd9020654c808080ff000c007407b93ea099a03cc307196d005e61b887501d2083400b4077806606e40c840758006075c0f2407383ae2ed2035ca91114901964d788a480c30d144b58003183501761468033011e2822029c893112a2dca023c41f017d010e4eb841f04b500ee01981cb11d900d612f8a4480470ba438f40219a8e195463f401d855a111200dcb3702f5005e1ab85a5019d004e14c82bc800f039c6714003802e274c001859d13b616842d2800717c2273c4ec8d4b00c236d4010899310761d0457e89d11862345c00d89cd16c6342c6968ca50c1e06c400e8d350c6e2f4460c8be719062fa451c83790026232c31c87790c9e03fc3ff87970046273421f859d13a216944ed883b15fa100c2028c6117b221944338227175e021423c8b310616287c3e2813700a21ca447c40239aea008c3878c5b0dea33cc62a8c49047221b450e8c93072e17644a78472804720ac59b8755014a2c0c4cd8c3319c5004e4ec80030b3a00840038be100362d8c65281b11a2e005c4e88d0b13a6276c41d8993003a18dc4e78be717a2320c51c83791a6a27345208d2d1862169457e87410b4201846da8d4b169a0ddc4158b3700460cec62d872d19e6315462489f3120a2b741708035183216744ed883b0b4a100c202867905ca2f6409b886518ca004a01acd750eaa0294581899b1866338a011c01d1a6a352c4ec80210e82000c2ce800717c2006c5b18ca50362345c00b89d11a16274c4ed883b132618dc4e78be717a2320c51c83791056) (q (ReplayFast.packedGroup 6 0x275c2df89af13ea306c39b8761014a319c618883080a7014c4ed406580ca276a035c06b13b5013602689da826b09044ed402f805e276a096c34d13b504ae5a189da825308ac4ed41239a4a276a090c4e313b5047e27289da823b18244ed411b87a2276a08bcb4113b5045665489da8227330c4ed4111901e276a087c33913b5043663b89da82172cac4ed41098642276a083c58313b5041657c89da820320cc4ed40ff94fa276a07dc4dd13b503e654d89da81ef271c4ed40f58b8e276a075c90513b503a64b289da81cf1cd44ed40e19082276a06ac8fb13b5033e48389da81871ccc4ed409f813e276205fc00f0006076422040af859e1842052c023114a36d46718c33172e02bc0d787551606029205ec4790177015467c89d91a962e2c18a80568157022c4828833066213f448689d8814f174425180a70156134c4af40ad916a064204fcd4b0e822fb204cc03314490246291878b13a5023e007828d01210236001800e810b000c686860e80db13f44ed406380c6003c35f89d080c72b4c03189cd00da021432189d8810b00fc4e78063139a1e0433a89d5010a02340428063139a00fc4e789d50c021e0415f86ef11b61f2418289d8811b1f344e689d50c02239c57385ab059a091a042c03f139e255c4ea407b824e0a3467485f3001101d61198083001101ce0bf8175053901c607b860e80db018c01f89cf02b22b4c4ea406983ba0892031c7bf13a101860938d08807f274439b800e807300e401f80c480a720ec4ec404397a225ac03084a9025100ee5f08509139d001601189db001e00142d289af008600ec1cd839f15b616bc4e8403b800a169400789d313ea273c4dd80630076010c4ec841f12da252c4b9844713aa255c66c4043801e000c01189db000a26ac4d489f5139e00ec5f3808316e6274c1408bf513ae1e74021816f02da014c4e989d70f3a26ac4d48bf717ea1c84393856d12c226145568aa50d0a030c416808d104d014e036805300d101b6400883b13b1010e007802313b600144d785a50b5e274201dc07113b22fd44fa89cf0046276c00289af001e1694356816f050209cc5fb8721135201b42b489d70e4e26ac3c785650abe15b417d81c7039a26ec4b689d3000633346678043013e23a4045829b055e1d3405d80c308320a5c4f28255055200ea038c1cf13a101b666782fb00da049c01189db000a26bc039802313b600144d782fb0386003c2d282cf00e21da44e8407380e6008c4ed8005135e003c2d2876913a101ce3088071801e00142d28b13137e0362036c02313b627d44e78bf717ea1c84393800500da01c44eb89a913561e3c4eb89d10046276c4e987a1024e003c1408003039e080c5068b8080e3003c03a8071000a003c01189db0b4a26bc67089d080e3018c01189db001e27d44e789d3000a1694547807102b61bec62f81bc80e3008c4ed8005135e003c2d285af13a101b617d81c30046276c00780050b4a263c5df89d700ea107c039839902b626bc2d789d080d3225c552406380c6008c4ed4063935a001201dc1110226096200cc9ad13b50016007800513b10056001805f0f6615b444e40098e9a08042b681dd0d5d00164e980630046276c034883b13ea273c4b689bb07e6000c13f8a77010a018c03488cb119a09fc002808300da02fa002c06300d223245fb8bf513ea273c39387210046276c46184b31076005404789f5139e25b40e18005017a01ec06a8bf717ea1134031806911921c9c390802313b6230c25988cd00e220ec4dd83f30076000c13f81c7039a2414483809913b629dc41d800304fe006423c88cb119a049c2b6898509421a144e8818309fe00243c88b3c8033341c4748801170210cc0b7889d01e6066400c4099939a02643428985060623a43578719099202b45c4891d11ea0ac42c5407b80c601a44648bf717ea27d44e787270e42008c4ed88c3096629dc46588cd107625b44dd83f30076005466780cf01062e040fb89850d0a25543c289cd00f61e2c23c8a1a819f276c41d8127000609fc05f80bb00da060c0b780cf0ada129c29d889c819f1ecc23c8036811f1ecc4c2868512aa1e143c5807b139902160428b810ada2fcc4e8408792ae139a042cd070e9901ee24e89d080c701c401189db00d220ec4fa89cf12da26ec1f9803b024e0054001827f00f6341c3ff85bb01160b8c44e874d0abe15944e9809f0f3a1e5c1768bef0c4e0c2c04284c5002a27d44e7827f0f1627444ab89d505d2004403181fd08320c2408a80be810b131423c8907093e2e242ec82f90906148c4ea882f13a101ee4e9856d0076049c03d808513ea273c01189db00d215b4038896d13760fcc00182e3056e022c02f889c810b126c527849880f715b403889f5139e25b403489bb07e6008c4ed800300f60b8c15b808b00be227203dc9f5139e008c4ed80690ada01c441d803b002a000c13f807b0f7627544fa89cf007613fc5fa81710046276c034898b130a15b4093800304fe333c02f84410e8a2b544e882350c22047c00882dd00c6306417f89cd01322a9203dc5d917ea060c09389bb12da333c32384790946183c26282fb01062ab45f7892d01861a2416840718006017c503403b80e200ec01189db00d227d44e78bf717ea1c843938ae513a6232446184b313b101c601189db00d220ec4ec403b8046) (ReplayFast.packedGroup 6 0x8c02641178046054a08ac023026900be011802e8227008c0964111804604a2086c0230241042e011811e8213008c08d41058046045a080c023022903ee011888681f3008c2c440f78046044a07ac023022103a6011810a81cf008c08440e18046041206ac0230201034e01180fa8197008c07b40c38046229205fc0230c9102ee01180f480db008c03640b5804632f2057c02301d102b601180e6814f008c57940a18046038204cc02301a90236011844e80ef008c06140759836274461885bf007101966bd89ca80b301640fd405f8702011421d836a80ab2b042f9404980922762016c6f50059000e02f8023016a000c2b5801f139d000e0418023016a000c4db80e113a219d400789cd0ec6015403e87b512b222ac02989d51a5a2ae40f48c19118d006e04189d91a961d0400d405f8046020c001876302b101565ad8083016a03845828b5b0106003c05a80e1121e010c4e84053801e05344e840498e8231b2021c127051a2c6c44e403f810601b40324007800e027a01bcd110fbe34443ee80a080630c1c26f8344805b273c00fc0d301f201fc041800f13a60a34093802300a6007c01f80030f8602d43b18765126a017c487800d017e2b5404c401f80fe020c093802300a6034c07c800f00ee274c1468d75023a09a413285a1140e34d44ec801f05ee02fc03e856d13a2053409c8231010a2e8c0fd802d001e01fc6718c1b17a20c4418d84cb185a1b1c4e885bf1862274c6da8479197a015467c8835017601e44ad804316c500b6355843102ca1d9c3b1875b074a27e43c589cd012e148c6a984b70d4a0ba4584401f93b2371403f80830e82352c00780d3023a09a45038d350b2e163c2d082651aea049c011805301f201dc0a78ce313a60a3428d8db518362f44188831b099600dc17a8671005a057c00689d519f223b427c848d0dd604340db806d15321b1c41a801b10d601d400f803108f2012436684d712b22a5c20c80790d9607dc0b18b6316c2032c0ca404980fe003c14681270412227404582f50046020c00789d30ce22754086806d024e057c27c814f051a00b4476808d08f2013405389cd027a181402484390b0100c633889d50f7614a449a85250062274203ac07f024e003c03b828d0f6e02b43668ad4806f034c08e826504d201fc04181270046014c07c800f00ee201c14682dd118e01d4011812f019e000408e85a10106049c02980d301f2003c03b814f13a60a3400f84c5015e0b3c173856d006e17442ec895913a21abc66080e70a4631c2097c083024e034c07c800f00ee27440a68231010a05a405782e70ada059c2e840758f6e04bc03a89d0825f003c0b4823113a102664638098823b233c4e840f980462d6a069cd1d13a1033637a84828133003c2ec89eb0132183a049c9d11862293201cc96b0069009e09d8a990126015a012c28100720dac013802502c5032622388e5158102d607580cf016900c61118030816b19e4001408d82a21aca041c00f13ae02ac50381cf13a101064ea87cd12ae2764300812e806b319c0028830805713641748cc0805324dc545893d182d007601589368007003c14080b5003a274400789d3024e00a44e8800f028e27544db8d2d000634244eb8a6713b100a62f98029011a07740a180c301ce275c5cc82091746038445b82e10ada022c17e823101f2273c37f85e705a62762014c14713aa003c03189d10082274c00e808d13ae020c05285230a42273c37a80cd0bb202d44db8ab908f228fc4ec8029006a0b845a8835119f902360938569011a2c72041c01d13a217cc0a389d5136e038405281cf02c2303c0414035806a2e62041c00f09da2e8c2b6808303dd02d63e189d28083051c03189d113a6035400789d515c20a3403f81a9139a047465d89d90052275a00ec00f0502051c4ea82e913a2003c4db89d900821bd44e7807f0a4201544e9801d00c2275a020c0a5136e051c4ea804108f202444ec82e913a2003c4e98127003a05ba020c9d313b227440a389d5014a26dc417809101d6033c06a850d0a3a148c02084c500c6003c3e180cd0bb227ac0938a1d029215b42b280c905c6034c4eb8b831132041405a8865088e27340048c95167900763e189d5020a299c22389cd003a0c94319401d88c22754463861d00fa074c220874d080610042b2801d03fa0db20b7cd0913ad05261428089015632ea0a3c9d9028e26dc2c689d2828f275c007856900fe2e1c4e840738292051c03940a7814e003a048c513012105b6055820a817b02f4007405d80ba272a0b4c28113f5011e02389ca82cf15e42bf89da82cb15e457f416385020312009c281002500762be801c82c302ac5f9415f85021ea20acc019177905560ec87ec8007000c007414d815634320a2c0ab1749050e001800e827f02ac60d891a82772a646148b22817b021466040ab8006003a052c003001d00c64ed89d116c2345403f8c1b06362f8c07e8a9909962f4464189f51a8a00c41bc89cd00fe1bac0938d0919c6275c69a89c517ba35d4052807f024e34244eb8bdd1aea34d45d4828d19c61c8c4d786eb0046073c39b8761017a01fc5d4828d19c61c8c2df86ff135e27d460d807d015630c44188c6713fa33e4338805f0ec2243c1498744817b229409d8617174636d405e413b80be1d8450240a597e201fc0938d091a6a))) (q (q (ReplayFast.packedGroup 6 0xc64e889d90156306c48d8c2d186202b400589cf0b7e02d45e8800d007600c469a807512d6256c1bc8040805f1efc4e8402b80121174007800113a2002419189cd087e34b42c980dd179a015401585a1001100ae21b897b00e2327c17582a107120462004c00f13a2014c6968083005e183c4e6802d023e0024140804b1a6a28a42b48089008e03c4079804f013617640288327064a0434015861d157d0146007800113a234b404d89cd087e32ac18b83af0772050448882e1105e048c3a4404f93a234d400489cd14222314463404b80a6020c017804b003e2f82025c9d113b200245a68d3916c6345434d80ab18362a6400285bf00a6020c01784cb00ca35144ad837900ea01060018d4b01061d046da811f1056046c67140218006008400d400993a227341508008805f27444e68113011a047c061809902ce02b403b8069005e2d9c0d4402f801e274469682e105d2273421f802f023e04144e9402f939e013c290813901b60dba012c00f13a20a040e7874c803b27441b6871f06f607f426b820480332744048882e8013003c4e880030b7e27345228b631a2a0074041811f022606a437a80ab1836003418d8d35099627643a0802f186230b4012800f13a200bc4ec8083139a044c0d480ab0dea047c1468a45087e34b404a80090ada243c0b3806905c20ba4048846f03d204c400c400993a2003c4e68095022606a4055800d0dea34b4307811f024e10fc021808b0162038c02588c7008213fc59680088083128408889d2804b20145018be1194a02c44b5804312b615b42b2855f121e0de40b38025015a01dc03484870da607ec6da8cfb19ce352c02b8bd10d3e320c03a402f93a2003c04189cd022602ac0068a451a5a183c21f8479019e03ac04c802f13a2000c007801d013236d423c808313b21d045b18d15139a044c0558c1b0636132c0068d35148a047c2df843f0aca157c6188c2d1a960094004851d0a421434652860512d6038c1a7895b06c2343c1bc8cfb19ce015c5c58ce2805f010c251808b0162274c17180e301ca232c02880970c0e1ef405780668013274400780971a5a183c4e68113024e0a3421f81e9198220bc4ac857d042e086c17782e1191200242e181c1037e02c405b88850b72038c1a3845a804b003c4e889cd148a10fc6968073140602cc05880f30e9207a4417895900f5007605289d1001e27341948a451a5a27445e680b905c1006600789d101c6037c0588214801b003c03089d0800735d4000c019001e27440008003039e0a0400e827307ea100c202800d10122762006c00f13a2000c0e78281003a09cc202840307ea0034000814f001e27444ea802f088e275c05080ab039e056c56d88c713a6287c17282e3004a22642b685db01922762012c00f13a2073c14080ab004a2e8a017c00f13a2073c03e87290fd900764e880010542273447289d8801b003c4e88001000614b44e688e513b1000600089d313a2000c0a8802f1a3a273a000c9d10006000468e89ce8003274400780e10006073c14080010802101453589cd0cc219bc339817113a500064e8800f01c2000c0e7828100020ff41fc8a6b139a1984337867302e2274a000c00f13a205440708003029a053c4eb80a1029202ac0e7828100020fc42018a6b12122c3462389cd0cc219bc33989d3016a191c0738b2f0082049c3b4852300ba051c23088c701b201f42b6874d1746059410781608003003c4e8815101c2000c0a481cf0502274c0ac8001001e274400180e113a605640a8814d029e275c0508149039e0a04291895713aa0044006866f0ce602d43238145024e2cbc0af8169028e058c463816f04ed003600789d112ae148c00189cd014614b2000c127000227440078003015605240a88127028a053c4eb80a1039e0a0423c80cf01d628f44e68b7b0a5a074c24e813507ea163c0698adb02d20cfc50e81530039000632380e7001a1bc437d849d04ee273451e800102de04da0b8c9d1001e05240a88003039e242405a80e70a46191c2ec828114d627340208c4705462c340a789d701420514093876902d2058a0b7c07d02d905a6007828100ba00cc20c8427183d058e00789d1029a02ac0e78281028e118446380d900fa1fb42b68ba3042a05940b0c2e908dd051e4e8860f03d2051c4f54159801e27440a8814f13ae02840a4800316be199433489cd016a14b437d80e70a46255c05141538ada0b8c16788991745028e00789d113aa056c0a689cd0146074c30788c70fca2b6a070c14f13ae052407089d282a3000c00786bf13a1053e4e8800f050202ac04481cf175905263e189d2828f15b40b24143906a27140cb895a827b2e2c02b41358552165c49841318096231a097c1a1033e03ac36940378f7627546a589d91a6a00dc02b408f82ba023a08ac957022904b62d6803882532f844ad896b000a1b845e883108233003c2d085de8173144c22e81190262131c05c41238ae611b2090ca2914220b72031c5650511000e03180028233003c30e861700fa046416e401b8046006a01fc023007d03fe01180fe804f008c013410f8046043a08fc02316b500660118018819f008c06740eb804603aa08ec0230245041e0118106802b008c00a40098046002203dc02300f5005e011801680d7008c03540578046015a08dc02303c5031e01180c6809b) (ReplayFast.packedGroup 6 0xc6a58ad313b2020c3a085bf00322f844e780050156073c0a680111836003448d800b1a6a00041938cc513a6338c03e8441004a159402c80070b4a00b407b8b611b6a03f454c8c310d8e25ac4ad89c502362dc462d8028800f274400780ab0002331403e8025045e073c22085650c2e049c1468007001e274400181cf15a600644e78909002205340558001198a11042b2807d004a016430b8ce313a6003469a8be11836002c48d800513b2020c3a085bf1a96146c6e2810d06b2251c67d8bd11b6a0c443708a990d8e2bec08b8c7f1716256c618896a800f002400789d100060ba40e78ad30032273c4848011029a02ac0008cc50882159403e802500b2338c193800d1a6a306c005891b051a276404187411a96146c4178479091636d40038931002a047c07f8b61127a2f446168cfb00f21b1c41a80c6801317cc0198009001e274400181cf15a600644e7890901560004671800d1a6a2f8460d800b1236276404187410b7e352c00a811f16c203d46188c2d01fa36d44b586c712b6271408d8c5100690026498816d07da031401e81030025001e4e8820f042611ba000c00113a2003c00180ab001a34d400c8be11836246c0a68145039e00146a58ad313b2020c3a080090a3637144e780070296242421b801d13a60084003801d19c6003c4e8801515a6047c00c80ab001a34d4008814d028a00142df802b0051008662d85af173a24c44808b61052e1d2400980fd038207240e68a9905c22ee45e88c11105e33ec09d8c8308c2066c06c8d47090e36d408b401d801e109c27f80628027003c4e88011029a05140e780ab024e0a343a485b9098213e446a8300800f003c4e880ab001a34d4008814d028a001456985bf003216942c789d3000e316c00a8ce3005600a2003c0ab183600645f0891b000e274400185a50156003469a8c1b000a352c56989d901061d0400c8be1139e12744e98013022a2f446da831100721b846088c27012620ac08d8ce28027003c4e880110b1e02ac009802503fa08bc4e98ad30032273c24e843f0b4a073c6a589d901061d040048127051a0dac068804501ae009c5d1880b05ee0ba400e83ef0a4603043c5816b0169001e5b080fd153230442d2800d1a6a00145698dc5000e02ac60d8be112362d8407e8a99182230a40068d35000a146c6e289cf12ae043c5e88db51906066c415802113fe03b2003ccfb0276001c5e88c82800f000c6a589d901061d0459b819b1a8e0124581839313fe001c00b402b9aca07ec01581bf070500a660d891b1532273c37a802900062f8460d800b12362d8407e8a990d8e276404187411a962f045e88db5190635144ad89c500ea046a014c0bb0006306c00586c713b2020c3a08d4b139e033467d8835005206140c08109006236d409e40298006306c00586c7106a27640418741014e352c01f8db500ae2e2c618812880272744007809d002230644e98019139e127421f858f028a049c14689d900fa231c16e82eb004e004c4e8800f01de00cc44f808b0b1e1694055800d028a020c0538957061e061c085816900b6071444280b708b5004e63c805f0a1a07145ea8b3d0025009e00789d1013a306416e82eb118e274c5698019139e12742d280ab1836002c006814d039e0a3404280bd0a461e2c04c80391b6a30441bc802f015200a467187bb004d00be000800f13a2027460c82dd05d6231c05e850d029a05140938b9305ca10641708c89037e2f52013c00313b2020c3a080a719f6339c5c5803680132744001800f051a00645f089cf139a2d8c69680090a5a10fc5bd80fd033a316c24e815b04c2055c2d2858f0156051400889d30242306c69a802d005e01f446382dd05d602f4291850d0f16181404c80e3069e36d41b08d0f19f6024c013402f801e27446968085002205140e780ab02b6273421f802517460ba401789d105d200644e7850d0e3e20bc3dd8086805f30ec10a8217012a231c25c402d801e274466283ff00fa02540aa402b93a234f409281fa803327640158019003d00ae4e88737001d006600c894713a500664e880991a3a047c00c829513a500664e88d1d0132047c00c89d7011a03e403b80ad014e059c290813908de01bc4e9401980fe003200ac08313b200bc00c801f002900664e8811f014e030c03b80ad035204144e9401593a6003c01589d9005e02ac60d8be10016273c6da8741023e352c00a8019005a0354080803900620de46188bd1001a011c69a803b02d61a2c026403b93a216fc4ec8b4d025a010201cc91b185900c64e885bf183630c4094402d93a2000c60d800b1236273c2df8053023a02fc67d8c31185a256456e81fb19c61b1c57d800d1a6a015c0948b8a8033276400a80a7023e11e448789d1001e02ac231804300fa270c52d88c6802b274400789d9005e02ac60d8be10016246c4e7851b1b6a16fc6e28741014e047c6a581dd186230b4018811d140e006467d8bd11a6a011c4b5802d13a2003c61881dd17c216fc60d80a7023e00e42d6803b18322d3403688c701961e5c03e8441002a15b4434831c805b256c34f837919ce008200cc9d1001e000c03b80ad1712306c5f0891b185a30c40ee800b139e00b46da85bf00a6047c08e86471572281c00c8cfb17a2051c69a81c3062234f43708ce312d61b1c4ad81430279011e18880050dc1)) (q (ReplayFast.packedGroup 4 0x1c01389d2800f001c00440038006274a003c01d0003273c000801f000e009400b801513b1001e00c800b025e001a000c00b0026000407f80068007002c0018001000e008c095402980a6183a00bc0130032005a013c00b000203a4001400581960012012c7d1000d008637f8000803f1bd40004009801212da00ec13913a1006e37e80008013004c0048019823e0002005c9d30016273c0038001020e000a004c9d1000a00240b34017801203ec0004015814e0012009c09900050046146800e801b00040028003023e01b4035400b93a21cdc007400980060234002400393b2338c0058009003e30c448d8c2d0006004400581288007000c00386eb13a5000e28d8b8b0156000c004800b00220004618850f0026246c61686c7106a003469a8c7f023e37146da801a80270014055800f13a20004003800d029a0a0405387370b4213c43df815d139e27341eb86f511d618045dc845d0aea023c4e9844d0ada1c6a002c0ab001a275a000c00b0002316c049801317c200143708bd10621004e68e89d080032744055800f000202241408cba8003003c00089d1001600240018dc513ae27643a08d4b1a6a04fc62d86bf01022a6459b8c111a8e01245818393002e027c09940118b7e2742005c0ab183500260008cf8800f2754000c00f13a2) (ReplayFast.packedGroup 1 0x20bbc001800513a5000e00380210005001e006801b000500060038029000200245d4800280130044627800e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000040100000000000000000a0084010000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000040100000000000000000a0084010000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000040100000000000000000a0084010000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 76, 86, 91, 101, 103, 172, 182, 230, 235] 0x840000000000040100000000000000000a0084010000820200004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
