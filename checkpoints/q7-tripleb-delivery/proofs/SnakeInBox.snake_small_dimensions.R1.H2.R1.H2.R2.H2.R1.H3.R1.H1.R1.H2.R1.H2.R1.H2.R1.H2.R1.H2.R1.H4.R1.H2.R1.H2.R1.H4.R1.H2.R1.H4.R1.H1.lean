import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x106605262)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17a2744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd9dac248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b826)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x109e0c264)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc6d8623e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f8ae)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x114621440)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x103163) (leaf 0xf75e725a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xce595242)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xeddd4254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744888d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10de14266)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102a03) (leaf 0x118e2a26c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x149862))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10ae0e264)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc8589310)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x122894)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc758e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x138840)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x107607262)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2744d88d) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2944682d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x117e2826c)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2444788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10114b) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5602c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcf597242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x11be3026e)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xee5d53a8)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf23e2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d80a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133836)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x105e04262)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11de34270)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12a8a4)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106e06262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45682d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x130830)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4b81f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10416f) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfe5f525e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x114e2226a)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c848))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf7de825a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1348b8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xced96242)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda19416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d5254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x108e0a264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfcdf225c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x10de14426)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x121892)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1025fd3f8)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x13783e)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120810)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13683c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11e80c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10f19b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105603262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1388c0)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11a804)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x132834)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1358ba)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13625c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x11862926c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3ac738af)) (.fork (leaf 0x110197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfedf63ea)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e003fe)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeedd63aa)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10960b414)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12f82e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x11462126a)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12d8aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10e615428)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcdd94242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc8250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1de3ac678cb)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1288a0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105e04406)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeb5cf252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11e635270)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc77c4fa98f463bfa7d3c5570fe614c27d2c0bf01823bf27d1c27b04f23be27d0c26d04d23be27cfc93b044a3d6a7cecdd11bc13d2e7a58c129f373d2c6084f999e96303a7cbcf4b18193e567a58c0a9cdb39b45954f939cda2ca27c8ce6d164d3e3e7368b249f1b39b45914f299e522c727c5cf2916353e267948b189f0f3ca458b4f859e522c52796cf2d15fd3e0e7968afc9f033cb457d4f7f9e5a2be27becf2d15ed3dee79d8aee9e573cac54f4f799e562a727bbcf2b15353dd67958a989e6f3cdc53f4f319e6229ba7b9cf3114d93cce7998a609e4f3ccc52f4f2394a23c8c7938a429ee33c8c51f4f6f925a15127b6c93108913dae495820e9ed324bc0464f67925601ca7b2c93f11f63d8e36a881c9ec324cc0448f5f862e02c27aec77712760c2c1704f5b85e60b8a7acc9370bb626ec2ec4f5784ea3be27aac5df0a7616ca7a9c5170a32252a7a8c6bd105e1bb270ece1d1df13d3e05a89329e9b309436b8c269e97301c7838c089e932c042a08b029e8f18ec31e863f0c823bfc3b3876912953d1617e82e69e87051c49b4f41925e3c940784e03926602c470180b69e7f1fd43fb8efa9e3b29dc53c8f1f88fe24e2796caf31e0a2bd2794cb1116263c962ae893e9e432c044ba8b029e5f2cb45978f35822a048449a857d126d39b658f8f0d16413cf656f8add12de2ad279dcaa31e763ce47958ad91e7a2a3c54f8aaf1e763cac79b8ad91e7a2b6c5608ac3156a2aac54e8e6d15193cf65658ac9150a25ac5434f3b9e763cf47958aa11e722a4c79a8a831e6229d47978f211e4a3ca47968f1f1e3a377c6ee8a049e3b3c745094f1f9e3e2882796cf2d14553ca67948a389e4b3c945244f219e422962797cf2f14cd3cf65518ab29e773cac79c8f37158a2b1c55a8aa3155e2a7c5488e6d94fe29dc4b38a789e473c8c5168f01145d3c8e7918a309e572a547858a969e733cdc79a8a809e6f3cdc79c8f2b1e4e3c8c5298a55149a29045218a3d146239b45174f399e66298a79bcf3114e13cd679a8f331e5e299279acf3114e53cce52d8f0914b93cc65348f0314d53cbe7908f2b14ad3c867928f21148d3c967948f25146d3ca67968f2914513cb67968f2f1bba376c5014f2f9e3a2842796cf1f143d3cae7908f2714893c867928f2114693c967948f25144d3ca67948f2b1bb637645004f2b9e3a283a794cf1f14393c9e7908f2314653c867928f2114493c967928f271bb2375c4ff4f279e3a2832792cf1f14353c8e7908a231e463c946ea8dd313f53c9678e8a089e473c7c50b4f219e423c8c6eb8dd513f93c8e78e8a0a9e43286478fc92f14293c764958a069e3700244d7800a9e3300244d6800a9e2f00244d5800a9e2b00244d4800a9e2700244d1800a9e2300244c5800a9e1f00144ad80069e1b00144ac80069e1700144ab80069e1300144aa80069e0f00044a980029e0b00044a880029e0700044a780029e0300044a680029dff24c449689469dfb24bc49589449df724b449889429df324ac49789409def002c49480089deb24940054ef39246002a778c91f00153bbe484800a9ddb241c0054eeb915e002a774c8ad00153b9e3ea800a9dcb1f4c0054ee38dd6001a770c6e9000d3b7e37380069dbb1b940034edb8dc6001a76cc6e1000d3b5e36f80069dab1b740034ed38db6001a768c6d9000d3b3e35680029d9b1aac0014ecb8d52000a764c6a700053b1e35280029d8b1a840054ec38d3e002a760c571000d3afe2b780069d7b15b40034ebb8ad6001a75cc569000d3ade2b380069d6b15940034eb38ac6001a758c561000d3abe2af80069d5b14bc0014eab8a5a000a754c52b00053a9e25380069d4b12940034ea38946001a750c4a1000d3a7e24f80069d3b12740034e9b8936001a74cc499000d3a5e23580029d2b11a40014e9388ce000a748c46500053a3e23180029d1b117c0034e8b88ba001a744c45b000d3a1e22c80069d0b115c0034e8388aa001a740c453000d39fe22880069cfb113c0034e7b889a001a73cc41b000539de20c80029ceb105c0014e73882a000a738c413000539be20880029cdb103c0014e6b800e10340024e69800e102c0024e67800e10240024e65800e101c0024e63800e10140024e61800e100c0024e5f800610040004e5d80060ffc0004e5b80060ff40004e5980060fec0004e5780060fe40004e5580060fdc0004e5380120fd40054e5187e20022727c3ef001139361e580089c970e6c0044e4987320022723c31f0011391618e80089c87087c0024e41843a001271fc21b000938f610c80049c7708040004e3983fe000271bc1fd000138d60fd80009c6707dc0044e3183ea0022717c1f3001138b608080049c5703fc0024e2981fa0012713c0fb0009389607c80049c4703dc0024e2181ea001270fc0dd0001387606d80009c3703640004e1981ae000270bc0990009385604b80049c2702540024e1181260012707c0670001383603280009c1701840024e0980be0012703c05d0009381602d80049c0701640024e0180ae00126ffc02d000137f601580009bf700a40004df9804e00026fbc025000137d60028023000d37ce0028021000d37c6002801f000d37be002801d000d37b6002801b000d37ae0008015000537a600080130005379e000801100053796000800f0005378e000800d0005) (ReplayFast.packedGroup 6 0x3bfa840c5110fad41fe49981e7017541f647888f9201141ee49d82e513360b8283cc57b10e13fc6045849312653d0664d8caca0d315ec44f86f1208d40e66858f131a1941366fd904d207140de6d59036a07324ec172899b05c141ce35f893ca07724cc0ee80b4a09724ec13982e0a0874104821905b20b2415477f50578efa402a826c033209a1f4482b904b207624d282bc033126a221482b506fa0de41cc8335029a05236d281bd0291b65415e49b904d0fa2412c01989351c1237e46fb905703c240dc81c5007905a20ac4a55057926e41343e8904b20ae02bc2498033126a00d470480371bf237dc8039069206e40e47a086f10e4a3ecc81f81d71fe1412e0198935110a412a83ac8f511de252a825d04b20ae41340198035006e3c247809074a0cf208c49f5075926a41d424980af20cd41de49a90759ffa24e429d8ffaa0e73b747708720a0e319ac25784d6a0df3b447698720a0cf419c49a90411ffa24e47fd847108ee14dc77f86b11df5419e26184cd200e26dc283504ba0960c3449d504b9e1237dc6fc80371c1200d4019904d20ae37ec15a9051209602bc49a8885126e124c37887250e963d0477f906703ae0784834903f1fe1418e49a866b20c5417e106905e9fe318dc75c8ff0a0db24fc3f5906b91fa154c40e5067926a40447e08f25114224fc3f58875122e06cc33f905511fa20927a0c47712713da631e8636a09700cc49a8885209637ec49b8035056a414482b904d015e124c01b8ded1bc6075c0f08f69204e0244821801901e624dc01a8e09006e37e46fb8def1e02379449f8f4111fa05341c590670aa618dc760881ea0d313042658504a0cf3c2483384711271419e49f88fd20823ed44138edd1dfe11dc49c50659f661bc4392504b9bee37ec49b82b51c1200cc6fc8031006e41340579057092600d46f78ded1bca378c8088fc10716412c82889350cd612bc26b8e9f110a24d43358f2520a23c24820905b20c63bfa825c1af0312412c7b450638b0a4172830c91311ea1a44493505f8d8224f282ec9350b5e3adc2d65055a0aa24d282cd059127d416e49f86cb1dba416640f89f710453dae75e8eb90b55401e26184cd0a0940fe81f8934a0af00cc49a90572076415c82680af092600cc49a8031006e37e46fd82b5200e4144802867f03661a74776c7d12047110c8135053895611b282bd057056a0ab48298937209a02bc2499023006624d401a80311c1200dc6fc8df71e1237c46f68de71bc624ec16e903903ae3bb47b487bb011e0a8c00b82a504223daa82bc2b5209a00cc49a8031006e37ec82890050ce624e282acebf1d7616aa7b5c98d127a1b047b55053a06e0ad48268dfb006200dc019893520a240143398938a0a31f04827c2e31275401e803893b0f820b8a826c969126540be481902ea0973d04048839501e54126151898d0549411e43889f910dd41166cf83bd1b41410e39887370e49410639189eb0e413d9e3d5894aa05336bc78b8db09ddb24cc802867d0ce240dc81d8937110a246437881e103ae40ac39187250e9a3b6477688750e6a1ccc8134eed9e02378c79f84ab1dda136c236850b118240a281ec55b10393fce3499030a047408c0188f1f1fe624cc81e8033092624d46f68de3207624dc0eb8f69011e005c03a8f66a04f409c499503f9d5e3ac42d5503d806624d46fb8df92046382481b903920773f9449d50399f82228481a893ea06f0f8c49d5035910a1bc480f50339f6a232a818c8fd205f156c31750138ef6404a816c911124d408e7f9893300623c7c0198935006e408c8028673127140ae3a788890e4940a63198eb31dfd409e27f89c90a013bb631b862f1dda409647c894aa04724ec6fd87c1056a0b8a803c66b095e1352810c93b0f8240764ce82e2a00324fc3f588fd10393fce01989351fe638246fc8df720024074810500192d23fcc3788033126a22140188f1f1c0e00dc6fc8dfb1bee400480381dd126e15ec44f886f13f221c2810c935126e077437888851f82228449f901f92321fac43a4fef9fde24ea80ecfe51275406e74b8efaa03324fc3f58f64a02f156c49b501582f606ba7eec57b10ed401e803866b1fb9404e3bc8efaa023054449b500f9d463ae477f500d8ba227642e9500b85c224ea804c74d0e9e252a803c1b31e9e19fc802c4d51392134a801c6d7127d40063e08fff85ca24ea7fec67312713fee49a85ad13b216aa7fcc343131a0d127fbc93b0f8209ac1714ff58e7e27ac39e4ff3927637ec130830b07c60b827f8c9350b561c9475e8fb29fdf1f047f6c26105d13fae35f88dd100d3fa649f8fb51ec93f9e47e862e9fcb0f8c1f38fe3910a15ec44f8fe18de221ba7efcf1707993f6649a866b0b0a3f627eec93b1e9e0b9425787c109a93f6e37786b50e453f6649a842f110a16b27ebc8ff0c5d3f5678285370a613f4e0c1817b03023be4481862f1e0e3f462ac8efa9f9f24dc2ab85d09f9b039c7e24fcb9e0a14dc2c085309f933c142ac85309f8f06e44c381b29f7b3ef43514fc585960b1c77e4fc3914a229c7e0c14b126d3efe49c874d0e9e184430c88db11ae252c7dec6471f7719147d94fb98e82279c3a24fb791c2238c14f4fb58fe21fcc77d4fb38ea21d2c77f4fb187ba060409281ae9f5f1bfc44a873c9f5b3b3c3f98efa9f531e847d44fab84fa)) (q (ReplayFast.packedGroup 6 0x45a646d88d71295459e13082e6a2cb0b9c4c882e0a2c7227c867886aa2c312447eb515f871204241b6515d8df2109c391515b8b02161c77d515983ca1a644995157838206c28aac18303023be28a9c30f062224cc24884fea2a324dc2ad90b4a29f3a0c7458720a29b16542cb8efaa2973c0420e4f238b22162c77d4f3b9276095412682e09ef71bc443f872a9ef324e430c89d10c293cae49c88df0a72184270fce1f1c763be2796c5530c7a18c2794c9331e9e25a405d4e6d85920b144a44f2198ee096c63c5147a28e3c847368f291f062c3c7968f2b15463de45558f7b1e7a2af2795cf7b1e7a3cac5608ad71e762bc2790cf2f1671451e5a68b4b228e2cec7908b3ca28f3e0c5858f8b1f263cce7978b369f073e0c7998f3115ae451c7958ac29e672bb47988ad315922b2c5758adf12e22b72798d147157e2a8c8a4cf77154d451e7bb8f7915593dde7bb914722923cc479991451e45452678e8a7ca28f44cc5455145a28a24cc52584451499451652590cd1499450e5fc8f1117f545066198f0f186944fe62086f5188544f689e893319fe0c6c67e513d99fa1f4467f4f379aee221c6bc5045a08a36848698d9ea08b411449e513b9b823c646e14f399b923c6c6e54f2b9ef22ac479591331e722a3a7bccf7922763c7479b513ba2662a327a6cf4d127d44e649c88df0a7e184289bc55b0d1218d289ac93702b201247e05133950a3fc4543513195ba2b7c292851f1dfd44be6388c85190e31dc63c8c6b132e318a896c4311256010a895c55b0d123f9a711c937028e388c0a551299dfe449e7858efca24b237c46951238d761caa890c63f0c7a3eca88fc75d1295447639e87470872442c77f87571295446e7708efea2171d548855119927214fc49c88df0cee185a88bc87313de21b288ac4770c35444e30b8938a22314fc30b510f9082209a886cd550696355a885c75b1dfd44264408870a20f24f47708ed91011441625684230839440e3ba847308d9440649990c321ff12ac2568efaa1fb1bc487dc87f10e143e649984850a023a8c31950f7926e227c7e790f70da243d287bd0cf0e7943d67e78efaa1e71bfc82750f19272238430950ef92723acc7578612a1d324dc2ea90e91d1a3bfa876d0e70c8e4022875c60f127143a649b90b51d621752873c6490c9a3eca872c9370d26155485a50e3926e24cc34990b5204e153c2428efea1c3020477e50df919627c44694f5784e23d5a86ec86d13ba21d286dc8fb0fd6232a71fc2b91c7e0afa86cc7e30fca3bea86bc5af12694356140893a9d6f24dc7578eb70ba5434e4768938a18724cc28190c321a3143477f50cf8df61bf477d50cd888e015449b50cb865a0cac77c50c986e20de44a450c78fa224ca862c7650ed63bfa861c9330a063a6c27f50c1876e0c841d850bf900e24f285ec5210a46252a85dc831105a20ac4178eff0a3614744a550b99aaa20cc6ab50b78f621ed477f50b58ba224da859c1dd020a3f1a858c5a3026e25ec09850af8a4e14a44a550ad8bfa17e44a550ab8bf618044a550a9927e3a3c2ad88fd1f6a2072853cfb31dfe1ac439450a58ab624fa851c7ad0f523bfa850c6f70fea21b284fc977029937ee6fd8033126a24ec49f83e3206b225481a5059927e1b2c82c909d906a20ec4a5509ba0e218dc74c8e9b09a5426680988caa12f1fbc3f68efaa12b1bdc39150939f661c92848cb6916f9423e287851120e9422627084eb09b537ee6fd908920f542362428632a11726e42845065817224ca6fcc6d5114a3fd282dcec91d9a1c8a844c033126a00d401b8dfb1e02422482d8df9110a419444286930fa2110c49d83070616267477690510916410477d8ec7113e3fd2747c693091640c2832c9350bbe15d429985b09f871b4c7e1505ba11200cc49a8035006e37ec82d869312760c2c4ce8eed20a212144429064a0b724cc185893aa04b23c481250719d463a842695089806624d44429088a09b0d344a44df992660c2c49d5089a11238240198df91c0e37dc0188037209a24dc6fd8f0120e2416c74781e1138640447928939127e18f447e86309d1f24d4747867312713a3e49d899d20a2401482a903f1ed618dc747906ea0b700cc7038df7006200dc8268035126e41c46fd893520b619cc49c505b92762674828900520b611dc49c506f927e23f47da90639042279c412505b9f661bc43924f6b9ed624d2838c93303ba02ea810c935207e3dac31a507f8986133428150818ec242027e1c93f11f63ed441050779d323a7c2824ffd9b163c546c650898066422401a80371bf63ff449a888520ee24ec4ce90511f8641927fec033126a3ff46fb8e07209a41fc01880371bf64014828899d12753f0e23b8938a08726140d8507f9266076405d5089a09a00cc01a80311c0e382401b8df91bf637dc7809089126a24dc7fe907f0fa23c2449f9043126e3c240eb8935126e41fc49f90111f863c9481090711d3e2214820905b20c63bfa821c1d720223f040d78fc320423c941298939031624ec23884771f6a3fa44ce8301110a24e449f8935208641bc7fa8eff0dae14ec82a82bd0b56209416685f30bea3af447a88ef0c2e236c83a9009210142260188033126a24dc7fe8df71c0e413483f80371bf64014828899d1275421e0eb9014a10b33141668cc6a10735546ab88411086) (q (ReplayFast.packedGroup 6 0x4a766618cd4a537330466a5299993632ba94bcc7319114a5663a8c88a52731d464552919efe317a7a5cbd71e954a3e5ec8f4aa51b2ebc5e1528b975a2f0a944cbaf17894a1e5c28b98a28f451c5bb5285a28e2dd27bbcacf1f193e0e7c18f7715513e0e5528aba9f3b36e47ce4f819b6e3e727c5cdb91b793e4e6db8dbca5074a0c5af4f33a5062d728a3d283228e2d827c7cf8f16894a0e9418f331f263e2c7c08f8316194a0e7c78b48a5033e3c5a34f9d9b763e72814cdad205141166ce9044a4ff366c82251959b32465293ecd9723293ff66ba8ffca4f735cc7fe51459ae2451293ccd6f22893dc66b68f70a4ef35ac7b852759a5a44f69398d1c9e4f33ec7934f7399f23dca81cccf7207244f46825039a072344a939d27124e633c489e8d00a4e740e4687527199b649be664926d996649ae64f92699922499e63d917f98ca3d3689f8c509eff308c7bf4f8798423e1a7c4cc1f1f11450660d8f90a27f3e5489f914118323d346145141a28230da89fd13f18893d2e5f48f4a9f372f9c7cd4f9997ca3e628a1cbe11f2d3e569328f9522862f7c8bf8beea287450c5fe52659792498e5da9261973e497e5c5925d96f6496e5b38f7d96a63e167978b3e9f1b2b8c8994f2f9e6e3cbc7c68f85160a2b847be4f2f9e5e2cc279bcacd22772a9455b4f75947a3dd279cca3b1ee93e767ce8f392276371a79ccf391b9d3e767ce8f372276371279bcf391b993ff67fe8d891e6e35fa7fecffd1b2545168a28d871e6e35f28a2cffd1b213dc67b88d851e6e35ea7b8cffd1b1d3c9e793913d1a113c9e81c8d169ee73dcc89e8d069ee740e468a4f1d9e3a44f46814f1da07234427bfcf7f1e3a3d346184f1da28230fa7bfd13f18993e1e7c38f7f1e9a30ba7bfd14118793e1e89f8c4a9f133e247c38f4d18593e1e8a08c3a9f1344fc6244f919f223e247a68c2a9f13450461c4f91a27e311a7a5cf4b1f2245fc5fb4f91a28630127cdcf9b1f2245fc5fa4f91a286300a7cccf991f2245fc5f94f91a28630027cbcf971f2245fc5f84f91a2862ffa7c7cf8f1f223e045848f889f1f3cbc59a5133a2663e3c7c38f7f160d44ce7978b329eeb3dd48998f1d1ee63c9c7b89144a4b3150c49c511f8fd214e48ed510b8fa20c6c499511d8c7618fc320863d223a1b2c77f84390e82442c88f4fcd9f663bfc3948ed10e8538e671c893d1c6a38ec1538fcd067d44168ad90cf1df610fc8824fbd9e223ef292bc933126e1a1c2818ec50ba54956782811b01de037a887c93f0d96443a929c93b04ee0c2c8b252519e322434490524f92760bcc8b34fe1910a3f82863c2e70626431a881cf03220549360bb81d907c604940dd524b9e02441285dcf03010e01a285ec82b105a42f485d52499e0601b41338068a05b3c6c816507fa0fe24ca923c7d12095491678190529ddb3bb449950619e364182921c87d111e21c27aacf55126949068ac81ec9ea33c3c7a84fa79e0a3e9a91fcadf0a262b7291ec2c312d20af291dc4d7137e137291cc1b112fa06d291bc9390c32270430b52358d363c6c45587cf124d41de83b89329ff33fe449e52338baa24da918c615127148be3098938a45b186449c522b9e221a8a914c5d7126d489e2ec8936a44b16d449a52239e0e1aba78acf1511614886404893ca43f207c49f521d904e24fa90dc821127d486678b890aa42f3c3c3765215903a24fa909c825127d484678c83eca41f0bac49d520d85d224ea905c2e71275482678584a8a40f3c1c10152059fe224c424a52039e121182900cf130fad47fe19f893ca3fb3c1406f51fb9e1a15ca8fccf0300d147de780802ea3eb053449b51f3868e24f28f8c33d127947be1a1893ca3db0d0449e51eb9e2a0e728f4c149126d479e09d8934a3cb04d449a51e39e12018a8f0c1311269477e09b8934a3bb04e449a51db9e0a14c28eccf1103f1475e405893ca3ab203449e51d38b6224d28e8c5ab1269473e2d98934a39b16b449a51cb901e24f28e4cf191241471e78d8926a38b184449c51c3816624ca8e0c0b1126546fe2828932a37b3c0c23651bb8a1224ca8dcc4ff126546de2838932a36b140449951b38a0624ca896cf1b07e537de6fb8e01225946c649a893d01d23abc7548f6ea29318f431b4f31808210cc49a4f819f023cc45738f3d15ba2b7c574851315962b3c55c8aa322913cc679891b11e622a8c8a48abb154a3dd48998f1d1ee63c9c8a28f711476257c51e51b1956a2ae45519148a14733148518cc6a35f24e423e88e10a8218428d6c133126946ae47e90dea35319a423e84d8a34f24dc07681552021469649981e7009a02c28d1cb630bce2d927f5cfeb127946861928ef8a33f3c6c1eb83f2a33b02dc499519b8f5e1ecc4a55199912e465e43989ed10d545168a28a4ea08b41146d25195a08a368a798cf3115a93c7678e8a7aa26744cc5445193927211ec8c751918ba624da8c7c9390c7e18528c6cd811132360a8c5cc7704ae31e28c4cbb10c862eca8c3c9390c7a14ec30c51859272252c8b486410c29460e2f881751dfe46067878efca2ff2fb48ac8beaa2fb2efc5d88989176545ee63b875318f145e67f880870c5d45de170893aa2eb229c49f50cda19a1114499517384c20bcc15351719272234430f8614a2df09bc17351239f66448c77f516d87be06ea8b5c14f126d) (ReplayFast.packedGroup 6 0x4c729c3c751270d505617b893aa78f3cfc9e35413926e15449098ebf244d50466998d48a3a724cc04491c09fc34fb47f053e5a7ca24da9d2d3a523a5503e7c98f80a7c724dc8a8855b27c550365b185f116c9502e5c48b90a81324dc2a786351d7a489a9c2c75127094fae8ad93eaa16f331485b8cc6a80f226c8165405910a21b2a01c93d0fc21afc43f9368a293153c8a454018d6a488a9ffc22d04523be29fec17702f23be29fdc1d103654fe63a089e50e854fde21c8740a7eb14dc77d53f3838204140d953cf927218f49e75069910a41a29f8cb630bda2d929f7cc1520be305a9f6c895127d3f8608f8105024224d47f08885117621c27f5c93d0fc221fc29e8feaa7d714cc8ed53e991fe12448b08eb30c654f9e46889f9119d4f962ad889722a24f8e73f9226a7c3442c1858fb9087224ca9d1d2a125964a8c67292a51ee64e8a9e0c63b27814f7e77f91230d764f764da8728a7b7442c1858741088624ca994c63d26514f6635f8f7aa7af24e431e853d2226134491753d58a7e24d29e9c1c1126a071c8888938a7a3225497b9304a79f24e40e381c1222614ec49a53cda3b63bea9e5cebb22254f0e9e18932a793059c8f553c79df614d48ed53c59df63c048aa53c383ba47029e0c64112954efe65e8cd2a1d339947308e8121d14ef61878932a77707749dcc11f035d4ba602892e8a76f3a0c73d91b4a76b24ec17c904f044e088c8aa501583b24052724ce4912914ece7d98eff0d921d1a9d8c2f7209d4ebe35e8726a75b14e477d53aba39a3a148e753a9a2b621b29d3c48f0c5d4e964e790d6a7474aa4692939b1a6e4e866a68d60a73f1b5444a8746a73b0b6c77e539ba56249e4814927d1f2640dc7c053999d023a2c8da5397838242ca9cac63f1dfd4e4e31f9208a7230764499538f845a08a48aa538d9276482c4c9904ea71715d42bc8efaa7132e445d25387a6f627949c05385885a4dfa9c1c8850e494e0621d889f0e854dfe442937d8e4a2784393537b8876227c3a04df9888637e29bcc63f0c654dde7d98eff0d7a3dea9bac53b23894dce31f84890c654dc649987cb1266124422191b8a6df10ac392933d1d1626f426d536d88e246f29b5c93b05ee482a9b4d0bf1d76472a9b3c1af12f606d29b2c42d0e4a3a3486b53638842452a9b0c54f26bf18f431a535d9d823ad431a535ba37627148d9535990fe4d5e35f93558e463a1c39553538856143426d5351927a21fc3ec9336a69f24cc2858487237d4d361bb915ea69710bc4458722a6931eec2179344a68f1434807534588fa19cc26a53438af6164c8ab8934a683156c24889030c5d4c7e335931ea67f24cc0ec91c0a67b3a2c74384d6a67747147509112a673142c23b84d8a66f24f49789302a66b3ee449f5333830e06347a15331a2ea0e2439e532f82fe05f4968532d8c6a18cc2a784851f654cae47e92f722423ecc994c5530c694c9e0bd92d2a64b2244991c87b10e94c86333931f8aee1992977c3b725dd4c7649a91e512e6479a98dc209058e0a9a98cc125024e3d5a98bc42522954c562c685891df54c4e0878ef8a0c7418c49f53118e7a1d0476990e8a61f160c2bf8efaa61b109c8a5530b8b1e227c435530988f2142c26c5307a2ea0e249824f698aa63da2982ceff1f661b2c3a35303927a472c8ea86bd0a7a3bfa980d1d51dba42fa97fc53d245d4bf63ee87df1df54bee35b9222a5f3161433252f7890a18fc97ac63713ae18ca979c15f02ca3f12978c82f10623bfa84fc937213e3f02977d0d311994bb62c2888110ed468619191a0a5d74b8496e806f20914ba601c810723ed4b9e07391dca5cb1a2c33252e382fe05f477c52e182aa05647e252df81de47f28f0d1e112f246b296ec15502b23bf296dc30b05d94b662c28885222d4b5e19492d5876e0ec2969c1d7038204140dd50d3a1a60ef449e52d1845e08c477c52cf8fce1fa477d52cd8fce1b3c9114ecf9d9e3b2c90a52cba10a334a964cd591ee14b1e6978d4aa58b34bc6a24f1d9a3e33cc78e52c399963372960cca119754afe6508cb4a57b31f464952bba27e319a95ccc5318cd45066298c6ca287450c8a052b7976e2f2a92ecbb717a1499692d8ba09f2b2e345d04f91971a2e9a7becf7d16f93cbe7978b5a9f2f2d045ad52699e5e2d52939cb4116a949d69388d5b24ea350a938d13d24ea351a89ed13d24e249cc690513da27a34c2938d26f1e3a49c467a526fa4da49bc66f526da4d649b4666526ba4ce49ac65b5267a4ce49a46515267a2fe499c64a517f9e9a45fc63f4f4da27e3d34634513fa27e3e5c7c88f95183944fe89f8c549f2f498c7cb926517c5498e93092631799498692f92611771497e92d925f1745496e92d925d171d496e7be925b16fd3df67c28f7d16d53e167978f8516ad3cbe7c68f2f168542063db8f1321014ad6781806d02f201a2894c25f0eb21d7c12e9128a30717b40b79182a0a71dec2388f03091a414a78cc6751e321ee444688e912414ace48e8496a08b246c2a3513b83e207ba79bc3eb07253dde1f480449f073e0c7bb51339f062b3c8998f3715c93e367c18f8d22762b427fecffd208949ee93d9044a4ff3ff493f52b1a4f649fa957cd531acd4ab66a88d66a557354c6b252a99aa23592953cd271a794a966938d3aa54733a479352a19986335a94fccc119ad)))) (q (q (ReplayFast.packedGroup 6 0x144c56e4fe1993a42147f054d9a5e21f6c83154d792760f8c7cf54d5823e534e0eb81b6a9a335846b190b91a823522a67c6732399528e6aa94a31aad53367ba8f391f0a42447be91a316a13fb649d82f71fd9532e5b1941b0bf624d2a64d18d1a9e512c957927f24f252be814927d206e52baa63c93f112a485436894c49e7b1a2c79e54c5a982530e8a6886aa9831bbc3798efaa75322149d454bf8c7e121431854bd87ce0f7c86f54bb8de221c2a5cc833127d52de49d822505f2407680e8ffea28f0c1c13082b8a95b21fc43a54b5a21641ea942cf39250a52d45a78f49295a451aa5acf33228d3d26a0d8b3aa96734643fc8d1a9e732c0479c8b01160652cc7a48938a96703a449a4f39927a4964581518da31a24fa7bacf7508623ce2a58ccef0f8233b2a57cdbf1f3952b67c79282a95707749f954a9a3462cf29eac1c727aa4712a53c8c911864852a52ce971d2a46e2a51c849108e3bfaa50c9390c7e463c74c8632a5cf055497350f99266121487c862f087e3f429c0c7512701527ea0e931b1df95276427884b2439526e47e87eb11a9526635886c724455156a2a9212a92f24f429e94958d6e42fa9d3c93727ca156c9d38f229f973bec84b85591f95524e49a8efb22b614dc9d554919cfe3a248da53b1a76224eaa47c93d1dfe4c0c35e8ee10e55523647f93e6a9173c7c23e82a4a91314342159353290f26f426b5379890a4de2a42c50f0a22252aa41c93f0fd6225447e86cb243a3b843a354819e3e11f482452ffa8e626f497f547f92663bfc21c90c2a62324dc44f84431e464c42a3ec9330a1612148df4dfb9bf6011c8fb547b860e442c7d993e1260950fe49f87eb11fa22542a9943f242551e6394872b0862221c8d6524589164912a01c93d280621fc9ac9440a8ef19cc2179004a80f23e4a035475860e227c9ed52ff927218f497f5473927218f429e91129fbb22147ee547190ce2184465546f8daa20a27fdc935111614fc7fd546d910e1c92883c93d087210fc77f8efb0a72441aa35c50f0cde1372a34c66f0cf24022a33c935085e22148ad905ca4a3220c9285465913e110c39e54638e4a3b643915461822224d2a2fc9350af63d529e3cefb1e4615249e3545d8cf619cc0d9810512693ae68e28eb924614dd649c867326e94d7e49c90ef26bd516e4998491204d40368068936a8b31b4477d54579d6646427a9c7cf1ea61f1c8569202a8ab3b5c90a5453877e0ecc1d854518382044c0d9544f927608ac999c30722ed50b621d8439126e077449951879e86386c96853af9f664ebc77f54479e4a47d2a1cc9370bbe153c7ac53df9f664f7a9d1cc97195632f49d154419f663bfc35e872aa8871f6c467534391fa4ca29eed3dd0e554f4612c8efc9eab24d42ef853b1eaa26d491253d786de25229dcc1d7277150fe7608634a82b24eca0a920b271a442ca1f81c7038224e449a93d727a20c2c499934303ae06bc08f8f35127e1fac44a888510e14d0e49b9343113e4f6c221873d262242d4919944328821784a038ea32462236c46b90089d473a7475191b4a7db23dca0354378bbe3bfa9e8c93b282a482c9c68939127e23f499493d0a7af50fc0e0893527ae24eca0a938d209e482c1858309286e05dc0bc92d120d224dc9f681c7038224d48348199033a06fc0e294391272235c46d8933221606340c78191288e063449c88e1283a434c98d8f0d230e3bf40388fb7209238d473693fd02ce37f48085447a88e121449f88fd280e50b49cf87410e8e433436b933320220af47258e6ca87305ec9f388fd127d50dea1b88fd127d50dea1b9438a89b353c957939b2897358ca24cd3f1a9150b6499874d285a40248558515202243348da54479f661d0421c9305127d5116113822327f950b680490ed0a2a48aaa1fc93b282a482ca1f938d247224dc9a1942ca887206c49f54419d3e3a648da542d926e227c885830b27b624cc8748443285a4c42a1fc93b282a4e34905910b209e0c2c499943f130a05dc0bc81b325a251049f98121126a22149f69046a88324dc44f93db0886164c3a8942d262150d62458f22a87f5054a1f9435286d50fe49d938d241624e49e8893ea87b1214813543b96c605a45b25439927650549c6920b12724f4449f543792724ca449f543591fa24faa19d1a316a249caa18c13f26393f7e1dc8fdea85f24e431f847b22654cae1dd92109fc33294a15ccb9199d44ce49c922f139e48c2846cfb32242423279ec48b0c5d3e0e7c18f3d22654f5e49d9415271a482c49e87e127ae50ac0e381c127aa24e449a88df1102446499d930123aa3b0477f93ab26863cd449b81af03ae24f43f088df23aa3b049e8893ea8574f5c49e87e1282a413c91c81b1126e0dac2c9889f21f950b673490e2a7af24eca0a920b061624cc49e87e1271a442c827887f27ae50b40bd898502ee05e449c92d111be4f9ca158fe1126e227c995542b8366071c9ea930126763ecca158efea85b4f5c49d941524164e3449c93d1127d50ae21c9334a657164c82353d1861624cc88593d126564f829eac1c127aa24e29ebc93d27ae237c49c53d7a7ae24f2a14cf0b1f65509e62b8c6aa84b2d8c2fb8b64a84724d40829416a843219c43088cca83f35544248d56a83b01bc1659048a8372d8c0ae8b64a833331416c8cc6a82f24d477e92dd0076) (ReplayFast.packedGroup 6 0xae2a85cac915463e0a7a9c4391ea53c9e793950aa54b3c9c9524f999f323e22799cf3316e14a9e9418b72aa17542c9534f7faa1634e2937d0391996338a78ecf1d27de3dd479c926e9f0f3e1c9f78f7f18c157ee7c38c5caa1b3e1c62d5039a07254327b9cce71ee557e633d8938ab8f398cae355cfa1b2573aacdc6c72b3557de72f87f52a25545e72e9516abeb225c3f58fdca9b3536449f54ef895e53baa09d413127d576e3dd95da9ec73d8c49f55f384e624ea816c89d20594b9e9738934a8031bbca0052ffa5fe24e2a2ec66928b95186334867b0ce651840d953db860e4f6a9f0c30727c14ed64c393b4a36712bc340850f23654c9e1ef9326a59b1de496654fd8df253f27e5ce5f1f9555361a8954ca9d753ac49b55f188de120c8de55ef82f209d485d53ed8f924fb2af6c5370afe476aa65d4cb16c93e5e9408f96abd745643458fc6abd324cc03e919cabcf45640ec862eabcb2214a3155e38d7e21fc39155e1a216482aaefd2071df1576e23e95daabbb10ac39455db8d7e23ac3c655d98a6e4712aebc93908fa57563399138aba733947b955c7ab8e24f2ae8c05123ed573e77d8f230aaa5712ae6c885085e1c8aae5c76f11c25232addc76f2b755726a318efeab8f4bc429e9220ab8b14e48ed55c38fd652f2a7ec43d29f953fe21e94feab83515477f55bf8bc648a2aded15926cd56ee79f88e12ac956e67e58efaab6f0c9c1948ef8ab6b4b5496b83271df156ce18782ec9f97396c72b8fcaab631afc9a555af926646744b09064a5474a8c95255ada17224faad5cf851efa4244a0d8b4ea5db1f6444a92ecab53333cad3d50d19c240e2ad2c0c90a2624caad1c93300a640eaad0c4d91362136aa1bc5e3286d567e56f8add0192536c49954d1a9a249e2aced083127d566e97e86b32445566663b899718f14b0e9618f1cab2f25241c2815b1f81565685c8d492b2734ac699559188861d02ac7c3e1127556362ca87ef10d5562e378888710e9562636a8faeab0f18cc4e98630a6db123c9b65585926607648ce4f63912a3d8aac1c10d02223be2ac0cf2310d555fe5ce9189174a2eeaa67c935085e533aabec631138618d2816c69b20593f5e2478fd6a7af0dcc9eb517d978245f45ce8ba4aaf709941e290c0aaf34bc49095577a3ee3be2826cd551aae44348265575976253ec5d95573926a07048f255399f6a54e292cd2590a8224d2ab8c08523f155361a7893f1dfa2104aa6556faa1634daab6c215058555ae86891b6aad320cc49f55678412557aab2c8ff11a9558e801923caac30afc4c782bcaabf0a9c4b282a0aabb24fc90e89d52435556e04482beaab319a4aabc47d09a9555647088d4aaa723f446a55519e120b5477e554f91c24712895cff1011244aaaa6cf091dfd552e3699222aa930124a75554791be2352aa2c93723ea25848b5554382e205cc7365541910a21daa9fc87f291d54f64528f64a92b24f477d92cf292954ee8ac8634aa7323ec46a55338fb654caa9bc93901ca038c8e288df127954d649a925923bd406e7a78e11238149660749259127939de73b8ecd203554ce47d901311a954c68bd8c80aa5f24ec17b826f271954b647e88caa8a30f8ca28552b8f820984907552996c62d940b781751df9549e18b80890571434628590d09f6f237c7db820b127954968d68e2923c9548e49991b3138646da721ce431df94c863479320a493021c9245521822246b2819c8fd2065547e25b8583087e4c32a8ec937114a3f3ca2c8ff4aa370a744cc829eaa3324ec7f6899522cd545e96792faaa2b1edc3df894aaa27417ca609222a89b4634a2653a3a31a52c4a598c87193232049d14f8f9e722d4449b8935167a506c7c78b5916d94e6e8c6939aa4f7463493d5271a96252cc7ba93ef1e7249c289ed4b129663ce47ba93ef227a3512951d4b125453c76a5994b11e394b268c692c8a4ef463493b55119e7252cca588f7527de44f46a55039a96240e2940cf392501450e9f79142a27f3ce49f78f75227e31b27c4d3ef1f11498679c8f7524c22f427c3d3ef1f0d4a469f792909e673ce4799550f9e723e3a797cf751e723cba941cf392505499e7ba93ef1e72499c65a4f4d9e724fbc7ba8f4ca5773dd479c93ef2575499679c8f7524c9497e79c8f7524bd49ae7ba93ef1e7249aa8bfcf751e724fbc8bf8c92a4d33dd479c9268a4c73ce47ba92629efb3ce47ba8f7c9f0b3ce47ba8f849f1b3ce47ba8f8c9f073ce47ba8f82a4b73ce47ba925b174d4a1e9429286a56346349584ffda31a3ff293fd18d24fd45168c69144a4f3463493c52a7a9664a9a952d4b325493dcea588f729e4f52c46758f26aa1b52cc691550ba9663492a84c4b109663bea8e4c7bf2391541e25884b31e7d53be33494ee9c1346b470491dcaa0b046408e8ef8aa07082c1798261053d54061ad8887208d53fe2568591229553f62568591262d53ee327864b1dfd53e649f855b112e3b3aa7bc307201553d649c94f38c7e3de2a78c93f1dfe4bc43659066a9df1a3c2c78664a8031b44a0054ed8ee61dd477d544391fa2374a2154eba3d225fc80854e984c23f14824512998ee44a463c54e78886229439e54e585a20b5c4a454e38446089c77c54e191fe232a8b3c93b05ee459aa6fc8fd0ab618d2985c9172615537617b9048a2cb459449d54db95be)) (q (ReplayFast.packedGroup 6 0x4a165bc9285170a2e6a814d703205140deb819036ae83596464b573f96f22e0ab9ecb7917015ceeb2c8c98ae73453443b53078f7610c426a57378d965cdc98251a98f761a3c49b8387127e46a47328e690e961b2cb9b9306a35324ec23e866923525c948bb8f310b4a0c04b1e9534ae6f26e43a1573592661a2c8689733a11646fab98d0970ab24852b97cfb327f15cb63e5843f0e795cae49f842b084a3bfc84b9454ae53447436589b90f8e1d0c3ab93c0a46f3de491b5727927e240c3ec8fbb8daa4872876d0ed1f764022b92c4af21a2137ab91d0d323895c86187900aa72b18f49ca571f81c647f2b8ec9032c1959de73e8742a46f48c491b90d32ced5c6e92c91c4abd3074c06295e8ae3303ac8fe57178616412a724d1ef1c9239368ff8e4d23dd45feafc90429e9b2de4b2c8aa31e9a4af4acc917ea95f5c0c93f94aeae2b1fac49f571384ca599ab88c88723c946663f59198a6c710d49b1570f9f2a497692e8f98ae1324d401f9708ae1b1fac8d5570b91be2332b84c93501c60e048d6570790fe1f844365705862a44b2accd59918c55c0e49f8da7120a36a28becbab22f95c0649c874b0ea23eccb7fc4772dfb5be480755ff922e1fac46952f3a5e657fc736500f89b226cc26e53bd927612bc9de907aa7973b049e5514fa29e3a2c4f68728a353181c8d484d51d06403ab7dc593021624da9fac42327e95be68e2900f24614b7e07192deadef24ec17c904eadeb395c22096d4adbf033c8e156bd8f765af28b1d163219e170c3a156cfad9e5b7c3dd878cade70c2c49956f1aade353283cc88520f15bbe2c79198a627045c98956eda56e450a95ac08704ce4ad2b75d2bf25855ba62208742adcf1b2c3a156e5858225b416156e39546468c49a95292b3e56aab70c1d926cd5b7e76a8ee32ab95b763e096db927648344ca920aadb3039c8ef56d792760f7c9d856d5a19e4fe286ad0d520155b4e3e0920eada32a8c4998ac929b63e127c6caa31f195b3e7688edd2ab95b3622187cb0e915b2ea868c6ead93221c8f956c792760bdc90556c58dee1be477d56c39df2021c15c56c1927a21fc8e54f8d9f1a3e0ca6d8acaad7f12443cf5695860e5a52b5ec4250e515aee44b87d910e15ae62ca91daad6f419c4f49212a6831a4c9a05521926a00e4a905575990a44bc63b8c792cfa315c3ac95752d6b3e645dd8bcead670ae44cc82baad633f84ad356af8ab620a2b0fd18f2c3d49b607191fea0734a0c81c8f3927de3dd49368ce29f334a0c7cc4f1da5063c728a1d28322853e6e9418f9aa51f4a0c9474f4ba5063d2a7a6d2831e994aee94192baa2ff4a0c8bf56ad927e23f4b065577a7fe55dab55c63d0c7e3bfab54c2632d4f084c90356a58fd6225443a56a3a46247142698e7d201d513669f893f1efe3534a2692af1a664e6c69590b91ac1576649c847d2bb15a860eb81aea3ef01348fb569f87ba4ee2b4ec6930ab61214317569b92665a660449584ab03227cac05697a19a10f47a14e138586384c15c569585e609841765693927e23f42ac9454ad2310bc49a568f9f7250b4982568d91c21dbc467568b8a6e54d2b44c93300a64f0ab43c4af0cd21992b42c7e52b89502e5df917d2312502ab41c93300a63ca2a9dc1b3208654eab40cfb3224610b49be55bf926e10ecadf54fba9f624e2b3fcb630bfe2d92b3ecc770ebe31e29b8d3710d2624ca7acc93722b215547ac567b8d26156c31c56799aba357c85c8d2b25894f466aa8d571086595a790cc7718f23c849e851cfa44a26d48e75677a4b247fab3ad5f90361496692c8938ace724e423a91c4a46710ec2f19232ace33c3c77f4e2b9c5647cab37d5f922b206dab36d5f9238959ae0909086a18b31dc8628c78acd315648ed5667ac12232ab32d0d3076e234ab31c08906160ae2b30c5230856134ab2fc51b0a42420ab2ec8f30c8218c2941cbdd2bf22f6a953d2a72506596c5ac5283a5062dc2b2dcb6316ca2d444c18b4eacb3323cb048c8cacaf3554aa68d56acab24e48f991ed12e6496449a86732389594e44a893eaca324e446f91c4ac9f12cc98b564d9272238423e92590cd24712b25c3db04d64ec2b24c20923e1591e2578932ac8b434c1cf88d2ac871b3c21f8efaa44324f491089e323a959067f890030f3a0c5c15c563f896a12dc77d563d82b6055c4a4563b88e646f2b1cc94b0c82239c91856378dea413ab1ad10b201558ce43a89db10d558c61f1811f037558be49c88e1226558b6499830b1c05576649c88e10ce65762b15c5a70b524712b14d1552b6e47f2b13c93b04c20c1cb035625967a3e5c49a8b6d16de506c5a79272ac470704821d0430365588649d830f27fe41eab03c93b0442581ab0fceb91dfd58764829214ac3723f499493950c69586649b8f232169585e49b84432c09585631f863d28f5584e8ac81d70c654be648b868b095e4be2b08c917229a1a2c25786649ecf1e9c7b3560f912e50dc2bd85dcac1b24fc2ad88972429582e49986850a1e46eab04c2771275492e72c924aac0f0bcc907534b8d6e4d2ab02c9370d264542b01c4790a16136ab00cd5d2289516e49987cb28b557fe0b081671f89492e8ad924aa513239490c528da51a4a245d88bb3175226245ce55fd927a237c85f4f899272237c99d4e9f89ae3a7c26a4de79bce37ac7ab8217060e) (q (ReplayFast.packedGroup 6 0x52c2bb7c6d129653f6e47088ccabaf433cb9651039762190c5d94e2f835e38bc0d84fff9ffe440c49a893908fa5764aeb836306c243fc49d8fdb2ede51da7ffc93306c60d8449d830b20f53f6e1b083632bae24ecbb79103126a22142638fdaaedf5dbc4ce8ffea27b44f481b92c92329575e88189352bae19cc49c51af927e23f4b9855d79276440c49a95d706be0d548d791ff2e9a24e27edd4b71fb55d660ec81aeae9b24d41b183612e99408e8118efaaa831bc4aa050239e024412ba6c2852e9a413a91bc55523b55d2e49a842f110a4172ba6c2f726915c6e8f991ef21a65c6aa21c53f23895dc649a85e30852435a881d103127551fe4eb947eaecf2d3cbb38936a207440c49e835f06aa0d8c1b283612ca61f8446e97712c121dd43b98f5d29ee402c499910b28865d341b0977106c6510cb048f5d2e9624caba6c93f11fa437ca3f88651222243449c847d223a5d32988d10b126624dc79184430d263bb48728485219e4c42a21c36306c23d743b987751266245c345914d2d0e24e2bb8c36106c65dc4185907aa2ff3a0c26c577186c20d94881893d11ba1f841af835506c624ccbb8917f288624e423e8933208657e491b86210c52189c4679087248e408c49b5443a88624cc49e836306c2594c9238933127211f492288dd0fc224fca4d88fd10ca2444486947f2eb24474a91957ca887510c49f517f86c20d941af835506c6594c8af8937127e1a4c2ad949b11fa24e4a2a886708fa4f8cb0d917f2c3d5dc646e87e1122e554c49f50e9926e43a49bd5457a8ae24fabb7c7c1209d5a162c585552d095c7636a971cac77123cb1d576da2160c2ca3e5767a4d25d9a7ffc7c11ffd5806954956f2c015dae3dd86bf0e4539167fe91951c895da643f86f110ed5d9e84894a92b55471e3e691c6aecb1eec7d993d8a8ff3994734974ea8fb51f4a3f57639cca51fa8b8cc6318b244bc635973b2a6232a48b857619e164b72b00cd4d1a6635846a49601295d55466628cc72832554485b575f9cc6399cba7575d88e64912badd5f9036d5d6635c86d124453b5e76b94b2aeaf17b42f88efeaeab39a473390d1237626e4a3e57538da23c8aba8c9c523755d3e49f92f1243a418c36585531dfd45c665e974119a632948b850f99f665b52a2bc9031ec5440e881893aa2474df42159122a4e33c2c77f5103a2060d8c1b283612ca649c4b0487750ee63d7480594572bf2410c0d9915921f1515e378836324e20d84b04900b127211f41af83552ca648dc49c9615127d3b563dd893908fa40142158eb92dfa5c0435d94b31daa1e32938c93911c249c486a893ea1f31bc4885893f287e23f487c947aa1d71f1c3a04f9f84c23e7a75bceb721d63af4a2b54839eae402aa7bd60929ed435647e93e6ab43568426d96a3886246b2938c93b22060d8c1b09271075e5a8cba5c93f11fa24e423e88e106be0d541b1836506c2594cba587750ee63d7486a910b060e1bc4b0a94832e995d2e49f88fd127211f447087eb06be0d541b1836506c2594ca4d924510ca402cb8b910b060e5854a41923728025d2aba6d2372e9757e4a91953aad475c5c49955238ab243bc87f8efb21a210fca915271927e1fac881835506ca0d84b29915726ce06c48ac89392bf2238423e87bb24e20d84abd527191fa471493889370ab65154b0d842b2d46134c7449190ae6f5cdc77f5749a0a624caba3c1bd039a06daba2d74325793dc673e84d2a4eb20e441f894aae6324fcb988efa9eeb49648ee53efae3a24fab47cfb32d1d52c649b855b0de2491c34984431fea4bdc7dc86d11f6658642458f68a9671d0c4dc87469e73329c65c5271836257e49dd813f126651dc80284312a6940e621f9316a5cb1d6477f4e4d837a46a60e781b2a7f706f49fd544d8c7a4342727d085258539168149037281d59e649f8d3f1a9259e28b8ccb92ba6333cab795a71a9a34cc6b08d4924fe35748149145281e49f693e9036a2070d541af964d22060d8c8b88361095e24cc7ae9507122e2334b8bd7171275440e86988dd23fd45c6b26835f06aa0d8c1b089390cd211f43dd91712c12440c0e181bd0382413c80584d51c8a393c2128e491e5653b2881d1712c1219a448b835506be11f491b88e11d724714881866512760d8c1b283612ca65134a278f5d209e24cc05382fb0de246a48d691391c9945c6334891706aa0d7c23e923711c23ae4881866512760d8c1b0917120964b94b79544d88fa4d2498391aca207238449d836306c2594c43488610b2e1654a769421127e09cca00914d22063a74a3d9176a5772de45518ab512662b24a6d92baadc72de4b715703ae065132ad5cb79154656aab2cd65916f22a8c81c4f1dacb22a8c5bc8f1ca9935c0ca6453a3acb25c0c9d154cd96f22a8ca66539bae064e6a941cb79154659649419270a27b59645518b79250644f28c6d65916f22a8c941918d1e7252cca5893ef1eea49d47b85511acb22de455192832a214af6b2c92bca27f2de45519283227d49865518b7924c14a66b2c92989e8359647a04f2f95463cba933d65915462de49419266ae872a8c5bc92baa4cb2a8c5bc9264a4bf2a8c5bc925ea4d759645bc8aa3250649aa934caa324d1498e5518b7924c53df65518b791ef93e165518f849f072a8c7c1509196f2424292dcb791546496a943cb79250d) (ReplayFast.packedGroup 6 0x5b848ac81dd126e156c47088fd29be5b3caf392059d2618fc9ca920527c64acc73a84bb097143b649c90ed28d248c2bc4c7bb1272609413986f1260e5e2487f85592cba24e423e8ed912724e54b0f922f0a6a3aac77f8ef52c2d597623e87bb1cc639842158751087251ec8028fb922ca19e433784eb0f8e1f3c891965d3029607649b9789088643d285ed2f726523bfa9f2d36722b210ac80295f9036248e4b7d93e4b04f24fca2a94990ab243fac10c93f0fd624ecb2998211266609c49c88e122860c2c23e893f304a5dec47e82730de20e8c1d68911121a5efc90590bd303a18fcaf8918f21e260a4afc925928ba3f1cc11950121fa47fac0ec93908fa24fc47e90ef11c21eec7d9912327b2221c43d965523fe443c92c8eff21e210ac9e0852309b5609e499893908fa1eec49f8935304e5b849b3915903ba609449b82730de2156cbdf88e12ef623f4b67961b26de21449f24fd18616598c8058e371bfa4ff28a1c3e707be23844665829927e077449b855b2c1a579c8018ff1051a0b02c13c3df30493b0629c8810a1df24e447090ef24263aec76090f0a17b24f443f90bcb043594c49c893f1276607c3dd948908fa4914c109825304e60a40bd88e111fa0e8c1d691431fa224fc47e89390f765224aed982b1d4e4ce4242981c9fa35954bc48fd11da94c1e183938f20953b5649f88fd221e3bfca1f982d93863cb27e8c7bb2c0652fc2128fd0a28724f443f91429deb4bdc8ac945ca2871eeca44847d22863a9477a900f0cf242f2c14c9352ca624ecc1381051272607cb5089352ca624ecc109827020a24e423e9245127e607c3dd948911c223f4c1489390f7624fc49a810511fa60b4470965310c64d9c0d891592bf24d0c76a947b305d60a6c1496c510e2221c9b381b1027e57e49839535238960be125907ab05b4ce4242863f2bf2584c0db582b927e23f4ba75829927e59a42ac853528aa52fc77f5827927e585c49f8937127211f492294011e45609647090d4b04724dca008f22b04324e4bbd893ea27745ec89d581f87ce0f7c47088ccac7324e423e85270a5258e449c5431926a04140cc9430b03b584ca2e581baa7657e491850bd88fa1eec49e86bf11d6576c8e5882b217a403c26d866f0856466cbbf4f219e1a3c82c0cd485201d450e3dd948925ee5dfabeed7dd12653a9649e977f1d4a576a95bd2b72285449e6aa8d5721060d441a79126b02f21fcb5d581590f6252a798c9351e62479e98e91e711d624f28f3d31d23ce496485f5777aeee24ca87bc93f0d963b5c90e58058da243fa76cc6cb29663b7c76c878cab07560c0d857b1af62601487b5813956a2cf449a89331592536cad5578182065e02c08c30b241953c67358e651cd253c2c07c34f23e56036185920ab0173dfc6a65779860e0884bbc5809895e5bcc8b24f6da19a3db2c03c1bd03754b969e087c722395efebdf893aadc700fc9f9813f2ae5405e8599016a56f5f1495b5801830606048aa95b730015f9655a8b3d2fca424478796e2a25335546ab884306a244a2b3ecc7718f259f497258059e46600e36894e6b0033e8c90357ff906e52128bfd17f09a95ff680196b29ca304fc72857fb90865532bfcd50b1f1a4e5c55a57f7967a24d449b8b5128365f6aa98d5312e815fd663597e0afe7031c4a457f1ac7a4c72920cc6322f64902bf7c2611cda0b0a76bcee11dad5fb679f97eb9e46465abf4cbd31f35422ea3e90d121155f9e5b6973cafcb2ad459e8935212256ac9f89130ad873d5cb6157e383b206e28c1d18316c95f866409740afbf238446657dd83ce3d82bedd27321214cce999893a9e633cc401f8722afb3390477e51238f76448abebc87113be21d2bc8c6f12f215f56bcb8d56a3f7154c418853d0c7a47ea8a5d14b12655f4e7929010afa342445c957cfabf23c7c80257cda5ba4042be5c9331592536c92d57c9a5ce3bf2be3cf272b4e5c0abe2d0911f295f0e1308fc521c15f06185961712655efe1859164af7b154c4219062aeab1214baa540fa81e5eee93b97b9a32a40dabdbcc5918d543d649b8f2321e95ed6130920caf673fc48dd57b18df624dc86785572c315ebe7ca96ecaf5b3204ba08ca4af571afcb604e31a7c65702728ce512ca638c2bd4ce1705815e9e5b18b652a523c2cbab513b99622ea4a058bd31f3654345d28bbb252a31bc5e78c851f325cec62b9299248331ac9d14e319c9638c41c7924122760e5abd2cf0f22615e8e65c95a8a1c30b0c15f821521c1390e5e78f989c270b0c7098e42af432ad44998ac929b64992bcfc0d312915e7604491a4a40f085c903579b8fb252b2931d26322855706a0995c0af3302148e053a1a7424e6abcbc34f06a23bf2bcac7d921f9448e7d99122af2710ac39257918fb25e4444a89df29595e4644a90fca03b407449d54b99aaa52e46ab5233a46624dabc7cca71972421466756a7ad4e3be2bc6c5592b89452eb1f8efb087e452abc5c7eb122e5e12bc4c7ed28015e1e918922f2bf23dd2bc2c5852a815dfebbf893caf071d447d4578182fa4b7a873d0e721d95dfe4759350aefb38648ff577b91c2526abbcc27305f20bb2bbbc08923815dd649e86bf10fe23ac85f518bae863d3495e918b189d5dce29c96c4aafb1fac48b88fb2aa9548e95c92bcae9b1ad4aa554b192765c5c8258933060e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2c9484f8ba0523e2a7c9d0291f255ceeb9d9298b07f5cec655573fae7632a2799cf332e7d4a9e953973e9f372f547cd573d96de5cf2c28c905127d43ae34d90eaa117422c499569584425a52745c27330115e1e8999786b097612c49d4f319e6224ea7cccf99127557c6af8893ab01b603449d5799af3224ca7cfcf9f12755e2e44a978aadeb3954b7a564bac9624eabc1c3e7209d492e72a924aab8f399cae355f79cba57daa89ce5d1cbe544aa8bce592a2d453e37a8232b02b605449d578186525e02c12c3cf30495e363ef978ca48b11c492256b7ad6e24fa741ce83229d5aa610296a8aa3f1bcca8f51b3a36624ca7b7d2591edd60e6c1c8938b09f0d3c96e584b84d65b1ac1cd821127e55f4c1c53b78ec61d849e05399891e1a248174f3184d60bdc9c65275a4ea355a8f3d3f9273e433488591c09ca324fc2ac9456afab5f546aa577f9072355aa5ec6890cc94e5e49d827330195c76b8e893ea37f2eec92e55e9abd224ca7ccc26b1eb549869308f98b07324fcc108935307204148df939711f61faca5e893aa72f60849cb95cb12714e5e49f9821120624d48df81c130720414b299397126624ec1ef915727e657ac0c08939027e4dccbbf893f0fb2394449e577faefe39444f0893d10fe479c01c8fab1e615dfe49a9821307246fc9cb8933127e04140e0893b07be455c9f987cb092257ac481893926e604fc728893d2efe21fc35f9399276e479c01f87209ca306041ef8e511f561bc4a0a51bf927e60848df9839309624d4082893b07be421a8dfc8fb0fd65a3449c584bb042612c49f87eb237d612eae58938b0931ca44f68720a37f24ec1ef89353072041449f98212ca624e423e91bf03ba06bca2e98493096613cbc184891d1618f42a99851245946fe23e83df127e240c3dd8933092249148df84ad307e1564a5f862f1e5a4564b959204a37f11f44999245092224fc48187bb291246fc8ac9553308e60fc78084252bae401426d95f91d4a06e49c79800a37f1eec499948908fa4914248893f120618bc8df85590aa61f343e296c5307e5d34212900528d6595433c9844b0a33aecb5b4e8b9d161bc47d9939eaf07240c7968e8b0de21b549cf97830f3d3a2e1ef9306b09f24e449f8903309e3a2cc28893f120618ac87c58519e5a24e423e985111c248c287cc79b24293a2e885893f12064ca49b98e8b1fe21e6c9e19689242a43342ac90f89d1724fc481932930a218cac27c93908fa24fc4818e931e5a61444709230b0a3442c23e893f12061eec31d985108563ea49ca86cd0d7648743c688e90f92613ac28c47d07be1eec26998511d1639f429295a33099614649f8903272a1b3435d924f0de248747708728b09f1f0c84e584d8de24fe2c25c47d1206124492284f5095a18bc2ac983eb09324e423e893f0f764db426a8425307e1564a2b58478ab218c2c22c6cd213a48728dfc9330922240c31791bf0aa643447d486cd0f3d52f6a5e9622abaf1b54aeb58439ce63bea861c4872411447e2ab911eaea324cc868975121856106123824923814e8695493a0b07f5b14ba68efab07b1a6c8e35091a1223e42c1dc26b2c0d60e6c10893f126e1fac2ad9456b0630f7cc1857c7aba65f1ac1bcd5d1c8b49e493b8e44b06b55bc6998d4d1a9235846ae9833a4f24652c18c17b2dc1583649f89030da61fb4b06542ba8563dca76ac935066e0ce4c11d1dd12ba477ac14d5f926393e3e7c7973cac4b5894b9e574199065d02999c24b266557c61109332aef30f7cbbc581584e60f7cbdf5709926a070408697089deb46245dd4ed9926e2d44a0d8f4cacbb24ec13092b385e64832a30c90d110619e48e45655a1a243fc26d531189164c42902d45d2009542ea858f8d29562ad2a07d5a71ac234cc93c8d491ffa3574814940ead9f5becc0d4fd18f6643b2c15c9330d263bb2c13c4372375607656f80cf15b940de3f094aca32b3ff493b9029232a3e2c81b8f9c9e8b3d1449e5789820a24da7a2d1f312e647b2c10d821122e3d12c12c37f076a60929f2c1dd0375609617d81cb24213d1649f977b12714b7e08192de9e631bc449a81c1127a5dfc43f86bf1cc63cc4a3d8f44a1d723bc34389b7201243ac83a4e51926a070408880391ca1608649f87eb3041394698e8e510365608649c893f127660848a1982504e64f9449a8939127660848a1978922b21a4c9f98936af1324e449f893b3042450cc1282730de250529f2c93306165b1ac0fc6bb0e961ca2bcfc0d12f3d554e9ca861f0c3a5152c10c93f0fd6608449c9553127d579e84b9196aaa7238448b9552b04324fc3f59821127224ec49f89352ca6579cc108939127624fcb29981f27ca2384bc4817b30494f9625584ad2ca624d449c893f303e4d9c8ac93e503ae60729f2d36722b211f43dd893f11fa4f9437898272179579e499830b2bce0f7cc1255e7abce2384c15817b0112233c99f83c904c23f42c15c93911c2579c499830b08fa1eec49f982504e61bc40c181812e2e0e8c1d383ad22ca60ac49f88fd11c224cc8ac81dd126e40c4a6f96cf240960aec158e611e1210ac9ac8751280651b4b2a91ff24b2039c8e28e1328c24acac15c30b127224fcc128273241611f447e88e130565ab41469562b05724dca2e918f2c3e5dfcc15910f2ca94ace71b8ef8abcf24cc23e893f26ce) (ReplayFast.packedGroup 6 0x2f1c49a941b167a543c3b987751e462d445ac97e7173a4a9c5cb8ba928165fa449c8b87172255fc72195fb2a165fdcbd78c59225e4a14946928f18e24a4cb9d87e10ede32c4b048d9519b224fc69f88fd217244944338d69257a57c449c9189170e2f1c49a941b167a0e04bdf96e312662b2455a94db227e5c0aaf8cd292be2490295ec76f178e24d4a8597f72f5e24e4a0d8b3d2a1e2d445ac97e7170e2e44abf8e4318b233645ce92a7172e2ea4a0597e92bf644bc942928d251e31c4949973b2f8e24ec12594f6ae075efc49d893507025b8c66c8bc728362cf48bd97e1307e32f495092cb2ba63c9cb8195a72f1e4af495d8c63060e4592ae1d8bf2842365449f88fd0fd6437c488890d10ce218c4288d69127224fc47e893b2b861fac69f8d2b127a2f1c49a941b167a543c3b987751e462d445ac97e7173a4a9c5cb8ba928165fa45c38b912afe390cafd9189250a4a34947876f196258244f88cd9020a45ec94a9743189e315c8978c712e764ccc55a847d0f763e3487797f7314e5ebc73091930c7e4504afc922f274649647558d551aae449ca76883f1c1239bc876946ca6672f1c49a941b167a543c5a88b592fce2e749538b971752502cbf48939170e2e44abf8e432bf6313c62b912f19b24ccca5597c715925ebc7c197f6ae8724f45c38cb119b22f1c49a941b167a0e04bdf96e312662b2455a94db24c63164897913f2e764e6cba1962718c55086a108938b0733ffcc1c5421ab962384a109820a4cb24e49329840a613522498451efabf242cac20d1892dd94c269848934afcb1c7c43a5309a24e420c0ac803d30524c22920d12f18e24a4cb9d8cb124814e6e695893d1a7e24fcba0983f197a4a84965939ab17b45ec95e56e3926a0414b7157c183ba5a3c97b8932a8d7313c8bd8c57190a5cec92057c79962313cbe38f8728d64a7abe3cc4f1f0e6314c1f978f197a4b2cbe35175a63a54d4b365557abf2555a95cd5f908fa471289dcc63173a313c89d54b18d7e1cb2c5fc937127e22a4c5f86890b1e62ce49f87eb31854f8e49b893f0ab64f8c894c62f225218d2c54d30726cd481e1149206b17f62fc49b893f115262a4c59893f127252c4c5fd8bf315224ec49f88fd2c12365449b855b126a24e495c98bf315224ecb04893f22ea0f8cbe098bca57335a4b2998ad0fd65f0490994552016459437a92b910e2605c1168249110e24f4bf291590d264d9c80d97993082387c9ff8ff11c3218c4c6091eea86b1a4c49f855b1d9e50d2c65c93b07be4ed48ab5435a86a18bac64d3f1281a621ac63c18326cd6316631917b2a4552c61ee893711520d8ca5858c3927e23f449b855b2062537c9f191299d3a44a2c60c63f2ff55f9649b855b27c6586a95ccbc7127246245ce8b3d2a1e4a9c5c38b9517522efcbf48c4f2a1a24ec3b7893f2f824a14945928f19623364b048b4f16b224dc631961722f64a5c6378acb190a3e0cb9d92732e7a2e44abf8e4318ae31acbf0983f197a4a8496595d31e4e5c0cad3978f257a4ae4bd7936b2fc962fec5487730eea3c8c49b50d98d7e1eec43f88710e46109486c58bd86c645dac5dcf0f272962e649d92d12e2d62de3dd8425208162d68ac9366b1671dd43b988c9118e5faac58ce43315f2e44abf58ad91fa570ac55d7991df162a67ff9838b14f1bc489158a59eae55c2c51c58f122e4c2c3349507297943eeb6290fab14321d482385911e7d44a6909945526ba3bfa9cdd2a32ba655bcb818d4d2b4e4abcbc7939b257a44a46b057af973a5ebac4fcf0d1f653e2e7c58f9c9f470f147d183b0b13b40142159736a6634334998589b9fe256bac4cd15527c9620e9a19882a11308bcc4958779f6661da742ceff31023a1484458978d12618aaadc2732ab5625637786f330d9624e8aa9156b1233becc47c5392225623624591b89bf31f2c6fc525da3124972c45c4412c9d622680186d52cc5621e7d99736aab70c2caad5885aae24b42c41d2f731033ecc98284391f7161fe6678f72b0fb4344807587b8226588ac3cc81923214316afd8c6e9e433c84862587788761d0ac31c54f0c7a618ac3ac32d21963e8cab85151a2a224dac39cfb3276610ec9fc4ee59dca46e29e6d315279961c697892fd242561be56f90af15b95876c28961d200618bc7f882c0aab70f14aad586d9df64bf429c90beb0d73fc48185869a2aa07040dd58679f223bd28a8d3151df611043449150a9e30a0c14682bea8fb156ca2a575f926624fc47e947f0d165d7ca3e4fbb927e23ec7dd4f939f263e02a3fc93f28fe53c2c32c087057d618e31b89c726c16186abf8e42b0bf109477d585d8bd217ac4a555598f761094aac55b3844256ca9f2c1c1020a4f92c2dcf8324e561666379857990a5cfac2ac2f3209d560e13e827f2b05614e04191f8a9a70414a69516da2aa45b2c26d159037143e649984430d26516abd7c939170e4624bd75845989e3e1aa35d83f197960061328e6d057d3a9665f8cd2a40b0c2cb95c0892b5d3e1e8a0917b2fc146566ae9194ac7712c4b1d5183a3062d8aab4cd552ad2355ab14cb632eae2d92825c93b060e412a6f5cdeb1bd258a2983c93b130e4c1abaad75512654be633592f8aa5754ac49d50398de612b481c54b792760f8ca5b559b9cb23974acd528fa51e3e1a7a5cf4b1f0d4a469479290a533)) (q (ReplayFast.packedGroup 6 0x2d64a19590197222eaca0550659be637b403f8fc5057d5ea6499807f2f524192a21c9390ce6510ac7fc6f520f563f623e87bb0f1963ee885920ab1f3221c44291dcaf575eac49e4ef59f1a4a045ac97e71726496c77a8938a95f49e4a5758f7926a15dc7aa58f5885e222c2db58f392660c3cb4453e98d164fa2c78d0e7246163be38984d6a8d7318cafd946ab1db24cc18592d1010a56bac68d60931a157763a895dcb19724cc86681dd1e8550ee74d92f4ac270984c0657259cca10acb92525da4be497293ad2751aa9608ec118934b18b313cc624e999e4a45aaa57c917295d4bee36892fa9d433a8474c9612aa532d8c5b29529126a468c49b943b319538a67f884fb238138867108e292a8963ae1b4836712760bdc130904eb1d31bc444a98deb1cf3f14aaf58e5a2b621dac71c1590096427ac70d3fd2d415b6649a8fc525c25b62928c66d11b24942c6fc6d50f961cf2995c37f265563761e883d91291636e1359666b1b31bc444383772d49635e47e84850c71635649c88df245d634e0ec93fd26cd48668b49218a77b24ec11593bcb1a324ec18596daa69f442c187934eb19f4f043b18f46b19b1eec21784d2af0b3cfcbc25841912a21da86bc42f21ad38ae71591feac4f3ed4b34516d83ba45b2a36cf2522c1564e8ac9592a40f09c490353a39e824a6aba1d63d22d54906a12967f1dfd5c0e0f49704adc74f0430d55f1a78218d2ad8c7bb2b614c262ac95ec9d0b23847425741a36e27348da58bd823e0f8c1b658cb82c63bf2be0c93d217f22043f090bea43348644a552678d8a488ab45c1232d1555467138e2d2a89564e79285cb1e8550cea198f492fcd49de1e18948ae0b0f0cb82586d91d661b2a19cf972fce50ccb9e58359f6a552a7b9ccb12f1e4b2cad38f7330695dfebbf8d54ad17046c77c56bd860e0bb2be3c7e12ac94f863a893e0ae731bc443f87d92e71619e5c38b9130ce24e2a00c7f128013a1646889f711994aee5dd8f9aabcf4534af3583985de4132aabc63f2229419e90e89d720cd6166a869858a8d731bca3550fb8de243ea7ffc93303ba5e62bfcc65f0cc621aa87dd0fb2ca65fe47ff955730714e6e215850d09ad51ae658946aaab312ccaac55578eea1dcc8a69556b027124431955bb922e56ea999c2f106025b6aa18c15d240544ee21584d6a1f7594cbfc893911c239e449f57878c7e4b74bc34e7991fa57fabfccfff2ff260e473c98beaaaf2324463886ab17f232446391969bdf37bcc5f508984624222c5fcded1be2505abfcc93b127e62b449c98390eea24fc73c97f9127262fcc1c877513e224fc47e8d951cf21fac4698911121a3ffcaab978d21f5555e49d95571a5635a449f87eb178e24e48c48b9d167a543c9538b87172a2ea45df97e9126a506ca858f972fce2e44abf8e432bf62e94942928b251e1dbc65889f12c12336447e8d3f020a318c637929322762f1c49c9189173a2cf4a8792a7170e2e545d48bbf2fd224d4a0d950b1f2e5f9c5c8957f1c8657ec942928b251e318c6379293127e0414a55915727e624cc8ac814528624bdc9a1803f2cfa570c999513b88fa43bc89d8bc7127246245ce8b3d2a1e4a9c5c38b9517522efcbf495fb250a4a2c9478c6318de4a4c6b4893f0fd6336447e97bf1266604cbd78c59225e31acb9d939b25762d4437894bb0e3a156c34984431fe65a7487b8e850bb944ee627913b0de252ec3dd8c572aea35546ab88872e7620fcbe390ed0f0e5ebcb5e87292fee53b421881412d163e9abfcc93d0fb65e347ff90faaaaf092ca7b55c3990a5cea81bc8c7206d39e673c893d127e1f64c1c95c3118e21fc3788fff10e939e6ae1893b30720a041ef8e7904a6092c8054e798de224e449d95c330720a0449f83df317e24d473c876d0ee2240c36a97311cea39bc739972d0e7a24ccaf094ab21661ef4aab4e79b17e570cc1c8e79118e45ec5e38939126a506c59e97f91f2e5f9c5c38b912afe390c6278c5718c631acbf08cb1173a543c9538b971752502cbf495fb225e60fc65e92cb250a4a349478c7125265cec9508cd92ba63c9c378893b050224fc1ef89f10eea1dcc7918b512fee5ebcc62978f2b4e3ffc6b492772f36564a93bccd922f62f1c49c957f1c86315c6318c6b2fc25ebcc62978f2b4e3dfc69f8d4d255e46245c3893f126a506c5ce8b3d1a92512c93c8ffd1f265ee493b8d5d2cf235546ab835110862104aa892c30f121e0c93393f326d6456488597c0a4cf2ad4898926715962b240ee945d231e3eccc4e4e799cf260e446395c29cf3570c49d9839050262fc7ff83df1cf2094c8b24e7992760a041ef8e79295a34ac5e3893528362cf4bfc8f972fce2e74a8792a7172e2ea4a0597e912722e1c5c8957f1c8657ec942928d251e318c637929312760a0408298cb302a604cbd78c59225e5cec6358933196235a423e91891a7e24fc1ef8cd911fa1fac3b990ef286a2d4495d98bd2e82329cbc7983f197e569c95092cb1a664a8cae98d492ade3534957944b24f23ff47c997b924ee3574378930910ea43fc38a91651d5a4f84a5f97369cf324fc3b6877112061b54b988e791ce61cf48859164a6131eec9845421af424af2a56c6f1206d4af6b7691891271570e49d95c30fc24af41b083e729594af6ae198bf257a5082a56c6f12959393e9338e4ea57b) (q (ReplayFast.packedGroup 6 0x1a2c7f35061914641828bac1e700a6054ac85d90b1f894cce1ea9332a5df11c480750618f9e4182c96d92d0e555a9e80186d52dc95bce25796f32db559b61af95449d773aec9095333861244b276acfc504120a82c75d8eb04c224eac75d8eb0b0a163c49b89352df60ddccb0893b1daa24ec13082f7283a63ac2c2893506ee5bec2c7893721a60ee44c683bb266624ec18496daa6674cccb1e982324b2039ca748efd1e3e01b4b3696a6a4ef0efc93b4ed585ee527a870c3c521c1658649a80e702aa608ac75c93b05ee09842c2893506ee215c43496fb0b1e24dc0ac8def304663ac07199610b0a24d4b7d83770b1e24dc0ac893b04c20bdc6f781c9039600ec430885d10d2277c8698ed525de45d478f8e9120924534765951922160c1c18487471cda1d4c1c193c8b2c36584cae83092db5657607181c9039624ec13083771cda0e0ccae806d051e4b44a8c8dfb0552577acb0c2f729ba0a9c036820725a2657e6fd8ef8b2bb0bdca81951b20be0cec9e487530e5626cc39356a7926a0ddc8ee91e50666038c01c92d12d4d3f6ea768fdaab57404c86d51bd88de12048de57679f1a5d9aa66d4cd2b5624d29c8d0cd08864e448e0595bb232430277ad5f90cd206c2799cf3316c64a9ca878b3d167626045b25895b12a24f2b24d6491279497692e8938af0b245cbc2543593ba50d2930cf7d24c151e69ee9478a7d7396c9f54f7d9efa3bd2b13ce572c4d645e7be9916ae4b398cb925365a6ca24d2c5cc3dd317161de7319876b06b3974c1a58a59bc66292ac1c9a12b05582e72f960aabaf3954aeb564f9caa593a835d06b127d638ec718936b217642c49b52fb8fba4beac8dc7dd323549463df9250a6674ccc49d588b8b1a622ac1dd83b127537ae3459686ae9b1db4ba6557d8ede55f26f2cde51bd56566b298390b2af234c4f988ccb207072cc814e29a2b238a2ba0d74112654ba611692e8a8031dcca00546191b65182b1dc7712c75431e3e090c6a833506466250999cb2397c47d9098b2ab37c46f695289be737d46f99528b2a724dc1218241042a4b748fa5323911e4c8aad0c4d92bf25682bced79d12655caeb958932b2a324cc0f39944b29f2254bb45739912a5ce2ca6c9370092404470580bcb2970f1c1e0963cb2933f14b725947910a15ec8234e1d8fc264726ffce3b1bfe3872ca2c933011258b2b85c7e12e1547868f08934b28724f43ed88df266d5f6e869829eaecf5d9cbed5941913e5502c9fc7a50f8a42029d5d3ab320964f649c893d291e14e47c4593b922e53bac9cc713240161ee1f1987aac974b44b254ea1b2324d36190934cac1724d48ad88852c154d3e4de98d4ad2f1d4490158439d5a610a98bc2f505de58f2738d10b2db54e763898fb30e1e3a7ab24d7972c923bf2a0cccc728324e729b1c93b07c64ec2ab5c8df11a55b4e49c88df25fd632e77d96c521fe1094a3190d109ad463e8c78938aea3012c7e05607926e077489a59338f2e64ca769ced11da61c9ab05c537299d64d649d83e33269454e499830f00a6406ac9ac22b2e415cbe44f972e9cdf0bdc036829ea7d7152c9f559379f661bc4bc99376b25b26cc393518f88ee463ab27c6f9229a593ab96c6fd2e59575e44a95d6b26724ec6b483e3127e1fac9f789373266395c3bc877b325a27ccb04993710ae165c42e8e7322b639d4737921d20da24d4c9a945122a624ec1f1822b2e42582c1839606ac1724cc248960b04560f8cba8869731965b4c3db87bf22164274ab558cba8a2518c868965509ae26f449c5153a7f23fd47d995e10f8224e4a2e8e9eaea35d448a996d328c564d649d8d6907c6395c8ac81dd1266575c1159153241a581c3e094632ea164de49f87eb28ae58244f9877b326664dc49d8d6907c624fc3f593ef126e047c72b8f25102a64d417b936b2762442c9c683632b12575cc655935927e1de4b0489f30ef664b4c999935326e20542a98f25127635a41f187eb27de24dc08f8e5726c6575c49981dd1272517473883631e8643349fc8ff50e9e3ecc890874d0f921e3c3c98477231e482428d91689ce31094b1a9051273e1cf47d98e711d3d4d8e2128f2512760f8c08f8e5704560e24b90893321fe4d8c98b90cd2d2e564c9a78edd1dc21ca418396d2a69f434477f934f1d425b4c26d5937927e1fac44a921cb26b24ec6b483e305e608948275933927e1fac7289012b2633d1c76e872ab25f5e4c77f592d9ad21be442d91aeb25724ec187920cb25345ac7028f42ac3f587c4375927ab2647a64bc91e8b24b1fe419096532975648e16582a2a86750ccb1255d5854a3c7caea8938b243237c467591fa7824bd2a02c585280948ee91d84dd09ae3c7c3e0829eae435c8449d591d90fe4372bedcb4f126e24d459d91a32fb5646e35b954aad9b2294b66591987b624ea964d2c52591645e77a8e429ee74aa47b959159e3e0a7ac89ce071c02470aaa7d54f12716446866873cabfb14fcafe590f9c42477ac86d3c12431642e0aa80ed22d54f3649e837724db49b449e52cf9df64b3c29c93ccb21347d4792909f320f1a2c31758339a7e34d46a496791ac660cac82d33b27963bfac81c2ff2655587e4fa886c9e8f3b4c770921ab19f633c3b08f46a76f24e491893b72c3d3846afc81c109a9385e70b8e11057d5d0e49b81052e8550ce940893716a2) (ReplayFast.packedGroup 6 0x54aacc6c26126353ace7da9970a39b10bc8e650c38a161e8c86155e3884a578ab8cc0e12e313abe7578eb2b3173beca60988ab313456434593f2aa7f54fc49e56a3927a0edcbcb980f1ff245c60738efca4c3400cb56580f927a0824c075981876e527ac91c06f324555ce77e92dd007655caabfc9e30e493ace7599112a8fb51f449f5433926e4b848575983a2165b6a74ec6351d3a18bab09d613127556c637895b0a6934d24339847d139263327fdc935085e3feacc3d2f726524234b9b521f927e240c36a921ea15f24dc8b5896320214ed649d8273276949c6a1292712a5147ae8aa83b0b14b16142bd8f352d4224da833d067127d39de44a90cf10e165fe0bd98af92722e1cc575211838a48427d5c7e11f554e9649a857b286e4e92a0cd0a31e125062723c93b0616597299fc93911c211f4918572b85ee53a2bbbc1d92eed42d68ac868903654296c2890a50c5d4e460c0971eaa3b4dcc7d9524d9eea24ec926822b095e24cc25884b30cbe196449f951d126e22947da912b31864e442ad90b4aa3b24dc885830b126612dc25a84432a39493649d83e32c8d5c3e5ce91892e1d4bf613288cca3fb24cc042962c9f57237ccab579d80d601dc8fc4e999122226c9e051ddac7a4772afec88b2bf9467e18c919eaaab278c3944f759eea24fab23c93b20f60c2cb234f758ca23dd41ee955502f624ec74c86f504620894bce8fab23fa12c4259865f0cc64bf4ca751fd927a0f1486051ab87060e1c4a45537a0e2429abcec4b1096624e4782832d24aa5e04a849259127a1adc97e88df2676571c8e28fb3097e130c3944e999eea0f7425797171265457e49c847729e955562578f75126655540c181813171432e3a88fb8aaab12cc25890972aaa19644818f751266077449c9373265224ec25984b12196457c1158fb30dea3a642ac862f1fe222548f34e99aaaa240c7ba83dd022624e436a832106ee06ec3318efb2cca404caa3951323fe04a49f783631d323d8a8afc32106ee0f7484b915f1ca2433c7d994b5273d432e25884b30cbe198c49e92fd329d4326792862ea9f31f1cc8f5841927608ac82555559eea0f7432f86630fd612bc49997170dea55541db893d10fe6102aaacf75095e24ccaaa893b07ba5c5c1178113046245b40de91550616077413296f305de0bd43f588fd0ca2196432f866329f208c4177826505920a2c143988530ea0ec41e190c9329e49b2a7cd4f91e3e432c93b83830786225449d830b04ca0f74089979d065a54dc1d891ab23f95e76c5c8085057e0efcb0e93171e4a156caa250cb87620afc04290caa9f324ec25789332e2e08c418582652de60bbc17a988530ea0a8478283b12a120f0c1df92770da2544c98b838329f245ac44a91ab9e4a5872aaac7eb11fa3dd41ee8663127609cc25784b32de624ccb8b822f046224e48aa955529da3c1414d98849eeb1fac7ba84af12653dd67ba91ab03ae24ec089979d037649340bc92d1061641eabcec4af033e06f40e18f75235624e449d86510cc60c2c04496892f3a5cac99f90cd1c8e46ac04484af12760c2c99f90cd2d125e740eb9945033e06f40e18f7532fe24f41bb866302263c1c84c86d104c241ecb7986f505de23f473b8f25330a37a4c52806b05160afc1e383c1262e25241c1916b113e55743a1979723d5391ea848f051eae5bcc80586f5310a3c7c1458e472d4e655ccb888db11ae1e543c887991f721cf43a788a3215e439c7df9209330d391e782830b2f3a3d5cc42972b1c8e02240eb88fd05160afcb5383c7078239dc4a48f250aae0e0cba159878a6a3eca8f5c75323d539de44a92149c7b38f48f551abb2fe24f449d8f750ca2196432f8663022623f4a9688d32cce3a5c257893303ba64d48d581c1033e24e425993432cd239dc77d8f071d965bcc185900b0462661c3e089331e4a6614042889512660c2c8e0919d219a1d0c7d984770a3e660c43b59879fce18d47f891212382433444a8742a35724e432f86591eea198ca9688fd11a6599c8d584af126665fc49e81dd0966661c49d82f73019661e55a811315963e0c94092a7326a535c6278e97193a2e741bb8d2b19b224ec6ca865126864624b348e771df6404c7658ec92de60c2c3e08b87172a2ea45df99870ab62d44a198b912afe3e6ca869981210a32c48bd8c6318de3214b9f8cbd19a6574cab78f8325024a9c94291892516313c5ca8ba9177e4a4494b8f4125364a8caee941b0c7e4484853959d27ba12f49558b3d15be498c9308d3f22e1660697a8ff1233a66047d984770a3e48b426992590b4a5a8acc0d98128f1661e499830b11fa3f9c31a8ff12242470486688950e85661677c91a12e3d660e38984d2b3031ca492c84bf245959a62ac96690c1218d2cbfc6630fb623f489289389eeb0f8c49d51dba3b63f547ba597da1a60e84469597b84e6599a9fbc75127ed65e649b810703ce01348d3564bac9624eacbbc93d0a7e22049805975927e22547dd59738fd62254435545ba8b606baac4c2212b11395672c8e5529871fac44a94c2a8b74564a2d55fdabfa24f2cb8c8fb119565be7d992f10aa620a2cb6ce290c6165aead39085199d65a629d8fb2a61b160c9865967b25a11dc7d959658fc24492cb1c9352df6163c98e92e1126d577eb2f9274b2bb24dc22188a51f9d4f26b7282c11fe2)))) (q (q (ReplayFast.packedGroup 6 0x1bd48ff91f3112a49649e68f1f00d624e491698c124394f3696893cd126a24e4916842f22424e54b3b84d2b0eb24f41db83210da21bd491188b92d2247fc92c91c49f47272c795915f2da612fc7d9955533d153d635b95dd13964bfc8af94f5097e429aa7ac6b72bba272ca7a92ff26ed4c4e49e87c10dea0c2c132905f333a0a4cc1a88b923d64c4cb48c88706ee5a4482051eb810a47acab85313927a225437a95dd046208bc9689313127a0c8470c918f1ff2443c77f5313a62624d48c78fb327b938c625884b31f6a23f436899a0a3d70e9c15f52cf927a0edc19099192a121b44967893b04ca5bcc17782f52e2e08bc18584b109663ed425788fd05920b2c143828b23d60e9c15895712b5e5a2c8d59551334147ae49d99192e2e24f41db826504626464190822f23d5668644a9214a35724f4b298353235648748f980cb2f2d55462ad8f252a8a55440f592f2aaa33c942ad955133414b3e49d99192e2e12c42598fb511fa24dc2ad88a5259e54243689214b477404cd1d52cf926e156c1188fb53232397c78292d112724b3c49e8321076e38c40bf8fa2a50764647d25567858e559aa88d5112506357a7d2c93b0616459ac73c937127a0994c73955f05920b147d283b11c32386c8ff91ed06e661d4cd081d503d64f5ac3ac6d122a13e9649e82ab07860ac4ad780c31f4a4f5c715515186a2594c8334e31926e22942ad86891d3a16247184e8b9d1624ea9efc5250a3e4f7acc2c93911c2661474b891729356616bc599852802395c8a88f7512696616a008efb1f6a24e4984924d1269454649b88a522a14c4e9899984ac270bdcb0957dd9266014cbee532f927609cc257893332325bccb8b828b051208c49979875076168ee97d893ca5934b24bdc524992760c1c7f6924927fd68e6035807904da05e48fc5617ac2e24dad1bc93b060e5462c1ace5f202660d2d1accb11fc168ce49e88df0fb6650c77f89e32b8d3a06740873cb46311ec31f87a324113a0e2158e8309a568be2178e9eb45b1a2c97b5a2ba83624daabdd9192af54e0eb629382b4533c94a2b5579aaf224fad13c93300fe385cad74f5b926e58f408495449bd337a46f18fa11eb562ce49f88973165689693082b8a2131f6488456bf92065afad11c7bb2bb968864158f14b43f1fec3ff8726b43b222c9d75a1b9e3e44ca90bc6bd059a485ad0ccfb31f72229421d9304ab7f1c0c38887409c43442c9065331926e4044998916aaaa3554471091ecb0f3204cc3c5487a90e136aa48d491086e1772919d23313a656fad0bd27f228a49f4d0acf9307ca3e2ad09c88f10f621da8cec933061646727eac5551fa9684637a920ca9f739aca7d5111927219cc8885853a7fa614ad07c7bb2bc947a68f48f42b23b1bd4c8e581391fe604ad06c3e32955682e1858271201568267b39208b40f24dc5a791a331196816c8097e8b38b24dc08299c4a12b21fc35b9094b4071bdcc8d52299d7e3ad49145a018a221f1c8db59ffaa0a5a82ce4d9c9127d38163e0938cb00f0744c034e019c0238148f259fda91266fabb3d7671f295c161c69704b3f7671449b59f9884a5952b87cf252865619e39c96a4a52b1bd4443835921b94a4e94992952b3231bacf9c93933e62b247c1962530ce5fdcb87993b12655b3636a96ccac2f2294b0b52739f1a49cacfbd05f23fd67ce4c399f31f1a2ad4cf6984ab3eb028479459e78c7a4484cf359f3b3e65894b8798672fee24ec0d68181030624e4139900b0de24b44c5159f3861624eacf8c6f130e567be37893b2b3db0c2c49d59eb817e01fc05e59e99f66679ebc99440b1cf37d46f898e6b3cb24f435e882f239555feaee8751085655fab87cbc732fe390ab1fc6d12c7d62365ac97e6ac7f24ccb1f988d1df5472e8e5893cb0cf24e45c3986702f65c3aa69c17b29a5678e1399888ae070f4cb814eb19d623afc83159e18456677e48b99dd8fd65bbacedc1cd03b62522cecc3e31eb9675e22187cf11563fd2b4cc93306165a62af2c42f2bc967565d48bbea1af221486b57f598c645ecbfa59d3927e1f6444b9212b3a30c0c16296e4b34b245ccd259cfa29a5b14b835271acfe49c2ca4c261329166968a699a4aec739847319762b39b4344cde59cb845654aab57c8972d5d67269789066af5724f446e97aaad8324f43ec92f11dfe1af4b604f3db0a23c940cb8f3cb38f61441e288d2b38b03b40aa90aeb3871bc4c4059c1a4b24782cdfd9430a1666f2bafc93f0fb65d7a865c439219566f6334999a9dc33b84c9659bb90be21846f551cda39a24d2740ce810e8d5f1e48b97c6b37319a48af59b79dfe4e542448638b36b24d421791d0b367245cb8359b188e25b12cd7c7cb273d430e23c90c2b35b3c9485751d7ad8a38728e5d1cb13a2475acd5c53f0b6d66a65c3925cb34f1654bc6535ba6b624ca8e3c9010d22224c8e359a5a19e65cabe1c3072f855916c289644a5cf24d41c092e71269668e2c7889710d5668649b8fc5325201241c392f329d54b9e97392e11f8a00f498e599f9f6a3bec36892230e1252caccec7f10da2544accdc477201d666649a930f299f222c29f94ceadbf24cc02496deb32f4d9477f57a5ab3e5094bd29528b32b434c1db9956b3270edc13283c5076166467168e27215d5d4649b81592ea1663e1059172a40f081c903552b860e) (q (ReplayFast.packedGroup 6 0x589678c950b12664c54aec99192c4a24ec185960933b25b6c1178231127262648aa955929da3c1414d9884ac4b631c9dd81813171576698a95d9167a543c95392852a162b2c7c19625172e4a343b7893b12660c2c78c88c9118e336465889f10eea1dccb048d693152231c3b98775127e1bc4a6158a9978e60c4c5483df302a2e7463193672e2e482c6278ba9074e67cccbf86f50f8245ec94c940b18ae24e47cd9581252e31aca8689372fee5f8489790b3344e5ebcc1f973b2bf2631465e933f231e4a84965863d2242500cae993d92cae3c9c6958d3f1ee562ae499830b226a01240818107315562a649d83df3151385e499807f1c2e470a98ad50b12663c6446488c7127627c43ba877307be5c5c0ee86f5126e4c54ac08113045e08c449c914b22aa4ae423e92951d5653b473a8e10a52b542c49981dd126e07648ac98b2a62b1dd4a8589330ee624ecb0483df0616482cc0a97171186232446389f11266077449b86f5262a066c0d387c103b2456444f9295281224e4334866523263ecca84964d0aaa3d648ed94790d765d5aa85d50b0ee61dd48a688c71bd624e2944d0072511542ea85893b07be412c49f89392a16580c78c90e5020a4af44619609112a62fc756889512760f7c843900b297e41caa85c9390dea580ca859037112a24faa85d5d9167a543c9538f1912760f7c872950b2c4a2e5c5c39901250a4a345e397e9251e041484398af1c8657ec9498b91173a2e9437a96031ad24af478288c31192231c66c876f196227c43ba87732c1234acaba9603257a231c75586f532e624faabad2b903064c1ca718c63189e56048bd8c6f18ae55d45a897f718d65cecbd797e1318a60fcbc78cbd2b4e4a849658d332546574c49f956f0ab222546a794bf255e60cc839936b23122e1ca0d8bc7156a536c23e8e4f238a47bc56452b9a57206c2b01cf1921ca041495e893b07be230c46489f12c061bd4118822f044a4224c70915526ce06c43dd893922b257e423e937926be471480291231d5210ac4269128ac07439495e8f191186582449d83df020a421c49c900b308224fcb298559297e41ce378947b27c250d6c169986a1cb4af43ba8773126e110c791889f21c94af646188c9257a24fca1a92bd2bb23c64b04876f0ee61dd44f888c71192230ca7690732c0550d649b94350d26225cc615603820a24fcb629603020a3c0449d83df22ae624ccc483a7075a0e8c983893926f24ca421f88951f66562ca3d94ad330e1d0c8bb893d1e12400c71a99611c2646dab01c7bb21fe1094b01893f12760f7c49c943f21fe24ec49c847d1c22607aa1fc47d2096402c708910b2bd606cca1f88952d1d607e49c847d07be06c4af5818303024d7ca7187bb084a607cb2a51b7927e3d14a7ac8952f3541ce78c92bd29da230c46488c713e21dd43b99609127e41cc49d83df308141ce839843f127e044c780893b07be2254a7a91591386514449c90ff08fa3cb48db83df045e45549b351b7ae2e433c87b90d1236e38843e094872b42107c92c9553245d46de86890ff236d53d6089893b07be53d4112908920721eec21290ff2c0650fc42b98a6a9eb24ec1ef893f112a433ca1f90f721fe5db48054e118f76109470852bda9da4af449d94fd29e94af649d83df1e32232446387750ee6433cac08937020a421aaa7c93908fa553aa7ac17b07be4ee449b507386f6221cc6c9073316d5766aec8f191192231c49d89f10eea1dcca768f0107be53d478c85a91192168446387730eea53b495e93f5222d53d6a7a86f5268a070421393a9022608bc844930f22da3f7449b53458dea24ec9d486f507be3c04112822f22aa1eec9a28f0122094d1649993451cea54249b393bb1272464c8ac943908fa58aa9a2c7bb268953d649d83df2e2e24cca7687750ee653d2b15d62b2d0153d67809104a7eb57e47808113229624cc7809104a29724ec1ef9717036208bc8aa52bd8cce24e278cc9352bb21dd48678773126a456ca7688c9118e27c449c8f190eea1dcca768f01126a605488289329e33109c44295411e324df444d90e7226645763c0878522b93f76867889f1fb9497e92f92bca2db45548b6914b24714d1649c867308fa4d149fa91c4b477318c6359530a5c7594c1b19046a39f473c49a592f9f6664baa9ec5572a793dc673d8f70ab835e5ccba5927926e456479299269f9f24dc7e78557244e39fcae0551387be3cc2ba6cf031f6a1b5477d90132e9a544c73752cfa59e12bc499532f89d66202896c1eb07860f4c89656b992760f3c17a920aae3f3c94b8f5181ab3e60748c091309f471f0490552cfa59e245c378865f32e550a6833906b28525a8aaf6d49927294b3ec8c8265096212cc745893b2e2e3ed418596f30dea1f049678f050ab24b4449c95ed126a3e8c49e8321076e0ddc44a96b905260a1c7b291eaad7347fc92c96b8a59f24ecc8c9717046208bc37a830b09660994a8492cf078a022499792e332b668ec15f52cfaa124b3cc8c971712763a2c37a82652de61f0497d88b929e94b3e9679509330a24f41db826511fa4a0c25989cb32323a2c49d971709623ed49de96f31c623c942a9931305423c7c36887c10dea61d476486b1279a221c1bb8935085e40ac26987251dce1d447d995371d36146c97a868d0cae23548b48938a79b3c7c49e83b70642) (ReplayFast.packedGroup 6 0x487475a97009d9b24ec49999191d9a08c4b8b4ecd9d9a4d7c49d91571ef6667437786d10fe2488c47e893d28020edc1358933064264647839313259e47ccb458f35021239bc49a842f0cd668bc82e97bd2d9147cec8c89332e2e3c1cc8c935f12664c4c9678ecd1276455c49e826b23e6221c1bb8935085e19ac8378fa5212547ce783991926be24cc9898ecd1276455c7bd999d0da21fc447e893d076e0c848ff91f3112a668490e903d236e63b449e834d06963c1cc8c893326264b3ca0083b704d60c843f8830b2e9a639c70c80e3076224d41e182b7056610bcad782a724760bd4bcf574d92660c2c49e834d11fa500437787f10da23c1c72c8e5f1df25d34042996f2b5e383414f82a105de0bd416591ab2aa163b6c8c935f22ae24f41908ecd28023c1c4999313076e1fc436888fd112a48748db903d12763deccce826b31da639ccc558edb23224f41908933076e47fc8f9925926264b3c1358fd924da65bc499830b259e09ac1d38e1920ca24e4c7697fb0a3e66f2d17c935085e48ec3779093110e1c648ff9a2f24b2429c74491cea12710bc37790930f820c2c905506f9cb2397482a903f20dd424ed179092b2df24cc1858ef9310a0214bce8f1f2b5e5fec28f900e9ef724ccc8c8f072e2e08c47bd9313a2aa4eea7bdc895236e1fc447e86d1242a3c94835921d127a6464764830b22de1f04b4886ef2bba22e41db83211ef6646472c830b22de5c5c47e87f1050e4c4a7bdd1ff23e649648879904a36f19a449c4ecd9276646449982252e2d5da608f9086a2af22543f8915725f6231cbb48f352c123b3476488b911fa24ec3689919236e3dec3a3873d32de399c70988950fe2455c97d88c72ed21b447668f7b11fa646449d8ec92c1246dc3a3996f1e6a22e471a4e139c265cd449998932bd613bcafc81832c965c027bdc6d10fe223f48ab991912764bec7648ecd2c1222548db90c71ef665bc885907b0462231cbb48f351e0e384cb9a893322aa624a8dbce81218e5772b9ad2fb1d9a384c499935f023e5cd4c8c9087112a23f4cc38938ae6b24cc2428e691cce4b3cb9a4e13a2ae4bec76688b912764d7cc8c830b22de1f049a5893525fe384c43f99e89c2724e48c795f90cd242ca71ac939231e060477a59899d3a5362c49d1590d1606ba8abd9191f3d5d6ebad918e9e033f14a4558c3a4ca63129afc937114a1fc4368903d91fa40f2844d4dd127547be7ca97c52b3e460a8cfc3c7233d5ba645296e8a68f48c48e29347201d4b3635b92cca55f18ccac399270c6148fe4998ac9247e5d5aabacd55108a355abc7ccb12f1d53863bc94e0ae77570cacc973ab40f3e34d038b3cacbb597449d58afb0b65f12c63cb4f318d5cfec2b973f2b33566463550739f2a5bb2701c9330112380ac5fd8bf12753d86499804f1ec14c6698c900ab17f0f8c183822b20f562f6115838931794af68ac868f035d43961e28273057d580e0bd957aaeaf5f44a548f96a39b24d444591cca8f35f54063904ca80b1bd4a02565b922e5c32c38d871127d3e367c697e72e7a596c93951db83ba06ba8f4d1e9126d3d6649c91892d694426c529108a8130f8c81a4e1191fa232a755c93700a60774711529592662b24a6d9268a573404ccb8514b860e37c410a99489ee71bd4906540385ee500ab2ec30704425972a01c7c128ed4a868b4907511a55ebebe28f491f29689e0ac81552f8544be130949e9dbf4b7416782d32c793b6e76d8edf0e4d3fee3398ffa9ebf014c7af57f784c253a498d8e151df968165d292baa083200440290409f073e0cbf3973d2cb6616ac63d8c716b25cf4d038b3d30b568ae7cb97d1167a468cd158b3aa50f4a1cd0259e78c7e679a797d8c71e5d5cfe643973eb07f321cc1f573b990e5cea949cc85307d57eeafd8c70aa1b54349495581aa1a31c2721cbbd1c853e6e5d48bc09e673ccc5ca540b9e662e5a942cf3325094a9e9538b94b2ff4a9c5cb4f91a54e4a12a66d4cd1f213e56a668f949f2f53345c94f8d9f1a3e5a940cf8d25013e0e7c18f96b35324dc72b8e5f1cb6225c87a4fb19cce3ec2c55d8ab126d3f3e7e7893ea92352444995573820a55ca7becf7d3351658e2c29962b16762cc49b58539bc6614acf1c3c533c549767be925c9f5f1b2c7d7553d8fe654f2896c31922595a461ba96909fab15d47ea5a01b40224cac8ec22b3239682ed05893a9bd337a449d5233a46624dab81c38d2e055ef6bde893ea33f078c8cf539186524e42afed5fd1279653e3ec994eaeef5ddc49958a986163bb2852c3c521494fae72f93eab0ef3984c3b52e38dea4b8ab99d733126560d672c9834b4631224d18557184ea55c2baec7752eb962668ac8ff1015a46ea8e3c915238d575e72b95d6ac9f3964b27560b9cb6582a97dc6ef25f5622e379988aa9f7398ca7d4fb1a86e14ec2db51eba9da450ac68c3e712755c2e48b970ab31739bc77c536d8ef64db2d02d28d34093d2e378930ab40b68147a550fd913e43f2925c6fd2495631e7c19280a49710fc9255315973a4624cea5625817e01bc0554f198922240cb3d56279cb615fc29b9626b3b318fc86155d9922e1faca96550b9276542c49995d933b23c64aec9625126e542cc8c93150ede24ec499830b0eea1dccb04822f0462631ccc58f0531a23be414d828d23d5631ec638fb125a1))) (q (ReplayFast.packedGroup 6 0x5184cf081bd2b6a471c99195972bde3c5c9fa5117a77a4dcc77f91170d6260d288bd14d122e1992ce7d9cf12794fd678f9818af9b436c378877b2f9968ce7319a32a38724fc8e188950de224d43f588852fad612e217984b1c0a13529dec9032651673e135893f339e4ef49fa59cf927e3aec33499cea7eb1f6443f86691e62381489d88df2a676794b7e8477266d673e96799cf122e165433259cf922e673c72c9532ab43245c7d559158e3e64528d8ce69339953ae8668f250b9a53aabe6c9170fd64264a6151c3927a0edc378893f112a1b54866817b020a075c99388fb0fd6470c90a8e172fae487479285cd110e4e7480891a7273e52cc0ac81292216406cb2459e3912a5fe2822c93f126a582c44285852d8a245cb0f4f6d82f6470a8e9c93303ce474aad2c5530c71385e49f86d5112a487475a8f62ae9f24fc3f58e512b5544569ca9114b39324fca3f939525ea3fc4241848b33925d3c499900330a20c2cb594ea1870a5fbab63ceaf26763bfa8e1c1d70375389e8c492baa69b08ac1ed934cb22b1c74179820b322a1352759c93f1d663fa47569012af531654ad5531b8f820a7a8e0c933061e47049ff59b38de266cab91d05f041664b288ad1151dfd4786bf0983ea39319a448788db239142263db874d0e49470670791c0a403225484b8876b0db24f435f986cae9b0894ba6565598ae5952bd2d7d12f4a3e5a73dd7d1212139f673e8e7aa44b1834912553391be54ca8f1c93b060e24d413082f7283a3bf401d91e2b1d7161449a98d90de21fac085946104c219a4c7582f7283a4c9495087b70e9a480416690892902028c05291e1282e4964b91931ab45339b4a6e51e3926a4b7477e94171f8202a404f91e3047a4832cfad9f5013e027404d996305453aee32a8eba9bdb37b470a94e8a26b24cccb080c122693aee49d8ebb127e245c37883e332e544d6b95809b1e515c36bbd970c9d771a2c75d8917127e1954ca75799926a14fc7ec565ba26249928c3c363230d3aee75d85cf219a1bc4b2d893f0caa5e62c93d3172fed5e6648b8f6f127a63643f5889512764564499830b2f320984cb98e7911fa434c805836325a2649c8f48e23226a038cd149213242a592480197a8acb724d4bc5893ea6bf0c9c9034ebb9d7624d448b893d12760984499830b219a4564bcc85cf0de224fc7b7935f219a45642e78ebb126a245c378893f1ede24f4c6c88952cb6055407390111c4e470c7fc565b8de243348ac85cf1276596c130893306165b1c75d8935127e245c75085951ce63dbc3f58895127a0edc3348e171cfa56947b6844b208a23f4aa999e32f9a082416382a11e3e46c29afd97306425c5cc5c96b92db60d8c0c082ef225a3f04a29963caf9b5f3449959e38c5a678c90a4e179ede4b3c1db8933061609848ac8669201e4bbc78f94c311fa531c79299272022392c970815702b20a84a40905f04120bbc17a98351dfa49dc70b4ea18b2a39cc2e7893b04c224cc18596c71d7624d449f92cf127a1fac44a8ea126be453423892ef1cfa3db422590450cd223f48d857cd9dfa5f34b6f4f6f82160424cb94ebbaf1624fab2dc93f2cb65dec49f4f158ec63c528d8d553245a46c475d8f6ea3870c843fc8655232d3c5643d888f106a3c52bbdc9172a165deaad2c93300fe56948e15655abf65cfac0fc93b04c24d8c96992b502ee4b42a1fd4ed1d095f367f8807f2f9a18c2c2ac93b04c26152b9ac7751d0938d65c397c4a60b213498251cda39a24d296dc22505e64b6a8e6c53f2399384e44a958cb317147ccde58f58a7e63d2c5dd8bb25b944ee73e913aaaa314f49104e7b9cf61372ab5c7db2ad554d6a9a922ca357082c1db82a6afcb1c14bf2596f84160edc14f579f9cc6399cd19ce6b3465639e7f893c2af9b3c94be6574d8dea22544355821aca658ccc104ea184563a82966c6ef259963b6443837721b95d5e5a78937318e49a4bab51b7b18e48facd0d0df2a16235291fcb4f126e2b2455a94db24d248faad9c26b05e656cab2fd65f2b3a148c93a51cfa4b2473a849c26f127541be153955f05423c7c3e0866909a95b2649a837732c14176acf9528a5df19a49775a2f82b2012c8f1568b85de0bd498b8949070a3f02a14d31517126402bb8c935110a5dc2cdcd9b912713dee15d899f05815da649d83db30815a0e49981dd2d05656e132995aa3e70f7c8ed5981926a0ddccb099809bf73b3449f4e9b89a63a6cac353138a3e11dc2694ecd9d9a1b443779313112a52ca989d3131d9a455c49e89392c061d3c3a6874b0ea223f489090bd0d2e270c3428f2d22d23ecc23b9132a0d768b48358efea6bf24e4c8c893b04d6455c49e8321076e3c1c76686ef0da22254a5987510e964d7c6fd915507626144084931323e6646449e8321021222546fd826b0fe21b44bb49327259e199c7bd9428a3e7624c85e5313927609ac3778ecd22ae24f4190935f0da26464783893502122254a598dfb2626500413582f7127a24d41bb810932c20edcab3941d2ae54c4ea14915511860c8444a94b30ea26464cc99893330e24e2a14c74b0ea224f41db86ef0fe21b447839223333a1c1c3858f45127250a480284771dfe210c8aa83b130a24872a14d1551de9383678f8e0d1dea40126fdc895046224f419083770da204243f88dfb28513dee45c88c3294e) (q (ReplayFast.packedGroup 6 0x34ccbaf8d2aa13f41ec905822f04620da41b182ef05ea4ff496f909f25a24b84ca59864a0d724cc18581dd2786474c7f88fe720f63c941b191e8a0773aecbcc8917127624fcbc587eb0de22254bc8958b127a40ec21c906b1bda3aecbcc8669122e1994739893b1b2a165449f978b126a17245a88f8f2f5232c444a87eb2b165e4449e903b1372336483594610de24c8c83094af337a0bdc130941d18c610e46958d69024245ec69f90cd03ae469ca3598eb03420f641e88261126a67b418082dd2f965074bf89572b1d755ccc7582c72ace082477b96a72916434c876546b8cd23aecbcc89170cca17240eb893f2f1624d409090cd234e41ac6318e73127622543f5958b2f2224f481d8cd920c210e44dc94db1a5635a459e950f1f223e3ccbf928d04c25ea46588b5128365184378917b1b2a34fc5c38b91320251ac59e950f32fe64045c894db1f224a3413089352836421464e99ed06020c24564985b2122389c94792971e824a6c95193a105ee50740e0957332065fc29d0cab524ba4314c2b8cbd19a6574cab799cd274151ae9b5920b249e2ad43e08c4f24e64ce494890912106670c94b8e2728d6497456484f911fa4474ad259bd927e1fac44a8917337a4bbcce194c50da241b2cb1c30732c537b647e9986a1db43b43a354af8a22143c95057cb967a543ccbf893528362b24c2d97d122fa536c7c8928d210a327455a97cb1c4e4a3c94b8f4125364a8cce692a9295e35846a6956f2ba6334c65e9857218a2e1c92e57f19bde559cb9583b901465fc2835d7990cd23aec48b8665127e5e2c49d88950fd6562cbc8893d2076418421c89b90de24c8c09085c9126a5184866873b060e41acbcc86691d76245c3328e73127e5e2c49d88950fd6562cbc8893d20765974627830719b210e4a6d8d2b1ad22cf4a878f910b923e3ccbf928d2f5232c45a88935283604846ca9085193a34fc86681d7234e452c8f18ab524e65f448be929131ce3fbc83d933907a206848418ded15925f2c713950d1e824a6c95192a9295e35846a6956f2ba6334c65e8f7d2ca941ae83588fd1cf2419c771945511ae42047929485278245a4915815d202247d40d4982eb1cf091412598e3329140ee3348ebb122e199409085c9126a433449991d30616077481d901b1cf2639c89a92f51fce182c7928e7d31764042cb1c22b20f537b68a58935060e19a42728ded09ae0bbc218931d3296689ace6cd551aae67348414ded84c219a486684e5011202f48078ded29023bf47039962a14f567cc0e96a2a61319a421793091df6429ca9b931331364bd2bccc93f259e5e62b61d12920c65b0c78496a2a3eb433479285cd23e95e6649d83df12765e6449f8ebb22764b6c21f8439345a4bc4ce454598f820a9ace4c93f112a1f64cd3972720ce6724a2c52db927e44ec49d97991d764334499830b2f224b6cc738f68a5b70c2c132887f25b666e4b6e9936a27724ecbcc893f1d7624f489d89b9087268b4c1d832126863bfc49f86cb112a66ecce19067317a672c76e9690b0775e6475d893f112a1bc4132983b0fd65f5c4428935020a24f489d9a2d0872110c4dc893b219a4d0c47e988128f644a4822904b1e4a673c122824b05864b848fa583b927a5e6475d86f1127e225489d9a2d0872110c21f893b04ca4334c2883c3077e4ca4cc390bd28f61cec8228e051e1e60ec84b9731126a44a4beb81051e4a221c9c89695214e10c479492e1262e4b7482496bd00d64ffa794d0110336479289dd13b127950ee31f943b337941be82f906ea27744ec75d9799023e24ec499830b04ca43340ee8fff1e52639c98581dd30a242943178fd91e4a3794c5c530ba1820604c5c4de5a4b2379289dc93f0fd65e6475d893f219a24ec499830b31ce4bd40ee901b1e521bc444a82650cd25f5c4438885126a041489a913b127e225437897d7110a24d408281dd1e1e1b2c96e930b2fa6400289dd39522761f0490550a5876e61441e183bf214a18bc792901102aa0564c935799927e1facbcc94a7087224eccf0893d11be24f449f8669264e21fca995799b3c25e6449e54a7927643348e951c3a1223d62cccc47133316786cf0817b2af56786cf083df12756786cf0893f2f2219a475d817b0de2225486687eb122e5e2c98581d732e624d4090893b25a6470c8e989b9294e3c9480892e12ab65d542a99880a94f24fc83086f1122e4c94a3088950cd2529c23892ef3032142c84788d731024f2c90954a78de224fc48b8e131caa5a9444a94c5333e1b44a5351d392660c2c8e959e1b3c20f7c49d59e1927e5e4449e8ebb219a24ecbc59045126a673ccf0904ab39b210442199ccb397672c49d504584ca19a42588e051e0611c482283070de24d7ca82984b09165c9497a9395307624d46f193911c363cf496b584b9e064d7ca828307096211c4132866931ce612c49a8de327223c947f3583bb07657926f1c3071e063be46f193ff25d2574423884311fde1352822c3070cd205ec1e291d30fd64114183826525ae4ffc8055045927a5e6443f88df264e67949a356c384ca4194165961cb3c30414116935f060e0f14bc099e1344e5b0c120909eb39f673c3348ebb0de20c1c132893f219a41148b3930720964e3470296b9227623ec1779117045a09943f581050de20c1c3348f6d078a075c8e99703122e) (ReplayFast.packedGroup 6 0x68a2822d5f32d72012c028893f2b6624cc3459343095e24d4082893b060e245c3f588fd2e26066c0d481a5027a050c822931d27224d7c2188ef91e625a548058e05290e383437a90d123f23c3ca31807b110e5f22b5cd5b3126a24ccc9d868b127e4d0c25781052be623f473996b91cf2236c82291b92b6624ccc9d893f126a5ae482295f3122e5c3434596872bb239e446b88db0b2a12bc082893b060e1fac47e97130cd23fc424596112d8a4c8c71196531d9e3c94a1982510581388e49a8e232ea23d0c7e28f25058218d476782150c16224c8f19818a37346e48dd990721a23c94857815d1e2a1f3cc8f5045922e56cc499893f2bb23364bbd8d2b2e1a42146588c9d167a543c5648f8332fe4c548c48b9d1f224a2c49a941b32762d44c2d97d1174a4aec94795f32cba313ca868f4125364a8c6ca94db1ad206a4a978ab52f4246fcb2a8c57197a334cae9956f299234ccad38fe1308a2e1c93156b9927e23f448b87eb2b6624cc257993b0d1624d408295f312760c1cb89866907be5974b5c936b2016482c7029489045a411485e96110d625c14787822d07be24d40828307033606940ef81cf1ca60bbc49a83bf24ee4c5c1be91e5086261247a38385288d394eada8e531fe201ec8bc92dd1e4a6424ca98ea09ca75584ada828b23f15c169839705037606f4b458e53077e6004bf795b500f645e47929952ab6757cc49d8307127e245c02995b329de44ac9e155b383ba57cc0298935020a24ec1838917127e1fac47e97132b6655b48b7893f2b661a2c9a189172be624d449d83072e1a1fac47e9713095e077402981050cd25994cfa95d91cf23aac97a965303ba24d408288fd1fe2122cb088ecf1e4a50cc12882c0a5eb641c97a8f250c1642bc0aa96411e1e559cc3e5641a5ba478c03f96409d5757cc48b893f2b661a2cb4399f51cf224d43f588fd2e2624ec183956d0b2a12bc0ee8053020a19a4b038eab1e863f147928f3d27923f9c31a96c5042a138c30599eb201d45be49e977b2a8e0f7c1df83c3074e45bcc03968aac83403c28980bcaadb077408290652ca655b47f896412ac25c3c90a556db20e3c94a19956d215d67d60ee95f300a624d4082893b122e24fc3f588fd2e260f7cb8293072e424e34c03822d2d160b241df9561010a56d2ad9d5f31276245c49f87eb11fa5c4c33498f31fe23cb4ad9893f11fa1faccfa84b1259e196432f8e7933c659a4b6259f5927e245c3f589352be624ecc798ff103ba0c1c029901b2b460414cfa81dd060e014c7ff8105122e1fac47e971307be5c14983938d2c42601c96b83bf2d1567d673c99f50caa22548cb59f591fa245cb8687eb2cca5c4c334866525ea18bccfa860b1e4a403c8578525317556ce49e88df2ef6551c96783df2b66457cb60887f0de23814a97936eaff31494a43556daada4b72a0bd2131fe201fc31896a31e12554acafd3ff32bd3b962c794bcb23f647c77291bab3d724d40e0810500a60c5c0ee99eb25ba505c073965331f221d297ed09325f957ce48b893f0fd62254af986f12c6557ce49f889511fa1fac73989172be639e446d86f12646465cbfc865526865ccc49f8895122e1fac73988fd2be6599cbbd893d1cf2434cc0491970caa4d0c37896ef1f1e2d448bd9323189e336446d8d2b1b2a5c346318d6921e668b483099c309fa53e2879d085196232748c48b9d167a543c7c8928b32fe4c5494892971e824a6c951893528362b2cc2d97d1174a4aecb659857197a334cae9956f299234ccad38fe12fc231ac62b91bf170e5f12b99c93320c24234a5787432e661b4424594c2b01324ec49a8105122e5c3410582f3054e4b9c0d0980921e645948279973221619547d793432ed957ce48b95f3127e4b3c44a8e7312760f7c37899730caa4d0cbaa9343122e1bc4b5295f3259e19a444a830b1f4a482ca1d939d0f821d0c36586d11dfe45fca61575592665d54ce18ded28f6431c9b59488a2ff11c48bf553198b231aca9850e1a2f65d12b81d14b1df960960ab815b060e09ccc12970321c2539476f5799926a4bac98e54fb976653ec5d856f3a2f6615abbdc8fd2ad559c6b389528a283313cc229141307d38a69de8e291e594cdec6292beaf1f5e3cad356eb993a4214b755a21911e21e4d104e6f9cde538aae3d5c71f664cdc44a88552e6d630e59e98c2ae4f24fc44a9726b1632e1cc585905a4e24992910d22126026412c57c93516765094c57503baeda482a739ce73127e40ec739977b127d40ee4708e789fb723843b7878c9c271fac48b8e131caa3f6a739ce7320764934739893b04c240ecb7982f30f8212bc499830b2a325e6449f90cd23a623f475d9343096612c47da8669126a10bcb13950929824c2473f95dd1ee23b2481988cf0cba489281dc93f1ce612cc2588fb5112a1bc4bfc4e73af32365449f8ebb0cd2433444a86f1122e5e2c33289351ce61724bd4893b20760f8c83589b90872658c6f6866907c6658c631826129ae313c66c89170cca215c49f978b167a543c7c88f8f32fe4a346588b51126a506c090917b210a327469f981f170e2ad4cdf99cd17226404939929121224a5c7138f412d964a6cc2b8cbd19a6574c79392a9213e2e1c6318c4f29b624fcbc58b3d112a45ec69f99ed1592497462b8c6b2fc268d4ad38f7f1a9a3584d0b8d5d1a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4842b86c93f2f165c3449d4f5f810a3d7ab86d2d92e1a535c49f893d023e5b2449a81c11bde0bdc130998126a1535e49f94d7127a24d496c8377317a225447e866904c20f8c7ba86f12a6a1a2c8d899872686638cc40553599b25c348428cb125b224f449a8377317a327459e950f156a3e34cbf931523122e74499830b07c641ec1178231170e2e445d292bb30b232f466995d304c257cc17782f50f8245ec6318f912516313c94892971e824a6c69592a303ba047c3788d3f112a23f43348f752836245c77287eb06c62d44c55966524e654d4be291bf18ae5fd47f095a72c0236548aa912d28a63d6c79292152d86484ca0b90032d460b2c7bd54d7a5b20984a6b58e3a18e4e6a91bc603246d5c36b86893eb1cf2134b73590f926a3bf496e990ea98f4f6c906533383d24cca7a8c6cb0e963d42ad9d39531ad5e4640c8e80b0b3313c631917b30b159c60e08deeae1b245cb86540f9fc2503a9a8c2f726a244ba99bd337258559fe62b97f4b30324d40848def33014cdeb769336a0df1f0417986ef269557763a586c30e854d468698e78ae735ce49a8850d25dd548e3a792a0ad875b0c49f52018b0a2214900565bacb6548aa9ac6691aaa355ca9a83511e1210acaee8fc520dd54d6ace863f126a449cace815908ee3a7c2189534a84b5094b3f9670a36312bc73391b0a59732c49655347a68e3ae4b8086cb0e91671e44793c0a5974b2cacc8cbc9cab32c4842929ab07f225ca3e5599a5265664c1f59fb9266022418591a4adcf3eccb738efeabcf355cbbf90830ea24fdca5987c7102e2064af855f38616482aba2cc6322f65d12b79cc63218a5bcaab0c0810596558296cc917127e1fac96c8917127e57cc44a8e571cb6397caf355f38fd657cccfd8e5511c2671a72ace55127e5e4449d95b3122e19a4082993b2be612bc0eb826120c21faccfd9851338e0f041e283c711be236c46b893d0de24c94a57981925de3c7ca638f25215e50cc98b9048a5b34b6449a59fb9caa24fcbc8893b2b660414c9d83072be612bc0eb99fb31ce09847399a272f8642bc02598e31e4a59341c682511fe20224b729a0105924164788968b2b194166a3089170de21fac99284af20c2225482c894b20ea484ca63883d21a24bba72ac93f0fd6245c96c95f3122e5e440eb95b33276041449f87eb12763954b2290af01de39ccd17818b249168becfd893b04c20c1c48b97c30096638c01d964d071a0e1411f82511fe20224d1796e50a260354736974103965c44c33564585ee0984d13815902aa5914c919702af2356ccbee95f2ac9b451cd1382511f813956af995b3127e5f7448b81d7327624ec72a8935020a67ecb269791127d593649e98d92c9a608c3788159304a384a72ac8950fd6245c3789632ab67245c49f87eb25b224d4082893f2b665e4449e558d9c4246caad9c6f12b6619a449f88950fd639cc48b96a52b1a39549709061095e4c9444194af25de669436887430e1e63ba970c917127e2254ac696a525c256cc33487eb2be639cc49981e7011224ec1858261313e434cc8a962d1c7e6144cd184b12a12531cad786d10e86487438787130ea23ad49898fccb34757cc48b893f0fd62254ac68e730cd256ccb528933011224ec185826103ce58b471f9851126a668c970989f21a66454bc898d9273a400c36896a732925314b6c91a732f211c42188df709aa3ddc3e082351fde38e48a7539d8e86487490a8eb5273938fe49997fd20ca38fc38787131dfa3c347d993132b5d645638a99150e861b44a84589f922e24fc44a893b04c239cc499830b2d4a1facaf980890cd2671cbfe82bf0e1e1c4cca895af1f8a4c4cc4f4e55922e24fc72a88952b1a5a94ad986690fd64b3caad90612dbe235c45c99c108e2667ab6fc93f122e556c83092cf1caa2254ac696a50fd656cc3348e73264a220cb6f88c330421b2c36894c508e24d1ac10c7430e1e1c4c9ce84d7290a20f490e56df91aa667c84792eeaab757cc48b893f03ae0f1444a96a52b6619a4739893301125ff44998089259e24ec3878713273a0c2caad84d71e1a5b7c7e252e18de224fc3f5891711c2668447788f52be624d4b26893b08fa6364ad98669112a668cb52958d1caa384ca7692cf03ae670449a893301120c2caad92e10522477cc109913321567069928883303156ce378893f2b665e4449e55b3922e24fcb528887126a6584ad9893b05ee0984a0e99c121a66634ab959c184c20bdca0e888732c219a449a81c12ae637bc163972b2902028cce091c4ab6757cc49f8e1312764c9c49a5811b02224eabfecfb90e86442cbfe55f3abe656cc49f89172a8e24cc18b87eb11fa5c4c49d94052812402aaa3c585122e1a2cb4355b3abe6245c49f87eb11fa5c4c49d95b3126612bcaa38b3d2a1e56cc5648f8332fe4c548c48b9d1f224a2c49a941b126664ec5a8985b2fa22e9495d928f127e245ca6d95f312765c3484287eb11fa5c4c64e8d6919625994b5c804b208a5764af996b9127e23f448b87eb12765c4c1ef8f3aabb33654bbd95d91a563364b2e8c4f2a1a3d0494d92a325d62ad4bd091bf2caa315c65e8cd32ba655bca648d332b4e3f84c228b8724c5551e49e977b2a8e0f7ca978e0510fe67f2975c935020a070417b95672a5e527c975979907b20f44cb090af013a028c1be8e2523b2) (ReplayFast.packedGroup 6 0x5e2c9938934a72f4e5c1ef893aa72f24ec49982f7272d57fe3e590cb120657fa8ffd72323fd3cbe79797e6a6d34da4a4759b3849e09149064f3191be3cc4c2099b32f8e16542cb90129cdf08dc737567f989e59fa9d9d3f727655deeb298746aaa31d44873955108ee3de2798c93b30823cc41ed95a09e633cc4c20893b05ee245c49f977b04d639cc36a8e71112a3fd29dec903277a5472798d8411e625682c88d0112ca664428e8ce8d23a1646648b99192ad54ace11092b2b40b2e748c49a04b1f70bcc1358f9931f65622aefd5df0a3a597abfcc42b2ff1610649f978b308224fc96c893b07c624d47cf981f2f7e46c4d19893d11be09847ba919f25b20da4c34519fa0a25224b6057bfb08224f496c893b07c624d47cf981f03ae09847ba893f30d21fe449997bf2be6467c044830b05de0bd43e0919d2016662c37a835d346623f4abf8fb31dfe536497886cb1e4a557490b8f5b07820afac20c91725b224ec1f189351f3e61a47ba984104c239cc3349951317e24fc83087f923664b641b49868a367402c44a910b061646cca3086f10e821d34a9159518646269449d83e3126a607c130811f12666544cfd95f3233e022418593fd23420bbc17a87c1201655c4c03979d06ba3c7c14584d52dca0afc21883c1329625248ef8e4122e13e7e49f8f9f0d164d0cd16893b04c24b641f19869122e1a2c49f968712760da4378885d28f6402a7cfc93b04c24b641f1986912660c2c1b4900ab0bf14e4c2f5841926a24fcc3487f925b264641d58321075a39ccc208f9f25a64f94b6b924726d53e7e96c99191f3e19a496c893f32326104c34832d064224f473989351eea47f48fc99a69c83390471e52478dea24cc8859a2d127e3ee4865893d127e237caa859a78d160c8449e89a706d2669c44a964f248e58fc7fa51f9927609ccc5c9717010a060c8fc86f51e3e403c7bc84e722423ee28fec66925b261a44d39841065a24ec13989351eea047c190893d1ce624cc0ee95f331725c5c042919d0f82060c8fc91fd0dea0d5c1ae99b91c2a55fc78f8f7909aa18f49ca84312dce3c3c452990eaaa324f497895511f6561a649f978b30d224fabb1d763275d61a6c3496471f3e4b62c34d869127624d4b2392d925fa66fc96c964723a66104a2796092e1566fec0f99bea5fb61a449d92d92c8e4bf4130944f1cf2639c37a93b0b1cf1a2cd16893b31ce4f84a8c4e79a3a6237c73c92d9126a3dd4c3492fd2c8e68b48e9893b04c2513c8ab88df122e5ce2cdfd1d30fb6237c96c8f7525fa46c4d1999bf10aa6794cfe90d10e024bbcc4a59bfa5fa46c4d1991d30fb6237c96c8f752c8e66fcae38261218d639e47e9987109a650aae3d57f33d2278cae35869ac8e474c4999869302a494cb855869926624ec18581dd23a6237c96c89352c8e0984c9a95f320161f0437a8231045e39e4b2392d9023e3dd497e91d31ce661a4abf98e6b37f432c8d899bf34664c12c73c6690fb6237ccdc96d331ce54cab23d2d907c624ea97ed2fd2c8e474c96c9a3725be1984329981f23994bf649f91d325b268dc3ed964711be4b7c97e981f276224d437a92ecac8f4b641f1893ab46f24fc96c9a372c8e225447e92df0de224ec7d2951912664f84affc68b330d68de96f9a3725b1591e96c83e312754b7e49d866923a64b6496f8f750cbe473296fc93f25be591c13092d92c06474c46f98bf07c61bc473995ff24a223bc47a971b20154b7e130964725b2580c8e988df317e19a437a92df126a4734445842f0cc24724ab588ef11ea39ccb8d96db0f8241bcccc84d4a5bf0894117823127fa1bd496f92d121763c7c75c96512e022004402992cac8f4b6433491d32c8e3dd432f91ccac8f24fcb2391d304c24b641f1900b22160c2c44a975eac8f474c96c822504561bd413083e311fa2254b23826107c657cc3e086f5044a55fccdc96d326ed591e49991b10d164d0ccc39881218e55fa8e9d1d325b224ec1f1964723a6198c96c8f75126a12c449f86f5096648028e9c93f25b224ec1f1893d23a65c3408f81d7317e4ad4b01981f2a32584c1309211126a442c184893326c6199ca8f86f5046208bc96893e127fa3c1407792552e3258c492c81bf2d563c7c990865b20ee59ccc7b9928a6434b641f19211023e4c84a1f9928ace72384a0096731df55aae91696ab2ca639ac7349880b2530984b9594dd32520e0c73651d3922e474ac7bd8f73431474e8e993472f1624d28e9c93b04c224f4b8692d92c0619a41f1811f12666544b4c91d32be60c2c866804d0f8241ec37a822f27fa23f4d1c8e852e6a437caac8facb47368e449a930d085e521c26a80c91e3e11c4c428fb52e32599476a8efca68f46c4b86893d25b262fc739906112760984b018669112a1bc49a392d912760f8c49e970d317e1bc444a8e7320c2098433488db11ae4cd4b8d907b046208bc9fe92df25a242ec78f828b30325a9c3a78742a66b24ec1f195f333064cd29a3d3470f824e6cb738eb91e3e57bc71592d912760f8cc5f86f125a2402caff946111de5c6a9a3c93b07c61bc444a901d330608c4117934727fa3c7c96f95ef25a138ae0bb92deae37442c1859335a366402499a5a39845e4ff41858261127a0ddc96f8ef9310a68e478f829305160a5cb8d8e2b2fb25b928cfc387233d48461b983bb05fe)) (q (ReplayFast.packedGroup 6 0x52dc49a86f12a262384442893f21aa3f2ca76842726fa4484b17915d910a4572b0ac9350ce6435a6f6cded05ee098449a938d281224fa6f6cded0fd624fad0dc2f72ef265546f99425225e5cac31f90d3343537b664e94b722f6318c6278f31178e2ceca87951b1bda2e1c953928d25324a5c7a092b50de20bdc1309085126a2214a898cd9127e502444a901d23523e948b395eb20862b24180830925a207147c18d692bfe4134c8085870b025fa4c2c929d2c2a446469f8d2b25463e74b7895d3277e32c4a2b90130c5a5052b4ec3e307ce58ca6f6cc9d296e45ec6318c4f1e622f1c59d950f173a46247c89299252e3d04a8986f104c20bdc842951b126a336449f8d3f11fa502444a901d23523e948b389331592442c180830927c25854b4f8ded1f065a74a5f91590d0a1a5ccbf8f2503664c540e29119170e5fa48268d2b17226164c30929d2cfe4a8c6528ea52ba65bc47ce8d6906c6564c8b590cd25e63ee4824874f0e9a3c7c8b49132ae5b404c3cb972ca47319cc8c754b7a96e1fac49f54b7acba52da9dad5a92d9334ccbdc944b24f249f4b6454b7aa3624d4a5b8f3105f24ed4a04893ea96f52dc49a86f1110a48e449a951b0de2221417c8f3131a240748d48237047239bc13b88bd1166494c8b2893322160c04184893f112a57fc7e593e12d3e58542c39987297e53b48ac81b3346644ccafc81c5223256e478f933b0da2537492c8ff525e639248fa4e6f9e620be4a8998d1203a1bc4a8d893f21aa434c46f88e1331e26647d294151cde624c4995239ad4a24fabbcc26128394ed680e94452d41621e6b08d3324fe35247c98d5d228a49f2bf3d2ad1f3a4ac46aa8d571f260d44bf3927ca7531dec3bc96c5275146a60df91a8abd705dcb50580d98ae39549658fb0a9a74474b1750bfa0be082c49e853f11be42fa993cd332f72512c93c93269ce34a6c7384f81b0fe4a947c0551b8de224d44428121023e411c44a893eab134ac4ac459ada4fa3e2ab6bd0c72195544e13295130dea5b5aa89d51307be24ea96ecf0b2d3a52fc96e99acaa27544c798951b126a0704a69893f020a6034af5942f219622546f6542fa216459ab4fd0cb286a6202a8dcf312a3624fc442817b2d3e24ec1ef87eb314a57fa8cad6f11ac249e494e95a9254634cc7bf8d492329546ea8d893f11c223f4a1798871e62546c49f893b11c250bc13988fd0fd66684ac7980d276a5de417c9165247258dc88593cf112a6202c43d3850de26034a898895286a621a83cc89720f148ae342922aaa2354448c6551b9e620994a8d93d3256a24ecb6b83df1bfe421a9e9d5132a361bc444287f9127e603444a93d307520eb4c928f351276459cc4991d0a7a724f4afe905f27a547469f08decaa37099449f8f312a3605ecb4f91d1127a05ec44a893b2dae0f7c37a9108a3a3546c0bd999307be24eaa8dd51b2a264742a8dc93d0a7e237cbe0905f27a724fc44a86f111be099449f8f3112760f7c17b936b2c2a4f4c89992391e3e0e8ca8d51d18de2221449f889511fa3f2c132980d1e6224ec1ef82f726d6442cb0a93e11bda45644e191d11e5a670c9e296a52c3e592c0c181aea78b0edc13288b5118e68cc8998f1f2092546c155999d040e4f1496a5a338c7e11bc89957bfa99a5ad27a4cf491f194eaeafc81c12755607e6b49278ac3f047c090961e9f3f1a147b352d98d0a1a5c4a55337af8a4cda9c2c6f12709597e75a8630a3a304640c081ae9d0f3a1c8e851ed910a4e92c06c93312760f7c13582f7301939c69518e70afcf5064bf351cf9e8a473c8f64f6fa10a4a7475292a51edd4e5e9589396ab134aac7c5556ba53a54767528fb0ad935b247c54f499e926232bbecf831e923cba737c93d041639bc11c977c9f3b4ab4814528b9a663dfc945944b25623e72738d3bf1edd4c9e93e9326af8f49f47c953279f265b267fe94c39a7e4ab2bf3d5a924f234cca2550999a664a2ab38cc6322f64a5a7b7d2a92ba64ac4b7893979f163584955514ba77e3ec695195d31f034aa4b789029a56235847cecf93255749e493e5659a4d63344b2c526f999e49ba962d2c51abd3dfe7bf92aaaf733dfc6a7556faade4aaa945d56f1a9d4a7e65e929e9f233e449455285a50a4a2a946cf912519569e942928ca5633654958527f9b2a49fa93ecd9524f95cf63e083e7241546368c68f332a1e2d64939973d172245f4bf496cb30ae32f466995d32ade35345d296b518ae31acbf08ca51972333cad38d331a92358c8a297b9250a4a34948950d1e824a6c95192ad1ffa3e748148dbe9f3b3e747c083e712755546aa8893cabcf4bdcaf358fbb1f624eac88d0af32215ff69fc97fcaf53277cbd44e6b9cd63ec2ab9d57312694cce1e39332a5674acc49d55f3abe624eabd2cf832f49658ecb1893ab1eb19ccc7a59418af665026facdf5229540f681e893ea4b73e5c92d51b7a36e24ca91fd23f126553367cb94ccaa7b54f449f563787ce58da7cbcf8d1f2d3cc6798893d127e4e5c48b978b0de224d47b79670a72f61049cb8917127e436c3bd87eb213255f4798893d332a5f9c49a86f129863dbcb649326afcf5e2c49f532792760bdc897893ca1af435c49a55ff912a52ea740ce8121ee3bfa714c9031c514ade95b9844a72f4e5ca89d51312754e5e49d98410de224fc44a93972bfe) (q (ReplayFast.packedGroup 6 0x1eecd11878b26a53eee49f88fd0fd61bc444a87cb0daa3eec70b84911ca23ecc3a4843f0872404c77f8ee30f3d5a5e2869696a7d743fcc49855927d63a74997862ead2f10e4b4b54238dea402a721c7c12be5409e842929d2a254be659d8ab529b6533449a96b525f22f1a9bfc42f26fd4c7ec68931eaf6b0bccbda556b926a502449d57a98b2e5ea2b90c93b04c25c82790cd3f127e34ac49e93d11e425eb4ab5510d9aaa355c88697d5069a032c8134f3188563cc27c1cf8317222ad45d296b51c8653ecbbc4dff99724652959c93b061e4aca7afc93303ba3d7aab3d2a725193fa656f8add2262149c7f454ab993a34ac49e8f6f1aae210c1a89419253a4a8c6958ea52582574cad496f11a665626956944b2b1154be49f91990b16164480990db127d4f8649d822b1e25426e2df909a9d87417c78f878b05413c4e187907aa38b5f549f94f81996232949658f80ac7b15ec33885e121ad409e0668948a6834d0449f4f199e3224fa8f7cb4f126e2ad449a8b3d24e652a2897cab512662b248975295956a4a52c2bd8572295544e6958d3f2ba65bc479392ad25623e4c93e9279289634cc84295a8a53f350494f5605926e110c49f87eb113e5d74b0297532a2552a6be294a923dd54c6a988ca4a53f32c4965929f1f61437ec2883c521bd56f64998eff090e56f48134f8199723e02a3ccd33127e4b1c85c8d5cabd324cc18599452d325f54af49478b28b24cc0ec9944a9a334ccbdc996125623e4ca68927ca3bb24fc49b8e8f2d52396473b56a9926e585c7478f22aa4335047d851ef956a47bcbe2512fa9b63d328f7d3f11f2a47bc7349130a46b23e491a572bb03a5442814cd352f7224fc85c8f7f205155cead4980b2b5a3e72c15cd352f714e5e7bf9396a62324cc49b889f262260aa870cc6321c16586ab792ad217235029bed2ad26f937be49d82612be55de68988f94b0f7142c80754b7a4fe3574a5b58379efe60da73bc93f0da23ed649f8fb52a2724fc452903c9e6349d4aef87b709ad4f7649f87eb2e39380e48b90daa01b24dc2ad88a508861a4c80655858112413418295851c06031cbea4fe98a52427298fccd91f615e16c45889f122e5e14258931ea73324fc2ad88a527323fa2945d29d2b524a8c9454edda18e3b749ee53f3a10a55aa9dacc571ad234acad58cb11caa4b2c66c908519724a8cae993b4b40f4a04d03568d91fe5a32c72c88131c96366c6c893d27e63cc4a898e77127661ec378887f2d4a24fac6cd8d9127568366b4979b3419588e7919198b1b324fcc6c962305ee5de2c6cc93f0fd663649f999a0ac471fac9f999a0b1b339dc49f93f331b222543f58f312a26075c0e081050372588c1ec83d130f60bdc37896a52c6637bccb095732e5644bc78f90d307726654b329325110654849fe82132d526524199830123b95aa610996a905be6522a90c1c1020a00e4a90931d24b258f48e2922f1e263b0c83a53f39e62544c0eb8e7731a24fcaa89d51327c224fc47e952f295624eaa97c93d11be659486a98d12a5d52aea89893f0fd652accd093e111fa599c46990d32ace39dc17b941d038204146ff942331b26582a55d3e131a224ec1839166a55735247c58d6325554ec649981dd22a54f86a898e771e624f8449f87eb112a1bc49d888e13342435449d98d12c124fcca55917722b2474449953b1a7c224fc37888950fd639dc9d8951311fa449449e98d911a6434cb3381c1020a24ec9b182f72c6637bccb0912eb41b34ac738549f910a21b4465858127514f8649d8e772a2624fc9f087eb11fa449449e98d911a6434ccd096670382041417b949f1e62544c9f0893f0fd6225447e96670dea39dcb19969d341a51449b5893322b2442cc41549f9bde6584a4f5709ae12538a7aed05329fa3cfa738ccb1210a39c2b7bc8ff2026232aa8dc333225d4f867988e7731a252ac49993f322b224fc97b889511fa1bd4a17969ea7671f2c9d94e779cee544c9f088e1127e546c3fc89351f964354cd0893b2c1253b4c688911121a53dcb7b91771eba1bc48ae910b12662254a694e77aa36544c3fc893f27c2238449a8fcb21aa1dd43b9915b06d2221473b59a191c223f4cd053e18de24f829d8d8d12762098449d4dff9276098449d82f728124e329f0d3e1127e546c3fc8935112a58cc1b4893b04c24d8a9f0d8d112760bdc9f0826127194f86a89893b05ee3cc4c68951b126a4f840eb92b5203a459c71d83691bfe0c24cff95eb31c237f4834995906623cdc0c68e4ab2b31fe41974e4ba0223d0c7259958afcf5bc4bf353e1aa262444486893f112a3cc4c688fa5126624ec8b3910b223a546c17b901d06d235a4180830911fa1fe449a8bc7110a4f8483495ff330e2d4479a9159036646a40e29119127a34ac8268d3f343568ee6318c4f2d9659fcc065a1b993a2ceca878b87254e4c545ce91891f225fa494796711e82336449d89351f4a4214d0d8ac9311a616c5c897c530c25bb4b798c5934764a74652951caa3724d4a8d8ded127a1f8444088df0a7e475498097c1127e544c46f853f1e62435447e96091d92659449d98d11222243417b936b2a5e4eacb1b910b22b2075c0ee88951266447485e97910c694eae44081b327564f54748915aa7574eac0d94ded9bda24eaaa0d15b2a814df693f94b7a28a49f4d0a4ded9bda) (ReplayFast.packedGroup 6 0x624c97b52c99a7e24fc3e787c719b24b0cb3c91451ffa3e2c9648d551aae5dfcaf3883f25b155a66278bc7126e2ad49408b511e922b2449994db252a68acc308c572cfe318ccbf93152fd25b2c9658c9d194a50acacc917b251a4a6494b95c3253a4a948428cb123122e745c397af2dda3364c62978f257e34cc96196f132c235246b192c5228a3ff47c595692591485677a918eaa171bc449b83df2a164854a4d893323b60484cb9893ea42b24dc37883df242a542c86b86f11272414c79f893f1ca2458444a9013333d485649991db024265cc49f549ba1ae575c49f550baa16435c8bd8c63178e313c55a9281126e2d447a4997f251a4a6494b8939262a5fa4b6595c3193a61646b486f1173a32c449f87eb22c223f4cb994f5112a22140908935167a47cc760941b1592618462b8cd92cb5542e49c88e12a16526c49f50dd8a7211dcc6a51378cd249347724ec1926e2ad49408b511e922e1c5c853df970e4242bb3c7bb156a5d9c8f78adf15ba14ec9ef542b99624214a155183956a2e448db93bb340d53d637894f49fb71aec7ed50d7a1ae542c49c88e1293624fababcab5340e5d5cbe8959f95be2b74acf851f230556ce2ad86932b65435e86b893aa3db24d421795e523d94ca643f9329217a632c35e8ec09e573cac87f5555895e4ee274dc4770c7e3a6a99ec42b26de4cf4aaa4e9d8c7e3a7489b98b4a1af435c1ed99629e0f24d478394ceb25724d48ad94ce9ff73fec49a4deba29a37aa86bd0d7126a221449f91618de25a928e6c935085e19cc8e6909522b5435e86b893aad132d94a0685bb225161ae2e3986b2d11435e86b9161210a0994658992b178e35a464e8c4f156a4a041ef90dd127a34ac49f8d3f112e1fac8cb96fb0af62cf47c6997f251a4a6490a96e1078a55846fa974712662b24a9494db1f2e421c8be8b4f26ce410cbf4991703b6070c5c3950d18ae595492f8f41277e61146528cb930fe33649c698392329485686b992b07be437449e83b722c2099449f87eb112e0c1c49c98b50ab623f4a3e9215242618bc8018ff1228e3dec165961b074a3a749a18f092a9a5a8c7a298ed050e3dca86ed0d710fe1f8437890dca1af435c49d565b9a56421494d92a31a7e4efcae996f1255a327455a8c6b2fc23294b588cb9306646549618d55257e443cbde965aad0710bc33993132d05435ec958937020a0f7c84386f1127235a4c95916119622d4449b941b020a435c8f9893f1a7e32745e38c4f156a4a047a4997f251a4a6494a97d122fa5fa4a868f4130c2315cb2a8cd9307a2cf43f596532c6560f6842929b1a564efc95295d32de24ab48c48b9d178e32746279421308a5ac4c1992c3257e2e1c89750d7927624dc132893911be21fc08283df1c0a3bd48c79473326d45868b0893ab3ef04b409799f72b994586c95893907be51848b0893721ae24fc47d87eb2332225c2c9858b0b224054809893320a660f479196c5314260d436994990e361c2438c955d242a3ad4bff85c30b72480c77a8f5ca1af458449b83df04d624e447f90d7325645841ef98b52e0e62ca86bc9350ce610bc2bd88851cd6435cbb886f11c0a651caf285bf0b8266da7aeceff08ee4012b8fd5e522615c1ec9583df22c224dcc5a88ff12725c1c49e859313ba1644b8f858b0b22404c4ee88ff28c2414c7ae9813307a5b14ab286410c764374302860b10f64614a8a993eae3f24ccb8f893f2c1a51f4a6f93a727295c7e3fc8f3f1e063f5cb8f9620b27f64fcb309394a2c364ac1ef826b127245847a78105210e64ac49c810523e624cc1ef88ff31264de47dd4f4f926a19cc21788852e963d3c49a8673110a4284ba5960b20a63814c654f4f9266077418786f100a63d3c7029997a626665a8b0d92b07be59acc95812123e624cc47f893907be624c9bc8fbaae0f24ecb83992b127245848eb893707be59aab83c6f12e0d475e1ef85930b16475c80a9748a2c364ac13583df1272237c3f095650ef21dec7918937024247cc4998f23126e048449c887f1c0a3bd4c4996d322c23ab4c6554cfa99e24d2783c42f28ee4254238915ab25724e4c958f07126e677449f592bb08224dccee893e9e0f3c1c49c992b27d25e04bee53e99272165c2ca9013127609ac47f93e912660c3c1ef86550cbe63ccad18e050de24db47f897f9229a3cfc31995ed127d3c1e49f87eb2ca6465abc0c93d0b0a24d4bc096fb0b2e16548099461127609ac33484af20a64534b628f3f1e0e195449f8e732a72471c99188d7290a60649ad8ef91e3e614a9f4c5970b2a404c49d8669095e4fa482991b12c225b1479f83df1c0a522477f86b124cd64ae2cb859520261f8446f95649df34ffc80784711df63c1c77c992b23ee1f042189486b2d74b04cb54ea5a10a3a9294ed08525394d663dd86bf10fe4d6488d992cabc75b14af15363967a54428e8c9370d2662ca8dbc93329b62b2455a8b912efa46da8bbc4312359665eaf29996ae7f2214aff507390863fa483957ffa1a220f4bff57af956a2b2494a97aeab035604b9f5333870e4cca997ce171ca2433c7405887ade2621ac2bcd2b2b3a59f4c2b56bf927e22543f587cb0daa3944b9696bea3e30d248f857ffaffe4342bf9d797069a0d2cbf957798ef6232a945cd2b2515381e703931caf0b1a24bc258af96762ad4c579778a6a7)))) (q (q (ReplayFast.packedGroup 6 0x5a4c7a3884b325a64c4768921a9e573bfc215900508fa3274b2a93bf2ba65bc49568f2b10a2212c44291d128f62cf40ef920b1f2a0bbcb76904d281d3cae77f842b0ea21c92a07d845281d617e499985f020a5bec8e8585f9272435c4638933248a24fcc2f88632f1a5b12c2fc93921ae563c4999747127e526cc16893b04d60edc43f88c7248a2444a3088bf118a22d4c2f893921ae563ca4d982d10fe2444a3088bf118a231c45a8f2b31263bd4acd842b26b9566e9228eff25e2566c994585fb0be1f044d987b726ee399490c95f9137a19bc0db900722b2671c7d9908b0e4e188c40298d4b38f24fc31a99c724254866286923b201e5c8ca408e8d319e1da4166922b200e4862badd37922b25d6a9bbc9b3275d617e9b78eff25e21af4a31959b30be20429aed3550e4a2014910d8cf222561ee23b987a9dc324f49818eff0d7a3b82bc9c93d10fe5e4ca9f545b90fe516aba3c93d21ae2314ac7974726ce077449b92212df643f2910c9392e8e435cac7893b26ce07748ac88bf126e4d8449e826b2be61f0443f88b51dea463cc9b588f9272435c49e887f122222fc46288b52b1e623ca4492212bf206dc8ac937926064d749bb52219272522486b88c7248a24f443f88c5116a4ce4b6992212ee6523aba3d0d7118a5d1c49e81052df643f449b57479272435cac78ef51272435cac788b528c2244449e887f12665d1c49d86f11e5609ac4d989332da6463cc4990c72ec53cae4e484c309923cac91886b7319e64b2ba3d0d7122222fc46288b52b1e24e4c4794892e8e4ce4b379378ae8f24f4b6986f12a7d623e49e887f28c23bd4c4986f126f25b4ca47842b212a1c9487f98cf311d48a64db922924253d7621786732bca3d72bdfc48b0da243d2881c89510fe1bc4c9b947b2e7941e683c89369d8757347619476a6570bd40e1932aa347470c8d19103167a5efa86bc93b21ae24e4ba3893f0cd24b3c77250d7927224fc86b9747126e39ccc2086d52b763b34967936d33af24fc44a964f235d58eec20893f11f658eaaddc9392e8e24dcc2090d711fe58ee37898410cd224fc73992cf0daa458444a87eb27395566aac963b2b755d1eba399d7126a24e48548fe31ff6580c49e59d7927e42a449c83c533ae5e7ccad90d718c645ec5e38c4f156a4a0485498311266536c564974733ae4fc4797997f251a4a6494b893f1cce398c841893929f637e46588d3f07be35a47f194f529161fac59e8d2b169e48fc92d991722fa336495d8c572cfe5b2cb9d92cb1caa4a94ae992a92de235847228d5d1a9234cccd096b0b3af1bc449f893921ae5d1c85499d7306209cc1ef83c5218224f43ed8ecd022624f44998443114a653c43f858b1e46679487f847121a2403cafc81b922b262648dd97fd09023eca795cf2b201d675e49f9831126609cc45283df23324584a3086f129fa1fac2c9858b1dea601423b850b201e12ac87f999f0da2230c45c8ecf33ae63c48b158058de2110c4529a192dce431c9c09805273556f673095bc9eab24cc3e584432e5e4e1cadece692b7942a6ba383df127224fc854934322b262d40d781b51e6a3d52854d74707be42a487c8fd70dea5c5a7ebc93921ae0f7cba390a9127e23f4d098fb31fae24d4452855b243e1b54c3998771dfe09ac76e4fd7927e156c36a98b51fae1bc4b748fb4a15324fc854974707be09ccafa9747127e586449c88fd07be156c74e965b06420ddc37888a504e662d4a3d8fb3331243043f59128abeb24d480689330616508cafa893eac3b1f046f75129927e418c894961d1e120b2cb515619927e23f4ba3855b21ae2294b2d8ecd127242a41ef893d11be3fec3ed98b51d3a55e446a903108763a54b0c4f55abf23d52d09c4890c7e561a721c87f1c8667a2b2dd0d722f6318c5e38c4f173a2ad4940893923123e4494c92972152681ccbf93152fd25b2cae18b4f2e8e0f7c6b48fe30de2227c49a8b3d1c3a62d493991dd15965d5cc308c572cfe566449f98b30ab623f43f59689203266846588cd92cb542a649c974707be435c85493bb12661a4c6fd893f29be3a3c452923528c21bc43f58f2334264b92cc4c93f11fa156c3ed998920c610ac3789a1ea1533f8c44f8935020a47cc49994fd127e42a48cc8e8f2ea55d1e49b83df2e8e4ee4a855333927e1fac70b548b8de20f7c49f966b32e5666e3a58fb321a2666a6ffcea52ba632c48428dfead8324f4afc893703ae1bc443f889533ca4344807847708e2659cb6099e93102408c82f8f090f82070ca458e2126660b147e2836301da5d0aba3d50b0de224dc1ef893f2cd665caab0c42b2d2d60b647e982d2685516e49999e913664ebc21c945aa8f334cc96197b9258e51e4cb08d631c89542e49b83df21ae24e4a8593bb12665584a1a893eaac324dc1ef950b277624cc08f89392ac224fca4d8fbaa86b398c37888fd112a50d2811c9352c16408aab0d50b21ae24e45e38937156a4a045a88f4907be4eec564893329b64a54d1598612cfe313c62b811f0de251848bd8c6332fe4a3494c9297262a5fa4b6595c323122e746588e55259624fc69f87eb112a668464e9085194a50ac793956107be4eec499893f0de2225408f88df10fe485449f827333d262043e09982aac334acb7892ad2936620466c96b11a66512c96492bf318a5bb45c397aea937) (ReplayFast.packedGroup 6 0x2314ac796e1126655ec08296fb126e24fc44b9228aaf7435cac788c52ed2580cb708933117e24fcb508937112e15449098ebf08864af48c85413926a19cc217853b110a3dac88952298aa248a4a094ea7a0a61b4c9e35603ac063a9cabd9768ac07435c75389392c0624f443394ceac073a9cbb49603127a57bc75390d72b1e044c49c88671dea623c88f893eabdf435c75397692b1e4ee449b4ea7a1ae23147538935110a57bc79a95ff127d405649a88850ce64d947ae55ef9272435c46295ef1d4e582c49a97692b1e405449990532d8a24fc83c90d72ed2563cb504ea7abde435cbb4958f2dc23a9c49c90d7118e57bcbb4958f12765b84499905325ae041449b94fd21ca244449f9a03112e0edc4bd95832df6518445f88c526ce38148ac954b1df6155c7d38fcf2426489c92c8f0b08ee142c2438eeb0de2411ca8096cd216210c4802866f0c066822753c6f11eaa24dc08296a0ad9b05d40b79648aa97041449b893f112e5bec37b954b208e1c24b6652d7aed2435cac7893b2dc224cc49c88c5117e4b5ca7e95ef20a62444a3088c7116a3bd4b5092bd04d624fc70288971d4e58347914ea79d4e24fc44b86f72a96411c38496cc9d4f43d477d85571f9e484c91384770a164ce477584d3246213c43238eef1d4e1bc44a59939208d4b5eb508936b407680c79192d6b237456cb9f50e5927a439408296fb126e21fc37896bb127d439649e90d7118a439449b97692bde24e4ac796e11266414cc8d90fca5af447c77d591b927a231c4318f23323624fa872d76921ae563cb5055efa1ae5da4462958f2bde435c49d82732ed20f1448888bf118a231c45a958f12725b8449990e525ae1bc4c0281052df6044449b9039113e52ecada893f1e06667c9b3915932b9601637896e1126609cca3096a1126e227c221893f21ee3bd495e99a9300a398423b96fd246243fc873976ea1cb435c462893d21ca0414b7d90fd126d439649c893d21ae563c46290e52ed2435cac796a0a1cb24dc87e858b1dea623aaf7c935127e6294b9f52d792760c1c13983c525ae4e3482593ff2bde021c14590e4b11f5da486b958f12765b8449984430de221fc13988c7116a24e4c4784770a16403c87f92bd0d6e545c918992d0e5e3a8ac47c6f110fe24ecc9b8fb30f8251d4905543d9266110ca7e86f110fe62d492295cf0d6e545cc96872f287a3ecac2fcf2321f95da649c97690c7a617c86b88bf118a22d4ac7988f022606c4afc8eaf2796418ac47c9350ce614ec8895769aed2435c432985e9d3f3a7cc475769aed25d6c49a842f127219ccc2f94a121ae22fcac7893b1bf64eec1858273126e5cf474d902b1f661c944268ef1126e19cc45f88c5116a51f477f9437246610ec901859d27161d0429184711de65b8abb4d76930bd623e9b78efeaeb7435ca50985f116a563c08981b12bf2463c7d988bf118a24ec9dd830b04e624dcb9e889f28fa3bfc21588530e4962463928723319e1adcc4854a19266435c49c88c7248a617ca5090d7127609ccc2f885910ca214c49c88bf116a563c089975b311e26ccce58fb329663b4c77f90c727ed623e49c90d72b1e22d445f985f02265d6c49d885910ca219c42988c5311e47449a690f7325d5286bb48dfb2045617e86b958f30be24d449f88c5294245640d78f352e7d528686b958f127624e4c2f893529425184488842f0de2221413995f30f821c94c67893f29be24dc8f98121112a411aa50c939126624fcc1690d72b1e617c49a893912662314463893f1276244445f94a10d261a1449b974729360484b9f5747927e24d449992452c165b1413997471db5528686b958f30be24e449988c7248a24fcb0596c5127609ccba394a09db74914442842f28c23bfc7ae8edb29321edc8ad909d24866432c7ec935127a57f435b992aae8f5b5c49a960b085e1d449c156d79c0a5b5aa50c93921ae22fc9bc985f2c16231c92296c5118a3bfc49f94992045617ec2f90d72b1e52849b3915903ba5becc5954a19272435cac7985f26ce456445f81dd126e4d844889461118a22d477a94a10de224fcc59983f29be214477f98cf08561c943e08deea6bb21fc9ae585f9266617c08296fb23a1617e378893921ae563c45a88bf12665d6c7dd893921ae231c499958f116a22fcbad985f127e60b4ba38d2b1592336449d8d69118a2f1c6588273210a63f43e0967d1cca24ecc49903aacfb1eec64e908504e659f469f94db189e462455a9281173a3e4494c959d1dfe60fc49b8ec12efa61845d2997f18ae3e6c95d95fb2b025434ae1929d277e4a8cae992a92de235847228d5d1a9234ccb588e052cfd63f6658967d1a7e24fc49994db1592313c8c48ab525022e747c892992912567477f8f5d167a3e347cb997f30c22e9498a8c57257657eca8695c31caa4a8c954983f126e2d44a0d9421228261149df95d32de235847228d5d1a9234ccb5886bb31fa448c3658ee329393ea623e8fa91fb538bec6793c11dd6480ac1fd83f127d5d1e49c90d72b1e22d445f89332eb65d1cc2f8d2b118e2b2449d8bc7118a4d9c77a8e2f04d62e1c8db98611f7624fcc16893b1e563e8c44a947a9e57336449f982d2cfa313c8c48ab525022e747c89299254e4c54bf4950d18ae57ecae18e5525464214658893b265634fca6d8d691e5624fca4c90ff0ab2)) (q (ReplayFast.packedGroup 6 0x327494b98591e824a748a553dfa2f6318c49994db15922f1c6278ab5250224dc5a8977d28364a54cbf8b8734564f7c79792873202389c62b953f252e5b2cb9d566f92760984183966f0456402ab37d603127a597c79a966f0de224fcbcf893d0fc2387448896baacdf24f4b2f8937299e5a82b2fc93b127a580cb2f88ff2cde0f9ccb2566f927a1f84b2f96032cde24f47fd98b530c623fcd0988df119e1de43bd95cf2c06597c47f893d11be233c3bd87792c12655cb379a131ff624ecc5a986330fa24cc78986f51c0a51844889793319e1e64ac355cf9f66573c44f96f4acbf59bc49d965f07ce0f8cb3a565f927659bcb2f893d292e58747fd98b510fe1bc4cf394df127d525e378893d1ff662d43f082612d0a21fc46f893329fa525caf8811326aa50f4c289379211a3b84863937aa117122c84555f1927a3fecc5a94fd292e227c3f090fd2be252b2b2fc93d2cde3fec49d98b52c061f84b2f8f13323a2444b698eeeacbf24ec18382612cbe08ac805565facde597cb01893d2cde3fecc5a89330fc253f4a4b89111ddd525e49e87e110fe237ca4b93c709164522b2fc93d0de23872b37c93d0fc2580cb37893d126e533c49d88df32ae0f9c8ed89330f961244b0188ff127a237c467877b10fe1bc4c7e965f2b7a516ab37c93d0fc224f449d966f07ce0f8ca7a893eacdf33646948cb12cde45ec5e38c4f23122ad49408b9d1f224a6449b8b511e9265fc98a97e92a1a318cb6595c32c06421494d92a3127a533c8ed893315924a54a6d9a2b30c2315cb3f92cb2ba6507c9498d6919b2313c5e38937156a4a045a88f49127624f4a6791db1266536c56492953456618462b997f262a5fa4b378c632d9659fc96595d3210a09846588d2932ee506c86b891110ce56c469995751a82526c88150d7ac0624dc49e94cf23b624ccb378d2932ca23f46a090d72ad1507e6588d29127a5e7ca0f8feb1a824aa4b589886aaeb580ccbb941b29b634a48bd8bc7189e462455a9281173a3e4494c8f4932fe4c54bf4950d18c65b2cae1929b25461bc449e887f28c2237cb7899611a92358c93f8f9324fa45146ae92c51aaa355caba92c3108e63d4cbb86f1127a21fc46f87bb2eea4f6429c946926d2666ac7acc9d257e63149328b3d0ce610bc29f98f5211242b488a55b199622e74b58978f2b62630a86bc93d11be5dd429c90d6a52759bc8bd8c4f178e2ad4940893716a23d24cbf93152fd2318cb65893d299e476c49994db15924a54d1598612cfe4a4c62b9189173a3e4494c950d2b86336469496032ed25e7ca0f929eaed333646278bc7126e2ad49408b511e9224f4a6791db1266536c56492953456618462b997f262a5fa4b378c632d9659fc96595d31a5232c48bd9189173a3e4494c950d2b86580c842929b254665dca0d97692f563274b589029170e4cdabb4c937127a533c8ed966f1a52580ccb2976911fa3504ab4566fac0624f449d87e12cde237ca46995707ce64ccb59565f9cc6399c31e965f260559be49d8261060e59bc1f1822b201559beb01893b2cde0f9cc0c566f9ad2580c49e89370fc2421465894cf178e313c8c48ab525022e747c8929916a23d24cbf93152fd2543466c8d292cde476c4998ac9252a536ccbb9a2b2836618462b91412bf65cec94e93bf127e34fc85c8fb0a99f048408294ceaceb24f43788e1cb03324f4cb288fd127d4506940893716a23d24cbf93152fd2313c62b95fb173a59548a08c9d24ca56c459e57b3927a237c43f94fd292e4f1a797cf2f2fa22f1c7ac991727be2ceab37c93d11be4bfa9efd41b27bd4c0673495b2aa7f34a449e893f1a7e42e4d1d587da9fa573acbbc93d11be24d4c7e867332ee11c4255987c9eab1bc47aa539b91be52343bc95ce9e6b5b84bac8f35299d3c061308f00a67324f443f9339273654fc77f96c50a724c02aded5bd26e613bc23b850b26e659bc80756b3ac06572c64e8bc7189e462455a9281173a3e4494c893716a23d24cbf9315127a237ca46877b31fa506c08291db252a5f44d02950d1e826184b2a929d18ae3eacb598f87194a3a949ab56b3a52a46245e396ed170e5f12a1ec93d1ff6237cc5a943d242a24cc22186f1113e24f443f8ee11f6661dc286947520063b2cb5990ff2f65674e49e8ffb2dc24d5449956bb927624f443f893f112e0c1c499826128c2237cb5d858b24c2156c47e90d52dca674c76782cd105620b487f8f2308e2122cc0c96750cde5452b3ac93d2d0a4254a9f939388ee142c9c955f1927a3fecb7d86f12d0a62d4488887f28c2237c9aa89b30f6e5874a1e88bd26f23b84b4b85b90bde57c29aac6f1127a21fc46f993726aa59d499c4eef927a5a14a3088df127e225c2ad94df206223f486a92131dde18fc31d98cf1d2a20aca8a96c52f2542562159489212a43fa774d36f1dc14d5649e90ff1dea4d529b4c105127a43fc77a93558d6e4d548c79368a6af34a449e893f1a7e42e498f57ab9266244449e887f28c2237c23e87bb2eea1afcbd5975d0a725b149ab992d26b23ba4c67850b090a48248cd866f276d5da649b9603127a237cbba95b10a7224d408291db1266435e3dd88cd2eba578eaf194ec9d3f518c74f5603ac06245c86b56ff9cc239a4b7f53e3927e24dc44b93e2a8274e6c85e5603ac06435c45a89392826435cb019769117e) (q (ReplayFast.packedGroup 6 0x19cc47d889521964e7c3838f5d207e41544144fc3926e389c0eb9366a8cf24d4442842f207e519c82a8e591f8553a666c987b12764fccace8f090a1a522480787c11e3e53a2713cec9126e24ecb01968d1c4e3e8449a88852bee24cc9dd91db024257fc49f55f7ac1624d437888ff20a612443e5924b2046404c367948d04c21e7cafb90d3059a51647614fa1820a476c49987cb127e1bc4c16949b112a6202713ce272c063e84499893b04c20c1c49f982d2b993e8649a8885085e19ccb018ec911fe24dc49d93bb23b60c3cc7f949f0242047408c974b1f425cf4c4995e526ca568c9898efe9c4f3b2449b810523b624cc49f949b1f753b2649d8ec907c6389c5e38c4f156a4a0449b8b511e9265fc9469299292645ec631929712763b241f18d692c066344658932d1a563364a0d8b8717226404bf496cb2b8624fca048b3d24e6470c62b967f1caa4b2c95195d31a7e5bc4ac48d3333425ac2713c935206a24faa49c9372926075c49d8ec907c635a41ec83d12c0663445e38c4f156a4a045a88f4932fe4a3494c932d1a563364b2f893f281224d459e8105283649cc0dc8b872fa242440de99012386389c62b950d2bf65cec69f97371d9224fcc6899a0ae6f327413096551ce24134ce882ef3365524e49d8ec907c6524c764932d1a56580c55a893728362f1c627928116a23d24cbf928d25324c54bf4950d23122e7449d83e31ad263446588cd9170e2e44c308c572bf65cec72a92a32e6e32748429655277e24fcae99409167a49ccbe296ed29fd524e49a9035127d62968bd8c4f18c65b2cae1893b07c635a4c688cb119b2315cb3f8e5525964a8cae9893f315a5ac469997b931495cdec56893ea903536c5e38c4f156a4a0449b8b511e9265fc9469299262a5fa4a868b9d12760f8c6b498d11962336456492953456618462b95fb2e7639549519481193a4214b2a93bf2ba624fca048b3d284253fe7c396b11a665ee4c52cd3f2b11520649d98ad127d3b2649b8ec927723b24a408935127e6294b9f5893926a19ccba598ff1c0a4052a40c93703ae4d9ac2bd87b1962336449d908504c2615c784842b0a1a52247e284dd0f825202764c937265a3b243789893126a19cc217888529fe047c9dd8933249624fcc1688fd112a526c7d994b32e6e1b44286949327d63feaa7fcb51156a624c59d9273126a4cb47648bc7250224dc7a48cd92c0635a4b4791db02425cfc49f4ffb88e21372b47d17b189e2ad4940997f251a4a6498a97e92a1a318cb6595c3196224cc56494db269268ac64e9861210a5954b3f8e55277e329465c9512b12733649968ec9126e04148ed8c4f178e2ad49408b511e9224cca6d9295159268acc308c5732fe4c54bf48c632d9659fc96595d31a5645ec94692992a1a570c72a92a30de2580ca30936731262e1ca678d332f72512c49f982d29362254b4787cf2bce55bc93f8f9324fa45146ae8d3f1a913b2649b965f2c063b247fd99631ad13fee5e38937020a476cb018d2b19b22e1c9934ec99d926414cb18d689d9324d4339893b04c21bc48ed97211c0a048408c974b27fe40547af5905967624d45e38c4f156a4a0449b8b511e9265fc9469299262a5fa4a868b9d196234ac66c89331592536c9a48f97193a61848428f412caa315c94d93bf127e34fca898fb1197235546ab8ca5069e61144209904ab9b24d4442842f0ce624ecc7f938d1c0a405439294032b9a3d742c3847129263a1c764860d21a94c9e55a9281126e2d447a4997f262a5fa4a0d92952fa26184627928d2532543462b95fb2e763954951893329b62b248c48b9d2f5e5bb47c392cb2ba64c9ca67d4db23122e746588c4f156a5ac4bc79349167a3b62a20c7cb0de24b3447d95d7112a432c77d93b325e21534a37532dac064cb4c68912511fa24fa996d32d288224eca678ffb0f8237bc49984430de226cca7f889f04c2237c70293672416431c8ac81d7315251d483f874b2202044c77a8eb7127e4f7cc01848121e944067fd936703ae24cc378946522b2110c44f88df21fa5bec2c58ef51d6e4404368893ea65b51043e08def1266533c7fd98b5280f1bc449d82610f6e1efc3e0920b218e62a4a3a9407090a1d3c890932d1f6623c4812985d28d252147de54cfa88224dca67893b0f8237bc49986f110fe09844d988df242a4bfc49f96d7275d447e2c5911ea8835104b378ffb0226237c43f8ef52b9159be7fd88df21fa21fcb7d8ef52b93463c97f9936a88324dc46f887f0de255fca678ef528e64854a205579927e156c47e947d2b6655e29aec87f26ba572279ac93f11fa60fc85e565188e25942b2fd65f127a24ec1f183e729ea24fab2fc93d2cbe3cd4b37997729aa24f47fd893320a61f84bd98f54a9ab658ccbb893d2cde597c79a893320a6617e3f092cd30bd65de49e965f126e533cb50566f927a24ecb2f8f35126659bccbb893f29aa1f84bcf887f33ca09849ef8e612b65535644a979f0de224ec49e87e104c221fcb2f8f351266237c49b94d52aaa57e4c3d999b28f664b4a5996a70d6e0b24b6053df913e1bc443f8fb3326e431cac85977acde45ec6319603127a1f84842887f1962597c79a893329b62b2466c8d29178e313c55a92811ad224fc69f979f217257fccbb96fb27be41a42c58b3d1f1a3e5cce9997f22fa1eec94692912fd2) (ReplayFast.packedGroup 6 0x498449d826119b267448268d3f1ce145d61c29174a0670f8cc6891990b1653f48f553bb92764e941f193bb178e313c5ce8ab5250246247c892992c0624ec9d283e331a23b24996903315965d5c49d830707c6634449f986b23315d5e5a79a0732fe4c54bf4950d127e50248cc99a1167a162c2c88c9d24e63d04bab986118ae57ec9da53bb926a40d449f50339d9224ec9d283e329fa580cc68893f112e3a3c47e855b2fd63b3c81953b5970e526c65293b4a74b3b24b8e93a4a007537cb57863b21394e969d28ec91276580c80193bb32825d6476493bb126a15ec9d286f1127619cca2f97712c16400c44f8443202a1f04130893f2dce61ec87f998330055d66499975906160dac98c5941926a6504488842f0de22214844963d0af658542f291690ce6518481293c1119e561cb048e95319224d4339945f113e1bc422190230d2642347658742b19324cc185973d1d3647b29ddd00319623b249d2889f0de245ec631932d1a5633645e38c4f156a044c9dd900319623b249d2960322f6318c9968d2b19b2597c5e38c4f156a4a04a6d98c92dc224fc69f93b9169e681c91f997f22fa4a3494897e9252e5b2cae1908525364a8c80694fd11c211f42218113113e4af477a8eb9335140368068c9d210a5b845648cb1113e1bc46958cd9178e313c59e940d18ae59fc96595d32de24ab4b588d332896352493f8f9324fa45146ae92c51aaa355c961834f1dae4afcbd398c5170e497a9ddc93315965b849dd8b9d1dea2d3c8c498b5170e460cc30967f2a9e34cc49f934311fa156c74e9123193a4214a3e93e31a7e44c4b14857b26c5448e37899a110a6448aaa7cb8719625ac4bc7954f318a5d9cb7658c9a74a3b24c64893ea0073b249d2917b18c64cb449d965f178e580c6278ab5250235a48348935167a3e34cbf928d25324a5c80193a522f6318c5e38c4f156a4a04764960320d22cf47c6997f251a4a6494b89351ad232c49968cd929b624fcc6496e115923e5c8be97e92d96570cacc81052d4156665a7940d18ae59fc9659599204e32e465296051939400e4998acb2dc20c2c98a9367316a5fa40ee96cb169e570c939975730c259fc49f88fd0ab640c474e8ff12d5a400c9e858c9b16a6862a06cb3d113e1bc4c8b940d319239a4ad959a9a8021bc4cd490f529da43fc8de93532dcd6866221889f0de25184a1a903129be4bdcd0c96e722421f3c270842b240617bc97253a5a74a24d433991db1d92582c2bd945f27de4f8449990532d8a672c80a53efa74a3b248348934a74b658c8ed96031d924e94b70893f112e23ec49994fd28c2414cc5a849127de5834c1f952f1e32156c7538f23336e2444b5b90d1085610dca4887c51c5d4e968ed8ec9274a3b2449d98b523b623fc9b0893f26825834c1f902f0ab666dc7f898f3274d4e9649a842f11fe684c442983f2749476e76491db1fab24ec13089351faa19cc183857b28be65ec11599cb326a483c49999b1280565ee8348934b36366c480a509b8b82426a8edc93b04c23b248ed830724c24d9c932c193032a0ae28edcbc7189e2ad494091db340e65fc9469299169e24ec1838ec9265a597cb018b9d262a62d4bf4950d127e537c2ad88fd20624d0c31f8ff124c262cc44b983f1d8e15ecb44913112662b2c59e9265322e315cafd973b1f0e4f446b4886732f664d2763c93f1d1e23f42ad96ad3166225c79a858b1e46484c21584372d8a3b3c763987911963a344288726a9376114b76906923dd476e08296a1178e313c55a9281127604148ed893329b62b24bbe997f251a4a64b2f83071d924cb4b018b9d262a4624c5a92612fd2543449f8f351fe6156ca4d8e65086e3fc4b078b3d1f0a3e5cc308c572bf65cec7138ac9178e6114b768b872951389e9e899631ad14f4662b95fb1a7e24fc6958cd9127660349e8826105960b02764c93b2c063b2471398d107c61bc495b893b1c4e0f8c9d486f12c0663447648b51126e4cb46958cd9020a5a340eb81b92bf224fc47d997122c21b5444a99731ec61de43bd8eb3308639d49ce568da8362f1c6278ab525023d24cbf928d253245ec63192970de235a4b018b9d262a462447f968d2fd2527c64e8b3d1e826164939929d2fa24a8cc30967f194a3a94ae98e35318a5b2295bc93511fe527ab64d96b2d9138d655a927328362f1c71a96eca75324ec71383e32c06634476493a91c4e580c7648937020a4adc0eb81b92fba24ecafc83e331a23f0a95bc937283624ec71383e31ad20f641e8960331a23b245e38c4f156a4a045a88f4932fe4a3494c932d1a563364b2f8b9d262a4624b4697e9193a54347a092b7178e313c55a9281126e2d447a4997f251a4a6498a97e92a1a32747a0960311fe46245ce941b020a24ec1f18d6931a234ac66c965f170e2e44c308c572caa24fc69f9409167a49ccbe296ed1f0e32947b78d551aae0d3ca55912f03ba4b747dd52b792664ec41878b872b462e44886986118ae595449f8d3f28123dbc59e8ca524e64ada9d4c9352c164ea447f88ca9f8724fccb8877911f6414c3788f6326661f2c36a889532e6610c3a48eb3095a666a713c9371276389c3788fc3126a19cc21788852e963f0c49a8ec91276580c9a495f6ae9724ccbac81212e965874ccb9698a447582c49a924b2026414c81186cf0de2488c3e58885085e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff46ab931f1a82605c2ad88fd2d9d617e49e96d31272237c43f918f326d4ce68a6893b127224f446f87e110fe4ce4c2f8f130dea08b411498d3291a23fcb69960934263814774585fb2c624f449c9339229a24cc829985ea673453449d8939127a237ccb187e110fe2f1c6b48c9d1d92313c55a92811962421499c86f5045a08a4c8e93fd173a2e1cb699189254e559ccea92992fd254347a0929b284258749b78ee108ee510c59e8f8d17226184b2a977926ad4ce649d830720f5508649c893d0fc2244449986931ddd453649d8939127a237c3f0887f28c23b2449b914d1f562444a1086f513265234b0487790ef64ce47d18f05127a237c25690ff0a72624426284c10e4a633c9175891927a5b4c46f9891085664f2782c93303ba014c8e08f051c36404c8f48e7525c54ce649c914d127a237ca10948d2c125b4c37a89370fc221fc99c938d03ba1f04a2e933d2dfe3b8299cccd9193a2f1c6278ab5250224dc5a88f4932fe4a3494c893b284208b4764822927fa50a4bf4950d1e8224e45c38b9130c2595494e8c5732c6453449e88df291a5824b698b9d283635a47029338a84324ec183907aa67324cc2488939127a237ca4690530fc221fca4493390ce626f459e9421308a329475294a30a1618fc3c89208a29b2f1c6278ab5250224dc5a88f4932fe4a3494c941b19b224ec694893d32c635a464e8ec9229a05dc0bc8b8727fe2e44c80893f1a7e3c4cbf490b9252a54348e18f411caa53828a6c93b060e09848428cb1178e313c55a9281126e2d447a4997f251a4a64a0d8cd9127224f446f996310fe34a46b48c9d173a50a4bf4950d1e824a6c951914d1f4663fc5c396d31722618462b96552ef2574c9cb81dd28ba463ccf45397970e24e48c48cb116a224f446f887f1a52518462789332f1612b425596ed308a5ac481493972dd624448978b3d085e19ccc48514d99b234a48428cb1193a2f1c6278ab5250224dc5a88f4932fe4a3494c94292fd254347a0929b254624e45ce893b04c2506ccb1893d10fe35a48a686f5170e2e44c308c572caa5de4ae99521294638149b7514d92760c1c83d5521970e24e48c48cb119b2237c5e38c4f156a11dcb7f9443167a49ccbe296ed308a5ac481496eb225e650e0ee945ca94734a449e94a332865482c65c885127219cc217900508e2632a9d2c693274a3cd2cb1d963127553867d896552ef332c484293beb2c70f8ccb15a258322063cd12560387c6658abc5cb51126e24cca6d97ae9c233844b1156eb99625baa833c93f112a419a764cec9127219a4bc589172c06610449b8ee52a0e3d2ab01d6031d925e2c48b97cd127d3aee49b8669122e3aec47f89172ef253848a69653232d3aeea8387f70fea4db477d914d2c9e3aec3325137ab5a3e72bc5cec9122e5e2a86fd0df29e15e2e76489392f1644dcbc589352f0a3b22bc5c9372f163b247ba8ec9122e580c7648939126e610449f8deb1ce63acc47d87eb2ef13ace49f86d511f619a437887eb112a593c759939d10ed5e2e49a8ec92f1624fa6f5c93b1bd60c3c11599609bd7580c7648939126637acc9d89369bd712bcc20936d122e5c54a708deab2c324ec1f1907aa72f34ccbdc939732c242e49588d4125553b2676489389c23384474a9030b053166cd104f9daba63c9cc058f9d31a24e5aa41c93b060e520a8d1cab52345561649981d92b09577eaef94870856521c218959d224e11dc0ac982909b15986b3092749f533ea477f4ed1956a5b44b474f3f8de2227c4fc946129fa48d43498f3f274a4914245854f118218cc84694b32b221f1c9e0887b325a3b449ca842b0bde5a5a8d1d1a32b3e470ab7bc7eb127d500e49d830729fa1a4c9d28f3f0b7e11c413094031ee648341159946a74b53f479f9245091623043175025a04a3a6a764cec90fd624fa764c93b2c063b249d298d107c6227c8cb858b0b225bdcb01893b274a0f8c76498d12776227c8cb858b0b2245ec6318bc7189e2ad49408fe5167a3e34cbf928d25324a5c6b483d907a24cb46958cd92cbe24fcc58893f1276580c9d283e31d9263449dd9324b16362c4af488fd170e232cc8094ed2fd232747a098591a7e39c2c58cbc7262a5fa4c5898a4a64b110c3789325113e518447e86930ab648d446992e5295e235cc6b967b0916588cc0186d12bba1f1c9c094b32d5e3bfc95094691d7e48aad0cc693343149967cb8ba4a77724ec9d283e32c06634476493bb24c94ae68cc858b0b224ae29ddc8ff11961de43bd889f2fd5499649d93a51d9249949dd893b274a0f8c6b483d907a2580cc688ec9265a34ac66c965f178e313c55a92812fba2d3cd03997f251a4a6482e93bb12764e941f1960331a23b24130893f23325becc1f505d959657a449f8d3f28122cf45c3927317224174c6899a0a0bb640464e97e91bea54347a08e712caa470c82e91a2a4cb3f9449a583f8b160c1c93088fd0ab61a4cb56983f24ca232c76581b91e4643fcafc84710916403ca268638a3d753f41f198d123d6396c72f889f2fd55f769dd893b060e580c9d283e31ad20f641e898d11d924cb4695965f178e313c55a9281020a506c0eb893f2fba06e45c39409037a4a9cab38b3d25323e345c899012fd254348198c9d04c25d5c8e196d124c26744a9396e5032e652c8ba8e6caeaf315cafd973b2caa) (ReplayFast.packedGroup 6 0x1fac7f9982d25ee49847f882c10596595c9458cb9194a3e1cb768b8729513c1e49d8f071d92416c0bc81772e7a24e449a867327fe24fc47d8f131266414ca33952b1272582cb628935110a19cc217947731964e0a783c93b193a2f1c6278ab5250224dc5a88f4932fe4a3494c8ec920b62e1cc8097e92a1a3d040bc81772e7a658c6b493ff2a563c4c6588ab5167624d449c960b189e24cc56494db1e0e51dca66847708e23d64b628c572caa5794bbc924124be61146528cb919b2409a82dd05b2c3a5cf4c828939127657dc499505bae7a641449c893b11fe24dc49a88850ce610bc82d8053061e40fc8428bc7126e2ad49408b511e9265fca1497e9189e327449c9963320a24ecb9e928d253254347a0905b170e2e44c30965518ae24d4442842f061e63fc39295e503ba33648c48b9d0ce62cec6b491311d3e5a0a81fd03f1ed665b48104e9f927224d43398885085e3a7c39294771eba13d474386073025416e49c893b2bee24cac65cf5d31963a1c82d860d27cd6416c82893b04c23812c82c93b126e658cc7e973d320a32745e38c4f156a4a045a88f4932fe4a3494c94292fd254347a08cb1210a4a6c49c8d6919b22e1c5c898612caa5de4ae68e631cce5b4cace8d2b1a7e3ec2ae6cbc7126e2ad49408b511e9265fca1497e9189e327449c99632e7a09843788b8717226184b2a8c5719b224d4442842f0e4a579418381dd210a4a3494c950d1e8246245ce8673167635a489896831272573449f59059ad224e44998f0732095a0e56591532d06509477f913f1d0e14fc790573d9d925cf449d817702f24ffc130830720155cf649b89392e7a4b74029893b061e5884714893eac434b7449d961d2c4224dcc14973d25ba336402981dd193a2f1c6278ab525022d447a4997f251a4a64a1497e92a1a3d0449c9189173a506c08298fd12763c4c37a8e4d036651745c38b9130c2315cb2a932b127210bc442812b1d3e404427a946ca6572cf493997c52dda61146528d3f127224dc0ee893b28ba4cac082999105de37bacc8cd2b092224dc02988ff32c624e4a308d6927e635546ab904d127e66444208f1b071a415ca7490d1255e3f0421584f3319e50c2b10cacb126e60a496e8cd903ba32745e38c4f156a4a045a88f4932fe4a3494c94292fd254347a0893923122e74695941b020a63f4cb18d691d920c3cc79915331fe2e1c707971f17225f14c3096ed18ae5954c228ca52c42386c8578d3f02b2471296ed73d31fa24e44998cd9305234ac64e8bc7189e2ad4940893716a23d24cbf928d253250a4bf4950d1e82536c94a8ac934566184b2a929d32c635a462b9189173a2e1cbc596ed308a3294752893f12764cac0828261060e393490582ef1a7e23fc0828fb11aaa355c826834f03be4b747dd50579aaa355c82b959cae7b60a46958bc732c635a449c973d2c3a33645c39326ae7b32746278ab5305234accb18d6912725cf47318e672b3a24dc5e3928116a23d24cbf928d253250a4bf4950d1e8232c4842929b1a7e2e1c5c898612caa5de466c8fb0ae7b24ec49b973d00a6077464e8bc7189e2ad49408b511e9265fc946929928525fa4a868f411962421494d98291a560414c7e99631ad224e499582611c9a51745c38b9130c2315cb2a95fb2ef234fc7c08cd9271a3ec4177893f1aaa413447e9991071a615c7a184ed09ea43227c0d73d1a7e2f1c49b8ab525022d447a4997f28525fa449c8b87172261846278c572bf6658c37898fd26560c5c64e928d253254347a08cb1210a4a6c8c48b9d305234aca0d81051ad22b2cad193b12e3e5f14b7698451f025f54886838d2c0d5c7e55a927324d25c7c59e573d978e60a4695893932c635a45c38cd9264d415e1a792dcb0533b2449d982902ee05e49ff830720f560a649c982912763eac46f948d2c12415c4c9973d127260a482b96d30dea237ca46877b0ef23eac488893731fa51849ae9943193a2f1c6278ab5250224dc5a88f4932fe4a3494c94292fd254347a0893932c660a45c38b9130c2595494e8c572da646245ce8cd911be506c6b4978b2dda61146528ea52ba63c9c89792c11a7e55ca9aec87f231e4d7421584251dfe3bec35e8539244264b2897cb8712724624627912f229a48e459e5057927260a449d88df291a0c1c82b5573aae6428c378957eb05324ec49c88df2b5a2f1c49b99631d920984c1486f5045a08a49fe96d319b254540ee945d231e390ac14c30704c2402aa8ac937156a4a045a88f4932fe50a4bf48c4f193a24e45c38b9130c25954bbc928d253254347a08e552ba63c9c62b96d323122e7446f87e128c235a44998ac92f16536cb769845299e40a47ce96eb1a823b6447e8b3d32ca19cc8888911231e190431d98cf229a5454c149242a29b21fcc9b58fd927224f43f098fd127224f446f87e128c23b2449d914d26723eac488991d0dea08b411493fd291a23fcb69960934263814bc998cf0f32561ac8ec93b060e41eac7ec93531fa19cc2389138a6734ce48a6893b127224f446f99630fc221fc6949461178e35a464e8ec9189e2ad49408cb1210a09841838e05201663fc1168229323a4ff44888b9d170e4624b6992a72ace6754a1092992fd254347a0929b30be24f43f0893909ea3bbac2fcacb30be19cc26284c1167a1c8ca3187251f06633cb2a98d52ef2)) (q (ReplayFast.packedGroup 6 0xf8c81a893e9d7762cc75d893911c224d49a4867308fa633449d96f712660c3cad197210a4a1bd4d0796f8adef24dcb7b8fd4b1673aecc5989392ab24c1ac59c939260e3b2449d81ad034a610449b993b316605dc0bc8f6127fe520ac59d841126e163c34498b2a60f3b249838ebb127205ec47096030ede23fc9f356039d924c1c49c8ebb2c0624ec183817902ee4ffc4c28261127e48343f5828d2dca085c9fe907b23d63d82983d30712723aecae58ec912764e3c4c3904aa60f3b24983893f1d7624ecc568ebb12722384764893f11fa1fac46787752c061dcc7919261112e582449d83070f0e4f843ba87731e4624fc2ad893908fa1eeca7e8693274a53b4a6f92371d054f8649993e11e2637bc3789047045a0a3414a829921b2221c1608e0f27fe387c9365603ac063b2475d8939127e05e40bb817b12764ffc47090d5315a53dab01c93b1d92580c9c789872095580e49d96031272518475d88e12b962f1c6278ab5250224dc5a88f4932fe4a3494c94292fd254348c48b9d1ad2506c23e87bb19b2658c1f38911127e34fc86a95e31a564d640ee86f128ba2e1c99f9193172218ecc67986126fe315c59e95fb2e7649ccbe296ed308a6034b30959ca6b324e475d960332c624fc47090d52bc634ac1f38cd92b962f1c6b48b87264d578e4fc88e108fa1afc43f95e30a725e34408886310624d6431f98d4b2c73aec49c893f0fd66682af1c7bb0eea578ab01d60312753aee7648ebb035a3aec764898731a2658cd139481257224fad13cec92902689c49f893b0fd609841839a24b44f2f1c6278ab52502689cd03997f251a4a645a78ebb1d92261cc68996312725184a408d69193a50a4bf4950d1e8224fc44b91990fd6156c47e857b2a5a3364cb288d3167a34ac9398d3f2d123b3cbe896231c22618474b8e950d2a1a0cb2a86311ce2554c3028f30b44f3aec764898731a25204cb19a27127e4ae63f592b8b44f3b24d139481127e1fac49d8261060e6892d13cebb1d92261cc68948132c624fc44b855b23321fac47e85c711963b3c70854819d763b240d6893b29020c3c7649a2702ee05e49ff8ebb130e06ac49f9409126a24e4ce298d121b658249068fab127a0f641e887eb03461e5c8334e0b9c16381a833c30f126e014c04480bd031a06140c89067329a42bca198157262e5fcc7ef59c5b44e3aec76481a3290206ac49f9409126a67140bb817927fe0c3c1e8893704c2022490682ef1bce062cca590ae9bcf379ccaf97c2b44f24ec75d9963344e52041878ebb07b20f4464e8ab5250224dc5a88f4932fe4a346278bc7253250a4bf4950d1e8224e48c48b9d1d92261cc6899631ad2506c66c98192f5e3eac695893f28122cf493997d130c2315cb2a93b11d763b244c397af31a224fc3f58491127254b43c893931f754ec69d895a3221a34fc7b78ca51f0e5bb45c397c4b44f24d481a893eaf5f658c75d8ec9130e634466c89372836327455a928116a23d24cbf928d189e2f1c94c94292fd254347a0893923122e746b48cb1210a4a6c69f893f11fa5024cb28b3d1a5649cc95197d130c2315cb2a97792ba65bc4ac48d332d623e1cb768b872f89520649d8ebb32c6520466c8bc7156a4a0449b8b511e9265fc49994db15924a54d15917d2fd2313c64e8ec92f5e2e1ca0d91c32caa315c75d928d253254347a0898731a206ac0d199631ad224e40c68191215e05740ac9a271f5624f4695893f1a7e502459e925f308a32947b79561224d520649a9035127d5ebe75d99632f5e24d481a893eaf5f24ec5c38bc7156a4a0449b8b511e9265fc49994db15924a54d15917d2fd2313c64e893930c2595462b9189173a5ebcb769845194a3a9475d941b251a4a64a868f41253a3b244c398d132c635a466c95d31e4e52047d58d2b127e502459e8f4d2d91520666c8c4f127224cca6d8ab5159224dc9408b511e924a54d158bc730c2315c8c48b9d2f5e5bb4c22941b1d92261cc6894cf290234accb2913711fa3502c0cd81912713aee75d99632136245c49c858f0cd252f4a838f4a9d773aec9838ec89d77426ccb18939126e3aecc20509ba1364c1c764509b92763b2484d817902ee4ffc183907aa137426c783893f0fd65c7284dc9391e0e658c84d893b19622f1c6278b9d156a4a0449c91891f224a6478398fd32c635a464e8ec91c0a58743788cd91e262e1c95393152fd254347a098f312723c1c3498ec71e0e1a4c702961d12720774a2e893f112e1fac7f988fd28fa13b4a094ec7927e1fac76358f3959663ccd038b9130c2315cb2a949b2ef23294b588cb9204e42146588c9d178e313c5ce8ab5250224e48c48f9125322e1c95393152fd254347a0929b1ad256b446f96d31f3a35042ad88fd302e5bec8a684770c7e606a84dc935085e19cc2bd9615213624e449a857b2c2a500c7ea509b9266587437891ed2136651ac79c22d0de2587418381dd00a663cc7af915328ba47047f88e1f1c3267a449f88970ab61facc3588fd0c62484c823863f2ff6221c7fc59e990fe237cb69918f33d138161308e0519b23c1c499869329b62b241838261210a32c45e38c4f173a2ad4940893923123e4494c98fd32c635a464e9069167a3e34b688f9732fe50a4c309a0518ae5954a8697791e82574c97b893312723c1c3f086932d0a425479a52f7927e) (q (ReplayFast.packedGroup 6 0x24d449b941b16a224cca6d8ac9167a2f1c55a8b8724bd49be8428cb11d7632745e38ab525024b6459e8f8d32fe24cca6d8ac92da268ac8be97e930b24efc8bd8c63189e4a3494c92971e824a6c49a893728362d44c8b967f194a50ac7938cb9170e497cc6292bf24de40a46958d332f72512ca61927f1f2649f493c8d691962327475d8ab51266536c96c8b3d159224d449b941b178e2d44c8b967f194a32e48428b8724be631495f926f25023e34cbf96d1345645f4bf49859277e50ac8148d2b1a665ee4a25917b18c6313c9469299252e3d0494d8f271a7e4ab46a4927f342a49f48a292c519b25baa814ccb1193a3aec55a893329b64b6459e8ac9126a24dca0d8bc716a2645cb3f8ca5197242145c3925f318a4afc93792811f1a65fcb689a2b22fa5fa4c2c93bf22f6318c627928d25324a5c7a0929b28563c9c8148ebb1962327455a893329b64b6459e8ac9126a24dca0d8bc716a2645cb3f8ca5197242145c3925f318a4afc93792811f1a65fcb689a2b22fa5fa4c2c93bf22f6318c627928d25324a5c7a0929b28563c9c66c96eb1a6a5ee4ad69448a05335a48148cd92dd55e966588cb9210a327495f926f277e4a6ca158f272f4a34ac69997b928963364b758d3f2cf24df2bd2cd6919b2409a96ccec925b205dc0bc97a50616481483492d132c14816bd28ebb04c20c2ca11961d210a32c464e917b18c62f1c6278ab525024b645c3956725324a5c7a0929b254e24e449b8b511e926404bf49859277e4814339842f0a7e222c46f9139269655fc7c4911108e2687475e915b33554816695893704c20c2ca1180892c3a3b2449c8673085e22143929205085e5874130830b2846221439287511d9205e40bb893928ee11dcace8cd920164b446b48d3f1f6148169029945234a4c4c9fe8fb31e1a652471b9a0aaf4b3b2496c817902ee098449997a520d24b4449c8673085e22142bd8e6b20a21bc4442842f12721c943a88f5caf4b5e948428cb11d7632745e38ab525023b2496c8b87254e2b2449994db126e5df4c8097e930b24efc8bd8c63189e559c94c92971e824a6c5a8963d167653347ac967f194a50ac65c817902ee3364b5892411e7e09849689050a48334ac69997b928963aec3788885210a32c49df8c9d22f6318c5e38c4f156a4a04ab39299252e3d0494d8f271266536c564842f127251dcaf2872508ee49043a8925f2b3a631494596eb1ad24b1ca5b563da10a32c475d8c9d178e2ad49408ec925b22e1c9538ac91266536c49b977d32025fa4c2c93bf22f6318c627956725324a5c7a0929b16a249a45c8941b238659fc6528cb902f205dc13097a52c7a336479f92d120a158f675d8ac9156a24cca6d8b5124d22e1c49b977d17222f1ca0d91c32cfe5e9469586f1110a42146588c9d25024a9cc8097e930b24efc8bd8c63189e559c94c92971e824a6c652942b1e4e32e4217893928ee1c9423b87512b3a3364b58928b1a6635a4bdc94489e7f35a4a895449a8965124a5b57a592663aec99d8938a5b3098496c97a51e7e0c2cb0e94232c793cfe96c97a512663aec49c8f3f328158f6217902b127219cc44294612c7a47b48449024af4b42146588ebb193a2f1c55a928125b22cec7c6997f28525fa4c2c93bf22f6318c6278b9d127246247c89299252e3d0494d842f110a1bc4bd2961d2bca1c948908f830ce6473429f847124593e0e66c8f83210a32c475d8c9d178e2ad49408b3b1f1a65fca1497e930b24efc21788850de21c9449e8cd92ba645ec6318c4f173a24e48c48f9125324a5c7a0929b1a564a943a895e516a22e1c5c898612cfe5ac469997b9289624fc83e8acb315e5bb4c6296eb258e52dc8938d3f32aa5caa7c1cd69127e41f45c38acb1f0659fc6528cb92a255e9696c8b3b156a2d44939908519623aec64e8bc725023e34cbf94292fd261649df917b18c6313c5ce893923123e4494c92971e824a6c4998ac929b65e9466c98612ba659fc79396b12d1e24f46958ed11a6635a4bdc944b127e1fac47e8895170e5e2cb7698c52dd64b1ca5b8d551aae0d3c8878d3f24e2544283ecebb085e221437887250ea224e4a1a8f5c9d3712149c9568f9d764cec49c52d9a5b224e4339842f110a51842bd86f11cd65a3cb0e87251f6611dc74d84d30a3641f2b47cebb12724b644999a19127d4b668428cb1193a3aec8bd8c63178e313c5ce8ab5250224e48c48f9125324a5c7a08673085e24dc5a881051e9265fca1497e930b24efc96c8d69110a1bc466c95d32d1e58740ee872503662e1c3a8912122322e4449f98610fd64584aff967f1222167c6528fbf197211dcace928aad1f3aec55a92811e9224e4499929526765a3a96cc937020a24e4339842f110a1bc496c830b2c3a0774cb0872503660da4890911933ee434c889918f32d14b668428cb11d7632745e38ab5250224dc5a88f4932fe50a4bf49859277e3364ae9917b18c6313c5ce893923123e4494c92971e824a6c793842f0de222148449461283624cc94a97d130c259fcb588b872f165bb4c6296eb1a6a5ee4a25933b1a5624fc963943511fa2254a5b8d551aae5dfc41f92d9330e42347a993f6a96f3dfca5b533b885e1bc4442908928c219cc29f87e111be44e4a39933b222211c4cb39a1d0c823a6435b969727ee42b477998e49d7724ec75d98b3126a) (ReplayFast.packedGroup 6 0x6404bf498591722506c8bd8c63189e559c94c92971e82063c31291e71cc211dc916994d194a59fc8e19273167a167cb9f594d9a5624f469f893f27e60c2cca691269f57225447d87eb28c24b3446f8fab2f2a3e249f389111d5a1decaa898432da93e2644a88fb0fd6237c7c493e72c123de44188eaf28dd3de643f86f11f6664dc863939e9f1311dc37894611f5621fc7c48f7912222014873992ca3cf22543788fb32766479acb0c17902ee4b441859960aef71f2c36a977aa91b5b449ee948cad5f1fac47f86d52d5e1bc49c3889f33e23bfc3e190030d064272a46c9391d765b4466c948d1a5624f464e917b18c62f1c6278b9d156a4a048c48f9125324a5c7a088ff2e5a24dc5a8941b1e922e1ccbf942917225fa4c3098592cfe4a746528ea5254a574c70b96d111fe4ccc49c972d126e0774a2e81051d761bc4a4696d111fe3b2449f87eb0daa2254cba8f631e4a5524b248fb31f764e7c3a191e7296a43347074e179ad224fc3f586d51a7e385c9f997e71aaa4b048a898c523025874b7697c524e649a459e907d1595592649e8377126e3c2c23b918f0c7e570491690d324b259247fc81552cd9552649b81592a91383e707836b230d5236b68893911be52343bd8ebb0de223fca20939b34261104b69972ea8835b4449c88df291a5824378972d126e0774a2e9a2aae5b5b4449c89332bee5b4487c8ebb193a2f1c55a92811d925b44b968d6928825a7c5c392a7236e45f4bf4985922f6318c627956725324a5c7a089851a5624f44998cd90de21f2ca6d8ac9126e2d44a0d8105252a3cbcb3f8ca5127e63a43f588fb0daa22548668d3f32ea385c7b18e8127e63c947858d55309e4042b4fc9331d761bc449c94610f9623fc248893f112a4e7cb4f93bd0e9e448423b850b24121a1434b8f66a88324ccb688ebb12723eac488893f0fc24b34378946120a61f2caeb939f28823bec87390dcae5b5b44b968ebb1d92432cb6893f712715cb649c95f712654fde4c2893327ee24f4378893320a61f2c0c688ff21f2124449b9715127e3eec7b18e5131d21b5444a95d7273e3c2c9c987ab0c5a56acb9690cd29d646bc9f68867291a47a40ac815d333a51a4869835f2b82473a9fbc6f128c2414c3e58fab259a237c3f0891110ce216481c93f71df614e4ae299870e96439c9a796c6b30f1f2c9cf893ea1975b4475d86f111fe24cc3e58939127e4cccb5f8fbb31d222548659987273e1eac277869728d2666ab68d6d104c23b2484892d9311324fc3f5819131125ab296cd0851962327475d917b18c62f1c6278ab525024b6459e8f8d32fe4a3494c92971e824a6c49c94292fd261649df9423280e35a466c951319723294b3f9861170e2e42a03d0851962327475d917b18c62f1c6278ab525024b6459e8f8d32fe4a3494c92971e824a6ca1497e930b24efca118d2b254a24f449c9189173a4244b688cd92ba62e1c5c89861280e59fc56596b11a665ee4a2594c3127e49fc3f5855b11fa3e4c93e91451a7e418cb3c8d492dd652dcc628d552dda0d44bde91811f29508e84896d104c20c2ca11961d25b22cf449a8cb11272237c43f87e133ce3364a6895ad1f3a587443f99e711be24d40898377345657e44de98d524b245dc8204f9d9ad243f4b7d8f9d0ab623f4a9d95f934553e768428cb11d7632745e38ab51f1a4a04cbf94292fd261649df917b18c6313c9469299252e3d0494d89391a823e74b58967f30c22e1c5c854d1a10a3aec64e8bc7156a2cf47c6928132fe50a4bf49859277e24e466c95d322f6318c627928d25324a5c7a0929b1a524a94a688d2919b2587443f99e711be24d45e38113170e68ac5c895f930c242d4b3f94df29725ac46a08d332de2352480554d19ad25344b58967f30c22e1c5c85091a10a32c464e8ebb22f6318c5e38c4f156a4a0496c8b3d1f1a65fc9469299252e3d0449a893716a2506c93997d1170e45f484897e91eb26164b3f93bf194a32e4abf90272da25e94764817902ee0c2c9689960a04f35a466c9026af4b55fc75d8c9d178e2ad494092d9167a3e34cbf8b5124e624d449b941b2fa245f4bf4985922f6318c627928d25324a5c7a08b8721223d64b3f8ca512722e748c497c52dda6314bd2557f926e5b440ee893928ba0984185942311be68aeb69918f1c855b468428cb1193a3aec8bd8c63178e313c55a928125b22cf47c6997f251a4a6494b8f41253624cca6d8ac92da268ac8be97e930b24efcabf8d2b254a49bc49a8939170e468cb3f8ca528563364b588d332f72512ca61927f1f2649f4c0f8ebb178e24e496c8935193a45ec6318c4f156a4a0459e8f8d32fe4a3494c92971e8224cca6d8ac92da268ac8be97e930b249bcabf94071d922e1c8d1967f19623364b589085277e3294a158d2b1a665ee4a25929b254a05e40bb86f1113e110c13092d1127e3bb469f8d489ddb52dc6aa8d571086063c0c88eed1f665ff2a03da19127d55fe937908519623aec64e8bc7156a4a0496c8b3d1f1a65fc49994db15925b44d15917d2fd261649df917b18c6313c9469299252e3d0494d893512723364abf8d692b5a2e1c8d1967f2d6234fc7ce557faafe49bc13089391d92501c0bb817925a24142a03c9330d26501a805cd63296d55fe378957f24de1f8444f89332af224e2776c9330d261214776900aa053)))) (q (q (ReplayFast.packedGroup 6 0x5bac69a97b9289634fcb3c92ad228a3ff47c9918d1d9252340bd8ebb127268645a8933b167a51fa8c6cd2b231a4b2459e98810ce63f2c87f987aa8ff34fc49c8ec9291a05ec8c48b9d170e2f1c75d917b18c6313c55a90b928fe5b4c898913cb19b237cd15548da91a6334c688ebb12760f8c378893f0daa436c44a87eb32e61de43bd8f6530861e547fa548da91a633449c893f31a21faccd0548db19a63445e38ebb22f6318c6278ab525023274a4686f11f222e1c953956725324a5c7a08f4920d2387444f8b3d127a3e34c8097e930b224fc49d8cd907a20f64af48ebb0fd64c9449c55e9abd234fcd064f49a10a32c464e8ebb22f6318c5e38c4f156a4a045c3956725324a5c7a0929b254e52346b498cd31a224dc5a88f4932022e44bf49859277e24fc81a94f5126a2cf4695941b24e64a948e1967f194a50ac66c96b11a6634fcc0595889f233aeca4686f112726334c688bc722f6318c6278ab525022e748c48f9125324a5c9ee90691c3a2cf46958f8d32fe50a4bf498a530c22e1c5c853dda91a63349ee8ebb178e2ad4940893716a23d24cbf94292fd245ec6318c4f127246245ce8f9125324a5ca4698cd31a2506c49f903529ea2cf469592732fa26184c5253dd926a40d449f548db19a0f8c49d58cdb19a24e4ae5948cb19b24e4a4688e108fa1eec37898cd1d9224e4a46893b27ba606c4999375127e238486a96093111633649a8673319a57949c296f8a6eb24e4a46981b12662b2c75d917b18c62f1c6278ab525024f749ba9069167a3e34cbf928d25324a5c6b4889f0de2518465888e1173a50a48c497e92d96570c49f94010fd64354cd08cd90eea244479190fd10e221ec5c38b9130c2315cb3f8e552596544c5c38b3d12722ad48f78f9503ba2b7c56e945d2c71606e75d93dd26ea24e4a46893f0fd65004a7e8443113e1bc4a3088e108fa1a4cbae855b11fa668487a8f2312220414438981b10f64b92a89d6ed318a329c65c9512a6eb044c49c948d27ba238423e893f0fd6156c47e99a13036214c31f863d314d4f76a4693dd2b9624e29eec939291a238423e87bb27ba24d4217867326ea44cc8388fb30de24dfa9eec93f126e506c0828ebb22f6318c5e38c4f156a4a045a88f4932fe4a3494c92971d924f745c399012fd25b2cae18b9102ee261449c948d11c211f43dd893b28c21bc466c978f1ad24a549fd904328ba070c75c923121ce24f469599fb12723aeca4687bb127e5184bc788e11d924f7423e8985126e24ec94a945d2462439c695893d1d72041482181c301120c2c9fd8d690fd6506c8bd8c63178e313c55a928116a23d24cbf928d25324a5c5c399012fd25b2cae18b9119624d248028b3d085649cc85b91c32536315cb3f92cb1bde53c417790df1a7e0f1c826931eb3f72b2ccfd971f27fa3d5c69f91c3341638dcd1d9663078e5612873d4f527b224448735295af1e35a4a468939127e336449b941b1d7645ec6318bc7189e2ad49408b511e9265fc9469299252e2e1cc8097e92d96570c5c88cb112664a549a491c32052315cb3f8e55318a4b2c6538cb92a2624e4a0087bb0d7e4f6443f98b722415e3e764893b27ba05e40bb92d12f1e0c2c83d578f9272523449f87eb19b224dca0d81051d7645ec6318bc7189e2ad49408b511e9265fc9469299252e2e1cc8097e92d96570c5c888e108fa24cc94a9349238640a462b967f1caa6314965978f2ba63c9ca5b948d127224fc49994010f761afc9ec887f316e4482a5bc93d1a560ddc6998d3f2f72512c6a494b71aaa355c1a7884322463c2cbc3512188fa4484bae93ad21e14f7649c948d11c24f7449f94010fd643543ba991b27ba24e449f948d0fd6668448888e119b2435475d88950de251846b4917b18c62f1c6278ab5250224dc5a88f4932fe4a3494c929728525fa4b6595c323122e74658847d0f76578c99381dd28ba2e1c75c923123262e448908641314e6274c30937f10f62b2c62b967f1caa2cf4c3792cb1db23ce4a895327927252349ee88e1127e43543f599a12bc634ac66c8d69178e2e1c993591bb23624d29eec93f126e3aec49c948d11c211f43f590d53342214c43393dd11fa50d481c98a729da1564a5f53dd92660774a2e8eb92326629aa46c93b291a4f74b68548dada224fc47d8d3f193a3aec8bd8c63178e313c55a9281291a2cec7c6997f251a4a6494b8f41126a10bc49c893716a249cc5c399012fd2616494e972d1ad2518437888850fd64cccb288cd921124584911997527e624f469592a312222b2c6aa92751fd253341a894cb1eb2506492f967f318a32949608ea530fe5f9ab96c937023e523459d8ab516a249ccb9681dd2da224fc36a88fb1a7e24d4217893928c21bc444287eb112a4ccc8448f651e4a55149f3877932661decaa093f322b6244493a85fb2c294f9ea3088fb126a436c9f394711222235c8559614aa8b5514c88836329694fce75d8c9d178e2ad4940948d16763e34cbf96d112725cb4b288d2b170e6404bf49859172245ec6318c4f251a4a6494b8f4119b24fcc652967f23863d646f995f723022b2ca665651926a19cc966853f2ca264aaa46d48d27ba5b42a46cbc71d92523449b89852e5a0414b6899611d9224e475d893728ba24fc3f588fb1ec63eac792933319b235a464e8ab525022e1c9538b511e92) (q (ReplayFast.packedGroup 6 0x22dc45a893f24465a94c5c8932ac3b3ecc3788ec9291a261c442842f0e4a58747dd55fd9d76523476496a92bfa428c1db89391f664b44a7986f1075a3ea47849a23127e417c3f58895273e3d149d993f922165704866942d20353ea63dd8fa8a5a324eca468ebb1d9224e40bd90a30de25aa4a3092d1270e227ccf787c92d5e24fa968cebb1d9252344c3818303025aa4afe90a304d64b446b4917b18c62f1c6278ab525022e1cab39299252e24e40bd92a7262a5fa4b6595c3193a616494e94f31a5633649518fb30de246245ce893716a23b04a0d98612cfe329475295d31f76077449f88952ef64e7c9fc8acb2216431c866901b2e3e595cbe296ed318a65ac69997b9289660dc69f8d489f775aa47dd8932a5a33ecc37892d12c6a4e7c49f50a39d9224e4a46817b2d52428c31f90c312664cfcafc90b2a14757f4a7996a91cc2428c73491311e1635a475d917b18c62f1c6278ab525023b24a468b872ace4a6494b893902f64a9c98a97e92d96570c64e9859253a5aa4244863f1a561bc48c48b9d11fe4dccd098631126e2d44760941b30c259fc6528ea5254a4e4c4998acb216649a4afc97c5231e5bb445b88b5318a4b04c3f8cd932d634ccbdc94c330664b0c49f926b112a58cc59e5393a8c2122437887cb20a64e4c34286970f563d9c804887b11224fe43a390471d5a590a785cec9291a24e4b5486f102260ddc190817b091218fc78581810306261c1d788ff12764dccd09863125a2456449b8f252c6a5c5449f99750daa5a8c0ac9330a9e753cc764948d12725aa4b9395fca9e757f4a468939076e21fc3788935085e19cc29f893b29e666d41358fb3326e68747449723325a48ec40184c3288542ce47f90b2ae4f05ec47f97271f8e684cbc4572790fe1bc47d9992d0ffe5c9a7e3c8ff29e64dccafc91591f8d57f649e96a912721bc443f95fd11d65dacc53918f099e68c2a79c47729e557f6764948d12720e8c1d795fd126a3aec49c8ec9291a0e8c1d795fd167a3274cf9967f194a3b2449c8ebb291a261c0bd818303025aa449e83af3266336446f88ff0de2421487c9a2b1c8657e4859da13216543e675d8bc712723b24a46817b156a4a045c392a7262a5fa4c2c96a9127a3a94ae9917b18c6313cab39299252e5b2cae1929d1a524a8c8c48b9d130e24cc56490f929b624dc5a88ed9283649accb59478b2671f8446f86f11ad264ccab2885910ce44e496688ff20a64ecc81c84770c7e52fc77d8ea931a944e6c5c8932abfb24f43f088df10fe1bc433995fd2272444482f8f1f2636679ab54cec9291a05ec4c38ebb12720ebcb5488b5118e24fca3086f112224224b548fc9127624fc44a948d116a231445f8ec9075a0ebc1d383a3127205ec4c391b72e2e57cc3e098cd33ee5ac4a2e893d06160a54146906521f63d14ab1923d2d5a487471b89372f2e0774c5556b19d763b24a4683a3075a3f248db96a9075e261caf987c1127205ec45f88b5127e6334cfb99f32cfe2cf46958cd9122251846b488c5196245ec6318bc7189e2ad49408b872ace4a6494b92a7262a5fa4b6595c323122e7464e908530b24a6cbbc95d31e4e34fcb7894c328ba2b2cb588d3328963524722983720e659e2844c935085e19cc4429089231e40ac44a86f1305a49147d9976f204540ae49995f30f8240ac39293c11f6614ec88959f78de241a4cfb90b2a8bb3aec44a86f11d9252340bd8987127260b48ee90f703ba51748c799c31dfe13dca4458cd8de26334b6795f9202d42ce8598936ad9f2254378887f319a679cbca89bd2d9d46deb548fc919b224446b4893f291a231c45a8cb11d7645ec6318bc7189e2ad49408ec9170e559c94c9297127205ec95393152fd25b2cae19189173a261c4998ac9236e536cd0c9861126e2d44bc58c572cfe3954a0d96ed2596533cc6295d31e4e3fdcb6993491a562cf46998e4f2f72512ca6196791c893fde764948d1f9233646b489872dd634d4bdc944b2cf2530c7224fc9927e3f24764948d0302060c49d98b925a23fdc4994fc9a91a3aec49f8ecd2d523b247e48938a0e75bac6aa8d5720e663127e4c8c7118a22fc1d683a302f606040c186f110a6219cc5c8933305a491481c8efb1f921564bc69259297e24f47d9837723fd5b4e23e87bb28c25b4cbb293d91fa2576ab54cec9291a0eb41d783a719623aec8bd8c63178e313c55a9281170e559c94c9297127205ec95393152fd25b2cae19189173a24fcb548d6922c253d43f58887110a24f469599a1126a2cf4cf98c9d18ae59fc72a908530b24b2c65292a5197250acb2c893b19b20c2cb5890651a665ee4a6198332dd66314b768d3f1bfe355cbea90a732aa3e54be28acb24e668645a8565992723b24a46817b0fd6668464e8d2b23122e745c38bc71d7645ec6318c4f156a24cc56494db343224dc5a8941b2cb23c7469997b9298660cab54c93f12725aa43f599a0ad5352347648181030662e4764948d2d5224fc0c08183126624ec9688ff79d9252340bd8935130e3fdc83e56a999b232c475d89391d9252340bd8bc7170e060c0c098b9236e6184b3f96b1127e24ccc1694db156a4a0495393152fd23274c2c977922f6318c627956725324a5cb6595c3210a4a6cae98f27130e22545648ecd23122e74a3086f10fd66864b548b512f16506cb7698c5257e) (ReplayFast.packedGroup 6 0x1bc4499893f112a24d4c3e87eb11fa5e7c10590ef07ce62b4cbe901f2fca465c99291732a061c74b7d89372f9e4b9a877c93f30fa23f43f58ab525022b2449994db2efa65fc9468b3d1f2e3b9449d965d178e5fa494789350de245ec44a8c6304c242146588cd921de3b9449d826105e6413cbcf893f30fa23f43f58ab525022b2449994db2efa65fc9468b3d1f2e59745e397e9251e24d4378917b112a318c8428cb119b242e443f9795324240a4772893f0fd624ccb2e88951d1e51f42de95612af140a649b8b512052506cc8b95fb2f6e570c8f093672ef260b4ae98f271f663274a9897452dd665ac7bf50ef9a5643bc772893b127e1facb2e8933264a6864488947d2be60414c708e20a1df24dc5a890292836645cafd97b72b86478495197792ba63e4cad48cb92a62327447090d50efe3a6c23e893b127e3b94877947b22c93ece49f87bb0efe3a6c7a88fb329623bfabcfc93f30fa1fac55a9281159224cca6d977d32fe4a3459e8f971dca59745e397e9251e24d4378917b112a318c8428cb119b224f4694979f10fe5e5480f99e52eba3b94b2e86f1126624fc44a94fd08861a4c7308e8f1dfe57ccab09877304e16f4bdf575d926e2d44814941b2eba645cafd97b7193a570c8f0953125465de465c942b2f755d7649f979f28025d74bba587da10a32c4772893b2cba45ec55a9281159224cca6d977d32fe4a3459e8f97178e5fa49478c63231224d413082f307be413cc3e95b7173a4994b5a90c52b8634fc378893f112a33643f5946111fa68648ee8b512052506c08297b723c25de4ae98f27170e462cbf08cb92b52602c956982b0de224fc44a9037248a4bec69f8bc7156a4a04a6d977d32fe3e5cbf48c6323122e7493296b5218a5edc8f09779210a32c48bd928d251e570cae98f27127e42e495488952f2a21fcd0c8b510fd61bc447e90f7305a5d14bf08cb92b52602c94d96eb08fa1eec8908e5733f1448635f87bb22423bec3968ead085652fcc38582b9a5660aca0896eb303e1eeca0099a1260224446ae977f2bce577c97284e9308e43fac3ec935127e3b9449d965d112a24f4bca90b91a520f7c55a9281159224cca6d977d32fe4a3459e8f97178e5fa494786f122f6318c8428cb119b25e7c81b924525f661f449b8b512052506cc8b95fb2f6e570c8f092a32ef2574cab79775193a54c465c95a9213245f49808d5d258e5bac49a941b167a24cca6d8ac9178e5d141ef966aaeeb24fc49e87d910fe679423e97750f7661b429c99f8afb73c7cbed4e8f8d2623f42ad86351d1e1fac44a9125223e244448690cf2e524b94d1090bca6cf3b9449d893528fa56dc49f88fd0fd60984179912526ce5114bc1536783ae4d9aa3ec93f11fa1fac4998895126e585c221855b2be61a4c2c891911cb251f4758908b21e956de499893b04c23b94b2e82f3127e05ec1ef95b71bd21bd49b3920b03ae442c9889803126d58ce49f88950fd658ca958cd3f25613886a308ee51276597422186f1127e225413082f32f6a3884a3a95bf0e961c5438b874f10e2521c2e297ff211e484aadbc17b2b6e664aaf9c93b04c23b94b2e82f3127e57cc80e924f1266511488584ab095a4562958d80b255a4ac47c5927d22fa5654c0f57bbab525eea827c93b044e413ac15d82b29864b12bddc93d1a5242e4bdd52c5a58e607c9808d3f25895bc6b78956f33593dfec158f7f2f8d68862f7875d344154c66319530b35b4ac48be99ac9f274264a6192b11f265ec493e57bbaade4264be3d2b122fa5f1ac13c50d304d5ec6c0f8d3f282149ee93d8efaa2b3110c44b915926ce075cbd8527ba19e600a8acd1590d1e4d9a8f0d17b23c15f868bd97e0a5374a6cc0f927b1f265eecad68d5ca60349ecbdd8f929cc339849804e599cb2397473b581f9ac6607a8becd61303d4a6e69a8d48a58f34cc96355fb98b257eabddcd692f754ac66b492b0a4f735a493d55c3ab864a6a7cbcf9722f95f86bf08ca6afb72384bed518ba3164382bdad7b5127565f6c68997ca51f4a3cb3854b1885652c2c70c223044e6382ba2cb87156a2e748c49744afbf1dd4bef577daefa681a772cee51d6624fc47d93329d673acc49f8ee52bfa52d4c45953d2026380aa5ad4b5259e05ec76454b5927e52d4ab586f12bfa24e449b8ebb1dca4b3c49f97cd11f652d4c8c891703ae39cc49e8377126e042444a87eb203265d41b0836727f26654792980f1f665d848b557cd922e5f32a5ac93f112a24dc75d8ee52bfa52d449c8e730dea24fc36a86691fea4fe43e48fb308ee3efc48b90192c9e3aa4ad554b5abfa24e449b8e731d763b9449f86d5112a52d47fa4eb3a59e05ec76452cf927257f49678eb30de2628a759ceb3126e3aec49c92cf2bfa245cb1d52cf92761bc4967889f1d7624e476495fd1dca3acc76692cf11fe684cc4b9873296a08c411791549d9b0f6c49d52cf926e3acc77289392bfa3aec49f86d5259e3b349b68e7333ad3aceafe8ee51d66622c9cc4eb39dca57f475984b30cc65d3a759d5fd122e3b94afe8ebb127224dc739936d1d653b9649c95fd30823b9449a9785126d3b96afe8939308224dc37889170cd23b9492698a2a8df154c4818831112a1f64a3755fdabfa5aa447f9332abfb57f449a961d1d925234b5489392bfa24d4339918f110a3aec37881810306))) (q (ReplayFast.packedGroup 6 0xc1c17b8f73256a24d40e0920d336608b411493ff2dca67449fe919701c60b247e281b931f205b4ced54f592763e941ef893f0fd60f8cc6898d9126e53d4bef94012c4553d649d8fa507c6636449b893f112e1facc68958b295a40d449a81c12332164ca7a83d907a2458401d8e09263a0cccaaf5161927e3e94c68893b07c6636449b87eb233240d449a99df112e1bc4a56916129ea3fb471d91ad11064c8cac581c10b263964b118e952a3600e4bf1893311fa48d4972967aa35b24ec7d283df127e63443f588fd1195546e17b95252a3646b2aafc3352a86557a7f6c93b05ee3e94c6883df07c624fc8b088830fd61bc499198d9126e46642c58591112e3fb4c08910b27b624cca73874d088649ec81689371266110c875881b20ea464476292571d2646d2816c8cb11a640b4a52868722d152b649d8fa507c66344c6c8937127e225ca56893ca9eb24ec130893b1f4a0f7c49f87eb31b224dc44b83e331a24ae4a7a97eb060e0f8c81a8935038263448cc85930fd6225c17b8df51ee65e6c80f893d110e481ca0e8ff9232e3bf2a7ad8d9126e24fc49d8fa507be0f8cc6891990b221fac44b94f52fbe5004bf654f5b1b224dc49d8fa507be24fc3f583e331a24ae466c94f51a5624f444b958b22c21bc48bd8c63206a2cf4a878935038246642c999df178e32c45a78c9d05ee421495a9709189e569c6f89955007638047059625170e502c9439901252e5fa49d1985925465de4ae992b12f465eb4a138e7b30b62b24185808903b202f2ad3c93b1f4a0f7c1f1893f206a24d4c6c893731a246642c981c129ea458444b87eb2b163fe437892b9127a0bdc95a9709283a3274cef8bc71f8a2e1cad382df2d4e40f2ad3cd2b19b232c4842917b18c6313c5a795a725324a5c9d192a31e6624f4bea82f730222b24c6399012fd26164bbc95d31a7e5bc27fcc93d01ce3fe471698f8ae131c54b8494c6afd70f7c1f198d12fbe5fac3b99142a32f24d401d82f7038263b48cb85931c16382470080ab01c601b4abb5625969e631cc468ac92c4a54a27d2c93b1f4a0c1c8b34fa5b1b224dc7d2858f12760bdc6f7942e9f4b3e94b0b542f9266636449b86f1113e50bcac8874b21d1585ec6c89371266585c49d84430d261bc4130942f28ca505476594a51e45585ec6c89332c2e24fa874c9371266110c349889f21d2438aa73d4e70e7a24cc866830b2eed5f8e9fe97e2af4732c484297a2a5034a0477283e312753b96772928112760894c2a55a79e66569a73dce7b1eb14a0649c9281302a245c49f98412f521fac47d893b1dca55f417995a1127a5994c6d820b054e5d34157920cb02b24ecc209281127e3b941ef9815126e0bcc1358f99271a459437a910b112a1b54739873cb02b4a04c20893b07be3b94c0a8e8b26e16106940893b308224dcc9d8933061624fc3f5858f1dca245cba697b4a5034a04c90893f0fd624ecb2e89031dca67941f399712cce4acc44a86f1203e1e5449f8ee50e2a4e7acf2cee512760bcc6f7965cb2435974c0a8ee4acbb3b94b2e928112666484cf2893b127e575c3f595cb1dca3944b5f9013059a4354869998eb2434a04cf28933127e1fac4818ee512760bcc49e912532420f9c84987792cba2434488893d11be414c49f87eb2bae2254af0946f1df65e3429c855910a2218c8ea99af31be4474415910731ae3e7c74d59e59dca5974cf2893b12664a0477282f304d624fc36a83df2bc2676444a89030fd6414c99759d99dca676474d82cd23556796772965d33ca24f449d83df04d624cc9408ee505e624fc44a95e128de1bc4ce199af08ee1c44a3b59e59dca597449f893d10fe1f64cf289351dca24ec13582f307be413c94089330922575cc74889531f61bc4bca99af2df61c3438b8711239620c497890d108ee136c80284ab09de3f4c77a58fb926624fc772843931f54a06772893b05e633648c48bc7127e2ad49408cb1210a597444a987d302a37bc3788e4707ce1fac47e901f32ca6684cb9969d32fa221c49e8d2b193a24d459e998f04165bec7c682c9058a65fc9468fb715965a6c5ce94292fd208ec94793a3170e4a8c9c496b52de65de4ae992b12b5232e4a9896ed23de3e54c0e96d8ad3724f418581d92d365114ca281b92fee38cc07391f131b93ede49d893f1dca61f4c0a87eb05e637bc1f399a111fa659449e997d331e59743789973112a5a7449a96fb04c2234c7db8f1f203e5f94992871d126e4014afc92e6b0fb336449d8ee52cba24ccc3e924b127e22543788885208e5a9448895d51a564d2464e908519622ad49408ac929b65df4cbf928d1f2e24ec772965d126661f449f88950de2221482387eb04c20bcc47e90bf0ce6166c2cf956121ee4e5488997db24593e5e59d8f97178e5fa494793a3254641a45a890bf2812518433982f323122e1c97c96f32ef2574c7c995a9197254c492f8b6316ca65546f986010b323c04972922cabab24fc47e8ee5217e51849a4867304c20bcc29f88df2baa555c1668f5123f651cc7a8889533863bfc3e385fd0bf242b49e09288a3f724fc8fd95611dfd492e772893b2cba24ccc3e924b26921bc449f889504c20bcc7e5996f1e3e51dc38894b30da256e492288c72c653f2e499987d249624fc7e588850de2225449e853f127a40dc46f9245292961f6772893b2cba) (q (ReplayFast.packedGroup 3 0x225c3f594f5173a4624cd088fd250a599c892997d05ee24f466c90352572677c8cc8935167a2f1c2c981c12a1e6634c919529311a502c98a97e9060e4984d08920d203e63b41168229232e3bf40738ff931f205ac0b68e6d20920b040368ff11c3e613481857e9afd20bdcc91893d331a421449a81c1196234ac64e87eb18c64a3c8bd958b27464a8cbea803b263a2e1caa19389331e5ad46279859284e5de4bd695d32f464ac2beac9351a5624f464e97d51dfa549401f98592ef2574c69f96f0a9eb24ec130893b1f4a0f8cc6883df31b224dc49f92b929ea0c1ca5690352332164ccef87eb112e0f4417b8f73203e) (ReplayFast.packedGroup 0 0x12724a04c6c8937169e24ec7d298d107be0f8c1e883d9127e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a00000840000200000000000004000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a00000840000200000000000004000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000840000200000000000004000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 102, 157, 178, 183, 205, 207, 218, 235, 243] 0x808000400a00000840000200000000000004000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
