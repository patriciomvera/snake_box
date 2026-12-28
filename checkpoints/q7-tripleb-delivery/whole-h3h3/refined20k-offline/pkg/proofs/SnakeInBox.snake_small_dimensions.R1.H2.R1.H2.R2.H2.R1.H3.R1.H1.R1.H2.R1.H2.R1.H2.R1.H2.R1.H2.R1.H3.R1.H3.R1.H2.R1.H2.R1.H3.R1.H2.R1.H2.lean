import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1478de)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc576)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436851) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2b7)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15b6af292)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1816fb2a8)) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1696cb594)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe619431823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x156ea6290)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0x10316d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a6ed2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3584)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x104147) (leaf 0x114a27)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69853)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc78881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1e22c456831)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16f6d729e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1546a128e)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1776e72a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1a432845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63746d89b)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4294)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1857032aa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a452825) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1498e2)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17def42a6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1686c929a)) (leaf 0x17a2d452835)) (.fork (leaf 0xd619431843) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x160eba296)) (leaf 0x1762d459833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11718f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1508f0)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1d432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e195) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x79072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15369f28e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1722d459895)) (.fork (leaf 0x1021842e859) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224446889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3346588d)) (.fork (leaf 0xee1d439863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2bb)) (leaf 0x1161bf)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14a8e4)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15587a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xf21d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0x13224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4f01e)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x157ea8290)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x19222424809))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x153876)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1141df)) (.fork (leaf 0x1722844c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4586)) (leaf 0x1722d44a835)) (.fork (leaf 0xce19431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f636c6989b)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f478881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x11318f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1161a5) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19a32462845)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17e2844f89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x73066)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1488e0)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152874)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x164ec2582)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc31853) (leaf 0x121812))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15e6b5294)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b899)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde19c23827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x10d1ab) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14f86e)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15a6ad292)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x168eca592)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x104169) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109153) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b434865) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152e9e28e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1518f2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd296)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1021842f821) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14224446889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c436831) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2b9)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe21a433865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(start h 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14a864)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x181efc2a8)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14e86c)) (leaf 0x16a2944a835)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1576a7290)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17aeee2a4)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4298)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c698cb)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239471865)) (.fork (leaf 0x17627c4d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16fed829e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x72064)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148860)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1776e75cc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432845) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1422644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10a175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15deb4566)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16ced229c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x159eac292)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x168eca29a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431823) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c631461883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da344668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0x115195) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153ea028e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2744888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x176ee65ca)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be36c6789f)) (.fork (leaf 0x10d197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d42a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c868)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e851) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xd219c32849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 46 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15d6b3294)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x15224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5602c)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149862)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1538f6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14d8ea)) (leaf 0x17a2d452895)) (.fork (leaf 0xe61ac32863) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a625449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b8e6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646a859)) (.fork (leaf 0x11518f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150870)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x13623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1566a5290)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1528f4)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5568)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1887092ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x10f1ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14f8ee)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15aeae292)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1548f8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb29a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xe619431843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23746d89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x161ebc296)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10aa13) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da334658c5)) (.fork (leaf 0x1021c436869) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2b5)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x173ee02a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xa4e5f382870ebe1d9409a8139125e23944ac428797ce1f3465b87ca85072e7c5d28c0484ef125c636849884a72cfc1298c8b09ed03ee07d813884e72fb44c28ccd130509665f1889904b1094e59b8b3f04a62fca138c8f9170a2b22137ccb104dd08461088bee84df1d8409a892911da2562135cbf5047e06f2133c2bb17d509964e6813484c72fb412f8c710719097e1c88bec82af055c3b78bf284bb0b145f5425997c629a435686e484a7113c27d425197da04e411e8901131501be5f98493093601bc2638136849f2fa40b48521030d09365f38609101a1f52125c14110761d7c3ac4249842e0b12123c40f081604da122c1ef17d1090e66b8b78847f2abc5588134847b265c4c8813884771ba45f14239943608e2108c21113de08e650f8138846f1bb45f1423597d2201465a87fe84570434087813684530edc1da8132842b11745568bf2842726245f6421197de27ac07d89ee841b0ec41d78132841742ec8654195832a3c42104c1951e1d07fe0ca8f0c83f7065478541f7832a3c220b8c1711c3d07d60b88e1c83db05c470d41e982e238620f3c1711c2d05b60b68e1083cb05b470741e382da38320f0c16d1c15077e0b68e0882fb05f46f841dd82fa37ba0edc17d1bd907660be8dea83af05f46f441d5801637820e9c1891b1107460c48d86839b06246c241cb8312360a0e3c17b1af507160558d64838702ac6b141818302354a0e0c1811aa1060e0c18d448317060c6a141779a6a062c0bb8d26837f062c69141bd97ea2e9c4878af68377029c0dcc43301fd06de5f488051942200a0dac77b100506ce5f6851f06920e220d7c8090eca1f4a0d6c8f31612249a0d2cf271e52067e488834b17d9065678280011e0d061e0f58be8806703fc019810482ff356c6ae80978cea025c5f7417d9bca05046f3416d9c0a381c0b5c16b0efe05b45fa416b82d62fa20bccdf3188637d20bace211c4605ce0ca81a317ce1e6c5f441719c26051c70a40d18d5e03445f5416f9ba2373c6d18c3b1b4902b60788dba8017002c6e58dbb01e6002c0bd81891b9602b46bc8d891b36002c0c480ab1b9602b46e68db11b66368c6d28d971b0e067c6ba40f39b1a30e46c740ad9b7635ac6168d6c8017069405681891b1605ec6be81871ad206046ac80f302e205cc0ba817902de002c86490c719d1002e0058cf682df05bc682417982fa343a0bac1791a3905ce0ba8d2c82e305c469e40f382fe352a056c18902f602ac0c081831b3e36846c68d8f1b1235e46bd8d6b1aca354c6a280f302ee05cc6928d271a4234540568d1281e734d469780f2834b06240bd80ab1b6a36dc6d18da5032e366c6c48d7b033f358c6ad8c251ab9065e6d28da31b1a30d46c7418b8316344409d8d12831705cc68a41899afe050c6c0417b8156061c6b340ab8312062c0bd817702e634dc69c8d311a4a349c6908d150156344a0c5c1831a8d06260c08d54830f061c0c1817f1a91061e0c08d56830734fc0018d408303353409e8d4e82ff05c40bd8d3a82e305d40b88d2a82eb05e40ba8d1a82f305f40bc8d0c82fb05f40bf90c7218a339a0bfc00b19e905f60b78d0282f705c40bb8d2882e305d40b88d1882eb05e40ba8d0a82f305e40bd90c5218633920bdc00b19e505e60b78d0082ef05c40b98d1682e305d40b88d0882eb05d40bb90c32182338a0bbc00b19e105d60b78cfe82e705c4683817302ea42fc85e8cde82eb002c676417382de33ea0b8c17102e6430485f8ce082e7002c677417199fa05be5ef8cf880172f6c675400980123254005415f8012324c005415980123244005414f8012323c005414d8012320c0054007801231ac0054005800a30540034147800a304c0034143800a30440034003800a303c00340018002303400141418002302c001413d80023024001413b8002301c001413997c22f74600413797be2f6c5ff413597ba2f845fe413397b62f7c5fd4131975e002a097cb5d001504b654e800a824f249400341139246001a088c921000d03f648f800681f7247400340f79236001a077c917000d03ae48a800681d3244c00340e78f1e001a072c78b000d03863c3800681bf1e1400340dd8f06001a06dc781000d036634b800681af1a4c00340d58d1e001a065c68b000d02ee32b80028173195400140b78ca2000a05ac64b000d02ce32480068163191c00340af8c86001a056c5f3000502ae2f88002813b001c2f780048133001c2f680048127001c2f58004811f001c2f38004810f001c2f28004810b000c2f180008107111c004407f86c2001203ec31d000101ee18d800080f30c640004077862e000203ac311000101ce187800080e30604002406f82f60012036c173000901ae0b8800480d304ec000406782720002032c1330001018e05d800480c302dc002405f816a001202bc0b30009015603f800080a301f4000404f80f20002023c0710009010e0368004808301ac002403780d2001201ac067000900ce031800480630184002402f806a0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc0888107062e094c5f6804304c60e3416d8e451c9e398c73f813b17ce0a5414b829b06563a14748828702ae37cc6fc81e103d2389c71a8e4b1cbe39ec7468ea717ea2d24176813903aa05f4701816d02e238b47208e571cd63a0c74b8eab1d823d9c840801d1e6a145c2928301029e0c7482b90b31dd62f8c14b8295053603ec7e78e8517ea41bc0d29035012e3b6c7fa8fff214a0abc7a88f7b1e8608fc66e8aa1042a1a6c33080bb016e19a405c909717e6409480b84f70dce0ccc7c98bef1f4a39c419683230b02141c3938bf11cea085c12b90ab1df23a241478ea31d5e3a6475e8eb71d3a3b5c7698eb31dce3b947f08ecf1dea3bcc7718f031e023bc40ca82091dfe3c940ff8f331e423d047988f4f1e7e3d847a68f771eba3e347b98f9f1f123ed47ce8fb11f963f747f78ffd2012405481090312086414c82f906b20ea41fc844909321360ad485490b12172082c85b90af214e0c4c84c9091210a41f4839906920b6413c81f902d203e404c8038ffb1fd63f647e28fb915062e9c18a834f142d0cc672f8e74861f3ab41478eae860300f45f380250056010c088825304c62fd45f6838d169200fc013803b17c60a5c180833104be067c5808029006e029c083830f176a2fc2187cbe306aa0c3a198c80f13422d7a187cbe317ce0a5414b86e70d422fc2176c29b061e2f8a16dc52917ed094e01d803f004e009401b80a70222041c0158be3052e00a401e8be7052a0a6c312833104a60a1c16d8beb057e2fc417888c105da202406d87670ffa2fcc5a683448663009c0128037014e04440838625005200f45f38bf5168a0cc4404877b069620043fe879711820afa198c03d17ce009c0158029007600fc0888025006e029c083833117ee2cfc27b8215167a2ccc5f1829517ea2d1401d803f004e009401b80a70222041c5f1829700060d444958bf086a30d5c1a886e686af2fd43918355027208f4481895f01fa2c021a8c027004a00dc0538111020e00ec5f186a117e10cc65fa8b450c4a2f8c14b8be7052a0a6c16d8beb057e0bc4460833106a10d56393872906150cbe5f4810717ce2f8c14a832f01b603945fa835517c62fc4543831886ab2fb412f838d0a72067c16e4317804a00ac021811117d20c5c0138025022200dc053810706aa2a1c5f84317862e2fda1aac027004a00dc0538111020e00ec18c8be286a70d4418b8bf686a32f8c14b82ed17e10d3e0cf890f04bd0d2e17f810a865b2fac3cb888c861327cc5f74305921e2d1413942ed97c624ac350895b0dce1c8c11e42d997e21a9c4e78a58857b2f9c40487950eb61f42153cbbf17e107c615e8bea8223029c01e8be700762f8c01b8043007e000c014802b004a009c09d81f1052a0c145f682d917d60cb41538c6f085a10c45f8838f14d21a843738bf701aa1c9c39481110a56145c1768b33167a2ee46028beb02b20afc10b82e906960af2176ca69012e2fac5f38295050e0bb415f821702ae0ba415e82d318060a3412b83090af20bac1568bf2868b0d145fb434b85a6300a153c027004a00dc05382d917d60cb4014803b17c600f45f38295007e0a9c14d434589ea321c27c42e797ee147c173431189ea2fda0a7d077029e41e2182c027005200ec5f1803d17ce0a540f880a7006e00945f1830506220c62182cbe317ce0cb4084830517d61e5c15986ad17e10a5644c88ad052a0d145f5431997e229a418c434598c60af2198c80901b61ff2196c2f30211094e1298bf683e3029c01d8037008200a4012802703e22f8c5f4832d06220cc418c41f197da2fa41a28c4703e214a45fb4345848a2fda1a1c92b14b10cd67e684111f9d0cce823904916362c7409c433194d22fc2197cbe902d207c42908bf6865b0bfc08442a391320a8a184cbf517ce0cb45f78669136e2e3411f830901f604e447889f2865b16042c38bf315421d9c09c830111e62b42195c2970cda0bb45f842db97c60a5c5f388990f2e038416d8bf0853f0a7c5fb43299f3e3ed2191d08d0b0a423a18ed00b029a403218dd09906250c2607280db06110c3e06a830e86332fc4350892b19ae296218bcbed0a520e3218ac9c317e10ad615a90a286270ad48504311952210d45f6430f97e20c3635086e684971e543be824a86172e8c5ce8c0486132bf45fa430181fa044c4ab42fb97ce1f6c3f587ce85db199c14942bf97d60afc62f826685d703a4075895685bf0ca416f42e7889e13d2171cbf505ba2bdc58b8ba318090b7e47e8bf281c32f9c3e780e10f9903960728be685bb2fd457c8cdd15f903ee06b80fb0271036e06d8be682232fb428f838e81cf04445f140e581ce03943e542ad8ece04e2153ca6917e1044615382ad05460a6a07dc0fb0222255a16dc6ad12561b9c4ad80d504790b665df8bf081f7035c07d424597d214a412242d79016203c60242d5a08e132c82442cd97ce1f743f687ce859742342c1908e858b2d3427a42bb931a32844c542b9843a158215bc959199a255a15ad09d02b2427a06ec92f139a239447140db81b603743e542b3997e2232158c9951666256a157d063167e419214dc29b17c50ab65f188990d3e1b92155c6a70dc90aa65f5823104cd0a9e5348bf085472fac456822505790a7e59b8b3f17e6115c27b429b8dca32ac3714299833e2fd214bca6917e10a565f588ad0491) (ReplayFast.packedGroup 6 0x1f4c5f3437f8f9a2f9a1b7cad117e50b0e1c98bec85830e245f641db85822faa0e6c2c317d5060e09e865e801300242e64045808a183c5f340f383b603cc6ec8dd11b9e07340798dd902de373c6e88ddb0e5636ec6df8da9030636340688d8e839b2f8c08a40f386de07346dd80f307020dbc1bf81831b5636440e580a902fe07040c58365037e347c60c8d2087030dbc5f18da51b520dfc0c140f39b4636a4079818286ff36340628d8e858f0bcc16340299f9a00a47e741c983922f9a1bec36706d204ca1bdcbe9033a058c0c343799cb2204472d427184e22fca1bbc45b02650dd600485b70b9906d65f4880903690dce51a8a3d18090d961b28d32839b07346e14037806e424a1b8c03721210dbe0e68dc482ff05fc6af40a9815235ba1b6c0a705fe09e21b5c7fd17d10d5647c89f280e30544038825a869f3f345108fce838f2fa43128b43038d0c1e775817b1dd10bde75e8e991d4107ce7bd89991ef907562958bed168e148c5fa41c38ce229cc0ccc23d06aa04e20cbc1f317d1062605385a704f105f65f58193059e0b0a0bdc17b060e22e45f4417b85ee2faa0bcc19303e105c62128a2117dd05b61c78bec82af12e45fa41558a620d3a081c13b0bf503b60aa815717cd034e0818c2b021102b62068409180502ae7bd83a51ef9002e0bc836b02e205b40c08e0302fa070c0cc800b015605ec0c48de11b9e378c6c68197015a363c6c68dd11b9e356c6ae80d30d8a2f8a056cd631af602b46c68dcf1ad603b2056cd891aea361c6ce8db1015a371a0ccc1991b2e07540b78dac838707540b781c31b6237240058de286d705d471641799c8639041b58e2f02f238c21b5c1811bfe07940fa81dd82ea38aa0c0c1dd06d607346e48181038636ca1b5cddf039a370c6dd8ddd1ba230f46e741cd830236bc6d68197030705dc6c9418182ee06646cc4177839a0dac1b6818103060d940bb436d82fe35821b5c0a91ae10d96697805b1a61001e77b80071df10d8e79a80051e6d0d865f88f4305b63d121afd00108723ffa0e9c1d317e6419459c906283a7418c10a9064806f00dc8478b89211900de5f9803682bf42ac0af90ac83a342cc00490b4838706646ce81d3015205ec6bc419983a206640bf81c2833302a46ba417f9ab605fc5f180951ab905d671081991c4205d45f587a11c4506665f38e2303322fda0d2cf29034a2fd41a68f26815335ac0548d6c83df373c6e887470e8204e20f5c08b010101ae5f481eb00d607ba1aec60b14d20ada1adca690c1624bc4ac435986820d9c18f43578c0a1f521aac8f112c10d4e5f98acd198a2b3a157c5a7055e0a8c04f8136855f058415740639f9a3f3c19a8a3f17dd017e031805f04ad0d465c48bf2869f0d2425a434b8f9e2f9a197c05307110cb60b987a117d50cae4dd8bf086471c9409c43178dd62f8a02ec16704f1016e02e805b17d10c565f9850908b2124a189c4c7099204da064c0c7019204ca180c9a3135a04e2176cbef11f229844db8b8505950b6e5fb893706d62fb2165c9eb17dd0ae62b784570ac10ace5648bf2855f0a2414042a384f209fc036829f851604da14bd047161a4122132c23907fa098e51d8a410271094e12b8c2104b508562858bf6838f1fec5f441c597ee13f463a84f6833f29e45428c0480bb01743158bec82230cfc20c83fc81cf167c15c40bb8e921d2c60240b9939e099201fc92f026900f684a85a9212d00965f58899004900765fb801d0b7e2f0c5f5403b8d4e04d201bd08d211e0b2c5c68bee805708f409c88e512bd00a65188a2b027100965f587970d3e22d4159401d804e009401b80a7022200f45f3803b17c6010c020803f005200ac00e829f054602e405d825304c502ee0138025005600a401d803f0082010c01b803d014e04445f3801d053e2f8c15180b917ea02ec5f6825f071a067c5a480e70ef60712073cbf5004e00940158029000600ec01f8041008600dc01e80a702222f9c00e829f17c60a8c08380e7017202ec5f6838d052e0bb409c8bf70a2e08742cf81c70cd22fbc1d485750ac2085418041c7804e00a40128037014e044400e813b005600ec01f8041008600f45f3829f17c60a8c05c823f0601071607282dc8177009c0148025006e029c088801d005600ec01f8041008600f45f3829f17c60a8c12980b9820e0cbc1a98be8816f08f44ad401d862e009c0128037014e0444083802b00762f8c14b803d005200fc5f38043052a094c5f6825f04c60e345fa8b49033e00743bd82dd01ca2c4459e8b3f17ee13dc10a8af706aa1b9c3508bf0803b00ac0888043004a0c5c129825f04c62fd45f6838d169200ec01f8027006e029c0838be3052e00a401e8be7052a000c00e8b33167a2cfc5fb84f7042a0bb409c8bf5033e2f8c14b80b717c60a5c14a83550dce1a845f840b796022c5405b87270e5230145dc8bf0816f2f8c14a86e70d422fc200ec111004a0c5c0138037014e041c0148bf7003a22d446082be803b010472c803d1c5e00a471080371b9e009c6c680251a5e05dc0c18181038a071c0e98d9b0076368c6d88be302fe35846bb81d11b2e36b46e48ddd03ba00fc69081bf1a66062c0e08d5f1ae607346c98da91b8a37640ed8e0103ca07d47158e3d014e35ac6b781cb1b22369c6e08dd503b237f40f181ed1c5238e472a8e670056))) (q (q (ReplayFast.packedGroup 6 0x5fa097c12f180901160e88045015112a67ac8f6e894f39644138e5a894b39641008e5a883f3f3420f8fce8943029c07f449f83ba057a131cfcd04c63f3a06bc30901ae0b2a24ec8eb07a908be116822f0265088e11082230265126e04d80bc87772fb41dd8cc70425126678982df1e2910ae7f9842b1fe9125e78988fb1e2912262628488892b1d6c1c6419982720664478836b9936257a162cbe910120f7c1b5832d0589124e1968be689233f147ec448f97d60be4246c1a104cd0aa617982a8877b2fb411e813912020ef2245c8f312b905c60b881368913130c60144878f2a1e6409a448597d6099c62781da88f717f408144798c0e1c9418b447797ee064c23acbf70a120712239cbef11f22e64165446988d22fda236c60b166e25620c1c683030511ae5f18a710c162f8c33988a5079111a60d0852906210d462c2835086db169c0b4836c88c302d405883c4815f2fcc1c3844b015e02ce059838288bf180c081445d88aa114c099416582ca0eca226cbe30cde1c8c11d444b96122c2c09c4097812e2f8a1bbc45906ed11261a3831e83fb0c9418f41f983f207f4123416382c60eca215c42b14e62fba1fccfd91fb60cd47e08fa31f590fde5fa84c50b260e721facbf50b4e059c1ee43f3a04e40f21f8d027207107b680d8ff703d90fbe7e88fe487db3ea47e143e99f523ef21f3cf811f2d0f967aa8f6a860f3d547b841f783ee0c1a1b1ceb31d910d867598ece84173a2474e41e79d123a8a09ec13d1ce9079671a8e508113022472541df9c6a392a0ecc1bf07f23f4a0dfc1bf07ee3efa0dfc1bf07ea3eaa0dfc1a507e63e620d2c00706c63e0a003c00706c23db2003c1a5037e07640038f1a834b06947ab41bf83be06fc1f88ee083bf075c1f78eca83af074c1f68eb483a7074c1f48e9e83a7074c1f38e8a83a704f41f28e7682eb00045f68909131a2524471413d818e079c73040c78112077c7264089829e05d471b4081827a031c044822f010105de0bb81e482ff05dc6df817f0416375a0a7c17703ae074c6e04037829e00da204c14f08110d961b28408888f410c82a4445a08a414a221d04320a511068109032887f4084818443d9fde07fa21acfc91fbd10b67e58fdc88533f247ee44279f3e3eda211cf771f1910867bc8f8c883b3de47c7441b83d23d820caced50329105e76b819488273aac76044119d023a52005c00b1cd907d60058e6a83cb36fc0eb417783ca05dc6ca41e59b2236aa0afd0a502bd077685290a881e703cc72a418b81e6394a005c0f30016395a0c0c18b1c7103ce20881dd03ea079407981811c0110460c58e3e881b062c71d415fa14e057a15ad09b056900de84580368813422401b4371a10e0dc21ffd08506e1053e830814e86cb417c0a7435fa0b60d92104d059041107fe7fe81fe83f73fec0fd431d9ff20c741af9004863b0c7480843f99f760fde7d383f59f2a0fce7bf83639ed20d860d28f5283d33c8c0f441e39e3e078a0f0cf1d03c10c1e78c81d8834b001c18383611e2e0694795436186c63ce2183c3611e8d0656773819483973b940e541c19dc607020fbcedf037d001e1f881f7000e3b741838eec800f001c77d43f19d8e0fbe75883ed9d360fa674383e79ce60f9672e81e79c92077e0ba8e3283af37540bf4175841605d40f381df1bee374c0eb417582ea3892105cdbd03a736446d340a99a4202a20e8cd1f0151057e0e981d102be42c20e8c1d12171074e10581d302be42ba0e9c1d1216d053e0a7907503a641aa0a7c14f20fd0d961b2907303a641a21b2c14f20f90826104907103a6419a104c14f20f507fe0ff835f201107fe18e901483f707ec1af900683f70c7480941ed83da0d7c80141ed863a403a0f4c1e903da069479941ed86c63d020f4c3611e9d078e0f181e9034a3cc20f4c3631e7d078e1b08f4c83c307840f181a51e5d078e1b18f3c83c30d847a541d983b207840d28f2c83c30d8c79d41d986c23d220cac19503b20c1c77a41d9800e3c0a0e5c20903960c1c77941cb800e3c020e0c1ff03820c1c77841c1800e3bfa0dfc1fb037e0c1c77741bf800e3bf20c5c18b03da03cc6fd81e2831705d4714417f82fe07a40f081d91bf105fe0ba8e268153072c054817f0382062c0df836487c711a45fa845d154e2fca0a0d06d03aa41ba09fc141033a058c09f43e1800224cc48488e286b300041ac4149828211540a4813e86af2f9c4068356860b0c145f640dd800203720d7c1af17cd09265f582d1049106b600281ac83d7033409e80a30756088c0f5423797c61b9c652823684ef09dc5f9424b9562092a15dc2bb17d902f60a180bc87bf20145f443dd896a2fd21edc80317d10f663ea8be687af0f645f743d58002238a1e9cacb17e50f4657c8bf4879f2c045fa43cd95f62fd21e5caf717e90f263728be2878f1b8c5f143c58dce2f8a1e1c9ed17dd0c7e000831e878327bc5f743bf8006193a1dec98d17d90eee4c38bec8773124c5f943b3828204fa1d8c3d717dd04ee09e808081c7038c5f14039827600e21d7ca5917e10e9624d8bf28747125c5f943a189322fca1cfc4b717e90e7625f8bf4873312f45fa439789762fd20e7c1cf17cd0e4e27e8bf6872313dc5fb438f89f62fda1c6c1410eb10e2e1c58bec871313fc5fb4387959e2fca1c2c7d117cd0e0e3e58be68703) (ReplayFast.packedGroup 6 0x13241d043e387c62fda258ce59105e396a1e8cbf5079633641e843dfa096413414b902507e10c168239049163a0c121edcf7b1efa02ac25841d587be0f6c02d81d5058113365f884cd026a24c41d7438187b2326c1c0454397e229841a145418efa09aa1eecbbf17e108461088bee80db0bcc13f806d04f108ee11d83c7018a0b840ed421187ba084200fc08d003d14fe17982788957026c255439997ea05a41cc434397e229fc1a1453d8136042213ec28902c209f229dcf7b06023df229cc2f30909093e5f482f10342093a226cbe309da325c22644e58e7a1d0c199447b9db60b8476c40f389ca03cc2338e4e81e703cc73344679cb2396c7238c5b1c890cae7c98f91075a0cac5f74305a08e0c1482443d38432119c124439f926211ea1c3cbf307a6330c1c3415597ea05542988349190a0e7a154c2a917d513fe7ea8fd7069e3ee41f444f1875a2fbc4db8bf089db2f8c3378723062d1106756829d1d5d10fe5f581f1186e0732209c4131d323a92159cbf3170e0aca06ac3c501aa0f220ffc1ff088107860ff843e838307040f044e581e639a2220c4ed08810b96276902e83d30b947e88fe883c7078c24b81e91ec5138e0f18f5e863b078c7ae42e5863a13c20fdcfed03f50b861708be705ca22b45f144af88fa120425740dd86fa04cc1bb84fe80cf2abc48280dc80cb019c032445f8f32117a229c92909c507f6229834703f9060e4e28182860b1364182435988b20e9c192835882cb119c0b244e189c22fba113c4e517ed05ce1138173110a099a0f2c40d03c914de1d384068a6b16fc5fb453381360412083c107186e0402297cbe70c160a1c59b84b717e60ddc0e2452d88ca119c099452b8c0e257a291cfeb03f5147616982c918050f365fa8b09120a0f3224ac7770929034606680cf0265031606280d117c5129647c846c83db07b421f413d852e2fd2063c0c7027a0cc42528e448a370d3c5f74109820a307408445179faa144e2788fe7063912ae010801905e60a8a11dcbe30476325c18b422b901a12aa00fc021003e006414f822a8a2337446e7811a8a1f0b541998bf48a1b07cc5f6450b9ef631dc7be43ef87de074201fc931007d01fe03f805f026d13d65f481a109e914162de8beb178a2fc208ac1150e822f8a0c8c2f3020904ae0c6819102650496244812502560c4a257c31300af095402b825a86ff2f9c305837e89372f8c6d284ae845708ac24d429f85120a7a280c5750ac112b628384ac85730ea42cf82b889ff0d041d381fc89fb2f8c45284f8851b0bcc1468595014e09fa224c465089113ee31181038f3217fc08144f997c629a430583c489af169c02e40c1819a028c09d40bf817e030409943058996135c5fa813716360c1227bc4ed205913d6294818687bb19bc09c439997ea14841ee419d97ea14841cc4165833a0592279c327026d0dbe1b78bf2812f2fd41e78cb50799025604a809686df0f4c658836e899f000c20c8136860b000c09c428194fe0c1213ec281185209f20decb4503790f5609a823f121624bc1ea406580ca04fa12cc2ff030d083e5f1860b04b1060e35a8182840f396472d8207041e04da25fc433097b029c1fd43238e460c8a257c14f099d0f5e2b884ae87632fbc1d88c7907ad10f60a3813888572fbc5c584be87872fbc25e83c284132efc5f541ed885610f20e8c1d1085607b2054c0a904110c76215831c881b050420641f7892e07da0f0c49703c1078e24b81e28837125c20d40f3828203ca003c141092e011400341d3828201140e941bf808a125c0a081be834b01140a08497034a3e5a044c045028202220ebc0450282075c764413d8282011409e40c782820114063414f828201140a7416f828201140b74411801610421b2c0a906c900de0548036881302a4204435f81520d7a220c1d1088110fe0e8843e83f710ac0fd41ff88563fc40ff44f183a24072276c1d1203d0b7e47d82df17dd09260b383b2839f2fac17982488083072402081ce89d70cb45f3819317ed13a60d481ab026513961c78c5707110d361878eba85330d3414c44e392121272270c3c319820f0226fcdd10e56373a0bbcbef1f4a0cd40bb427b8b4e05a413d44dd97d6068417881cc86ff22941bf44db97d60bcc06181da89ab01140a080c7066204f41bc8e46832f05a40cb44d39ede07d67a88f5883173e1c7a883e4830324a44968134801705040fa818b1c8a12640c0800a8317062c0054499894a38ba0e8cbf7202e0f8c80c41419be603b46fa40a982822fda022c0a9008a2f8c30681d0892f125c24c8bee88573fd47f9842b14ea2f8a0c0c18101e5117e35c861f08bd01261bc8e3080732fd41a4851f07b90076024801d007105560aa8bf489a3239447f83d4899f374408a8dce899b1ad435c8134898b328c1e244c18e4e1ca4602447988f22f8a25fcbef11f619cc16544bd994a0c2225dc90f160512e65f581a105f20afa25bcb3901ed08565f38b370eda0a1a07bc21517e502d64ad80f712b102c605a80b1078d0e465fb81930a120e42245c23d091604e20ccc23d033112d611e813911e625821b5c36b12c112c61cd8136895f16742b041af97ce20243b281af19360f62256c503180512365f582f1091912ae4048138840b413c82882d5206a40ea0bfce59040a396a0bbcfad1f823f520b7c17702de)) (q (ReplayFast.packedGroup 6 0x2fcc0a9831486f72fa4294805906f509e60b582788367016c31281b287332fd41a38465073112f61a384bc8a5729c42c8438b932e14aa08dce99023507de0fb904684bf2fdc22785210725081e7a885a082ff2fb41c58c7504bd04ee045813a826f396472d820717ce0de45f4817f026d16de2a58bf089b72fac168821709b516ce5f18a710c160f1a2d6c6690a91049e5f988f7024d15ee3b0803e86a7129c258813886732fcc3b38b0b06a502ae2c283390af602ac14e84fa86f70bfc1bd44a5901a0e12218ca7109490c062d284308137026c2d640e181c20c0209fc219027d16c6538860b056d09c65f98b370ec22aac138420384a6095c04a8548833b2fd40b4819c826f080c09b453d94c200fc1d7410d821a14f22d7cbc517e1114e557845283973adc0e54547863a151a1e2cbe30c0e1c941e245ad823a04da2d5cf8908210ef61de8bec8b432fb47b281f307cd0f0e1ed81430a75011608f80448423084447883c28b332fac1678223087d0b2e53882ca8b2f167c1148560825f2fc453283a7025d0ef611e83bc823f047c6e841fb9faa07ea2cac4e31ee5163e2c7853a877b187410943bb97da08f41de861d077502ee6e880bb1b9d16463378a1f13e915b62ba83a901cd0c06180895686733d6c7a883e4858f2fac0c98339186e16420afc2cf058d00f601e815e858f0344163456b82de077a2a3cf730a673e2424a450b9ea20f9227fcfc71fb10f9618385850ada07cc7b383e483a73a140e9830f09f5105e00a800d0a8d078e20b81e2832b06540f1441b882e106a0eec195083500f601e81dc8823142c208449f8a163eca24ac50b1f6103ce079856a83973b4c0e544739cca14ca0eac1b703a904860908bee846f08dc5f143df89fe2f9a06bc0d717dd03f607e8bf0874f031424f439987322fd20a0c14117e10c862398bee863f0c8418f43a58f2a1252032c06900c907f61d381fc82ef0e940bb41f787be41220ebc0a101fd046e0eb81f68123024405e409b8236026a1b0ceb706c1164e35386ab026916465f582cf044a0732198c33103cd0cae1af80a9065515b67c3856c8613374408e8dce824323c451d8308823f373c08f81208b1f051c1ed436386c607da2b7c1ef0add07c609581f08b1b0b9481f436386e20d8a260cb110981162e7b78584825304a409245899da2072a2c3ce630a6506360c681488b0b3e142b6458385fe06ea2bfc1df06610b6e16d8bf0839f2fac06181ce8afb0cc474743718662082a193cfcd1f9e107c193431b86e20c6a193ca41064d15ee7bd839b1ef9062e0c5856c800b00140f741c19d9a07022bcc0a700d904860908c028aef181c4ad40d791f22e1406b44ff90121d9c1c243a59f5e3f0427f83a51fa90e7e30a839e8ae72e5c5c98c048adf3d4400343e787ca0f9a26ac8f715a506fe3b08286808b01140df8fb9069e0fba1d9c14b076508de3028725046d0e8e1d18bf2899f2f9c404876507b1127e35682a8809339140248be8892f29941e4404981120122239c67308e511ee5f5821709b90cae01b83710655106620f81371f9a10647e7404986620124063418b9ece3d6c7b7818a84c73f347e7841f099e098a14ecead053a3aba1ffc14302710f7e5898b19180904be5f889af14fe0eba096c12d025d0e9619a8fa2865700f418d849e83b32fd481a903b07bd07461ff831a828329944d780fd8d422a0c1d740c7874a03f40634045865603f41d2847b03a2125c022814103b23f92213c3a501fa13521f3c32b07cd1046195842686530cac19441d381fa0e940e941bf86560e9407e847b037d022607e808883af03f41d281d682df03f40b74331874a0cc215ac3a50821002e1d2800b1d023a5a01ec03d05690c6e01e831a8adb0cac7cd456b874a39f2299c3a51cf1142e1958f9c88e729c4239409b813604020d2c2ef022e14ca0adc15b0765001e1d2832b01fa001c1f382f7034900c601883948733169c1cc436186c20702218c43100110bde7b2850b1ecd0a8675382f6853b0a8414e8136874b39bc10f8e70869b3a64752834c87470e9462283a28ad30474080456789ee40fa2b2c8a309f1158e5f582f301a2076a27dc36303ed020605283ab010110165f582f301a212121b7c6ab126a13ea093cbf316120dba089c403185e1012075c0eb0226025a077c0ef024e025a175c2eb012d04fe0a5813e893724ac16d846917d9053e07e814f093503f66c68d8f018903a607480fd012d14fe053853e8abf0c747b944df812a09520a8c15104ad053e0a7816f09be36ea2aec601126229a44af430997de2984184445f9262117a1d0cbf30b0214240a9854706ee0e8219ccbeb059e2fac1128178864f106451d833880df2fcc09b832700dd12f62d384bc897f0d242d384be8ab7029c26b455983823adc7664557874e04ca26bc3fb18f20ff221ec1770a25041e023810685972fbc33982ca8293059c0a441c188f607020fbc47b03ed072e23d81ca882f11ec20b419588f60652003c47b000d069623d81a485972fbc5c582ca845b08b426b4339887a04da18fc3a706720c7a2aacbeb05e2099a2a9c0a703210eb61d689bb17dd15465df8bf0871f2fdc2278509071d153e25b8509016a15363058be68a97335c1d7431997e22a1c18c454997c629c430583c88a8f054c1678223011609522a2cbf302a2) (ReplayFast.packedGroup 6 0x27c2198bf50692169c20384f108f6013c0a1801902aa2fa428f844f07ee09541fa833d0a1212dc2568119003e2f9c23f847d17e22fd45f18a690c160154240847d17ea064406880c503fa2fbc14f821708d60144257405597d60e3c10786ad113202541a1834b058608ac04180e111e20ec2028c2e10405013e2198bf1013e00645fa85a70692113c12a851f07ea069408b829105de0314080802d009e10cc0d28117013e0bbc080802d17e203145fa85a702aa2fa41a4844f04aa147c1fa840f00a213c402a813300ea066c5f78143089e142423e848317ce017c5c5846b024204341268bea80bf120423e805f042e0822028c40f17de2fc40628433013e00645fa8349089e095428f83f50b4e055c1fd89af0336142423e848108fe2f9c2248543017e04cc161846b00a201fa027c407017a013c04a80dd17de114c2848be7011a083c235854917d60b8410b84ae88a7089c22944738866101c1d5832e88cf124c262436d97e6113c1d1427b814e0db462e827a829f053c2c3847308ce077a26ac13908961352231c4fb026e0dc21d6c331061e156212acbf50a3e0952119cbe905f20eb202ec23300b90836106846286e70dcc115432f97da0df4197813288c7167410e8462842b229410a44cb83be0dc2004c437001106e602c81b887772fb453f83ba893f182c534895a892b2d14487898e88a33a641878ea1039505560aa8bf4856b2b0456282b6829305242c3847308ce15aa0b4c2b502d1109e5df8bf0883b3e2c24a44119f16127a206cf8b08210f5e7c4849e8713138c20e431d89c63dd2105c31d0839070675c81c081e703cc74841e781e63a4a005c0f30015031e06381e683e3031c10541e5818e3a3a0a7c14f03c905be0a7840c829305bc0f2412b825605220b0c16117ed06060f88bea810b02140c043418026109a0decab103790c5e4e18340848b09145f441139386044a168c2d117d5086610c838885fb0bf426542b385662fca047c45107ad021e043808e832b0c5c5f14169882614540ca415582d2055219ecbf5089e0cf21c0c38117cd06f63be81bc899312dc284854d056d131602c8582821b030c179810c849b2f9c1158797112a06bc09c8609049a122e1a580ed096e0ee21ddcbed12560eea06acbe30c160352048c28b081e024215cc505057111d606286ad04cd118e2ba850508c6158212ccbe900b214c412c443b966e122a201c4630b72100a122c059048905861bb847482af2fd40b084c902ad052611781490265100e1128402862f131418b4339966e0ce2205c5bf0079100e1d48500875b2fa402c84f486eb0bcc28f843b0b460dd2181c41d1ea20c7202ec59d00b900261818008821f043c026810a82270eb44db840b02250d061d689b70806103c5f742c197da0d041b382c08a7f2fa472283790ad114561a6858887c30f841a541f1859e07c2263cbf50a8202e225fcbf1177d0126024820a8817102c5f7407d868201f408943958b5214fa083c10707290cf65fa833d098e0952210c9c309e212fa20ec41d08420bdc7b940118866029c1a0801083bf053c0ef44b5847a15dc25a425997d205a412c438b8716265c30385148ad3393c2c34497892e2f8a186cbe306460c32174c2e905ea300a1c7c7970f4e0e3c5f342d1842e0b440ed44b197da3d940f9858a830f2fc406289af0a8504a6258812880f72fa45f6843300b20b040c3807a8a03166c28041ad8cd200fa077cbf5120a03bc07581ac86872fc453483428a7b2fa41bd84688a432f9c305838289270dec06842018402209c5f3418780d2061a020c153008101ee03d802f02650dfe59b876d06fd012e0258568800b14442538005026d056e5f88bbe828b05140ad438982960922188c38909260c4228accc312b5136e5fa851509860952163cbeb0b720b1a259d035096640da267cbe308d622943398cab0b6508565f3860b042908d65f48619101a08d2234cbf706fa11a21ffcbf706fa0c42094c4a707fe04da014c029000604a2159cb370565132e21b8374893b374404d8dce8303060424e42b385662fca1eecbf71386132c5f183dd039d132e53486ab0685024604f8090839f2fac26d8c57039d117627281f687a316a42cd83d0884f11741d9419797d214840cb43f597ea0d241fa4049829e0122063c427018e2f9a23dc349072d03fe02d862505e603fa140c28117d9114e5f58bbf17e1026e395809a84232fbc538821082bf085c0af43d7843a0f5a1fec5c117d502ae0558bec877b14f45f8408f811e0ef20b6c16d17d90e1644c8384873b133c5f342cb85962fba09fc45b027d0e6e4de8452825304a47e643978b4e0ff201ac2c3006a0b021c4cbf7062231441c44049809215fa19bc2e11132076a18acbf30b022fcc192831484ef132c13b425597ea0e74625839682db0e6c19b816c8117022c10d8254870b0b8423d417192a208f44a680d482533f3c20f8170824b08ac1c24123824a04a4091831284ef03b413b45c185e608bc13345bd977e2fc2114c4330201066e1c48227002f16bc5f54011802e0044114859f07f503de59d80f682c7085c0cd814b02c516ee0c987a717d515fe7228be917ce38bc1bc857e899f229426745a188be092c09a4401887229fc20045919fae144a1f0c0d504550ace3b682b2817308fc09a80b907c10f564e183d4862b)))) (q (q (ReplayFast.packedGroup 6 0x2fdc09885af0b7e2faa098c13117ee0a9c0e3cbe917da40d47a88f65061e368c0b78e8501e601841a68e451c5e077c7468be706f20cc40e5855f1f4a07cc005841b08460ca48128bf317de2fac7628559034a3d647d681b71f72063c0c88335003e3f040f081fb0ace111c0e3902903d20fa408b8206838f08140e3803d0386415c1af41b797d6085c5f68bf5168a2f8c5f3860b121e0bcc19b8bf1125629a41b78a7f05020aec16c84c704d6252417d4131884e2fdc5f585bf1f4a39146d18e2f03be3a140308e8d17d22f9c1bc8331061e3b142ac81a51f5a2fac10b8bf317ee113c0b780f3069a072c5f681f31eca3d44005841b08460ca45f78581051204c40bd82bf014a169c01884e9064a07f427383b906da090425180a7050904c67a88f59034a2fac5f982d51eca157c5f1902503ca2fa45f68b4517d6085c5d3890f05e60afc27581ab035208345f8892b14d229fc5dc82bb014e0b642d38993176a0dbc11f82790976090c0db813105ad07967dc818f03220cd400f8fc103c207ec101905703a200f40e1835f209e07948148fe10a2d03de2758bed168a2fcc2278be70c162e9c5f8892b14d20dbc53f828105b21fc43ee82cd047e0f6407b827709750a267d281a51f5a069c5f590571fc20a22148cbf305aa40945f78523066a100c147c42d0a2e07b41184289a06e2fcc16a902517de0cd4201826484ff0cd4132406182de0182107c52303fe083c2c6827b83a2413c117c22f081509867b28f510abe069413a424d885a3eb41304029888e09340e89047209200f426c8029038509d67ac818f0322094a12ec25d029d09b67d28bef0a2e16447e68fcf083e0fa42128463040d00a6014825a84cb10b4130c4ff04a5097624c8568849b111c1264231a052083c0f2820503a208c201bc037088e080c16a903484b7145c1af9029040909567b28bed03e6108a129c1ed0a46110c2b3824d83a2413c118c03d045f0d7c0e1421b93c627941b541e99faa07a210cc3f12099083e172844484130b94820420389ee11120f2c4f7208107667e38fda83ab3f1421a400b8016104a0e8d08106c9071e8408408838742040e84005829200120a8c52502a106e600783408063086c01840c78372031a0dec1bd17e906ee22a82188373053c0f241a59ea206920d9ca69096902ce5f386090165043622e873f021902665f18607013105de5f789b7064105c628185190725028e05181b8815340d45fa8fb902ee0fa42899029207608141af8037007a0c6c054904b03b2411c824817107dd069e7a88bed1eca07cc2a341a59eb212c20cdc2ff04f50656053840083233ee41fc80511f89063e7dc843508523f1419a8fa3027501461eb8051082105fe6e887471b9d05c658e84d904c505866e88dcf06121d1c19340df9eca2fb42ca8160813b2fb410983cf0796037c0b840998e8e0652011ceaf051e3ab2010c023004201fa00dc099013a14ea00cc019003601fa0b0c1f30a650216042813482bf3d4428583070821055e5df8bf082ab2ccc1a540e39d32038a0a8c5b506010536537899312b5050e25b81c482773d6402940058afa00140f240e38afa038a099c14700fd048e288807e80a70c740294121896e127a08ccec5097d01b6118806c822f3a641878362821f06ac5f58bbe821b1394287874503ed041e269841c81c73a84187855881c33a141d6406f8a8a01ba009cbf70026003c0c7816081932f8c08a866d078d030e25b825e816f035405b40bf803e2fba058c3ab0aad02965f5825d18ae076a046c5a505f9020e19681a717ce16ec5f44081a08e2ca4824407f87b6143203ac5ab00a21032030c14f0a7e38c202fc3490b4e10cc2ad405585120542029c533083a014617b8f6e80832f9c16780408087014c0dd4039977e2fc2019c19302bd00c605283ab027500765f18139045618140588747077d00265fa83490a3e113c12a80090626010c019801d086601340538106803b2fd42278349001200745f183190a3e00cc12a8313006a10ca00ecbf10066010c5fa8349089e095400483130006147c2d3803902d605545f483f709b600745f78a61136e10cc1138035006206cc28484b70a0e11f4240831912562efc0618be717822ee418882e700a205ec17a827504c209b417482a503aa071c162812304ca094c0a680e3101615cc0e183c080a3030c168401d8066010c5fa8349089e095400483130a3e0fd41ac8081019213a400e80dc8067010c5fa844f0692002428f825506260fd41b3837d014a00ca027cbf10d4229a42a5404794d203f2019c0330866013417980d10216043c0238be3063205fa019c43305e60344019404397d62efc5f84031808600c2004cbf100122fac5df400980122efc5f8401f84620ae2004c009039e2f8a004c1cf042e2fc400486a1013e00645fa8349089e095428f83f5067a169c0ab801f013e2fc42198bf506920c5c2d3851f05fa0bcc004844f07ee0fd426d82db06ce034453480fd178211ec0ed84150a39007e113850908fa12045f38319003e0d641238472803f2fbc267829f00a2096a004c09f17ea169c28f844f07ea10cc004836706d2007c17980d1045e0644030827e803f2fc45f58bbe80132fd42d3851f003e0dd400485af17d5007e5fa851f0692113c1fb804f003e1054256819a803f2fd428f844f0336) (q (ReplayFast.packedGroup 6 0x24c0f740199d0a0f9c010801900fe0a740b041078a66041c0108019053a1562021c0d100850226722808917d1017617980a700ba03440218596825f3a1408b821707ce04ba024ce851b462f8c2c280ab003601240f7851102650586288800682b7135c19d82a282af07d403a41538612001a01ed03517ea3ee4812803d17e504be13e812e808316f4020414d861e072a097c4ab00fd02265f38e2f06f2132a040c08901020fb201ec1911f5a3f0401e404180822fda02bc669030501065f582170b7e01041678193087d01060208be300ae2fb40a68be681bf06a40dd405780ae2fda01ec1ed0a46159c223825303a2411c824803d09b22c740e1826304b501c62238070815b01cc1a7828e80e73ee40c783e903da1644118407187ce02a202bcbeb0b7e015c5f582cf0326085c21f405797da015c18c8be280af2fac2df8fe100ae3e8c7228da31c5e077c7628be917ce0de4742811700c23a341d68f5b0a163eb40b780f3069a162406f8071206a2fc48128bf302d209541948beb00822fb45f18f51040e24ac82b83ed03b2148c03985670ae2115c07383b5076e13a4097818f01520784223407197d601c41678193042e16fc21f408da06e0992038c07117c60c645f6407180ae3e8c7228da31c5e077c7628be917ce0de4742811700c23a341d68f5b0a163eb45f582f320ae05bc079834d0b12037c5f8816904aa0ca4020820707da0764053822d1fc201cc2828bf30ae2029c2d38beb042e113c0738597076a043c03840738a463d4406f9025014a0d3c7dc818f00e60232052c523204a10b428b808d83c200da039cdbb1b462f8c2c8851707d2081c0b0811a80df08e4108405797ee2fac2df8be317da010402b814d17d62f9c1678193042e10fa013cbf317d62f9c01383150301015e5f585bf17d60bcc5f9801f042e368c0b78e8501e601841a68ec50b123d947a8855f02d209545f681f30b5601bc0208e8d1c8a2fa40be8be71c5e0de40ef9057075a069408b82071f5e3f8402b8187036d01c65f582f3042e01c2037cbeb17c62fb4020806f029a2f9c1678193042e16fc21f406f97da2fc40208da302de3a140798061069a3b142c48f651ea2157c0b4825503e616ac5f18beb1d1a39145f483191b7601bc2df8beb17da0bcc10b80a70b4e07ac7f08bf305aa409449589b71eca3d442af8a7108063b140be8be706f20eb482b81a500e603140c383af04ea10e426b8347096613a40dc80d080e72fac1798217014e169c0f58bf3089e0afc05284e905920b4c0fe834700e6139c27783a3011a130c24480ad085e14da037cbf3089e16040ef80891c5e1444184850900dd053647c8b370b6104c60bd8336808301045df8bf08103045c1f34071887e0afc06883d302ce0904142404197ee2fac10b82f3008216fc0be404197d60bcc10b830f17da2fc44958be314d201c48118fa51b4605bc74280f300c20d347628589034e3d440b48255065201045f78e8d1c8a2fa45f38e2f06f2182c15881df075a06947d68e99022e081c1f681d91fc2148c82b813d05c2228c45580a5018a16dc53f819f1f72063c040833507d209b40f0820307de40a41f9820920a2412c0988505065504f65f18be706de182c59b892b14d20a1c3b3826f0d4e02da098c131052e080c13d413197ea40dc201844720760744828822e80e32fdc5f58071059e064c10b85bf087d01c65f18be70c16010459b8be917da2fc453482b5050e0b845f58bef042e0bcc05280cf00e203341bb85050ad901c65f68be700822cdc5f18bf11256127c5348beb17d2085c30582b5050e0b8417980a5018a16dc4b28fe11d320c3c1ae8ab920ae22ac4518abf029a0ac47d28e851b4601847468ec51c8a38bc0ef8379075a06947d6813102de03cc1a68589034e05a412a832902a62d141858071206a04f458141539f4a368c0b78e8501e601841a68ec50b12069c7468e451c5e077c5f48be706f20eb40d28fad00822fac74c830f20ae04c40b48255065240dc7f08070827b05ac0c4413185aa04f2038c3711f4a2fbc27d820707da076419a842d0a2e083a020c15717ee2fac2df804116ea2fbc5f58071004e07945f8407197d6010410f8bef17e603dc00f807081ef2fac167817880e3368c0b78e8501e601841a68ec50b123d947a8855f1f4a05a412a832917d6010410f8bef17da3a347228be917c62f9c717837903be0eb40d28fad17e23f8418c892b1b76415c02b8a7f038e0bcc14482bf066e05cc5a2890f01ee0aec0da899103de046c1038fa502de3a140798061069a3b142c481a71d1a391471781df17d22f9c1bc83ad034a3eb41f681d902d20954194829117d5015e7ac90251f72063c0c883351f8207b42918517006d01060208bc117e101060ad8bf717d604c45f98bef004e2fc400f81e4804f2fcc2c08be70a12054c18a8193059e105c02081c9004e0ddc1d08223077201c402b84f283cb2f8c5348bed12563e946d1816f1d0a03cc030834d1d8a16240d3816904aa0ca45f580c5204a2fbc7468e4517d20de482b8fe10b6e29fc0678fb9066a075424881e10a4600dc28b8fc11f5a06941d681df1c5e0c540c98598806f40945f99029041208141af81c3006e102a098cbf7026216bc0f2413197ee2fbc098831517e60a9c0c041e58b7e2faa0c0c58117d6085c20b81808263) (ReplayFast.packedGroup 6 0x29c21981eb1d8a04cc27481690b1238bc15f843f08ea077c06780d105c20eb41bb814b076605141c48f5114d2182c27c8f5901aa0f2482b8025063a01d404a825705160a7c13483050676044c26b8e9901020d0c024815f1ece09fc00c8fae804f00e40134025809a0474114401197d62efc5f8400797c600a45f8816100822fdc008800717d200941128bf30ae2113c28f808f01be02a41db83fe8053001c0088bf70052010201dc0450a1500a65f98029043a023c1da8571089e0172003cbf717e6004422782d517d205841bc8fa317de40940208e851b460184746816f01e60d340058e4517c63a64228830f1d42078c0038bf11fc200a482b84771ea238bc044820b03be0d84194813b1eb200ec22f83191ece01b47b7834f0aa23b145b680ab00ae3eb411f808c80772fa40208bf302c200440148bf7000e3d441878e851b4601847468e991d42113c23b808906c205bc079834d08a23e8c09d800b03c6082c1948e451c5e415c10b8fe106f236ec0298bef069e3d441878e851b4601847468ea106c23d645f1905717e226dc7f08be906f23e8c5f980411c8a002401c8aaf15623b1427d850b1f5a13fc05283ed010a3d9c2a1836f0075001e6d1816f1d0a03cc030834d00163a3422881e31d323a841878bf300222fa40b083791f462fbc5fb80411c8a2f8c7f08029000e05cc717808903be0d841c483291ea20c6409d8f591ece415c7b7806d069e154476280ab1f5a13fc05285a7025e0fb2003c04117e62fdc0048da31c8a3a140208bf71f462fa40b0837900220184746816f01e60d34228830f1fc22fcc01482171b76002c0f18f5104160ca4227905708ee38bc74c80891d420d840298ba717de0d3c7a8830f1d0a368c0308e8d1d323a841b08f5902de03cc1a684511f4604ec00581e304160ca4179821717c62fc45328fe117d20de40208e450072169c21980a71d8a09e427d850b1f5a13fc05283ed000e02146e88dcf02fe3d9c3a48115168a29fc0c3892b09762ee45da80ff092a066458b812c80db3d647b38f6f063a3e8c09d8bf305aa2fbc8128fb90072169c76280ab1f5a06447e0812f0a4602b2029cf511eb20c7409d8e9917e60b548128fb90072169c2bc8ec509f6142c7d681911f82148c052807302a61062014cbf1177e2faa008cbef17c62fd400889b10052014c5578ab117e229945418b6d00ae1332029cbe917c60584014802517ea00445f789b117e6085c03680c500a615c45f8814114ca2a0c5b28b7500ae24bc1de84870efa0e341d280ed00de08dc23c82e109bd014e7d18e851b460184746816f01e60d34228800b03c60c3c74c8ea100da04642ac838906522f8c0628be902c200a4012821717de00441a7903517ea2fdc8128bf317e23f845329057089a02047ad818700a6062c7d6826506660c1423c828b013e12ac078809507d602f2040c30f1d3201047428da309f6059c044406d97d22f8c0b08029004a085c5f7801113622fd40408bf102822a0c3508b6516ea24bc02b83bd090e0e94036806e8103368c0b78e8501e601841a6800b1d1a11440f18e991d422fa45f181610052009410b830f17ea00445f7834f206a3e8c5fb902514e200e476280f70ab202241c4832909f62fc47f083191eb61a8482b818b00a611347d68265066608dc0368083052901b65f18237026208d2022c5850246046a014c16117d22fcc5fb8011005202045f8905705e60c3c7d18da302de3a140798061069a00e4762858902d23a341bc8e45058e38bc0ef83ad07120ca411284570ae236ec5f7834f206a40940208e99022e3d6c029842d1ea2142c7d684ff03c23f842918567088e043c0c38f67010a0fb428b9029014e0a3405481510b3e40ec102806d038a12ac19585070a0601fc0228218821f00e45fb802917e602045f882250ae202a4154408197d62efc5f840299f463d445f4816106f22fd40408dbb20ae2fbc00889b1069e40d45f18bf100723b147f0802906de150c083c6a7047d02167428da317c60f9c00c801b028e11042b740499eb20122040cf511b762fbc00889b1069e40d45fa8be902c20de47d18be317e2415c01c8ec51fc200a42a186a713622fd40de836f121e0212014cda302de3a140798061069a16247b3855f0016106c105832900823a347228e99061e3a842ac81071eb200a40248fac8053409421684ff03c22fcc6d18be30a4609942b3904720922c6c26c8b1d078607bc040802881cf2f8c35385ac80933d9c7b78048812703ac4ab4071828e006c0f7403d8126163a008c16102f22fcc5fb8bef00723f845f1801120ae3e8c6d1816f1d0a03cc030834d1d8a16240b48e8d1d323a84187855907120ca410b8fb9206a409409980a7011213ec7ad831d00a607540f68f510a160c640c8803d1ece148c2cf806d0ace12ac03f807081532fcc22b810f0352165a008d0571f46368c0b78e8501e601841a68ec50b1205a47468e991d420c3c2ac83890652085c7dc903517d20de45f78bf7204a2fcc0208e451b760a3409982f31c5e022427d8f5b063a014c0ea8fe103da3d442858191007a148c2b884570022039c0a88567076e111c27480a9038a001c2838503023d05e65f58bbf17e1055616b8155180905ce227847682cf004c23b8459006505865f38bf702662efc5f8413397d6085c179817c8127))) (q (q (ReplayFast.packedGroup 6 0x2fc40bb8a6908ea0734170802d17d22f8c5f58bf300da0962016cbed1256020c5f6892b17d62fa417881cd17c611d42aa85a714d22fdc1278197005a07e40d88165016206542db408397ce182c3b68b37016e0e0c100819717ed01b60d181850109007e00f8bf1177d007e282806d17c62fac5b28b6f01062fdc0998be7114a182c3b2809d013e2f9c5f18bf117d60e9c235801f17dd020e5b98b6517d614140368be317ee028c5f380a517e22ed45dc80a9018a0e9c246808317d2007c04940a988d602fa049cbe3010a29a45f38bef0596024c33988f1101e202c1b984e0814b01b45f180a317ce22945fb8b6f0a0a2fcc159808d166e1db44798be9091a03145f88a6909fa0354059813881472fdc163409f810606841ce8be8813b2f9c5f98387166e0392049cbe317ce182c4528457085615c4014408f8342030a046c21517cd022e5f18667055502161bf8be680233d447ac8f6f1d0a368c0088be280db01b45df8bf080db01b45fb82c681032f9c59b8be30c160f84479809280ff2f9c59b8be30c16039c2bd828680e72f8c5348be70d4203541e28bf508962cdc30582eb00e101b6282806c80e301cc5f3406d97e22efc5f1800717ce01b45f8806f17ee15b4238846f17d607ac274807080e70c343b3828680e32fac06882a880df2fbc138804280db2fdc037806d0ae2001c5f8807317c62fc453484570a0a2f9c59b860b03420be424d807100c611d4218895b016a2b1423080d517de148409c820101b609145f685b7075225b44b283d10ac101ce5df8bea80df2fdc22b850500da001c5f38b3717c6182c5f8806f14d2126c0d0846d00c62b14143407194d2126c4ac406d8ae214140378bf708ae01b40d581a90b2d01b60038be917e201b2037cbf1177e2faa036c50517c62f9c59b860b00c60a1c3b0804305722fda031c2e1113210fa021cbef05da06b4218403986462c5c01c403b97d6034425c403989820c8a003c00703362f8c01d831900722fac5df8bf08073001c01c85bd042e00f60c282cf05f2005c0e64039842e2fcc5fa8bf1176a2ee45f1800700762f9c5fb81a105f200f42de8017057e03144958a690b6e29e402480cd019e0ddc0c38fb920ae07cc01c8f651ea2368c0b78e85002a03cc1a6841b08463b142c4855f0b56182c1588dbb1fc240d481281cd05c20b4c0218be317ce182c5f8849717e62fd45da8bb9007624ac53485b714f201240038bf7002e05c482b81f31eca3d446d1816f1d0a0054079834d0836108c2de8ec50b12157c2d582b11b763f8481a9025043627944b6896512de0adc26483930a4e01b4130806f00ad010e7d181a703aa018c00b800700862fca031c26104a6015c2488063017501be08f8159017501b65b78b6b013900f601d81f300723d947a88da302de3a1400a80f3069a106c2118fa506522fbc0038bf517e22f9c5fb81a105f22f8c534892b1fc240d48128bf3002e2efc5da8bb919ae0afc82b8ec5018a16242db8343034e29e47dc81d500920cd42488253044a0ae201cc00717e600f40c285bd002e004c01c403d800e2f8c01d8bf317ce2fdc0d082f917e2005c02e82210a522fc4534892b002e017466b847508b60ebc1c989710241006e7b38f5100463d647b78dbb1d0a368c055801b0a2207c200dce851b46053c7468ea11ea22fb45f180530b0a07c400d803c80bb2efc5f581a10071015e7428e2f018e0c3c2ac40219d0a16142858021026e045a02ac5850a16008400d812903a5005e29a801680a73d9c0e084a9015500c65fb8529034200c2026c0c5066d01265f1810d0aca07da021c57102c6165a011ce851b7605247468ea10046156201dc03b177e2fc201dcbeb000e00ec0d08bf680772fdc5f9800717da04fc01c8bc117e100e65fb852917d612e41a2836701a100ce0e983e680330be406680a2802b03cc0054007800e00542d78bea80230f942c2801100e2074a00acbf70b7e001a008cf511eb23dbc01d400d85e60d640218026800f01045f98bf7000e004400c8bf101be00340d58026801b113c28f83ff001a00540668bbf07f900c61be8344804f07ac06e401980222fcc5fb82170062116422d803900320b842b1401997e22f8c5fb8007004e006435084f90e560244008821717e6001c2c08be317ee009c5f48e851b4601847468bf1061e3914018845908b600cc024860b14d2006414d809500aa1a845dc8bf5176a13e4086816f01e60d341bc8331029a002c0f1838906323d9c2ca815700723b1482b84571fc240d4812807f1ea23d647b7858500a209fc7d7808107cd01261bc833106c23a641b840339b46077c0198e2e80632fdc0038027007201245f9800700220b840208be317ee0d64018804d02960342026cbf30b02085c04584e9087d00c614a81a90061012600c8be306323d9c7428da300c23a345f4804117ee001c008802706f22fcc5f880391d8a39145fa84771c5e077c1d6860b206a05bc079834d0b1205a4181859502ae3d447ac8f6f042e1604534829b012a01543508bb9176a13e4086872b20ae3f84812801f012201fc2c2805104fe3ebc08b83e680630a540d5803101b9011635581068053122c1c0401980220bcc6dd8be917c601045fb8007004e0de410b8fe117e240d45fa8bf30b0240947428da300c23a340b780f3069a39141ac801f0072) (ReplayFast.packedGroup 6 0x3d447628da302de3a140798e2f069a16240098f670abe2fb44e18a69166e182c24f80fd005a36ec0d481ab065a06841ef8e4503de015c7ac8027001500be5f582f3003e00a45fa8ba70002001c55090351ea23b146d18e85000a38bc0a7801317da2f8c5f88a691d1a2f9c5f48e4704660dec0d0852909720e140ef816b02ba00ec03680cd01aa0f341a980e11eb200bc24d807700f500be5f683671fc201642948f511b4605bc74280f3069a16247b3855f13862f8c5348007166e127c07e83af02da36ec02e8439093a415c005402997d60bcc5f18001000e00145f88029003a004c05381eb17da0d24219851f045a0cbc1be8465063e00d4157402d97c629a45f38b370c16018c23a828701aa1184156402980522fa2015cb3711da0d6a014cbeb0342004c5f68259002e2fac0d08001000e00145f38b3717c6182c25c8063019a033c143852d01da0594234401d938629a45f38b370c162fbc02180d7001e1d843ca8a1b0249004e5fb8bf113862f8c0028be70002001c5f58343002e031425c8be9027a0bcc19b400f97de2e141aa400b9ede3d446d1816f1d0a00540ee80f3069a1624105807500aa01448118007052e002c811800715420a5c7a88da317c63e8c7d2827f13622e1447c852b024e0ce47d7853b06a600ca005cfad04ca09fc28d400597d62fdc0c982cf002e10fa000cbe317e200144e1800117da002c00983dd17ee005c1a18be314d22f9c452860b01162fac06286a1091a2fa4179828104ce016c19680d30192003a009cbe317e200045f6800513860d0c5fa8be317e229a40058be7114a182c045800117da24ac1588bb5000a29fc4e1802d17d6031435086ab05e6005c5dc847503b62fdc196844f03422fa4007866d019208ec39f873d01b2032c1418155142e05642a98299086e10bc26d851c801f2f9c45281af17da29fc495823d07760aec650890704a204d43af8356801700145f8800117da270c5f18343002e020a000c01f17e200144e18be314d200b45f5800b001e004c5f388a50c162fdc23580d501162fbc01e8ba7049600fc00b8bb900022f8c5f38bf7114a29a406a860b01160f2400b824b007e02344e1844f0a3e00bc1d7843905e600743cc8103035e0e7c02d81390a9e089c1c98367035213a406881d6803b2f9c1258ba7138608fc09a83d500ce0b7c115802916f2212414383d9096e0cb41c94001803a0bcc1d7843900021e64081839f035e016c09c854f00620f8c0e281a906b200e2000c9c317c629a45f388a50c16022c125803f011a0f245d38beb01aa005c1d78439047e04d41ea800100ce0b7c1158045019a033c27483770a5e00a4015404597d60bcc5f18be7114a035413384eb09d206bc05081390132041201ec09f005900e606884a0806303a4075855c803b2f8c53488a50c16022c5da845f047e0072014cbe706a221840148287065a050a017c04717c5004e0168012803b2e9c5f184fd010a019c4858039012d003e0058bf1000a270c5f18beb0d42003c5fb8017003a027c016402b90922de2007c0130059002e0168beb17d22fdc1bd8017091e0334018400597c62fc45348beb001e2fb4495804505e6029c66b8bb5005e00145a2800b17ee005c099400b97ce2294305836f0496022c15880b9047e04d41cd890917de021c0158bed168a24ac484808717c629a45f388a50c16022c1b780c514a205d4139800b052500ae27e80d5052600ac0ba8949028e1dec21c8a790426016c080811d0e92026c12382e3067e0e5a005c05b0192034a002c02f003e2fc482b8bf717722ed400b8beb008a0bcc6dd800f17da24ac0f98f651f722f8c534802d1d8a3d446d1816f17d2391c0d084dd04ba3f8423a82e103ce16dc0058a7903ba108c01e8be71c5e182c23580d50092077c5f78fa5000a0cd419482a1085216240d3849100c240d4129820f204a10f41c5843b034a129c071406197c62f9c3058be90342065c04780b70eca08041c1403d807a2faa017c00f17da07cc7b28ec51ea2368c0b7802d008a007c00b8bf1013a01840f3800b03ba108c6dd8be317ea00bc5f38e2f1c8a077c00282a10b12157c2d58be9011a40941bc82d5206e415c7f080e304c100be5fb844f17d60bcc4958a6901060e44242818d0b6e00bc06680d1087201e404a409d97ee2fd422785a717d606841cc848d033a097c06884810491025625e812a808b003c5f68be30631003e5f18bf114d200b45f5809d17ce2294305809f0146005c66b8bf70032007423583c917de00340f58863001e06a4297401d97c629a45f388a50c16022c125803f014e10cc17980c50d56011423a84a1021204d4275805b0192000426881af09d2007404a867301820eac5f7401997ee2fa41bd80190061028e053843317c629a45f388a50c16022c5f586a1099e13f45f786ff0e562fdc1ac80a30b4224bc02740a385e62fa41bd805901a2042a04fc00917ed027601680128127119c5f4401397d6005c23b801317ee1164202408597c629a4452860b0116168201bc52303fe083c14b8036805b005c5f18bf3005a02345fb813281072fac062853880db0be423a402d802e2fac5f48bf117e600b45fa8aa1170e0bc45f1806d08ea073417082cf17c629a45f98be70eda2cdc27e80d5015d00b60168beb0b7e2fda016cbeb17d20bc45f18bf300da)) (q (ReplayFast.packedGroup 5 0xbcc0078f670abe2f9c00f800317ea415c0038297206a3f840048dbb06f2002c00a81dd04163a345f1801b070a018c72281a903be0034070902302ae004413a401b80322fac179800f014e000c7f084330012002c7dc83351ea23b146d1816f00023a1407980051c5e0d342c48f670abe00540ee820b000e2f9c59b8be30c160a1c3b38bf114d2035429d85ab085213e401283c9003e2fd482b8aa1206a00ac5f58e9902b6008c00d85a91eb206440408037090e19a421e401d97da010409e81a100c5004e5508be7166e182c5f782ed00862e143378012801f2fc40008007000a2f9c59b8be3027a01340074003800a00640058be30002001c5f88beb0005003e534892b093e25c42db4003886629a45f38b370c160bcc053805f0b4e10841768043001e044415e80fb00060aba004cbe3005a3d447628da302de000474280f3000a38bc0a7834d0b12007c5f183191ece157c7f08bf117ce00641bc800b000e00540ee820b1d1a2fac179800900be2fd481a829720ae00840008007000a2fc400580190012017c5fa8aa117c60c642198be717d601642948385058201cc00e803a804339140ef80e11eb2055c7b7802900c60cdc0d481ab01e2009c0489023004209d2016c31917d900a65fa8aa117ce2f8c3508a69166e182c27c807100e61c9c39488f312ae2ed44d0830a803b01941ca401997c60004003800517ce2fc45348b370c162fac5f481a100da018c06a8029001600040028be317e22f9c5f58be9034201b403184f9003a001c25c80cd17d201640d082f90a5201ac21980a70a7a024c00c804b00fa091c037402997da24ac0d9849f0b6e039406d896d12ca066c16e401d97d212e45f582f9063203d407c86ff17da13d4027852909360b04034803a80132f8c3508a6917ce2cdc3058bef00de010c5c284ed00122aac009c7610f2a0af425284d480172fdc00b801f00522fd45d38001000e2a8414b90351ea23b146d1816f1d0a03cc0028e2f029e0d342c480131ece157c5f68bf113862f8c5f38a69002a07741058e8d166e182c5f5830f05e600bc00e80ef20ae3f840188e991d420cd40f585591eb2055c01681a903560cb40d080dd07be3914044902303de014c00580511b7609943508a8306463eb411d8fa50cd209c41de402d800a2f9c5fa8bf1003e415c000800715420a5c81a8f511d8a368c0b78e8501e638bc1a685891ece157c5f18063005a00cc039807f1efa408c00d8fa50a660932019cbe317e229a40008007000a2f9c59b860b00c600b41438ac512ad00c60008007000a2fc45f18be7005e00a400f8bf5174e2a840778fe120ae00745f582f3206a) (ReplayFast.packedGroup 2 0x117ee2fc45df81ce80032fc45df8001042e2faa000c001177e2fc2000c01717ee2fc40028be70002001c5f58be3003200745f18001000e00145f8801900062fd40098be700562cdc3058beb05e600240628593066e06fa004cf511d8a368c0b780011d0a03cc0028e2f029e0d342c4801917d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080400000020000040000000000000000000000480100000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080400000020000040000000000000000000000480100000a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080400000020000040000000000000000000000480100000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 76, 87, 90, 182, 205, 234, 243, 251] 0x8080400000020000040000000000000000000000480100000a0000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
